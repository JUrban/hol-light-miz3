(*                (c) Copyright, Bill Richter 2013                           *)
(*          Distributed under the same license as HOL Light                  *)
(*                                                                           *)
(* An ongoing readable.ml port of Multivariate/topology.ml with 3 features:  *)
(* 1) A topological space will be an ordered pair α = (X, L), where L is the *)
(* the set of open sets on X.  topology.ml defines a topological space to be *)
(* just L, and the topspace X is defined as UNIONS L.                        *)
(* 2) Result about Connectiveness, limit points, interior and closure  are   *)
(* first proved for general topological spaces and then specialized to       *)
(* Euclidean space.                                                          *)
(* 3)All general topology theorems using subtopology α u have antecedent     *)
(* u ⊂ topspace α.                                                           *)
(* The math character ━ is used for DIFF.                                    *)
(* This file, together with from_topology.ml, shows that all of              *)
(* Multivariate/topology.ml is either ported/modified here, or else run on   *)
(* top of this file.                                                         *)
(* Thanks to Vince Aravantinos for improving the proofs of OPEN_BALL,        *)
(* CONNECTED_OPEN_IN_EQ, CONNECTED_CLOSED_IN_EQ and INTERIOR_EQ.             *)

needs "RichterHilbertAxiomGeometry/readable.ml";;
needs "Multivariate/determinants.ml";;

ParseAsInfix("∉",(11, "right"));;

let NOTIN = NewDefinition `;
  ∀a l. a ∉ l ⇔ ¬(a ∈ l)`;;

let DIFF_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:28:4:DIFF_UNION:0" {miz|!(u:?354081->bool) (s:?354081->bool) (t:?354081->bool).
    (u:?354081->bool) DIFF ((s:?354081->bool) UNION (t:?354081->bool)) =
    ((u:?354081->bool) DIFF (s:?354081->bool)) INTER
    ((u:?354081->bool) DIFF (t:?354081->bool)) [1] by StepToTactic " set";
|miz});;

let DIFF_INTER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:32:4:DIFF_INTER:0" {miz|!(u:?354112->bool) (s:?354112->bool) (t:?354112->bool).
    (u:?354112->bool) DIFF (s:?354112->bool) INTER (t:?354112->bool) =
    (u:?354112->bool) DIFF (s:?354112->bool) UNION
    (u:?354112->bool) DIFF (t:?354112->bool) [1] by StepToTactic " set";
|miz});;

let DIFF_REFL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:36:4:DIFF_REFL:0" {miz|!(u:?354135->bool) (t:?354135->bool).
    (t:?354135->bool) SUBSET (u:?354135->bool)
    ==> (u:?354135->bool) DIFF
        ((u:?354135->bool) DIFF (t:?354135->bool)) =
        (t:?354135->bool) [1] by StepToTactic " set";
|miz});;

let DIFF_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:40:4:DIFF_SUBSET:0" {miz|!(u:?354162->bool) (s:?354162->bool) (t:?354162->bool).
    (s:?354162->bool) SUBSET (t:?354162->bool)
    ==> (s:?354162->bool) DIFF (u:?354162->bool) SUBSET
        (t:?354162->bool) DIFF (u:?354162->bool) [1] by StepToTactic " set";
|miz});;

let DOUBLE_DIFF_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:44:4:DOUBLE_DIFF_UNION:0" {miz|!(A:?354190->bool) (s:?354190->bool) (t:?354190->bool).
    (A:?354190->bool) DIFF (s:?354190->bool) DIFF (t:?354190->bool) =
    (A:?354190->bool) DIFF ((s:?354190->bool) UNION (t:?354190->bool)) [1] by StepToTactic " set";
|miz});;

let SUBSET_COMPLEMENT = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:48:4:SUBSET_COMPLEMENT:0" {miz|!(s:?354223->bool) (t:?354223->bool) (A:?354223->bool).
    (s:?354223->bool) SUBSET (A:?354223->bool)
    ==> ((s:?354223->bool) SUBSET
         (A:?354223->bool) DIFF (t:?354223->bool)) =
        (s:?354223->bool) INTER (t:?354223->bool) =
        {} [1] by StepToTactic " set";
|miz});;

let COMPLEMENT_DISJOINT = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:52:4:COMPLEMENT_DISJOINT:0" {miz|!(A:?354256->bool) (s:?354256->bool) (t:?354256->bool).
    (s:?354256->bool) SUBSET (A:?354256->bool)
    ==> ((s:?354256->bool) SUBSET (t:?354256->bool)) =
        (s:?354256->bool) INTER
        ((A:?354256->bool) DIFF (t:?354256->bool)) =
        {} [1] by StepToTactic " set";
|miz});;

let COMPLEMENT_DUALITY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:56:4:COMPLEMENT_DUALITY:0" {miz|!(A:?354293->bool) (s:?354293->bool) (t:?354293->bool).
    (s:?354293->bool) SUBSET (A:?354293->bool) /\
    (t:?354293->bool) SUBSET (A:?354293->bool)
    ==> ((s:?354293->bool) = (t:?354293->bool)) =
        (A:?354293->bool) DIFF (s:?354293->bool) =
        (A:?354293->bool) DIFF (t:?354293->bool) [1] by StepToTactic " set";
|miz});;

let COMPLEMENT_DUALITY_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:60:4:COMPLEMENT_DUALITY_UNION:0" {miz|parameter u be ?354344->bool;
!(A:?354344->bool) (s:?354344->bool) (t:?354344->bool).
    (s:?354344->bool) SUBSET (A:?354344->bool) /\
    (t:?354344->bool) SUBSET (A:?354344->bool) /\
    (u:?354344->bool) SUBSET (A:?354344->bool)
    ==> ((s:?354344->bool) = (t:?354344->bool) UNION (u:?354344->bool)) =
        (A:?354344->bool) DIFF (s:?354344->bool) =
        ((A:?354344->bool) DIFF (t:?354344->bool)) INTER
        ((A:?354344->bool) DIFF (u:?354344->bool)) [1] by StepToTactic " set";
|miz});;

let SUBSET_DUALITY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:64:4:SUBSET_DUALITY:0" {miz|!(s:?354371->bool) (t:?354371->bool) (u:?354371->bool).
    (t:?354371->bool) SUBSET (u:?354371->bool)
    ==> (s:?354371->bool) DIFF (u:?354371->bool) SUBSET
        (s:?354371->bool) DIFF (t:?354371->bool) [1] by StepToTactic " set";
|miz});;

let COMPLEMENT_INTER_DIFF = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:68:4:COMPLEMENT_INTER_DIFF:0" {miz|!(A:?354401->bool) (s:?354401->bool) (t:?354401->bool).
    (s:?354401->bool) SUBSET (A:?354401->bool)
    ==> (s:?354401->bool) DIFF (t:?354401->bool) =
        (s:?354401->bool) INTER
        ((A:?354401->bool) DIFF (t:?354401->bool)) [1] by StepToTactic " set";
|miz});;

let INTERS_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:72:4:INTERS_SUBSET:0" {miz|!(f:(?354436->bool)->bool) (t:?354436->bool).
    ~((f:(?354436->bool)->bool) = {}) /\
    (!(s:?354436->bool).
         (s:?354436->bool) IN (f:(?354436->bool)->bool)
         ==> (s:?354436->bool) SUBSET (t:?354436->bool))
    ==> (INTERS:((?354436->bool)->bool)->?354436->bool)
        (f:(?354436->bool)->bool) SUBSET
        (t:?354436->bool) [1] by StepToTactic " set";
|miz});;

let IN_SET_FUNCTION_PREDICATE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:76:4:IN_SET_FUNCTION_PREDICATE:0" {miz|!(x:?354475) (f:?354479->?354475) (P:?354479->bool).
    ((x:?354475) IN
     {(f:?354479->?354475) (y:?354479) | (P:?354479->bool) (y:?354479)}) =
    (?(y:?354479).
         (x:?354475) = (f:?354479->?354475) (y:?354479) /\
         (P:?354479->bool) (y:?354479)) [1] by StepToTactic " set";
|miz});;

let INTER_TENSOR = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:80:4:INTER_TENSOR:0" {miz|!(s:?354515->bool) (s':?354515->bool) (t:?354515->bool) (t':?354515->bool).
    (s:?354515->bool) SUBSET (s':?354515->bool) /\
    (t:?354515->bool) SUBSET (t':?354515->bool)
    ==> (s:?354515->bool) INTER (t:?354515->bool) SUBSET
        (s':?354515->bool) INTER (t':?354515->bool) [1] by StepToTactic " set";
|miz});;

let UNION_TENSOR = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:84:4:UNION_TENSOR:0" {miz|!(s:?354551->bool) (s':?354551->bool) (t:?354551->bool) (t':?354551->bool).
    (s:?354551->bool) SUBSET (s':?354551->bool) /\
    (t:?354551->bool) SUBSET (t':?354551->bool)
    ==> (s:?354551->bool) UNION (t:?354551->bool) SUBSET
        (s':?354551->bool) UNION (t':?354551->bool) [1] by StepToTactic " set";
|miz});;

let ExistsTensorInter = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:88:4:ExistsTensorInter:0" {miz|!(F':(?354584->bool)->bool) (G:(?354584->bool)->bool) (H:(?354584->bool)->bool).
    (!(x:?354584->bool) (y:?354584->bool).
         (F':(?354584->bool)->bool) (x:?354584->bool) /\
         (G:(?354584->bool)->bool) (y:?354584->bool)
         ==> (H:(?354584->bool)->bool)
             ((x:?354584->bool) INTER (y:?354584->bool)))
    ==> (?(x:?354584->bool).
             (F':(?354584->bool)->bool) (x:?354584->bool)) /\
        (?(y:?354584->bool).
             (G:(?354584->bool)->bool) (y:?354584->bool))
    ==> (?(z:?354584->bool).
             (H:(?354584->bool)->bool) (z:?354584->bool)) [1] by StepToTactic " fol";
|miz});;

let istopology = NewDefinition `;
  istopology (X, L)  ⇔
  (∀U. U ∈ L  ⇒  U ⊂ X)  ∧  ∅ ∈ L  ∧  X ∈ L  ∧
  (∀s t. s ∈ L ∧ t ∈ L  ⇒ s ∩ t ∈ L)  ∧ ∀k. k ⊂ L  ⇒  UNIONS k ∈ L`;;

let UnderlyingSpace = NewDefinition `;
  UnderlyingSpace α = FST α`;;

let OpenSets = NewDefinition `;
  OpenSets α = SND α`;;

let ExistsTopology = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:104:4:ExistsTopology:0" {miz|!(X:?354705->bool).
    ?(alpha:(?354705->bool)#((?354705->bool)->bool)).
        (istopology:(?354705->bool)#((?354705->bool)->bool)->bool)
        (alpha:(?354705->bool)#((?354705->bool)->bool)) /\
        (UnderlyingSpace:(?354705->bool)#((?354705->bool)->bool)->?354705->bool)
        (alpha:(?354705->bool)#((?354705->bool)->bool)) =
        (X:?354705->bool) [1] by StringToTactic "\n    intro_TAC !X;\n    consider L such that L = {U | U SUBSET X}     [Lexists] by fol;\n    exists_TAC (X, L);\n    rewrite istopology IN_ELIM_THM Lexists UnderlyingSpace;\n    set;\n ";
|miz});;

let topology_tybij_th = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:116:4:topology_tybij_th:0" {miz|?(t:(?354746->bool)#((?354746->bool)->bool)).
    (istopology:(?354746->bool)#((?354746->bool)->bool)->bool)
    (t:(?354746->bool)#((?354746->bool)->bool)) [1] by StepToTactic " fol ExistsTopology";
|miz});;

let topology_tybij =
  new_type_definition "topology" ("mk_topology","dest_topology")
  topology_tybij_th;;

let ISTOPOLOGYdest_topology = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:124:4:ISTOPOLOGYdest_topology:0" {miz|!(alpha:(?354755)topology).
    (istopology:(?354755->bool)#((?354755->bool)->bool)->bool)
    ((dest_topology:(?354755)topology->(?354755->bool)#((?354755->bool)->bool))
    (alpha:(?354755)topology)) [1] by StepToTactic " fol topology_tybij";
|miz});;

let OpenIn = NewDefinition `;
  ∀α. open_in α = OpenSets (dest_topology α)`;;

let topspace = NewDefinition `;
  ∀α. topspace α = UnderlyingSpace (dest_topology  α)`;;

let TopologyPAIR = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:134:4:TopologyPAIR:0" {miz|!(alpha:(?354801)topology).
    (dest_topology:(?354801)topology->(?354801->bool)#((?354801->bool)->bool))
    (alpha:(?354801)topology) =
    (topspace:(?354801)topology->?354801->bool)
    (alpha:(?354801)topology),
    (open_in:(?354801)topology->(?354801->bool)->bool)
    (alpha:(?354801)topology) [1] by StepToTactic " rewrite PAIR_EQ OpenIn topspace UnderlyingSpace OpenSets";
|miz});;

let Topology_Eq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:138:4:Topology_Eq:0" {miz|!(alpha:(?354821)topology) (beta:(?354821)topology).
    ((topspace:(?354821)topology->?354821->bool)
     (alpha:(?354821)topology) =
     (topspace:(?354821)topology->?354821->bool)
     (beta:(?354821)topology) /\
     (!(U:?354821->bool).
          (open_in:(?354821)topology->(?354821->bool)->bool)
          (alpha:(?354821)topology)
          (U:?354821->bool) =
          (open_in:(?354821)topology->(?354821->bool)->bool)
          (beta:(?354821)topology)
          (U:?354821->bool))) =
    (alpha:(?354821)topology) =
    (beta:(?354821)topology) [1] by StringToTactic "\n    intro_TAC !alpha beta;\n    eq_tac     [Right] by fol;\n    intro_TAC H1 H2;\n    dest_topology alpha = dest_topology beta     [] by simplify TopologyPAIR PAIR_EQ H1 H2 FUN_EQ_THM;\n    fol - topology_tybij;\n ";
|miz});;

let OpenInCLAUSES = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:151:4:OpenInCLAUSES:0" {miz|!(alpha:(?354934)topology) (X:?354934->bool).
    (topspace:(?354934)topology->?354934->bool)
    (alpha:(?354934)topology) =
    (X:?354934->bool)
    ==> (!(U:?354934->bool).
             (open_in:(?354934)topology->(?354934->bool)->bool)
             (alpha:(?354934)topology)
             (U:?354934->bool)
             ==> (U:?354934->bool) SUBSET (X:?354934->bool)) /\
        (open_in:(?354934)topology->(?354934->bool)->bool)
        (alpha:(?354934)topology)
        {} /\
        (open_in:(?354934)topology->(?354934->bool)->bool)
        (alpha:(?354934)topology)
        (X:?354934->bool) /\
        (!(s:?354934->bool) (t:?354934->bool).
             (open_in:(?354934)topology->(?354934->bool)->bool)
             (alpha:(?354934)topology)
             (s:?354934->bool) /\
             (open_in:(?354934)topology->(?354934->bool)->bool)
             (alpha:(?354934)topology)
             (t:?354934->bool)
             ==> (open_in:(?354934)topology->(?354934->bool)->bool)
                 (alpha:(?354934)topology)
                 ((s:?354934->bool) INTER (t:?354934->bool))) /\
        (!(k:(?354934->bool)->bool).
             (!(s:?354934->bool).
                  (s:?354934->bool) IN (k:(?354934->bool)->bool)
                  ==> (open_in:(?354934)topology->(?354934->bool)->bool)
                      (alpha:(?354934)topology)
                      (s:?354934->bool))
             ==> (open_in:(?354934)topology->(?354934->bool)->bool)
                 (alpha:(?354934)topology)
                 ((UNIONS:((?354934->bool)->bool)->?354934->bool)
                 (k:(?354934->bool)->bool))) [1] by StringToTactic "\n    intro_TAC !alpha X, H1;\n    consider L such that L = open_in alpha     [Ldef] by fol;\n    istopology (X, L)     [] by fol H1 Ldef TopologyPAIR PAIR_EQ ISTOPOLOGYdest_topology;\n    fol Ldef - istopology IN SUBSET;\n ";
|miz});;

let OPEN_IN_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:165:4:OPEN_IN_SUBSET:0" {miz|!(alpha:(?354970)topology) (s:?354970->bool).
    (open_in:(?354970)topology->(?354970->bool)->bool)
    (alpha:(?354970)topology)
    (s:?354970->bool)
    ==> (s:?354970->bool) SUBSET
        (topspace:(?354970)topology->?354970->bool)
        (alpha:(?354970)topology) [1] by StepToTactic " fol OpenInCLAUSES";
|miz});;

let OPEN_IN_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:169:4:OPEN_IN_EMPTY:0" {miz|!(alpha:(?354979)topology).
    (open_in:(?354979)topology->(?354979->bool)->bool)
    (alpha:(?354979)topology)
    {} [1] by StepToTactic " fol OpenInCLAUSES";
|miz});;

let OPEN_IN_INTER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:173:4:OPEN_IN_INTER:0" {miz|!(alpha:(?355008)topology) (s:?355008->bool) (t:?355008->bool).
    (open_in:(?355008)topology->(?355008->bool)->bool)
    (alpha:(?355008)topology)
    (s:?355008->bool) /\
    (open_in:(?355008)topology->(?355008->bool)->bool)
    (alpha:(?355008)topology)
    (t:?355008->bool)
    ==> (open_in:(?355008)topology->(?355008->bool)->bool)
        (alpha:(?355008)topology)
        ((s:?355008->bool) INTER (t:?355008->bool)) [1] by StepToTactic " fol OpenInCLAUSES";
|miz});;

let OPEN_IN_UNIONS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:177:4:OPEN_IN_UNIONS:0" {miz|!(alpha:(?355036)topology) (k:(?355036->bool)->bool).
    (!(s:?355036->bool).
         (s:?355036->bool) IN (k:(?355036->bool)->bool)
         ==> (open_in:(?355036)topology->(?355036->bool)->bool)
             (alpha:(?355036)topology)
             (s:?355036->bool))
    ==> (open_in:(?355036)topology->(?355036->bool)->bool)
        (alpha:(?355036)topology)
        ((UNIONS:((?355036->bool)->bool)->?355036->bool)
        (k:(?355036->bool)->bool)) [1] by StepToTactic " fol OpenInCLAUSES";
|miz});;

let OpenInTopspace = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:181:4:OpenInTopspace:0" {miz|!(alpha:(?355046)topology).
    (open_in:(?355046)topology->(?355046->bool)->bool)
    (alpha:(?355046)topology)
    ((topspace:(?355046)topology->?355046->bool)
    (alpha:(?355046)topology)) [1] by StepToTactic " fol OpenInCLAUSES";
|miz});;

let OPEN_IN_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:185:4:OPEN_IN_UNION:0" {miz|!(alpha:(?355075)topology) (s:?355075->bool) (t:?355075->bool).
    (open_in:(?355075)topology->(?355075->bool)->bool)
    (alpha:(?355075)topology)
    (s:?355075->bool) /\
    (open_in:(?355075)topology->(?355075->bool)->bool)
    (alpha:(?355075)topology)
    (t:?355075->bool)
    ==> (open_in:(?355075)topology->(?355075->bool)->bool)
        (alpha:(?355075)topology)
        ((s:?355075->bool) UNION (t:?355075->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, H;\n    !x. x IN {s, t} <=> x = s \\/ x = t     [] by fol IN_INSERT NOT_IN_EMPTY;\n    fol - UNIONS_2 H OPEN_IN_UNIONS;\n ";
|miz});;

let OPEN_IN_TOPSPACE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:195:4:OPEN_IN_TOPSPACE:0" {miz|!(alpha:(?355110)topology).
    (open_in:(?355110)topology->(?355110->bool)->bool)
    (alpha:(?355110)topology)
    ((topspace:(?355110)topology->?355110->bool)
    (alpha:(?355110)topology)) [1] by StepToTactic " fol OpenInCLAUSES";
|miz});;

let OPEN_IN_INTERS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:199:4:OPEN_IN_INTERS:0" {miz|!(alpha:(?355149)topology) (s:(?355149->bool)->bool).
    (FINITE:((?355149->bool)->bool)->bool) (s:(?355149->bool)->bool) /\
    ~((s:(?355149->bool)->bool) = {}) /\
    (!(t:?355149->bool).
         (t:?355149->bool) IN (s:(?355149->bool)->bool)
         ==> (open_in:(?355149)topology->(?355149->bool)->bool)
             (alpha:(?355149)topology)
             (t:?355149->bool))
    ==> (open_in:(?355149)topology->(?355149->bool)->bool)
        (alpha:(?355149)topology)
        ((INTERS:((?355149->bool)->bool)->?355149->bool)
        (s:(?355149->bool)->bool)) [1] by StringToTactic "\n    intro_TAC !alpha;\n    rewrite IMP_CONJ;\n    MATCH_MP_TAC FINITE_INDUCT;\n    rewrite INTERS_INSERT NOT_INSERT_EMPTY FORALL_IN_INSERT;\n    intro_TAC !x s, H1, xWorks sWorks;\n    assume ~(s = {})     [Nonempty] by simplify INTERS_0 INTER_UNIV xWorks;\n    fol xWorks Nonempty H1 sWorks OPEN_IN_INTER;\n ";
|miz});;

let OPEN_IN_SUBOPEN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:214:4:OPEN_IN_SUBOPEN:0" {miz|!(alpha:(?355191)topology) (s:?355191->bool).
    (open_in:(?355191)topology->(?355191->bool)->bool)
    (alpha:(?355191)topology)
    (s:?355191->bool) =
    (!(x:?355191).
         (x:?355191) IN (s:?355191->bool)
         ==> (?(t:?355191->bool).
                  (open_in:(?355191)topology->(?355191->bool)->bool)
                  (alpha:(?355191)topology)
                  (t:?355191->bool) /\
                  (x:?355191) IN (t:?355191->bool) /\
                  (t:?355191->bool) SUBSET (s:?355191->bool))) [1] by StringToTactic "\n    intro_TAC !alpha s;\n    eq_tac     [Left] by set;\n    intro_TAC ALLtExist;\n    consider f such that\n    !x. x IN s  ==>  open_in alpha (f x) /\\  x IN f x /\\  f x SUBSET s     [fExists] by fol ALLtExist SKOLEM_THM_GEN;\n    s = UNIONS (IMAGE f s)     [] by set -;\n    fol - fExists FORALL_IN_IMAGE OPEN_IN_UNIONS;\n ";
|miz});;

let closed_in = NewDefinition `;
  ∀α s.  closed_in α s  ⇔
      s ⊂ topspace α ∧ open_in α (topspace α ━ s)`;;

let CLOSED_IN_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:232:4:CLOSED_IN_SUBSET:0" {miz|!(alpha:(?355282)topology) (s:?355282->bool).
    (closed_in:(?355282)topology->(?355282->bool)->bool)
    (alpha:(?355282)topology)
    (s:?355282->bool)
    ==> (s:?355282->bool) SUBSET
        (topspace:(?355282)topology->?355282->bool)
        (alpha:(?355282)topology) [1] by StepToTactic " fol closed_in";
|miz});;

let CLOSED_IN_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:236:4:CLOSED_IN_EMPTY:0" {miz|!(alpha:(?355291)topology).
    (closed_in:(?355291)topology->(?355291->bool)->bool)
    (alpha:(?355291)topology)
    {} [1] by StepToTactic " fol closed_in EMPTY_SUBSET DIFF_EMPTY OPEN_IN_TOPSPACE";
|miz});;

let CLOSED_IN_TOPSPACE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:240:4:CLOSED_IN_TOPSPACE:0" {miz|!(alpha:(?355301)topology).
    (closed_in:(?355301)topology->(?355301->bool)->bool)
    (alpha:(?355301)topology)
    ((topspace:(?355301)topology->?355301->bool)
    (alpha:(?355301)topology)) [1] by StepToTactic " fol closed_in SUBSET_REFL DIFF_EQ_EMPTY OPEN_IN_EMPTY";
|miz});;

let CLOSED_IN_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:244:4:CLOSED_IN_UNION:0" {miz|!(alpha:(?355330)topology) (s:?355330->bool) (t:?355330->bool).
    (closed_in:(?355330)topology->(?355330->bool)->bool)
    (alpha:(?355330)topology)
    (s:?355330->bool) /\
    (closed_in:(?355330)topology->(?355330->bool)->bool)
    (alpha:(?355330)topology)
    (t:?355330->bool)
    ==> (closed_in:(?355330)topology->(?355330->bool)->bool)
        (alpha:(?355330)topology)
        ((s:?355330->bool) UNION (t:?355330->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, Hst;\n    fol Hst closed_in DIFF_UNION UNION_SUBSET OPEN_IN_INTER;\n ";
|miz});;

let CLOSED_IN_INTERS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:253:4:CLOSED_IN_INTERS:0" {miz|!(alpha:(?355365)topology) (k:(?355365->bool)->bool).
    ~((k:(?355365->bool)->bool) = {}) /\
    (!(s:?355365->bool).
         (s:?355365->bool) IN (k:(?355365->bool)->bool)
         ==> (closed_in:(?355365)topology->(?355365->bool)->bool)
             (alpha:(?355365)topology)
             (s:?355365->bool))
    ==> (closed_in:(?355365)topology->(?355365->bool)->bool)
        (alpha:(?355365)topology)
        ((INTERS:((?355365->bool)->bool)->?355365->bool)
        (k:(?355365->bool)->bool)) [1] by StringToTactic "\n    intro_TAC !alpha k, H1 H2;\n    consider X such that X = topspace alpha     [Xdef] by fol;\n    simplify GSYM Xdef closed_in DIFF_INTERS SIMPLE_IMAGE;\n    fol H1 H2 Xdef INTERS_SUBSET closed_in FORALL_IN_IMAGE OPEN_IN_UNIONS;\n ";
|miz});;

let CLOSED_IN_FORALL_IN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:264:4:CLOSED_IN_FORALL_IN:0" {miz|!(alpha:(?355444)topology) (P:?355445->bool) (Q:?355445->?355444->bool).
    ~((P:?355445->bool) = {}) /\
    (!(a:?355445).
         (P:?355445->bool) (a:?355445)
         ==> (closed_in:(?355444)topology->(?355444->bool)->bool)
             (alpha:(?355444)topology)
             {(x:?355444) | (Q:?355445->?355444->bool) (a:?355445)
                            (x:?355444)})
    ==> (closed_in:(?355444)topology->(?355444->bool)->bool)
        (alpha:(?355444)topology)
        {(x:?355444) | !(a:?355445).
                           (P:?355445->bool) (a:?355445)
                           ==> (Q:?355445->?355444->bool) (a:?355445)
                               (x:?355444)} [1] by StringToTactic "\n    intro_TAC !alpha P Q, Pnonempty H1;\n    consider f such that f = {{x | Q a x} | P a}     [fDef] by fol;\n    ~(f = {})     [fNonempty] by set fDef Pnonempty;\n    (!a. P a ==> closed_in alpha {x | Q a x})  <=>  (!s. s IN f ==> closed_in alpha s)     [] by simplify fDef FORALL_IN_GSPEC;\n    closed_in alpha (INTERS f)     [] by fol fNonempty H1 - CLOSED_IN_INTERS;\n    MP_TAC -;\n    {x | !a. P a ==> x IN {x | Q a x}} = {x | !a. P a ==> Q a x}     [] by set;\n    simplify fDef INTERS_GSPEC -;\n ";
|miz});;

let CLOSED_IN_INTER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:280:4:CLOSED_IN_INTER:0" {miz|!(alpha:(?355621)topology) (s:?355621->bool) (t:?355621->bool).
    (closed_in:(?355621)topology->(?355621->bool)->bool)
    (alpha:(?355621)topology)
    (s:?355621->bool) /\
    (closed_in:(?355621)topology->(?355621->bool)->bool)
    (alpha:(?355621)topology)
    (t:?355621->bool)
    ==> (closed_in:(?355621)topology->(?355621->bool)->bool)
        (alpha:(?355621)topology)
        ((s:?355621->bool) INTER (t:?355621->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, Hs Ht;\n    rewrite GSYM INTERS_2;\n    MATCH_MP_TAC CLOSED_IN_INTERS;\n    set Hs Ht;\n ";
|miz});;

let OPEN_IN_CLOSED_IN_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:291:4:OPEN_IN_CLOSED_IN_EQ:0" {miz|!(alpha:(?355650)topology) (s:?355650->bool).
    (open_in:(?355650)topology->(?355650->bool)->bool)
    (alpha:(?355650)topology)
    (s:?355650->bool) =
    ((s:?355650->bool) SUBSET
     (topspace:(?355650)topology->?355650->bool)
     (alpha:(?355650)topology) /\
     (closed_in:(?355650)topology->(?355650->bool)->bool)
     (alpha:(?355650)topology)
     ((topspace:(?355650)topology->?355650->bool)
      (alpha:(?355650)topology) DIFF
      (s:?355650->bool))) [1] by StringToTactic "\n    intro_TAC !alpha s;\n    simplify closed_in SUBSET_DIFF OPEN_IN_SUBSET;\n    fol SET_RULE [X DIFF (X DIFF s) = X INTER s  /\\   (s SUBSET X ==> X INTER s = s)] OPEN_IN_SUBSET;\n ";
|miz});;

let OPEN_IN_CLOSED_IN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:301:4:OPEN_IN_CLOSED_IN:0" {miz|parameter alpha be (?355701)topology;
!(s:?355701->bool).
    (s:?355701->bool) SUBSET
    (topspace:(?355701)topology->?355701->bool)
    (alpha:(?355701)topology)
    ==> (open_in:(?355701)topology->(?355701->bool)->bool)
        (alpha:(?355701)topology)
        (s:?355701->bool) =
        (closed_in:(?355701)topology->(?355701->bool)->bool)
        (alpha:(?355701)topology)
        ((topspace:(?355701)topology->?355701->bool)
         (alpha:(?355701)topology) DIFF
         (s:?355701->bool)) [1] by StepToTactic " fol OPEN_IN_CLOSED_IN_EQ";
|miz});;

let OPEN_IN_DIFF = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:306:4:OPEN_IN_DIFF:0" {miz|!(alpha:(?355730)topology) (s:?355730->bool) (t:?355730->bool).
    (open_in:(?355730)topology->(?355730->bool)->bool)
    (alpha:(?355730)topology)
    (s:?355730->bool) /\
    (closed_in:(?355730)topology->(?355730->bool)->bool)
    (alpha:(?355730)topology)
    (t:?355730->bool)
    ==> (open_in:(?355730)topology->(?355730->bool)->bool)
        (alpha:(?355730)topology)
        ((s:?355730->bool) DIFF (t:?355730->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1 H2;\n    consider X such that X = topspace alpha     [Xdef] by fol;\n    fol COMPLEMENT_INTER_DIFF OPEN_IN_SUBSET - H1 H2 closed_in OPEN_IN_INTER;\n ";
|miz});;

let CLOSED_IN_DIFF = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:316:4:CLOSED_IN_DIFF:0" {miz|!(alpha:(?355769)topology) (s:?355769->bool) (t:?355769->bool).
    (closed_in:(?355769)topology->(?355769->bool)->bool)
    (alpha:(?355769)topology)
    (s:?355769->bool) /\
    (open_in:(?355769)topology->(?355769->bool)->bool)
    (alpha:(?355769)topology)
    (t:?355769->bool)
    ==> (closed_in:(?355769)topology->(?355769->bool)->bool)
        (alpha:(?355769)topology)
        ((s:?355769->bool) DIFF (t:?355769->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1 H2;\n    consider X such that X = topspace alpha     [Xdef] by fol;\n    fol COMPLEMENT_INTER_DIFF H1 - OPEN_IN_SUBSET SUBSET_DIFF DIFF_REFL H2 closed_in CLOSED_IN_INTER;\n ";
|miz});;

let CLOSED_IN_UNIONS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:326:4:CLOSED_IN_UNIONS:0" {miz|!(alpha:(?355811)topology) (s:(?355811->bool)->bool).
    (FINITE:((?355811->bool)->bool)->bool) (s:(?355811->bool)->bool) /\
    (!(t:?355811->bool).
         (t:?355811->bool) IN (s:(?355811->bool)->bool)
         ==> (closed_in:(?355811)topology->(?355811->bool)->bool)
             (alpha:(?355811)topology)
             (t:?355811->bool))
    ==> (closed_in:(?355811)topology->(?355811->bool)->bool)
        (alpha:(?355811)topology)
        ((UNIONS:((?355811->bool)->bool)->?355811->bool)
        (s:(?355811->bool)->bool)) [1] by StringToTactic "\n    intro_TAC !alpha;\n    rewrite IMP_CONJ;\n    MATCH_MP_TAC FINITE_INDUCT;\n    fol UNIONS_INSERT UNIONS_0 CLOSED_IN_EMPTY IN_INSERT CLOSED_IN_UNION;\n ";
|miz});;

let subtopology = NewDefinition `;
  ∀α u.  subtopology α u = mk_topology (u, {s ∩ u | open_in α s})`;;

let IstopologySubtopology = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:341:4:IstopologySubtopology:0" {miz|!(alpha:(A)topology) (u:A->bool).
    (u:A->bool) SUBSET
    (topspace:(A)topology->A->bool) (alpha:(A)topology)
    ==> (istopology:(A->bool)#((A->bool)->bool)->bool)
        ((u:A->bool),
         {(s:A->bool) INTER (u:A->bool) | (open_in:(A)topology->(A->bool)->bool)
                                          (alpha:(A)topology)
                                          (s:A->bool)}) [1] by StringToTactic "\n    intro_TAC !alpha u, H1;\n    {} = {} INTER u /\\  open_in alpha {}     [emptysetOpen] by fol INTER_EMPTY OPEN_IN_EMPTY;\n    u = topspace alpha INTER u /\\  open_in alpha (topspace alpha)     [uOpen] by fol OPEN_IN_TOPSPACE H1 INTER_COMM SUBSET_INTER_ABSORPTION;\n    !s' s. open_in alpha s' /\\  open_in alpha s  ==>  open_in alpha (s' INTER s)  /\\ \n    (s' INTER u) INTER (s INTER u) = (s' INTER s) INTER u     [interOpen]\n    proof\n      intro_TAC !s' s, H1 H2;\n      set MESON [H1; H2; OPEN_IN_INTER] [open_in alpha (s' INTER s)];\n    qed;\n    !k. k SUBSET {s | open_in alpha s}  ==>  open_in alpha (UNIONS k)  /\\ \n    UNIONS (IMAGE (\\ s. s INTER u) k) = (UNIONS k) INTER u     [unionsOpen]\n    proof\n      intro_TAC !k, kProp;\n      open_in alpha (UNIONS k)     [] by fol kProp SUBSET IN_ELIM_THM OPEN_IN_UNIONS;\n      simplify - UNIONS_IMAGE UNIONS_GSPEC INTER_UNIONS;\n    qed;\n    {s INTER u | open_in alpha s} = IMAGE (\\ s. s INTER u) {s | open_in alpha s}     [] by set;\n    simplify istopology IN_SET_FUNCTION_PREDICATE LEFT_IMP_EXISTS_THM INTER_SUBSET - FORALL_SUBSET_IMAGE;\n    fol  emptysetOpen uOpen interOpen unionsOpen;\n ";
|miz});;

let OpenInSubtopology = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:367:4:OpenInSubtopology:0" {miz|!(alpha:(?356118)topology) (u:?356118->bool) (s:?356118->bool).
    (u:?356118->bool) SUBSET
    (topspace:(?356118)topology->?356118->bool)
    (alpha:(?356118)topology)
    ==> (open_in:(?356118)topology->(?356118->bool)->bool)
        ((subtopology:(?356118)topology->(?356118->bool)->(?356118)topology)
         (alpha:(?356118)topology)
        (u:?356118->bool))
        (s:?356118->bool) =
        (?(t:?356118->bool).
             (open_in:(?356118)topology->(?356118->bool)->bool)
             (alpha:(?356118)topology)
             (t:?356118->bool) /\
             (s:?356118->bool) =
             (t:?356118->bool) INTER (u:?356118->bool)) [1] by StringToTactic "\n    intro_TAC !alpha u s, H1;\n    open_in (subtopology alpha u) = OpenSets (u,{s INTER u | open_in alpha s})     [] by fol subtopology H1 IstopologySubtopology topology_tybij OpenIn;\n    rewrite - OpenSets PAIR_EQ SND EXTENSION IN_ELIM_THM;\n ";
|miz});;

let TopspaceSubtopology = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:378:4:TopspaceSubtopology:0" {miz|!(alpha:(?356168)topology) (u:?356168->bool).
    (u:?356168->bool) SUBSET
    (topspace:(?356168)topology->?356168->bool)
    (alpha:(?356168)topology)
    ==> (topspace:(?356168)topology->?356168->bool)
        ((subtopology:(?356168)topology->(?356168->bool)->(?356168)topology)
         (alpha:(?356168)topology)
        (u:?356168->bool)) =
        (u:?356168->bool) [1] by StringToTactic "\n    intro_TAC !alpha u , H1;\n    topspace (subtopology alpha u) = UnderlyingSpace (u,{s INTER u | open_in alpha s})     [] by fol subtopology H1 IstopologySubtopology topology_tybij topspace;\n    rewrite - UnderlyingSpace PAIR_EQ FST;\n    fol  INTER_COMM H1 SUBSET_INTER_ABSORPTION;\n ";
|miz});;

let OpenInRefl = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:389:4:OpenInRefl:0" {miz|!(alpha:(?356226)topology) (s:?356226->bool).
    (s:?356226->bool) SUBSET
    (topspace:(?356226)topology->?356226->bool)
    (alpha:(?356226)topology)
    ==> (open_in:(?356226)topology->(?356226->bool)->bool)
        ((subtopology:(?356226)topology->(?356226->bool)->(?356226)topology)
         (alpha:(?356226)topology)
        (s:?356226->bool))
        (s:?356226->bool) [1] by StepToTactic " fol TopspaceSubtopology OPEN_IN_TOPSPACE";
|miz});;

let ClosedInRefl = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:393:4:ClosedInRefl:0" {miz|!(alpha:(?356248)topology) (s:?356248->bool).
    (s:?356248->bool) SUBSET
    (topspace:(?356248)topology->?356248->bool)
    (alpha:(?356248)topology)
    ==> (closed_in:(?356248)topology->(?356248->bool)->bool)
        ((subtopology:(?356248)topology->(?356248->bool)->(?356248)topology)
         (alpha:(?356248)topology)
        (s:?356248->bool))
        (s:?356248->bool) [1] by StepToTactic " fol TopspaceSubtopology CLOSED_IN_TOPSPACE";
|miz});;

let ClosedInSubtopology = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:397:4:ClosedInSubtopology:0" {miz|!(alpha:(?356297)topology) (u:?356297->bool) (C:?356297->bool).
    (u:?356297->bool) SUBSET
    (topspace:(?356297)topology->?356297->bool)
    (alpha:(?356297)topology)
    ==> (closed_in:(?356297)topology->(?356297->bool)->bool)
        ((subtopology:(?356297)topology->(?356297->bool)->(?356297)topology)
         (alpha:(?356297)topology)
        (u:?356297->bool))
        (C:?356297->bool) =
        (?(D:?356297->bool).
             (closed_in:(?356297)topology->(?356297->bool)->bool)
             (alpha:(?356297)topology)
             (D:?356297->bool) /\
             (C:?356297->bool) =
             (D:?356297->bool) INTER (u:?356297->bool)) [1] by StringToTactic "\n    intro_TAC !alpha u C, H1;\n    consider X such that\n    X = topspace alpha /\\  u SUBSET X     [Xdef] by fol H1;\n    closed_in (subtopology alpha u) C  <=>\n    ?t. C SUBSET u /\\  t SUBSET X /\\  open_in alpha t /\\  u DIFF C = t INTER u     [] by fol closed_in H1 Xdef OpenInSubtopology OPEN_IN_SUBSET TopspaceSubtopology;\n    closed_in (subtopology alpha u) C  <=>\n    ?D. C SUBSET u /\\  D SUBSET X /\\  open_in alpha (X DIFF D) /\\  u DIFF C = (X DIFF D) INTER u     []\n    proof\n      rewrite -;\n      eq_tac     [Left]\n      proof\n        STRIP_TAC;     exists_TAC X DIFF t;\n        ASM_SIMP_TAC H1 OPEN_IN_SUBSET DIFF_REFL SUBSET_DIFF;\n      qed;\n      STRIP_TAC;     exists_TAC X DIFF D;\n      ASM_SIMP_TAC SUBSET_DIFF;\n    qed;\n    simplify - GSYM Xdef H1 closed_in;\n    !D C. C SUBSET u /\\  u DIFF C = (X DIFF D) INTER u  <=>  C = D INTER u     [] by set Xdef DIFF_REFL INTER_SUBSET;\n    fol -;\n ";
|miz});;

let OPEN_IN_SUBTOPOLOGY_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:425:4:OPEN_IN_SUBTOPOLOGY_EMPTY:0" {miz|!(alpha:(?356456)topology) (s:?356456->bool).
    (open_in:(?356456)topology->(?356456->bool)->bool)
    ((subtopology:(?356456)topology->(?356456->bool)->(?356456)topology)
     (alpha:(?356456)topology)
    {})
    (s:?356456->bool) =
    (s:?356456->bool) =
    {} [1] by StringToTactic "\n    simplify EMPTY_SUBSET OpenInSubtopology INTER_EMPTY;\n    fol  OPEN_IN_EMPTY;\n ";
|miz});;

let CLOSED_IN_SUBTOPOLOGY_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:434:4:CLOSED_IN_SUBTOPOLOGY_EMPTY:0" {miz|!(alpha:(?356478)topology) (s:?356478->bool).
    (closed_in:(?356478)topology->(?356478->bool)->bool)
    ((subtopology:(?356478)topology->(?356478->bool)->(?356478)topology)
     (alpha:(?356478)topology)
    {})
    (s:?356478->bool) =
    (s:?356478->bool) =
    {} [1] by StringToTactic "\n    simplify EMPTY_SUBSET ClosedInSubtopology INTER_EMPTY;\n    fol  CLOSED_IN_EMPTY;\n ";
|miz});;

let SUBTOPOLOGY_TOPSPACE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:443:4:SUBTOPOLOGY_TOPSPACE:0" {miz|!(alpha:(?356491)topology).
    (subtopology:(?356491)topology->(?356491->bool)->(?356491)topology)
    (alpha:(?356491)topology)
    ((topspace:(?356491)topology->?356491->bool)
    (alpha:(?356491)topology)) =
    (alpha:(?356491)topology) [1] by StringToTactic "\n    intro_TAC !alpha;\n    topspace (subtopology alpha (topspace alpha)) = topspace alpha     [topXsub] by simplify SUBSET_REFL TopspaceSubtopology;\n    simplify topXsub GSYM Topology_Eq;\n    fol MESON [SUBSET_REFL] [topspace alpha SUBSET topspace alpha] OpenInSubtopology OPEN_IN_SUBSET SUBSET_INTER_ABSORPTION;\n ";
|miz});;

let OpenInImpSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:454:4:OpenInImpSubset:0" {miz|!(alpha:(?356532)topology) (s:?356532->bool) (t:?356532->bool).
    (s:?356532->bool) SUBSET
    (topspace:(?356532)topology->?356532->bool)
    (alpha:(?356532)topology)
    ==> (open_in:(?356532)topology->(?356532->bool)->bool)
        ((subtopology:(?356532)topology->(?356532->bool)->(?356532)topology)
         (alpha:(?356532)topology)
        (s:?356532->bool))
        (t:?356532->bool)
    ==> (t:?356532->bool) SUBSET (s:?356532->bool) [1] by StepToTactic " fol OpenInSubtopology INTER_SUBSET";
|miz});;

let ClosedInImpSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:459:4:ClosedInImpSubset:0" {miz|!(alpha:(?356563)topology) (s:?356563->bool) (t:?356563->bool).
    (s:?356563->bool) SUBSET
    (topspace:(?356563)topology->?356563->bool)
    (alpha:(?356563)topology)
    ==> (closed_in:(?356563)topology->(?356563->bool)->bool)
        ((subtopology:(?356563)topology->(?356563->bool)->(?356563)topology)
         (alpha:(?356563)topology)
        (s:?356563->bool))
        (t:?356563->bool)
    ==> (t:?356563->bool) SUBSET (s:?356563->bool) [1] by StepToTactic " fol ClosedInSubtopology INTER_SUBSET";
|miz});;

let OpenInSubtopologyUnion = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:464:4:OpenInSubtopologyUnion:0" {miz|!(alpha:(?356630)topology) (s:?356630->bool) (t:?356630->bool) (u:?356630->bool).
    (t:?356630->bool) SUBSET
    (topspace:(?356630)topology->?356630->bool)
    (alpha:(?356630)topology) /\
    (u:?356630->bool) SUBSET
    (topspace:(?356630)topology->?356630->bool)
    (alpha:(?356630)topology)
    ==> (open_in:(?356630)topology->(?356630->bool)->bool)
        ((subtopology:(?356630)topology->(?356630->bool)->(?356630)topology)
         (alpha:(?356630)topology)
        (t:?356630->bool))
        (s:?356630->bool) /\
        (open_in:(?356630)topology->(?356630->bool)->bool)
        ((subtopology:(?356630)topology->(?356630->bool)->(?356630)topology)
         (alpha:(?356630)topology)
        (u:?356630->bool))
        (s:?356630->bool)
    ==> (open_in:(?356630)topology->(?356630->bool)->bool)
        ((subtopology:(?356630)topology->(?356630->bool)->(?356630)topology)
         (alpha:(?356630)topology)
        ((t:?356630->bool) UNION (u:?356630->bool)))
        (s:?356630->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t u, Ht Hu;\n    simplify Ht Hu Ht Hu UNION_SUBSET OpenInSubtopology;\n    intro_TAC sOpenSub_t sOpenSub_u;\n    consider a b such that\n    open_in alpha a  /\\   s = a INTER t  /\\ \n    open_in alpha b  /\\   s = b INTER u     [abExist] by fol sOpenSub_t sOpenSub_u;\n    exists_TAC a INTER b;\n    set MESON [abExist; OPEN_IN_INTER] [open_in alpha (a INTER b)] abExist;\n ";
|miz});;

let ClosedInSubtopologyUnion = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:481:4:ClosedInSubtopologyUnion:0" {miz|!(alpha:(?356730)topology) (s:?356730->bool) (t:?356730->bool) (u:?356730->bool).
    (t:?356730->bool) SUBSET
    (topspace:(?356730)topology->?356730->bool)
    (alpha:(?356730)topology) /\
    (u:?356730->bool) SUBSET
    (topspace:(?356730)topology->?356730->bool)
    (alpha:(?356730)topology)
    ==> (closed_in:(?356730)topology->(?356730->bool)->bool)
        ((subtopology:(?356730)topology->(?356730->bool)->(?356730)topology)
         (alpha:(?356730)topology)
        (t:?356730->bool))
        (s:?356730->bool) /\
        (closed_in:(?356730)topology->(?356730->bool)->bool)
        ((subtopology:(?356730)topology->(?356730->bool)->(?356730)topology)
         (alpha:(?356730)topology)
        (u:?356730->bool))
        (s:?356730->bool)
    ==> (closed_in:(?356730)topology->(?356730->bool)->bool)
        ((subtopology:(?356730)topology->(?356730->bool)->(?356730)topology)
         (alpha:(?356730)topology)
        ((t:?356730->bool) UNION (u:?356730->bool)))
        (s:?356730->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t u, Ht Hu;\n    simplify Ht Hu Ht Hu UNION_SUBSET ClosedInSubtopology;\n    intro_TAC sClosedSub_t sClosedSub_u;\n    consider a b such that\n    closed_in alpha a  /\\   s = a INTER t  /\\ \n    closed_in alpha b  /\\   s = b INTER u     [abExist] by fol sClosedSub_t sClosedSub_u;\n    exists_TAC a INTER b;\n    set MESON [abExist; CLOSED_IN_INTER] [closed_in alpha (a INTER b)] abExist;\n ";
|miz});;

let OpenInSubtopologyInterOpen = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:498:4:OpenInSubtopologyInterOpen:0" {miz|!(alpha:(?356820)topology) (s:?356820->bool) (t:?356820->bool) (u:?356820->bool).
    (u:?356820->bool) SUBSET
    (topspace:(?356820)topology->?356820->bool)
    (alpha:(?356820)topology)
    ==> (open_in:(?356820)topology->(?356820->bool)->bool)
        ((subtopology:(?356820)topology->(?356820->bool)->(?356820)topology)
         (alpha:(?356820)topology)
        (u:?356820->bool))
        (s:?356820->bool) /\
        (open_in:(?356820)topology->(?356820->bool)->bool)
        (alpha:(?356820)topology)
        (t:?356820->bool)
    ==> (open_in:(?356820)topology->(?356820->bool)->bool)
        ((subtopology:(?356820)topology->(?356820->bool)->(?356820)topology)
         (alpha:(?356820)topology)
        (u:?356820->bool))
        ((s:?356820->bool) INTER (t:?356820->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t u, H1, sOpenSub_t tOpen;\n    consider a b such that\n    open_in alpha a  /\\   s = a INTER u  /\\   b = a INTER t     [aExists] by fol sOpenSub_t H1 OpenInSubtopology;\n    fol - tOpen OPEN_IN_INTER INTER_ACI H1 OpenInSubtopology;\n ";
|miz});;

let OpenInOpenInter = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:511:4:OpenInOpenInter:0" {miz|!(alpha:(?356882)topology) (u:?356882->bool) (s:?356882->bool).
    (u:?356882->bool) SUBSET
    (topspace:(?356882)topology->?356882->bool)
    (alpha:(?356882)topology)
    ==> (open_in:(?356882)topology->(?356882->bool)->bool)
        (alpha:(?356882)topology)
        (s:?356882->bool)
    ==> (open_in:(?356882)topology->(?356882->bool)->bool)
        ((subtopology:(?356882)topology->(?356882->bool)->(?356882)topology)
         (alpha:(?356882)topology)
        (u:?356882->bool))
        ((u:?356882->bool) INTER (s:?356882->bool)) [1] by StepToTactic " fol INTER_COMM OpenInSubtopology";
|miz});;

let OpenOpenInTrans = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:516:4:OpenOpenInTrans:0" {miz|!(alpha:(?356902)topology) (s:?356902->bool) (t:?356902->bool).
    (open_in:(?356902)topology->(?356902->bool)->bool)
    (alpha:(?356902)topology)
    (s:?356902->bool) /\
    (open_in:(?356902)topology->(?356902->bool)->bool)
    (alpha:(?356902)topology)
    (t:?356902->bool) /\
    (t:?356902->bool) SUBSET (s:?356902->bool)
    ==> (open_in:(?356902)topology->(?356902->bool)->bool)
        ((subtopology:(?356902)topology->(?356902->bool)->(?356902)topology)
         (alpha:(?356902)topology)
        (s:?356902->bool))
        (t:?356902->bool) [1] by StepToTactic " fol OPEN_IN_SUBSET SUBSET_INTER_ABSORPTION OpenInSubtopology";
|miz});;

let ClosedClosedInTrans = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:521:4:ClosedClosedInTrans:0" {miz|!(alpha:(?356936)topology) (s:?356936->bool) (t:?356936->bool).
    (closed_in:(?356936)topology->(?356936->bool)->bool)
    (alpha:(?356936)topology)
    (s:?356936->bool) /\
    (closed_in:(?356936)topology->(?356936->bool)->bool)
    (alpha:(?356936)topology)
    (t:?356936->bool) /\
    (t:?356936->bool) SUBSET (s:?356936->bool)
    ==> (closed_in:(?356936)topology->(?356936->bool)->bool)
        ((subtopology:(?356936)topology->(?356936->bool)->(?356936)topology)
         (alpha:(?356936)topology)
        (s:?356936->bool))
        (t:?356936->bool) [1] by StepToTactic " fol CLOSED_IN_SUBSET SUBSET_INTER_ABSORPTION ClosedInSubtopology";
|miz});;

let OpenSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:526:4:OpenSubset:0" {miz|!(alpha:(?356970)topology) (s:?356970->bool) (t:?356970->bool).
    (t:?356970->bool) SUBSET
    (topspace:(?356970)topology->?356970->bool)
    (alpha:(?356970)topology)
    ==> (s:?356970->bool) SUBSET (t:?356970->bool) /\
        (open_in:(?356970)topology->(?356970->bool)->bool)
        (alpha:(?356970)topology)
        (s:?356970->bool)
    ==> (open_in:(?356970)topology->(?356970->bool)->bool)
        ((subtopology:(?356970)topology->(?356970->bool)->(?356970)topology)
         (alpha:(?356970)topology)
        (t:?356970->bool))
        (s:?356970->bool) [1] by StepToTactic " fol OpenInSubtopology SUBSET_INTER_ABSORPTION";
|miz});;

let ClosedSubsetEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:531:4:ClosedSubsetEq:0" {miz|!(alpha:(?357006)topology) (u:?357006->bool) (s:?357006->bool).
    (u:?357006->bool) SUBSET
    (topspace:(?357006)topology->?357006->bool)
    (alpha:(?357006)topology)
    ==> (closed_in:(?357006)topology->(?357006->bool)->bool)
        (alpha:(?357006)topology)
        (s:?357006->bool)
    ==> (closed_in:(?357006)topology->(?357006->bool)->bool)
        ((subtopology:(?357006)topology->(?357006->bool)->(?357006)topology)
         (alpha:(?357006)topology)
        (u:?357006->bool))
        (s:?357006->bool) =
        ((s:?357006->bool) SUBSET (u:?357006->bool)) [1] by StepToTactic " fol ClosedInSubtopology INTER_SUBSET SUBSET_INTER_ABSORPTION";
|miz});;

let ClosedInInterClosed = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:536:4:ClosedInInterClosed:0" {miz|!(alpha:(?357068)topology) (s:?357068->bool) (t:?357068->bool) (u:?357068->bool).
    (u:?357068->bool) SUBSET
    (topspace:(?357068)topology->?357068->bool)
    (alpha:(?357068)topology)
    ==> (closed_in:(?357068)topology->(?357068->bool)->bool)
        ((subtopology:(?357068)topology->(?357068->bool)->(?357068)topology)
         (alpha:(?357068)topology)
        (u:?357068->bool))
        (s:?357068->bool) /\
        (closed_in:(?357068)topology->(?357068->bool)->bool)
        (alpha:(?357068)topology)
        (t:?357068->bool)
    ==> (closed_in:(?357068)topology->(?357068->bool)->bool)
        ((subtopology:(?357068)topology->(?357068->bool)->(?357068)topology)
         (alpha:(?357068)topology)
        (u:?357068->bool))
        ((s:?357068->bool) INTER (t:?357068->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t u, H1, sClosedSub_t tClosed;\n    consider a b such that\n    closed_in alpha a  /\\   s = a INTER u  /\\   b = a INTER t     [aExists] by fol sClosedSub_t H1 ClosedInSubtopology;\n    fol - tClosed CLOSED_IN_INTER INTER_ACI H1 ClosedInSubtopology;\n ";
|miz});;

let ClosedInClosedInter = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:549:4:ClosedInClosedInter:0" {miz|!(alpha:(?357130)topology) (u:?357130->bool) (s:?357130->bool).
    (u:?357130->bool) SUBSET
    (topspace:(?357130)topology->?357130->bool)
    (alpha:(?357130)topology)
    ==> (closed_in:(?357130)topology->(?357130->bool)->bool)
        (alpha:(?357130)topology)
        (s:?357130->bool)
    ==> (closed_in:(?357130)topology->(?357130->bool)->bool)
        ((subtopology:(?357130)topology->(?357130->bool)->(?357130)topology)
         (alpha:(?357130)topology)
        (u:?357130->bool))
        ((u:?357130->bool) INTER (s:?357130->bool)) [1] by StepToTactic " fol INTER_COMM ClosedInSubtopology";
|miz});;

let ClosedSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:554:4:ClosedSubset:0" {miz|!(alpha:(?357150)topology) (s:?357150->bool) (t:?357150->bool).
    (t:?357150->bool) SUBSET
    (topspace:(?357150)topology->?357150->bool)
    (alpha:(?357150)topology)
    ==> (s:?357150->bool) SUBSET (t:?357150->bool) /\
        (closed_in:(?357150)topology->(?357150->bool)->bool)
        (alpha:(?357150)topology)
        (s:?357150->bool)
    ==> (closed_in:(?357150)topology->(?357150->bool)->bool)
        ((subtopology:(?357150)topology->(?357150->bool)->(?357150)topology)
         (alpha:(?357150)topology)
        (t:?357150->bool))
        (s:?357150->bool) [1] by StepToTactic " fol ClosedInSubtopology SUBSET_INTER_ABSORPTION";
|miz});;

let OpenInSubsetTrans = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:559:4:OpenInSubsetTrans:0" {miz|!(alpha:(?357192)topology) (s:?357192->bool) (t:?357192->bool) (u:?357192->bool).
    (u:?357192->bool) SUBSET
    (topspace:(?357192)topology->?357192->bool)
    (alpha:(?357192)topology) /\
    (t:?357192->bool) SUBSET
    (topspace:(?357192)topology->?357192->bool)
    (alpha:(?357192)topology)
    ==> (open_in:(?357192)topology->(?357192->bool)->bool)
        ((subtopology:(?357192)topology->(?357192->bool)->(?357192)topology)
         (alpha:(?357192)topology)
        (u:?357192->bool))
        (s:?357192->bool) /\
        (s:?357192->bool) SUBSET (t:?357192->bool) /\
        (t:?357192->bool) SUBSET (u:?357192->bool)
    ==> (open_in:(?357192)topology->(?357192->bool)->bool)
        ((subtopology:(?357192)topology->(?357192->bool)->(?357192)topology)
         (alpha:(?357192)topology)
        (t:?357192->bool))
        (s:?357192->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t u, uSubset tSubset;\n    simplify uSubset tSubset OpenInSubtopology;\n    intro_TAC sOpen_u s_t t_u;\n    consider a such that\n    open_in alpha a  /\\   s = a INTER u     [aExists] by fol uSubset sOpen_u OpenInSubtopology;\n    set aExists s_t t_u;\n ";
|miz});;

let ClosedInSubsetTrans = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:574:4:ClosedInSubsetTrans:0" {miz|!(alpha:(?357263)topology) (s:?357263->bool) (t:?357263->bool) (u:?357263->bool).
    (u:?357263->bool) SUBSET
    (topspace:(?357263)topology->?357263->bool)
    (alpha:(?357263)topology) /\
    (t:?357263->bool) SUBSET
    (topspace:(?357263)topology->?357263->bool)
    (alpha:(?357263)topology)
    ==> (closed_in:(?357263)topology->(?357263->bool)->bool)
        ((subtopology:(?357263)topology->(?357263->bool)->(?357263)topology)
         (alpha:(?357263)topology)
        (u:?357263->bool))
        (s:?357263->bool) /\
        (s:?357263->bool) SUBSET (t:?357263->bool) /\
        (t:?357263->bool) SUBSET (u:?357263->bool)
    ==> (closed_in:(?357263)topology->(?357263->bool)->bool)
        ((subtopology:(?357263)topology->(?357263->bool)->(?357263)topology)
         (alpha:(?357263)topology)
        (t:?357263->bool))
        (s:?357263->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t u, uSubset tSubset;\n    simplify uSubset tSubset ClosedInSubtopology;\n    intro_TAC sClosed_u s_t t_u;\n    consider a such that\n    closed_in alpha a  /\\   s = a INTER u     [aExists] by fol uSubset sClosed_u ClosedInSubtopology;\n    set aExists s_t t_u;\n ";
|miz});;

let OpenInTrans = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:589:4:OpenInTrans:0" {miz|!(alpha:(?357334)topology) (s:?357334->bool) (t:?357334->bool) (u:?357334->bool).
    (t:?357334->bool) SUBSET
    (topspace:(?357334)topology->?357334->bool)
    (alpha:(?357334)topology) /\
    (u:?357334->bool) SUBSET
    (topspace:(?357334)topology->?357334->bool)
    (alpha:(?357334)topology)
    ==> (open_in:(?357334)topology->(?357334->bool)->bool)
        ((subtopology:(?357334)topology->(?357334->bool)->(?357334)topology)
         (alpha:(?357334)topology)
        (t:?357334->bool))
        (s:?357334->bool) /\
        (open_in:(?357334)topology->(?357334->bool)->bool)
        ((subtopology:(?357334)topology->(?357334->bool)->(?357334)topology)
         (alpha:(?357334)topology)
        (u:?357334->bool))
        (t:?357334->bool)
    ==> (open_in:(?357334)topology->(?357334->bool)->bool)
        ((subtopology:(?357334)topology->(?357334->bool)->(?357334)topology)
         (alpha:(?357334)topology)
        (u:?357334->bool))
        (s:?357334->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t u, H1 H2;\n    simplify H1 H2 OpenInSubtopology;\n    fol H1 H2 OpenInSubtopology OPEN_IN_INTER INTER_ASSOC;\n ";
|miz});;

let OpenInTransEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:601:4:OpenInTransEq:0" {miz|!(alpha:(?357383)topology) (s:?357383->bool) (t:?357383->bool).
    (t:?357383->bool) SUBSET
    (topspace:(?357383)topology->?357383->bool)
    (alpha:(?357383)topology) /\
    (s:?357383->bool) SUBSET
    (topspace:(?357383)topology->?357383->bool)
    (alpha:(?357383)topology)
    ==> (!(u:?357383->bool).
             (open_in:(?357383)topology->(?357383->bool)->bool)
             ((subtopology:(?357383)topology->(?357383->bool)->(?357383)topology)
              (alpha:(?357383)topology)
             (t:?357383->bool))
             (u:?357383->bool)
             ==> (open_in:(?357383)topology->(?357383->bool)->bool)
                 ((subtopology:(?357383)topology->(?357383->bool)->(?357383)topology)
                  (alpha:(?357383)topology)
                 (s:?357383->bool))
                 (t:?357383->bool)) =
        (open_in:(?357383)topology->(?357383->bool)->bool)
        ((subtopology:(?357383)topology->(?357383->bool)->(?357383)topology)
         (alpha:(?357383)topology)
        (s:?357383->bool))
        (t:?357383->bool) [1] by StepToTactic " fol OpenInTrans OpenInRefl";
|miz});;

let OpenInOpenTrans = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:607:4:OpenInOpenTrans:0" {miz|!(alpha:(?357434)topology) (u:?357434->bool) (s:?357434->bool).
    (u:?357434->bool) SUBSET
    (topspace:(?357434)topology->?357434->bool)
    (alpha:(?357434)topology)
    ==> (open_in:(?357434)topology->(?357434->bool)->bool)
        ((subtopology:(?357434)topology->(?357434->bool)->(?357434)topology)
         (alpha:(?357434)topology)
        (u:?357434->bool))
        (s:?357434->bool) /\
        (open_in:(?357434)topology->(?357434->bool)->bool)
        (alpha:(?357434)topology)
        (u:?357434->bool)
    ==> (open_in:(?357434)topology->(?357434->bool)->bool)
        (alpha:(?357434)topology)
        (s:?357434->bool) [1] by StepToTactic " fol OpenInSubtopology OPEN_IN_INTER";
|miz});;

let OpenInSubtopologyTrans = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:612:4:OpenInSubtopologyTrans:0" {miz|!(alpha:(?357476)topology) (s:?357476->bool) (t:?357476->bool) (u:?357476->bool).
    (t:?357476->bool) SUBSET
    (topspace:(?357476)topology->?357476->bool)
    (alpha:(?357476)topology) /\
    (u:?357476->bool) SUBSET
    (topspace:(?357476)topology->?357476->bool)
    (alpha:(?357476)topology)
    ==> (open_in:(?357476)topology->(?357476->bool)->bool)
        ((subtopology:(?357476)topology->(?357476->bool)->(?357476)topology)
         (alpha:(?357476)topology)
        (t:?357476->bool))
        (s:?357476->bool) /\
        (open_in:(?357476)topology->(?357476->bool)->bool)
        ((subtopology:(?357476)topology->(?357476->bool)->(?357476)topology)
         (alpha:(?357476)topology)
        (u:?357476->bool))
        (t:?357476->bool)
    ==> (open_in:(?357476)topology->(?357476->bool)->bool)
        ((subtopology:(?357476)topology->(?357476->bool)->(?357476)topology)
         (alpha:(?357476)topology)
        (u:?357476->bool))
        (s:?357476->bool) [1] by StringToTactic "\n    simplify OpenInSubtopology;\n    fol  OPEN_IN_INTER INTER_ASSOC;\n ";
|miz});;

let SubtopologyOpenInSubopen = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:623:4:SubtopologyOpenInSubopen:0" {miz|!(alpha:(?357558)topology) (u:?357558->bool) (s:?357558->bool).
    (u:?357558->bool) SUBSET
    (topspace:(?357558)topology->?357558->bool)
    (alpha:(?357558)topology)
    ==> (open_in:(?357558)topology->(?357558->bool)->bool)
        ((subtopology:(?357558)topology->(?357558->bool)->(?357558)topology)
         (alpha:(?357558)topology)
        (u:?357558->bool))
        (s:?357558->bool) =
        ((s:?357558->bool) SUBSET (u:?357558->bool) /\
         (!(x:?357558).
              (x:?357558) IN (s:?357558->bool)
              ==> (?(t:?357558->bool).
                       (open_in:(?357558)topology->(?357558->bool)->bool)
                       (alpha:(?357558)topology)
                       (t:?357558->bool) /\
                       (x:?357558) IN (t:?357558->bool) /\
                       (t:?357558->bool) INTER (u:?357558->bool) SUBSET
                       (s:?357558->bool)))) [1] by StringToTactic "\n    intro_TAC !alpha u s, H1;\n    rewriteL OPEN_IN_SUBOPEN;\n    simplify H1 OpenInSubtopology;\n    eq_tac     [Right] by fol SUBSET IN_INTER;\n    intro_TAC H2;\n    conj_tac     [Left]\n    proof     simplify SUBSET;     fol H2 IN_INTER;     qed;\n    intro_TAC !x, xs;\n    consider t such that\n    open_in alpha t /\\  x IN t INTER u /\\  t INTER u SUBSET s     [tExists] by fol H2 xs;\n    fol  - IN_INTER;\n ";
|miz});;

let ClosedInSubtopologyTrans = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:643:4:ClosedInSubtopologyTrans:0" {miz|!(alpha:(?357615)topology) (s:?357615->bool) (t:?357615->bool) (u:?357615->bool).
    (t:?357615->bool) SUBSET
    (topspace:(?357615)topology->?357615->bool)
    (alpha:(?357615)topology) /\
    (u:?357615->bool) SUBSET
    (topspace:(?357615)topology->?357615->bool)
    (alpha:(?357615)topology)
    ==> (closed_in:(?357615)topology->(?357615->bool)->bool)
        ((subtopology:(?357615)topology->(?357615->bool)->(?357615)topology)
         (alpha:(?357615)topology)
        (t:?357615->bool))
        (s:?357615->bool) /\
        (closed_in:(?357615)topology->(?357615->bool)->bool)
        ((subtopology:(?357615)topology->(?357615->bool)->(?357615)topology)
         (alpha:(?357615)topology)
        (u:?357615->bool))
        (t:?357615->bool)
    ==> (closed_in:(?357615)topology->(?357615->bool)->bool)
        ((subtopology:(?357615)topology->(?357615->bool)->(?357615)topology)
         (alpha:(?357615)topology)
        (u:?357615->bool))
        (s:?357615->bool) [1] by StringToTactic "\n    simplify ClosedInSubtopology;\n    fol  CLOSED_IN_INTER INTER_ASSOC;\n ";
|miz});;

let ClosedInSubtopologyTransEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:654:4:ClosedInSubtopologyTransEq:0" {miz|!(alpha:(?357664)topology) (s:?357664->bool) (t:?357664->bool).
    (t:?357664->bool) SUBSET
    (topspace:(?357664)topology->?357664->bool)
    (alpha:(?357664)topology) /\
    (s:?357664->bool) SUBSET
    (topspace:(?357664)topology->?357664->bool)
    (alpha:(?357664)topology)
    ==> (!(u:?357664->bool).
             (closed_in:(?357664)topology->(?357664->bool)->bool)
             ((subtopology:(?357664)topology->(?357664->bool)->(?357664)topology)
              (alpha:(?357664)topology)
             (t:?357664->bool))
             (u:?357664->bool)
             ==> (closed_in:(?357664)topology->(?357664->bool)->bool)
                 ((subtopology:(?357664)topology->(?357664->bool)->(?357664)topology)
                  (alpha:(?357664)topology)
                 (s:?357664->bool))
                 (t:?357664->bool)) =
        (closed_in:(?357664)topology->(?357664->bool)->bool)
        ((subtopology:(?357664)topology->(?357664->bool)->(?357664)topology)
         (alpha:(?357664)topology)
        (s:?357664->bool))
        (t:?357664->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1 H2;\n    fol H1 H2 ClosedInSubtopologyTrans CLOSED_IN_TOPSPACE;\n ";
|miz});;

let ClosedInClosedTrans = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:665:4:ClosedInClosedTrans:0" {miz|parameter u be ?357715->bool;
!(alpha:(?357715)topology) (s:?357715->bool) (t:?357708).
    (u:?357715->bool) SUBSET
    (topspace:(?357715)topology->?357715->bool)
    (alpha:(?357715)topology)
    ==> (closed_in:(?357715)topology->(?357715->bool)->bool)
        ((subtopology:(?357715)topology->(?357715->bool)->(?357715)topology)
         (alpha:(?357715)topology)
        (u:?357715->bool))
        (s:?357715->bool) /\
        (closed_in:(?357715)topology->(?357715->bool)->bool)
        (alpha:(?357715)topology)
        (u:?357715->bool)
    ==> (closed_in:(?357715)topology->(?357715->bool)->bool)
        (alpha:(?357715)topology)
        (s:?357715->bool) [1] by StepToTactic " fol ClosedInSubtopology CLOSED_IN_INTER";
|miz});;

let OpenInSubtopologyInterSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:670:4:OpenInSubtopologyInterSubset:0" {miz|!(alpha:(?357787)topology) (s:?357787->bool) (u:?357787->bool) (v:?357787->bool).
    (u:?357787->bool) SUBSET
    (topspace:(?357787)topology->?357787->bool)
    (alpha:(?357787)topology) /\
    (v:?357787->bool) SUBSET
    (topspace:(?357787)topology->?357787->bool)
    (alpha:(?357787)topology)
    ==> (open_in:(?357787)topology->(?357787->bool)->bool)
        ((subtopology:(?357787)topology->(?357787->bool)->(?357787)topology)
         (alpha:(?357787)topology)
        (u:?357787->bool))
        ((u:?357787->bool) INTER (s:?357787->bool)) /\
        (v:?357787->bool) SUBSET (u:?357787->bool)
    ==> (open_in:(?357787)topology->(?357787->bool)->bool)
        ((subtopology:(?357787)topology->(?357787->bool)->(?357787)topology)
         (alpha:(?357787)topology)
        (v:?357787->bool))
        ((v:?357787->bool) INTER (s:?357787->bool)) [1] by StringToTactic "\n    simplify OpenInSubtopology;\n    set;\n ";
|miz});;

let OpenInOpenEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:681:4:OpenInOpenEq:0" {miz|!(alpha:(?357807)topology) (s:?357807->bool) (t:?357807->bool).
    (s:?357807->bool) SUBSET
    (topspace:(?357807)topology->?357807->bool)
    (alpha:(?357807)topology)
    ==> (open_in:(?357807)topology->(?357807->bool)->bool)
        (alpha:(?357807)topology)
        (s:?357807->bool)
    ==> (open_in:(?357807)topology->(?357807->bool)->bool)
        ((subtopology:(?357807)topology->(?357807->bool)->(?357807)topology)
         (alpha:(?357807)topology)
        (s:?357807->bool))
        (t:?357807->bool) =
        ((open_in:(?357807)topology->(?357807->bool)->bool)
         (alpha:(?357807)topology)
         (t:?357807->bool) /\
         (t:?357807->bool) SUBSET (s:?357807->bool)) [1] by StepToTactic " fol OpenOpenInTrans OPEN_IN_SUBSET TopspaceSubtopology OpenInOpenTrans";
|miz});;

let ClosedInClosedEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:686:4:ClosedInClosedEq:0" {miz|!(alpha:(?357848)topology) (s:?357848->bool) (t:?357848->bool).
    (s:?357848->bool) SUBSET
    (topspace:(?357848)topology->?357848->bool)
    (alpha:(?357848)topology)
    ==> (closed_in:(?357848)topology->(?357848->bool)->bool)
        (alpha:(?357848)topology)
        (s:?357848->bool)
    ==> (closed_in:(?357848)topology->(?357848->bool)->bool)
        ((subtopology:(?357848)topology->(?357848->bool)->(?357848)topology)
         (alpha:(?357848)topology)
        (s:?357848->bool))
        (t:?357848->bool) =
        ((closed_in:(?357848)topology->(?357848->bool)->bool)
         (alpha:(?357848)topology)
         (t:?357848->bool) /\
         (t:?357848->bool) SUBSET (s:?357848->bool)) [1] by StepToTactic " fol ClosedClosedInTrans CLOSED_IN_SUBSET TopspaceSubtopology ClosedInClosedTrans";
|miz});;

let OpenImpliesSubtopologyInterOpen = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:691:4:OpenImpliesSubtopologyInterOpen:0" {miz|!(alpha:(?357903)topology) (u:?357903->bool) (s:?357903->bool).
    (u:?357903->bool) SUBSET
    (topspace:(?357903)topology->?357903->bool)
    (alpha:(?357903)topology)
    ==> (open_in:(?357903)topology->(?357903->bool)->bool)
        (alpha:(?357903)topology)
        (s:?357903->bool)
    ==> (open_in:(?357903)topology->(?357903->bool)->bool)
        ((subtopology:(?357903)topology->(?357903->bool)->(?357903)topology)
         (alpha:(?357903)topology)
        (u:?357903->bool))
        ((u:?357903->bool) INTER (s:?357903->bool)) [1] by StepToTactic " fol OpenInSubtopology INTER_COMM";
|miz});;

let OPEN_IN_EXISTS_IN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:696:4:OPEN_IN_EXISTS_IN:0" {miz|!(alpha:(?357965)topology) (P:?357966->bool) (Q:?357966->?357965->bool).
    (!(a:?357966).
         (P:?357966->bool) (a:?357966)
         ==> (open_in:(?357965)topology->(?357965->bool)->bool)
             (alpha:(?357965)topology)
             {(x:?357965) | (Q:?357966->?357965->bool) (a:?357966)
                            (x:?357965)})
    ==> (open_in:(?357965)topology->(?357965->bool)->bool)
        (alpha:(?357965)topology)
        {(x:?357965) | ?(a:?357966).
                           (P:?357966->bool) (a:?357966) /\
                           (Q:?357966->?357965->bool) (a:?357966)
                           (x:?357965)} [1] by StringToTactic "\n    intro_TAC !alpha P Q, H1;\n    consider f such that f = {{x | Q a x} | P a}     [fDef] by fol;\n    (!a. P a ==> open_in alpha {x | Q a x})  <=>  (!s. s IN f ==> open_in alpha s)     [] by simplify fDef FORALL_IN_GSPEC;\n    MP_TAC MESON [H1; -; OPEN_IN_UNIONS] [open_in alpha  (UNIONS f)];\n    simplify fDef UNIONS_GSPEC;\n    set;\n ";
|miz});;

let Connected_DEF = NewDefinition `;
  ∀α. Connected α ⇔
    ¬(∃e1 e2. open_in α e1  ∧  open_in α e2  ∧  topspace α = e1 ∪ e2  ∧
    e1 ∩ e2 = ∅  ∧  ¬(e1 = ∅)  ∧  ¬(e2 = ∅))`;;

let ConnectedClosedHelp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:715:4:ConnectedClosedHelp:0" {miz|!(alpha:(?358136)topology) (e1:?358136->bool) (e2:?358136->bool).
    (topspace:(?358136)topology->?358136->bool)
    (alpha:(?358136)topology) =
    (e1:?358136->bool) UNION (e2:?358136->bool) /\
    (e1:?358136->bool) INTER (e2:?358136->bool) = {}
    ==> ((closed_in:(?358136)topology->(?358136->bool)->bool)
         (alpha:(?358136)topology)
         (e1:?358136->bool) /\
         (closed_in:(?358136)topology->(?358136->bool)->bool)
         (alpha:(?358136)topology)
         (e2:?358136->bool)) =
        ((open_in:(?358136)topology->(?358136->bool)->bool)
         (alpha:(?358136)topology)
         (e1:?358136->bool) /\
         (open_in:(?358136)topology->(?358136->bool)->bool)
         (alpha:(?358136)topology)
         (e2:?358136->bool)) [1] by StringToTactic "\n    intro_TAC !alpha e1 e2, H1 H2;\n    e1 = topspace alpha DIFF e2  /\\   e2 = topspace alpha DIFF e1     [e12Complements] by set H1 H2;\n    fol H1 SUBSET_UNION e12Complements OPEN_IN_CLOSED_IN_EQ;\n ";
|miz});;

let ConnectedClosed = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:726:4:ConnectedClosed:0" {miz|!(alpha:(?358232)topology).
    (Connected:(?358232)topology->bool) (alpha:(?358232)topology) =
    ~(?(e1:?358232->bool) (e2:?358232->bool).
          (closed_in:(?358232)topology->(?358232->bool)->bool)
          (alpha:(?358232)topology)
          (e1:?358232->bool) /\
          (closed_in:(?358232)topology->(?358232->bool)->bool)
          (alpha:(?358232)topology)
          (e2:?358232->bool) /\
          (topspace:(?358232)topology->?358232->bool)
          (alpha:(?358232)topology) =
          (e1:?358232->bool) UNION (e2:?358232->bool) /\
          (e1:?358232->bool) INTER (e2:?358232->bool) = {} /\
          ~((e1:?358232->bool) = {}) /\
          ~((e2:?358232->bool) = {})) [1] by StringToTactic "\n    rewrite Connected_DEF;\n    fol ConnectedClosedHelp;\n ";
|miz});;

let ConnectedOpenIn = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:737:4:ConnectedOpenIn:0" {miz|!(alpha:(?358309)topology) (s:?358309->bool).
    (s:?358309->bool) SUBSET
    (topspace:(?358309)topology->?358309->bool)
    (alpha:(?358309)topology)
    ==> (Connected:(?358309)topology->bool)
        ((subtopology:(?358309)topology->(?358309->bool)->(?358309)topology)
         (alpha:(?358309)topology)
        (s:?358309->bool)) =
        ~(?(e1:?358309->bool) (e2:?358309->bool).
              (open_in:(?358309)topology->(?358309->bool)->bool)
              ((subtopology:(?358309)topology->(?358309->bool)->(?358309)topology)
               (alpha:(?358309)topology)
              (s:?358309->bool))
              (e1:?358309->bool) /\
              (open_in:(?358309)topology->(?358309->bool)->bool)
              ((subtopology:(?358309)topology->(?358309->bool)->(?358309)topology)
               (alpha:(?358309)topology)
              (s:?358309->bool))
              (e2:?358309->bool) /\
              (s:?358309->bool) SUBSET
              (e1:?358309->bool) UNION (e2:?358309->bool) /\
              (e1:?358309->bool) INTER (e2:?358309->bool) = {} /\
              ~((e1:?358309->bool) = {}) /\
              ~((e2:?358309->bool) = {})) [1] by StringToTactic "\n    simplify Connected_DEF TopspaceSubtopology;\n    fol SUBSET_REFL OpenInImpSubset UNION_SUBSET SUBSET_ANTISYM;\n ";
|miz});;

let ConnectedClosedIn = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:749:4:ConnectedClosedIn:0" {miz|!(alpha:(?358386)topology) (s:?358386->bool).
    (s:?358386->bool) SUBSET
    (topspace:(?358386)topology->?358386->bool)
    (alpha:(?358386)topology)
    ==> (Connected:(?358386)topology->bool)
        ((subtopology:(?358386)topology->(?358386->bool)->(?358386)topology)
         (alpha:(?358386)topology)
        (s:?358386->bool)) =
        ~(?(e1:?358386->bool) (e2:?358386->bool).
              (closed_in:(?358386)topology->(?358386->bool)->bool)
              ((subtopology:(?358386)topology->(?358386->bool)->(?358386)topology)
               (alpha:(?358386)topology)
              (s:?358386->bool))
              (e1:?358386->bool) /\
              (closed_in:(?358386)topology->(?358386->bool)->bool)
              ((subtopology:(?358386)topology->(?358386->bool)->(?358386)topology)
               (alpha:(?358386)topology)
              (s:?358386->bool))
              (e2:?358386->bool) /\
              (s:?358386->bool) SUBSET
              (e1:?358386->bool) UNION (e2:?358386->bool) /\
              (e1:?358386->bool) INTER (e2:?358386->bool) = {} /\
              ~((e1:?358386->bool) = {}) /\
              ~((e2:?358386->bool) = {})) [1] by StringToTactic "\n    simplify ConnectedClosed TopspaceSubtopology;\n    fol SUBSET_REFL ClosedInImpSubset UNION_SUBSET SUBSET_ANTISYM;\n ";
|miz});;

let ConnectedSubtopology = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:761:4:ConnectedSubtopology:0" {miz|!(alpha:(?358466)topology) (s:?358466->bool).
    (s:?358466->bool) SUBSET
    (topspace:(?358466)topology->?358466->bool)
    (alpha:(?358466)topology)
    ==> (Connected:(?358466)topology->bool)
        ((subtopology:(?358466)topology->(?358466->bool)->(?358466)topology)
         (alpha:(?358466)topology)
        (s:?358466->bool)) =
        ~(?(e1:?358466->bool) (e2:?358466->bool).
              (open_in:(?358466)topology->(?358466->bool)->bool)
              (alpha:(?358466)topology)
              (e1:?358466->bool) /\
              (open_in:(?358466)topology->(?358466->bool)->bool)
              (alpha:(?358466)topology)
              (e2:?358466->bool) /\
              (s:?358466->bool) SUBSET
              (e1:?358466->bool) UNION (e2:?358466->bool) /\
              (e1:?358466->bool) INTER
              (e2:?358466->bool) INTER
              (s:?358466->bool) =
              {} /\
              ~((e1:?358466->bool) INTER (s:?358466->bool) = {}) /\
              ~((e2:?358466->bool) INTER (s:?358466->bool) = {})) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    simplify H1 Connected_DEF OpenInSubtopology TopspaceSubtopology;\n    AP_TERM_TAC;\n    eq_tac     [Left]\n    proof\n    intro_TAC H2;\n    consider t1 t2 such that\n    open_in alpha t1  /\\   open_in alpha t2  /\\   s = (t1 INTER s) UNION (t2 INTER s)  /\\ \n    (t1 INTER s) INTER (t2 INTER s) = {}  /\\   ~(t1 INTER s = {})  /\\   ~(t2 INTER s = {})     [t12Exist] by fol H2;\n    s SUBSET t1 UNION t2  /\\   t1 INTER t2 INTER s = {}     [] by set t12Exist;\n    fol t12Exist -;\n    qed;\n    rewrite LEFT_IMP_EXISTS_THM;\n    intro_TAC !e1 e2, e12Exist;\n    exists_TAC e1 INTER s;\n    exists_TAC e2 INTER s;\n    set e12Exist;\n ";
|miz});;

let ConnectedSubtopology_ALT = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:788:4:ConnectedSubtopology_ALT:0" {miz|!(alpha:(?358636)topology) (s:?358636->bool).
    (s:?358636->bool) SUBSET
    (topspace:(?358636)topology->?358636->bool)
    (alpha:(?358636)topology)
    ==> (Connected:(?358636)topology->bool)
        ((subtopology:(?358636)topology->(?358636->bool)->(?358636)topology)
         (alpha:(?358636)topology)
        (s:?358636->bool)) =
        (!(e1:?358636->bool) (e2:?358636->bool).
             (open_in:(?358636)topology->(?358636->bool)->bool)
             (alpha:(?358636)topology)
             (e1:?358636->bool) /\
             (open_in:(?358636)topology->(?358636->bool)->bool)
             (alpha:(?358636)topology)
             (e2:?358636->bool) /\
             (s:?358636->bool) SUBSET
             (e1:?358636->bool) UNION (e2:?358636->bool) /\
             (e1:?358636->bool) INTER
             (e2:?358636->bool) INTER
             (s:?358636->bool) =
             {}
             ==> (e1:?358636->bool) INTER (s:?358636->bool) = {} \/
                 (e2:?358636->bool) INTER (s:?358636->bool) = {}) [1] by StringToTactic "     simplify ConnectedSubtopology;     fol;    ";
|miz});;

let ConnectedClosedSubtopology = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:798:4:ConnectedClosedSubtopology:0" {miz|!(alpha:(?358716)topology) (s:?358716->bool).
    (s:?358716->bool) SUBSET
    (topspace:(?358716)topology->?358716->bool)
    (alpha:(?358716)topology)
    ==> (Connected:(?358716)topology->bool)
        ((subtopology:(?358716)topology->(?358716->bool)->(?358716)topology)
         (alpha:(?358716)topology)
        (s:?358716->bool)) =
        ~(?(e1:?358716->bool) (e2:?358716->bool).
              (closed_in:(?358716)topology->(?358716->bool)->bool)
              (alpha:(?358716)topology)
              (e1:?358716->bool) /\
              (closed_in:(?358716)topology->(?358716->bool)->bool)
              (alpha:(?358716)topology)
              (e2:?358716->bool) /\
              (s:?358716->bool) SUBSET
              (e1:?358716->bool) UNION (e2:?358716->bool) /\
              (e1:?358716->bool) INTER
              (e2:?358716->bool) INTER
              (s:?358716->bool) =
              {} /\
              ~((e1:?358716->bool) INTER (s:?358716->bool) = {}) /\
              ~((e2:?358716->bool) INTER (s:?358716->bool) = {})) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    simplify H1 ConnectedSubtopology;\n    AP_TERM_TAC;\n    eq_tac     [Left]\n    proof\n      rewrite LEFT_IMP_EXISTS_THM;\n      intro_TAC !e1 e2, e12Exist;\n      exists_TAC topspace alpha DIFF e2;\n      exists_TAC topspace alpha DIFF e1;\n      simplify OPEN_IN_SUBSET H1 SUBSET_DIFF DIFF_REFL closed_in e12Exist;\n      set H1 e12Exist;\n    qed;\n    rewrite LEFT_IMP_EXISTS_THM;\n    intro_TAC !e1 e2, e12Exist;\n    exists_TAC topspace alpha DIFF e2;\n    exists_TAC topspace alpha DIFF e1;\n    e1 SUBSET topspace alpha  /\\   e2 SUBSET topspace alpha     [e12Top] by fol closed_in e12Exist;\n    simplify DIFF_REFL SUBSET_DIFF e12Top OPEN_IN_CLOSED_IN;\n    set H1 e12Exist;\n ";
|miz});;

let ConnectedClosedSubtopology_ALT = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:827:4:ConnectedClosedSubtopology_ALT:0" {miz|!(alpha:(?358830)topology) (s:?358830->bool).
    (s:?358830->bool) SUBSET
    (topspace:(?358830)topology->?358830->bool)
    (alpha:(?358830)topology)
    ==> (Connected:(?358830)topology->bool)
        ((subtopology:(?358830)topology->(?358830->bool)->(?358830)topology)
         (alpha:(?358830)topology)
        (s:?358830->bool)) =
        (!(e1:?358830->bool) (e2:?358830->bool).
             (closed_in:(?358830)topology->(?358830->bool)->bool)
             (alpha:(?358830)topology)
             (e1:?358830->bool) /\
             (closed_in:(?358830)topology->(?358830->bool)->bool)
             (alpha:(?358830)topology)
             (e2:?358830->bool) /\
             (s:?358830->bool) SUBSET
             (e1:?358830->bool) UNION (e2:?358830->bool) /\
             (e1:?358830->bool) INTER
             (e2:?358830->bool) INTER
             (s:?358830->bool) =
             {}
             ==> (e1:?358830->bool) INTER (s:?358830->bool) = {} \/
                 (e2:?358830->bool) INTER (s:?358830->bool) = {}) [1] by StringToTactic "     simplify ConnectedClosedSubtopology;     fol;    ";
|miz});;

let ConnectedClopen = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:837:4:ConnectedClopen:0" {miz|!(alpha:(?358864)topology).
    (Connected:(?358864)topology->bool) (alpha:(?358864)topology) =
    (!(t:?358864->bool).
         (open_in:(?358864)topology->(?358864->bool)->bool)
         (alpha:(?358864)topology)
         (t:?358864->bool) /\
         (closed_in:(?358864)topology->(?358864->bool)->bool)
         (alpha:(?358864)topology)
         (t:?358864->bool)
         ==> (t:?358864->bool) = {} \/
             (t:?358864->bool) =
             (topspace:(?358864)topology->?358864->bool)
             (alpha:(?358864)topology)) [1] by StringToTactic "\n    intro_TAC !alpha;\n    simplify Connected_DEF closed_in TAUT [(~a <=> b) <=> (a <=> ~b)] NOT_FORALL_THM NOT_IMP DE_MORGAN_THM;\n    eq_tac     [Left]\n    proof\n      rewrite LEFT_IMP_EXISTS_THM;     intro_TAC !e1 e2, H1 H2 H3 H4 H5 H6;\n      exists_TAC e1;\n      e1 SUBSET topspace alpha  /\\   e2 = topspace alpha DIFF e1  /\\   ~(e1 = topspace alpha)     [] by set H3 H4 H6;\n      fol H1 - H2 H5;\n    qed;\n    rewrite LEFT_IMP_EXISTS_THM;     intro_TAC !t, H1;\n    exists_TAC t;     exists_TAC topspace alpha DIFF t;\n    set H1;\n ";
|miz});;

let ConnectedClosedSet = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:857:4:ConnectedClosedSet:0" {miz|!(alpha:(?358981)topology) (s:?358981->bool).
    (s:?358981->bool) SUBSET
    (topspace:(?358981)topology->?358981->bool)
    (alpha:(?358981)topology)
    ==> (closed_in:(?358981)topology->(?358981->bool)->bool)
        (alpha:(?358981)topology)
        (s:?358981->bool)
    ==> (Connected:(?358981)topology->bool)
        ((subtopology:(?358981)topology->(?358981->bool)->(?358981)topology)
         (alpha:(?358981)topology)
        (s:?358981->bool)) =
        ~(?(e1:?358981->bool) (e2:?358981->bool).
              (closed_in:(?358981)topology->(?358981->bool)->bool)
              (alpha:(?358981)topology)
              (e1:?358981->bool) /\
              (closed_in:(?358981)topology->(?358981->bool)->bool)
              (alpha:(?358981)topology)
              (e2:?358981->bool) /\
              ~((e1:?358981->bool) = {}) /\
              ~((e2:?358981->bool) = {}) /\
              (e1:?358981->bool) UNION (e2:?358981->bool) =
              (s:?358981->bool) /\
              (e1:?358981->bool) INTER (e2:?358981->bool) = {}) [1] by StringToTactic "\n    intro_TAC !alpha s, H1, H2;\n    simplify H1 ConnectedClosedSubtopology;\n    AP_TERM_TAC;\n    eq_tac     [Left]\n    proof\n      rewrite LEFT_IMP_EXISTS_THM;     intro_TAC !e1 e2, H3 H4 H5 H6 H7 H8;\n      exists_TAC e1 INTER s;     exists_TAC e2 INTER s;\n      simplify H2 H3 H4 H7 H8 CLOSED_IN_INTER;\n      set H5 H6;\n    qed;\n    rewrite LEFT_IMP_EXISTS_THM;     intro_TAC !e1 e2, H3 H4 H5 H6 H7 H8;\n    exists_TAC e1;     exists_TAC e2;\n    set H3 H4 H7 H8 H5 H6;\n ";
|miz});;

let ConnectedOpenSet = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:880:4:ConnectedOpenSet:0" {miz|!(alpha:(?359060)topology) (s:?359060->bool).
    (open_in:(?359060)topology->(?359060->bool)->bool)
    (alpha:(?359060)topology)
    (s:?359060->bool)
    ==> (Connected:(?359060)topology->bool)
        ((subtopology:(?359060)topology->(?359060->bool)->(?359060)topology)
         (alpha:(?359060)topology)
        (s:?359060->bool)) =
        ~(?(e1:?359060->bool) (e2:?359060->bool).
              (open_in:(?359060)topology->(?359060->bool)->bool)
              (alpha:(?359060)topology)
              (e1:?359060->bool) /\
              (open_in:(?359060)topology->(?359060->bool)->bool)
              (alpha:(?359060)topology)
              (e2:?359060->bool) /\
              ~((e1:?359060->bool) = {}) /\
              ~((e2:?359060->bool) = {}) /\
              (e1:?359060->bool) UNION (e2:?359060->bool) =
              (s:?359060->bool) /\
              (e1:?359060->bool) INTER (e2:?359060->bool) = {}) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    simplify H1 OPEN_IN_SUBSET ConnectedSubtopology;\n    AP_TERM_TAC;\n    eq_tac     [Left]\n    proof\n      rewrite LEFT_IMP_EXISTS_THM;     intro_TAC !e1 e2, H3 H4 H5 H6 H7 H8;\n      exists_TAC e1 INTER s;     exists_TAC e2 INTER s;\n      e1 SUBSET topspace alpha  /\\   e2 SUBSET topspace alpha     [e12Subsets] by fol H3 H4 OPEN_IN_SUBSET;\n      simplify H1 H3 H4 OPEN_IN_INTER H7 H8;\n      set e12Subsets H5 H6;\n    qed;\n    rewrite LEFT_IMP_EXISTS_THM;     intro_TAC !e1 e2, H3 H4 H5 H6 H7 H8;\n    exists_TAC e1;     exists_TAC e2;\n    set H3 H4 H7 H8 H5 H6;\n ";
|miz});;

let ConnectedEmpty = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:904:4:ConnectedEmpty:0" {miz|!(alpha:(?359094)topology).
    (Connected:(?359094)topology->bool)
    ((subtopology:(?359094)topology->(?359094->bool)->(?359094)topology)
     (alpha:(?359094)topology)
    {}) [1] by StringToTactic "\n    simplify Connected_DEF INTER_EMPTY EMPTY_SUBSET TopspaceSubtopology;\n    fol UNION_SUBSET SUBSET_EMPTY;\n ";
|miz});;

let ConnectedSing = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:913:4:ConnectedSing:0" {miz|!(alpha:(?359119)topology) (a:?359119).
    (a:?359119) IN
    (topspace:(?359119)topology->?359119->bool)
    (alpha:(?359119)topology)
    ==> (Connected:(?359119)topology->bool)
        ((subtopology:(?359119)topology->(?359119->bool)->(?359119)topology)
         (alpha:(?359119)topology)
        {(a:?359119)}) [1] by StringToTactic "\n    simplify Connected_DEF SING_SUBSET TopspaceSubtopology;\n    set;\n ";
|miz});;

let ConnectedUnions = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:922:4:ConnectedUnions:0" {miz|!(alpha:(?359176)topology) (P:(?359176->bool)->bool).
    (!(s:?359176->bool).
         (s:?359176->bool) IN (P:(?359176->bool)->bool)
         ==> (s:?359176->bool) SUBSET
             (topspace:(?359176)topology->?359176->bool)
             (alpha:(?359176)topology))
    ==> (!(s:?359176->bool).
             (s:?359176->bool) IN (P:(?359176->bool)->bool)
             ==> (Connected:(?359176)topology->bool)
                 ((subtopology:(?359176)topology->(?359176->bool)->(?359176)topology)
                  (alpha:(?359176)topology)
                 (s:?359176->bool))) /\
        ~((INTERS:((?359176->bool)->bool)->?359176->bool)
          (P:(?359176->bool)->bool) =
          {})
    ==> (Connected:(?359176)topology->bool)
        ((subtopology:(?359176)topology->(?359176->bool)->(?359176)topology)
         (alpha:(?359176)topology)
        ((UNIONS:((?359176->bool)->bool)->?359176->bool)
        (P:(?359176->bool)->bool))) [1] by StringToTactic "\n    intro_TAC !alpha P, H1;\n    simplify H1 ConnectedSubtopology UNIONS_SUBSET NOT_EXISTS_THM;\n    intro_TAC allConnected PnotDisjoint, ![d/e1] [e/e2];\n    consider a such that\n    !t. t IN P ==> a IN t     [aInterP] by fol PnotDisjoint MEMBER_NOT_EMPTY IN_INTERS;\n    ONCE_REWRITE_TAC TAUT [!p. ~p <=> p ==> F];\n    intro_TAC dOpen eOpen Pde deDisjoint dNonempty eNonempty;\n    a IN d \\/ a IN e     [adORae] by set aInterP Pde dNonempty;\n    consider s x t y such that\n    s IN P  /\\   x IN d INTER s  /\\ \n    t IN P  /\\   y IN e INTER t     [xdsANDyet] by set dNonempty eNonempty;\n    d INTER e INTER s = {}  /\\   d INTER e INTER t = {}     [] by set - deDisjoint;\n    (d INTER s = {}  \\/  e INTER s = {})  /\\ \n    (d INTER t = {}  \\/  e INTER t = {})     [] by fol xdsANDyet allConnected dOpen eOpen Pde -;\n    set adORae xdsANDyet aInterP -;\n ";
|miz});;

let ConnectedUnion = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:946:4:ConnectedUnion:0" {miz|!(alpha:(?359370)topology) (s:?359370->bool) (t:?359370->bool).
    (s:?359370->bool) SUBSET
    (topspace:(?359370)topology->?359370->bool)
    (alpha:(?359370)topology) /\
    (t:?359370->bool) SUBSET
    (topspace:(?359370)topology->?359370->bool)
    (alpha:(?359370)topology) /\
    ~((s:?359370->bool) INTER (t:?359370->bool) = {}) /\
    (Connected:(?359370)topology->bool)
    ((subtopology:(?359370)topology->(?359370->bool)->(?359370)topology)
     (alpha:(?359370)topology)
    (s:?359370->bool)) /\
    (Connected:(?359370)topology->bool)
    ((subtopology:(?359370)topology->(?359370->bool)->(?359370)topology)
     (alpha:(?359370)topology)
    (t:?359370->bool))
    ==> (Connected:(?359370)topology->bool)
        ((subtopology:(?359370)topology->(?359370->bool)->(?359370)topology)
         (alpha:(?359370)topology)
        ((s:?359370->bool) UNION (t:?359370->bool))) [1] by StringToTactic "\n    rewrite GSYM UNIONS_2 GSYM INTERS_2;\n    intro_TAC !alpha s t, H1 H2 H3 H4 H5;\n    !u. u IN {s, t}  ==>  u SUBSET topspace alpha     [stEuclidean] by set H1 H2;\n    !u. u IN {s, t}  ==>  Connected (subtopology alpha u)     [] by set H4 H5;\n    fol stEuclidean - H3 ConnectedUnions;\n ";
|miz});;

let ConnectedDiffOpenFromClosed = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:960:4:ConnectedDiffOpenFromClosed:0" {miz|!(alpha:(?359483)topology) (s:?359483->bool) (t:?359483->bool) (u:?359483->bool).
    (u:?359483->bool) SUBSET
    (topspace:(?359483)topology->?359483->bool)
    (alpha:(?359483)topology)
    ==> (s:?359483->bool) SUBSET (t:?359483->bool) /\
        (t:?359483->bool) SUBSET (u:?359483->bool) /\
        (open_in:(?359483)topology->(?359483->bool)->bool)
        (alpha:(?359483)topology)
        (s:?359483->bool) /\
        (closed_in:(?359483)topology->(?359483->bool)->bool)
        (alpha:(?359483)topology)
        (t:?359483->bool) /\
        (Connected:(?359483)topology->bool)
        ((subtopology:(?359483)topology->(?359483->bool)->(?359483)topology)
         (alpha:(?359483)topology)
        (u:?359483->bool)) /\
        (Connected:(?359483)topology->bool)
        ((subtopology:(?359483)topology->(?359483->bool)->(?359483)topology)
         (alpha:(?359483)topology)
        ((t:?359483->bool) DIFF (s:?359483->bool)))
    ==> (Connected:(?359483)topology->bool)
        ((subtopology:(?359483)topology->(?359483->bool)->(?359483)topology)
         (alpha:(?359483)topology)
        ((u:?359483->bool) DIFF (s:?359483->bool))) [1] by StringToTactic "\n    ONCE_REWRITE_TAC TAUT\n    [!a b c d e f g. (a /\\  b /\\  c /\\  d /\\  e /\\  f ==> g)  <=>\n    (a /\\  b /\\  c /\\  d ==> ~g ==> f ==> ~e)];\n    intro_TAC !alpha s t u, uSubset, st tu sOpen tClosed;\n    t DIFF s SUBSET topspace alpha  /\\   u DIFF s SUBSET topspace alpha     [] by fol uSubset sOpen OPEN_IN_SUBSET tClosed closed_in SUBSET_DIFF SUBSET_TRANS;\n    simplify uSubset - ConnectedSubtopology;\n    rewrite LEFT_IMP_EXISTS_THM;\n    intro_TAC ![v/e1] [w/e2];\n    intro_TAC vOpen wOpen u_sDisconnected vwDisjoint vNonempty wNonempty;\n    rewrite NOT_EXISTS_THM;\n    intro_TAC t_sConnected;\n    t DIFF s SUBSET v UNION w  /\\   v INTER w INTER (t DIFF s) = {}     [] by set tu u_sDisconnected vwDisjoint;\n    v INTER (t DIFF s) = {}  \\/  w INTER (t DIFF s) = {}     [] by fol t_sConnected vOpen wOpen -;\n    case_split vEmpty | wEmpty by fol -;\n    suppose v INTER (t DIFF s) = {};\n      exists_TAC w UNION s;     exists_TAC v DIFF t;\n      simplify vOpen wOpen sOpen tClosed OPEN_IN_UNION OPEN_IN_DIFF;\n      set st tu u_sDisconnected vEmpty vwDisjoint wNonempty vNonempty;\n    end;\n    suppose w INTER (t DIFF s) = {};\n      exists_TAC v UNION s;     exists_TAC w DIFF t;\n      simplify vOpen wOpen sOpen tClosed OPEN_IN_UNION OPEN_IN_DIFF;\n      set st tu u_sDisconnected wEmpty vwDisjoint wNonempty vNonempty;\n    end;\n ";
|miz});;

let ConnectedDisjointUnionsOpenUniquePart1 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:994:4:ConnectedDisjointUnionsOpenUniquePart1:0" {miz|!(alpha:(?359767)topology) (f:(?359767->bool)->bool) (f':(?359767->bool)->bool) 
    (s:?359767->bool) (t:?359767->bool) (a:?359767).
    (pairwise:((?359767->bool)->(?359767->bool)->bool)->((?359767->bool)->bool)->bool)
    (DISJOINT:(?359767->bool)->(?359767->bool)->bool)
    (f:(?359767->bool)->bool) /\
    (pairwise:((?359767->bool)->(?359767->bool)->bool)->((?359767->bool)->bool)->bool)
    (DISJOINT:(?359767->bool)->(?359767->bool)->bool)
    (f':(?359767->bool)->bool) /\
    (!(s:?359767->bool).
         (s:?359767->bool) IN (f:(?359767->bool)->bool)
         ==> (open_in:(?359767)topology->(?359767->bool)->bool)
             (alpha:(?359767)topology)
             (s:?359767->bool) /\
             (Connected:(?359767)topology->bool)
             ((subtopology:(?359767)topology->(?359767->bool)->(?359767)topology)
              (alpha:(?359767)topology)
             (s:?359767->bool)) /\
             ~((s:?359767->bool) = {})) /\
    (!(s:?359767->bool).
         (s:?359767->bool) IN (f':(?359767->bool)->bool)
         ==> (open_in:(?359767)topology->(?359767->bool)->bool)
             (alpha:(?359767)topology)
             (s:?359767->bool) /\
             (Connected:(?359767)topology->bool)
             ((subtopology:(?359767)topology->(?359767->bool)->(?359767)topology)
              (alpha:(?359767)topology)
             (s:?359767->bool)) /\
             ~((s:?359767->bool) = {})) /\
    (UNIONS:((?359767->bool)->bool)->?359767->bool)
    (f:(?359767->bool)->bool) =
    (UNIONS:((?359767->bool)->bool)->?359767->bool)
    (f':(?359767->bool)->bool) /\
    (s:?359767->bool) IN (f:(?359767->bool)->bool) /\
    (t:?359767->bool) IN (f':(?359767->bool)->bool) /\
    (a:?359767) IN (s:?359767->bool) /\
    (a:?359767) IN (t:?359767->bool)
    ==> (s:?359767->bool) SUBSET (t:?359767->bool) [1] by StringToTactic "\n    intro_TAC !alpha f f' s t a, pDISJf pDISJf' fConn f'Conn Uf_Uf' sf tf' a_s a_t;\n    !s.  s IN f ==> s SUBSET topspace alpha     [fTop] by fol fConn OPEN_IN_SUBSET;\n    !s.  s IN f' ==> s SUBSET topspace alpha     [f'Top] by fol f'Conn OPEN_IN_SUBSET;\n    rewrite SUBSET;\n    intro_TAC ![b], bs;\n    assume ~(b IN t)     [Contradiction] by fol;\n    ?e1 e2.  open_in alpha e1 /\\  open_in alpha e2 /\\  e1 INTER e2 INTER s = {} /\\ \n     s SUBSET e1 UNION e2 /\\  ~(e1 INTER s = {}) /\\  ~(e2 INTER s = {})     []\n     proof\n       exists_TAC t;     exists_TAC UNIONS (f' DELETE t);\n       simplify tf' f'Conn IN_DELETE OPEN_IN_UNIONS;\n       conj_tac     [Right] by set sf Uf_Uf' a_s a_t sf bs Contradiction;\n       MATCH_MP_TAC SET_RULE [!s t u. t INTER u = {} ==> t INTER u INTER s = {}];\n       rewrite INTER_UNIONS EMPTY_UNIONS FORALL_IN_GSPEC;\n       rewrite IN_DELETE GSYM DISJOINT;\n       fol pDISJf' tf' pairwise;\n     qed;\n     fol - sf fTop fConn ConnectedSubtopology;\n ";
|miz});;

let ConnectedDisjointUnionsOpenUnique = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1023:4:ConnectedDisjointUnionsOpenUnique:0" {miz|!(alpha:(?359992)topology) (f:(?359992->bool)->bool) (f':(?359992->bool)->bool).
    (pairwise:((?359992->bool)->(?359992->bool)->bool)->((?359992->bool)->bool)->bool)
    (DISJOINT:(?359992->bool)->(?359992->bool)->bool)
    (f:(?359992->bool)->bool) /\
    (pairwise:((?359992->bool)->(?359992->bool)->bool)->((?359992->bool)->bool)->bool)
    (DISJOINT:(?359992->bool)->(?359992->bool)->bool)
    (f':(?359992->bool)->bool) /\
    (!(s:?359992->bool).
         (s:?359992->bool) IN (f:(?359992->bool)->bool)
         ==> (open_in:(?359992)topology->(?359992->bool)->bool)
             (alpha:(?359992)topology)
             (s:?359992->bool) /\
             (Connected:(?359992)topology->bool)
             ((subtopology:(?359992)topology->(?359992->bool)->(?359992)topology)
              (alpha:(?359992)topology)
             (s:?359992->bool)) /\
             ~((s:?359992->bool) = {})) /\
    (!(s:?359992->bool).
         (s:?359992->bool) IN (f':(?359992->bool)->bool)
         ==> (open_in:(?359992)topology->(?359992->bool)->bool)
             (alpha:(?359992)topology)
             (s:?359992->bool) /\
             (Connected:(?359992)topology->bool)
             ((subtopology:(?359992)topology->(?359992->bool)->(?359992)topology)
              (alpha:(?359992)topology)
             (s:?359992->bool)) /\
             ~((s:?359992->bool) = {})) /\
    (UNIONS:((?359992->bool)->bool)->?359992->bool)
    (f:(?359992->bool)->bool) =
    (UNIONS:((?359992->bool)->bool)->?359992->bool)
    (f':(?359992->bool)->bool)
    ==> (f:(?359992->bool)->bool) = (f':(?359992->bool)->bool) [1] by StringToTactic "\n    MATCH_MP_TAC MESON [SUBSET_ANTISYM]\n    [(!alpha s t. P alpha s t ==> P alpha t s) /\\  (!alpha s t. P alpha s t ==> s SUBSET t)\n    ==> (!alpha s t. P alpha s t ==> s = t)];\n    conj_tac     [Left] by fol;\n    intro_TAC !alpha f f', pDISJf pDISJf' fConn f'Conn Uf_Uf';\n    rewrite SUBSET;\n    intro_TAC ![s], sf;\n    consider t a such that\n    t IN f' /\\  a IN s /\\  a IN t     [taExist] by set sf fConn Uf_Uf';\n    MP_TAC ISPECL [alpha; f; f'; s; t] ConnectedDisjointUnionsOpenUniquePart1;\n    MP_TAC ISPECL [alpha; f'; f; t; s] ConnectedDisjointUnionsOpenUniquePart1;\n    fol pDISJf pDISJf' fConn f'Conn Uf_Uf' sf taExist SUBSET_ANTISYM taExist;\n ";
|miz});;

let ConnectedFromClosedUnionAndInter = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1046:4:ConnectedFromClosedUnionAndInter:0" {miz|!(alpha:(?360145)topology) (s:?360145->bool) (t:?360145->bool).
    (s:?360145->bool) UNION (t:?360145->bool) SUBSET
    (topspace:(?360145)topology->?360145->bool)
    (alpha:(?360145)topology) /\
    (closed_in:(?360145)topology->(?360145->bool)->bool)
    (alpha:(?360145)topology)
    (s:?360145->bool) /\
    (closed_in:(?360145)topology->(?360145->bool)->bool)
    (alpha:(?360145)topology)
    (t:?360145->bool) /\
    (Connected:(?360145)topology->bool)
    ((subtopology:(?360145)topology->(?360145->bool)->(?360145)topology)
     (alpha:(?360145)topology)
    ((s:?360145->bool) UNION (t:?360145->bool))) /\
    (Connected:(?360145)topology->bool)
    ((subtopology:(?360145)topology->(?360145->bool)->(?360145)topology)
     (alpha:(?360145)topology)
    ((s:?360145->bool) INTER (t:?360145->bool)))
    ==> (Connected:(?360145)topology->bool)
        ((subtopology:(?360145)topology->(?360145->bool)->(?360145)topology)
         (alpha:(?360145)topology)
        (s:?360145->bool)) /\
        (Connected:(?360145)topology->bool)
        ((subtopology:(?360145)topology->(?360145->bool)->(?360145)topology)
         (alpha:(?360145)topology)
        (t:?360145->bool)) [1] by StringToTactic "\n    MATCH_MP_TAC MESON [] [(!alpha s t. P alpha s t ==> P alpha t s) /\\ \n    (!alpha s t. P alpha s t ==> Q alpha s) ==> !alpha s t. P alpha s t ==> Q alpha s /\\  Q alpha t];\n    conj_tac     [Left] by fol UNION_COMM INTER_COMM;\n    ONCE_REWRITE_TAC TAUT\n    [!a b c d e f.  a /\\  b /\\  c /\\  d /\\  e ==> f  <=>  a /\\  b /\\  c /\\  e /\\  ~f ==> ~d];\n    intro_TAC !alpha s t, stUnionTop sClosed tClosed stInterConn  NOTsConn;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha /\\  s INTER t SUBSET topspace alpha     [stTop] by fol stUnionTop UNION_SUBSET INTER_SUBSET SUBSET_TRANS;\n    simplify stUnionTop ConnectedClosedSubtopology;\n    consider u v such that closed_in alpha u /\\  closed_in alpha v /\\ \n    ~(u = {}) /\\  ~(v = {}) /\\  u UNION v = s /\\  u INTER v = {}     [sDisConn]\n    proof\n      MP_TAC ISPECL [alpha; s] ConnectedClosedSet;\n      simplify stTop sClosed NOTsConn;\n    qed;\n    s INTER t SUBSET u UNION v  /\\   u INTER v INTER (s INTER t) = {}     [stuvProps] by set sDisConn;\n    u INTER (s INTER t) = {}  \\/  v INTER (s INTER t) = {}     [] by fol stTop stInterConn sDisConn - ConnectedClosedSubtopology_ALT;\n    case_split vstEmpty | ustEmpty by fol -;\n    suppose v INTER (s INTER t) = {};\n      exists_TAC t UNION u;     exists_TAC v;\n      simplify tClosed sDisConn CLOSED_IN_UNION;\n      set stuvProps sDisConn vstEmpty;\n    end;\n    suppose u INTER (s INTER t) = {};\n      exists_TAC t UNION v;     exists_TAC u;\n      simplify tClosed sDisConn CLOSED_IN_UNION;\n      set stuvProps sDisConn ustEmpty;\n    end;\n ";
|miz});;

let ConnectedFromOpenUnionAndInter = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1082:4:ConnectedFromOpenUnionAndInter:0" {miz|!(alpha:(?360480)topology) (s:?360480->bool) (t:?360480->bool).
    (s:?360480->bool) UNION (t:?360480->bool) SUBSET
    (topspace:(?360480)topology->?360480->bool)
    (alpha:(?360480)topology) /\
    (open_in:(?360480)topology->(?360480->bool)->bool)
    (alpha:(?360480)topology)
    (s:?360480->bool) /\
    (open_in:(?360480)topology->(?360480->bool)->bool)
    (alpha:(?360480)topology)
    (t:?360480->bool) /\
    (Connected:(?360480)topology->bool)
    ((subtopology:(?360480)topology->(?360480->bool)->(?360480)topology)
     (alpha:(?360480)topology)
    ((s:?360480->bool) UNION (t:?360480->bool))) /\
    (Connected:(?360480)topology->bool)
    ((subtopology:(?360480)topology->(?360480->bool)->(?360480)topology)
     (alpha:(?360480)topology)
    ((s:?360480->bool) INTER (t:?360480->bool)))
    ==> (Connected:(?360480)topology->bool)
        ((subtopology:(?360480)topology->(?360480->bool)->(?360480)topology)
         (alpha:(?360480)topology)
        (s:?360480->bool)) /\
        (Connected:(?360480)topology->bool)
        ((subtopology:(?360480)topology->(?360480->bool)->(?360480)topology)
         (alpha:(?360480)topology)
        (t:?360480->bool)) [1] by StringToTactic "\n    MATCH_MP_TAC MESON [] [(!alpha s t. P alpha s t ==> P alpha t s) /\\ \n    (!alpha s t. P alpha s t ==> Q alpha s) ==> !alpha s t. P alpha s t ==> Q alpha s /\\  Q alpha t];\n    conj_tac     [Left] by fol UNION_COMM INTER_COMM;\n    ONCE_REWRITE_TAC TAUT\n    [!a b c d e f.  a /\\  b /\\  c /\\  d /\\  e ==> f  <=>  a /\\  b /\\  c /\\  e /\\  ~f ==> ~d];\n    intro_TAC !alpha s t, stUnionTop sOpen tOpen stInterConn  NOTsConn;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha /\\  s INTER t SUBSET topspace alpha     [stTop] by fol stUnionTop UNION_SUBSET INTER_SUBSET SUBSET_TRANS;\n    simplify stUnionTop ConnectedSubtopology;\n    consider u v such that open_in alpha u /\\  open_in alpha v /\\ \n    ~(u = {}) /\\  ~(v = {}) /\\  u UNION v = s /\\  u INTER v = {}     [sDisConn]\n    proof\n      MP_TAC ISPECL [alpha; s] ConnectedOpenSet;\n      simplify stTop sOpen NOTsConn;\n    qed;\n    s INTER t SUBSET u UNION v  /\\   u INTER v INTER (s INTER t) = {}     [stuvProps] by set sDisConn;\n    u INTER (s INTER t) = {}  \\/  v INTER (s INTER t) = {}     [] by fol stTop stInterConn sDisConn - ConnectedSubtopology_ALT;\n    case_split vstEmpty | ustEmpty by fol -;\n    suppose v INTER (s INTER t) = {};\n      exists_TAC t UNION u;     exists_TAC v;\n      simplify tOpen sDisConn OPEN_IN_UNION;\n      set stuvProps sDisConn vstEmpty;\n    end;\n    suppose u INTER (s INTER t) = {};\n      exists_TAC t UNION v;     exists_TAC u;\n      simplify tOpen sDisConn OPEN_IN_UNION;\n      set stuvProps sDisConn ustEmpty;\n    end;\n ";
|miz});;

let ConnectedInduction = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1118:4:ConnectedInduction:0" {miz|!(alpha:(?360910)topology) (P:?360910->bool) (Q:?360910->bool) (s:?360910->bool).
    (s:?360910->bool) SUBSET
    (topspace:(?360910)topology->?360910->bool)
    (alpha:(?360910)topology)
    ==> (Connected:(?360910)topology->bool)
        ((subtopology:(?360910)topology->(?360910->bool)->(?360910)topology)
         (alpha:(?360910)topology)
        (s:?360910->bool)) /\
        (!(t:?360910->bool) (a:?360910).
             (open_in:(?360910)topology->(?360910->bool)->bool)
             ((subtopology:(?360910)topology->(?360910->bool)->(?360910)topology)
              (alpha:(?360910)topology)
             (s:?360910->bool))
             (t:?360910->bool) /\
             (a:?360910) IN (t:?360910->bool)
             ==> (?(z:?360910).
                      (z:?360910) IN (t:?360910->bool) /\
                      (P:?360910->bool) (z:?360910))) /\
        (!(a:?360910).
             (a:?360910) IN (s:?360910->bool)
             ==> (?(t:?360910->bool).
                      (open_in:(?360910)topology->(?360910->bool)->bool)
                      ((subtopology:(?360910)topology->(?360910->bool)->(?360910)topology)
                       (alpha:(?360910)topology)
                      (s:?360910->bool))
                      (t:?360910->bool) /\
                      (a:?360910) IN (t:?360910->bool) /\
                      (!(x:?360910) (y:?360910).
                           (x:?360910) IN (t:?360910->bool) /\
                           (y:?360910) IN (t:?360910->bool) /\
                           (P:?360910->bool) (x:?360910) /\
                           (P:?360910->bool) (y:?360910) /\
                           (Q:?360910->bool) (x:?360910)
                           ==> (Q:?360910->bool) (y:?360910))))
    ==> (!(a:?360910) (b:?360910).
             (a:?360910) IN (s:?360910->bool) /\
             (b:?360910) IN (s:?360910->bool) /\
             (P:?360910->bool) (a:?360910) /\
             (P:?360910->bool) (b:?360910) /\
             (Q:?360910->bool) (a:?360910)
             ==> (Q:?360910->bool) (b:?360910)) [1] by StringToTactic "\n    intro_TAC !alpha P Q s, sTop, sConn atOpenImplies_ztPz asImplies_atOpen_xytPxPyQxasImpliesQy, !a b, aINs bINs Pa Pb Qa;\n    assume ~Q b     [NotQb] by fol;\n    ~Connected (subtopology alpha s)     []\n    proof\n      simplify sTop ConnectedOpenIn;\n      exists_TAC\n      {b | ?t. open_in (subtopology alpha s) t /\\  b IN t /\\  !x. x IN t /\\  P x ==> Q x};\n      exists_TAC\n      {b | ?t. open_in (subtopology alpha s) t /\\  b IN t /\\  !x. x IN t /\\  P x ==> ~(Q x)};\n      conj_tac     [Left]\n      proof\n        ONCE_REWRITE_TAC OPEN_IN_SUBOPEN;\n        intro_TAC ![c];\n        rewrite IN_ELIM_THM;\n        MATCH_MP_TAC MONO_EXISTS;\n        set atOpenImplies_ztPz;\n      qed;\n      conj_tac     [Left]\n      proof\n        ONCE_REWRITE_TAC OPEN_IN_SUBOPEN;\n        intro_TAC ![c];\n        rewrite IN_ELIM_THM;\n        MATCH_MP_TAC MONO_EXISTS;\n        set atOpenImplies_ztPz;\n      qed;\n      conj_tac     [Left]\n      proof\n        rewrite SUBSET IN_ELIM_THM IN_UNION;\n        intro_TAC ![c], cs;\n        MP_TAC SPECL [c] asImplies_atOpen_xytPxPyQxasImpliesQy;\n        set cs;\n      qed;\n      conj_tac     [Right] by set aINs bINs Qa NotQb asImplies_atOpen_xytPxPyQxasImpliesQy Pa Pb;\n      rewrite EXTENSION IN_INTER NOT_IN_EMPTY IN_ELIM_THM;\n      intro_TAC ![c];\n      ONCE_REWRITE_TAC TAUT [!p. ~p  <=>  p ==> F];\n      intro_TAC Qx NotQx;\n      consider t such that\n      open_in (subtopology alpha s) t /\\  c IN t /\\  (!x. x IN t /\\  P x ==> Q x)     [tExists] by fol Qx;\n      consider u such that\n      open_in (subtopology alpha s) u /\\  c IN u /\\  (!x. x IN u /\\  P x ==> ~Q x)     [uExists] by fol NotQx;\n      MP_TAC SPECL [t INTER u; c] atOpenImplies_ztPz;\n      simplify tExists uExists OPEN_IN_INTER;\n      set tExists uExists;\n    qed;\n    fol sConn -;\n ";
|miz});;

let ConnectedEquivalenceRelationGen = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1175:4:ConnectedEquivalenceRelationGen:0" {miz|!(alpha:(?361253)topology) (P:?361253->bool) (R:?361253->?361253->bool) 
    (s:?361253->bool).
    (s:?361253->bool) SUBSET
    (topspace:(?361253)topology->?361253->bool)
    (alpha:(?361253)topology)
    ==> (Connected:(?361253)topology->bool)
        ((subtopology:(?361253)topology->(?361253->bool)->(?361253)topology)
         (alpha:(?361253)topology)
        (s:?361253->bool)) /\
        (!(x:?361253) (y:?361253) (z:?361253).
             (R:?361253->?361253->bool) (x:?361253) (y:?361253) /\
             (R:?361253->?361253->bool) (y:?361253) (z:?361253)
             ==> (R:?361253->?361253->bool) (x:?361253) (z:?361253)) /\
        (!(t:?361253->bool) (a:?361253).
             (open_in:(?361253)topology->(?361253->bool)->bool)
             ((subtopology:(?361253)topology->(?361253->bool)->(?361253)topology)
              (alpha:(?361253)topology)
             (s:?361253->bool))
             (t:?361253->bool) /\
             (a:?361253) IN (t:?361253->bool)
             ==> (?(z:?361253).
                      (z:?361253) IN (t:?361253->bool) /\
                      (P:?361253->bool) (z:?361253))) /\
        (!(a:?361253).
             (a:?361253) IN (s:?361253->bool)
             ==> (?(t:?361253->bool).
                      (open_in:(?361253)topology->(?361253->bool)->bool)
                      ((subtopology:(?361253)topology->(?361253->bool)->(?361253)topology)
                       (alpha:(?361253)topology)
                      (s:?361253->bool))
                      (t:?361253->bool) /\
                      (a:?361253) IN (t:?361253->bool) /\
                      (!(x:?361253) (y:?361253).
                           (x:?361253) IN (t:?361253->bool) /\
                           (y:?361253) IN (t:?361253->bool) /\
                           (P:?361253->bool) (x:?361253) /\
                           (P:?361253->bool) (y:?361253)
                           ==> (R:?361253->?361253->bool) (x:?361253)
                               (y:?361253))))
    ==> (!(a:?361253) (b:?361253).
             (a:?361253) IN (s:?361253->bool) /\
             (b:?361253) IN (s:?361253->bool) /\
             (P:?361253->bool) (a:?361253) /\
             (P:?361253->bool) (b:?361253)
             ==> (R:?361253->?361253->bool) (a:?361253) (b:?361253)) [1] by StringToTactic "\n    intro_TAC !alpha P R s, sTop, sConn Rtrans atOpenImplies_ztPz asImplies_atOpen_xytPxPyImpliesRxy, !a b, aINs bINs Pa Pb;\n    !a.  a IN s /\\  P a  ==>  !b c. b IN s /\\  c IN s /\\  P b /\\  P c /\\  R a b ==> R a c     []\n    proof\n      intro_TAC ![p/a], pINs Pp;\n      MP_TAC ISPECL [alpha; P; \\ x. R p x; s] ConnectedInduction;\n      rewrite sTop sConn atOpenImplies_ztPz;\n      fol asImplies_atOpen_xytPxPyImpliesRxy Rtrans;\n    qed;\n    fol aINs Pa bINs Pb asImplies_atOpen_xytPxPyImpliesRxy -;\n ";
|miz});;

let ConnectedInductionSimple = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1198:4:ConnectedInductionSimple:0" {miz|!(alpha:(?361404)topology) (P:?361404->bool) (s:?361404->bool).
    (s:?361404->bool) SUBSET
    (topspace:(?361404)topology->?361404->bool)
    (alpha:(?361404)topology)
    ==> (Connected:(?361404)topology->bool)
        ((subtopology:(?361404)topology->(?361404->bool)->(?361404)topology)
         (alpha:(?361404)topology)
        (s:?361404->bool)) /\
        (!(a:?361404).
             (a:?361404) IN (s:?361404->bool)
             ==> (?(t:?361404->bool).
                      (open_in:(?361404)topology->(?361404->bool)->bool)
                      ((subtopology:(?361404)topology->(?361404->bool)->(?361404)topology)
                       (alpha:(?361404)topology)
                      (s:?361404->bool))
                      (t:?361404->bool) /\
                      (a:?361404) IN (t:?361404->bool) /\
                      (!(x:?361404) (y:?361404).
                           (x:?361404) IN (t:?361404->bool) /\
                           (y:?361404) IN (t:?361404->bool) /\
                           (P:?361404->bool) (x:?361404)
                           ==> (P:?361404->bool) (y:?361404))))
    ==> (!(a:?361404) (b:?361404).
             (a:?361404) IN (s:?361404->bool) /\
             (b:?361404) IN (s:?361404->bool) /\
             (P:?361404->bool) (a:?361404)
             ==> (P:?361404->bool) (b:?361404)) [1] by StringToTactic "\n    intro_TAC !alpha P s, sTop;\n    MP_TAC ISPECL [alpha; (\\ x. T \\/ x IN s); P; s] ConnectedInduction;\n    fol sTop;\n ";
|miz});;

let ConnectedEquivalenceRelation = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1213:4:ConnectedEquivalenceRelation:0" {miz|!(alpha:(?361540)topology) (R:?361540->?361540->bool) (s:?361540->bool).
    (s:?361540->bool) SUBSET
    (topspace:(?361540)topology->?361540->bool)
    (alpha:(?361540)topology)
    ==> (Connected:(?361540)topology->bool)
        ((subtopology:(?361540)topology->(?361540->bool)->(?361540)topology)
         (alpha:(?361540)topology)
        (s:?361540->bool)) /\
        (!(x:?361540) (y:?361540).
             (R:?361540->?361540->bool) (x:?361540) (y:?361540)
             ==> (R:?361540->?361540->bool) (y:?361540) (x:?361540)) /\
        (!(x:?361540) (y:?361540) (z:?361540).
             (R:?361540->?361540->bool) (x:?361540) (y:?361540) /\
             (R:?361540->?361540->bool) (y:?361540) (z:?361540)
             ==> (R:?361540->?361540->bool) (x:?361540) (z:?361540)) /\
        (!(a:?361540).
             (a:?361540) IN (s:?361540->bool)
             ==> (?(t:?361540->bool).
                      (open_in:(?361540)topology->(?361540->bool)->bool)
                      ((subtopology:(?361540)topology->(?361540->bool)->(?361540)topology)
                       (alpha:(?361540)topology)
                      (s:?361540->bool))
                      (t:?361540->bool) /\
                      (a:?361540) IN (t:?361540->bool) /\
                      (!(x:?361540).
                           (x:?361540) IN (t:?361540->bool)
                           ==> (R:?361540->?361540->bool) (a:?361540)
                               (x:?361540))))
    ==> (!(a:?361540) (b:?361540).
             (a:?361540) IN (s:?361540->bool) /\
             (b:?361540) IN (s:?361540->bool)
             ==> (R:?361540->?361540->bool) (a:?361540) (b:?361540)) [1] by StringToTactic "\n    intro_TAC !alpha R s, sTop, sConn Rcomm Rtrans asImplies_atOpen_xtImpliesRax;\n    !a. a IN s ==> !b c. b IN s /\\  c IN s /\\  R a b ==> R a c     []\n    proof\n      intro_TAC ![p/a], pINs;\n      MP_TAC ISPECL [alpha; \\ x. R p x; s] ConnectedInductionSimple;\n       rewrite sTop sConn;\n      fol asImplies_atOpen_xtImpliesRax Rcomm Rtrans;\n    qed;\n    fol asImplies_atOpen_xtImpliesRax -;\n ";
|miz});;

let LimitPointOf = NewDefinition `;
  ∀α s. LimitPointOf α s  =  {x | s ⊂ topspace α ∧ x ∈ topspace α ∧
    ∀t. x ∈ t ∧ open_in α t  ⇒  ∃y. ¬(y = x) ∧ y ∈ s ∧ y ∈ t}`;;

let IN_LimitPointOf = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1237:4:IN_LimitPointOf:0" {miz|!(alpha:(?361720)topology) (s:?361720->bool) (x:?361720).
    (s:?361720->bool) SUBSET
    (topspace:(?361720)topology->?361720->bool)
    (alpha:(?361720)topology)
    ==> ((x:?361720) IN
         (LimitPointOf:(?361720)topology->(?361720->bool)->?361720->bool)
         (alpha:(?361720)topology)
         (s:?361720->bool)) =
        ((x:?361720) IN
         (topspace:(?361720)topology->?361720->bool)
         (alpha:(?361720)topology) /\
         (!(t:?361720->bool).
              (x:?361720) IN (t:?361720->bool) /\
              (open_in:(?361720)topology->(?361720->bool)->bool)
              (alpha:(?361720)topology)
              (t:?361720->bool)
              ==> (?(y:?361720).
                       ~((y:?361720) = (x:?361720)) /\
                       (y:?361720) IN (s:?361720->bool) /\
                       (y:?361720) IN (t:?361720->bool)))) [1] by StepToTactic " simplify IN_ELIM_THM LimitPointOf";
|miz});;

let NotLimitPointOf = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1243:4:NotLimitPointOf:0" {miz|!(alpha:(?361784)topology) (s:?361784->bool) (x:?361784).
    (s:?361784->bool) SUBSET
    (topspace:(?361784)topology->?361784->bool)
    (alpha:(?361784)topology) /\
    (x:?361784) IN
    (topspace:(?361784)topology->?361784->bool)
    (alpha:(?361784)topology)
    ==> ((x:?361784) NOTIN
         (LimitPointOf:(?361784)topology->(?361784->bool)->?361784->bool)
         (alpha:(?361784)topology)
         (s:?361784->bool)) =
        (?(t:?361784->bool).
             (x:?361784) IN (t:?361784->bool) /\
             (open_in:(?361784)topology->(?361784->bool)->bool)
             (alpha:(?361784)topology)
             (t:?361784->bool) /\
             (s:?361784->bool) INTER
             ((t:?361784->bool) DIFF {(x:?361784)}) =
             {}) [1] by StringToTactic "\n    ONCE_REWRITE_TAC TAUT [!a b. (a <=> b)  <=>  (~a  <=> ~b)];\n    simplify NOTIN NOT_EXISTS_THM IN_LimitPointOf\n    TAUT [!a b. ~(a /\\  b /\\  c)  <=>  a /\\  b ==> ~c] GSYM MEMBER_NOT_EMPTY IN_INTER  IN_DIFF IN_SING;\n     fol;\n ";
|miz});;

let LimptSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1256:4:LimptSubset:0" {miz|!(alpha:(?361856)topology) (s:?361856->bool) (t:?361856->bool).
    (t:?361856->bool) SUBSET
    (topspace:(?361856)topology->?361856->bool)
    (alpha:(?361856)topology)
    ==> (s:?361856->bool) SUBSET (t:?361856->bool)
    ==> (LimitPointOf:(?361856)topology->(?361856->bool)->?361856->bool)
        (alpha:(?361856)topology)
        (s:?361856->bool) SUBSET
        (LimitPointOf:(?361856)topology->(?361856->bool)->?361856->bool)
        (alpha:(?361856)topology)
        (t:?361856->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, tTop, st;\n    s SUBSET topspace alpha     [sTop] by fol tTop st SUBSET_TRANS;\n    simplify tTop sTop IN_LimitPointOf SUBSET;\n    fol st SUBSET;\n ";
|miz});;

let ClosedLimpt = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1268:4:ClosedLimpt:0" {miz|!(alpha:(?361878)topology) (s:?361878->bool).
    (s:?361878->bool) SUBSET
    (topspace:(?361878)topology->?361878->bool)
    (alpha:(?361878)topology)
    ==> (closed_in:(?361878)topology->(?361878->bool)->bool)
        (alpha:(?361878)topology)
        (s:?361878->bool) =
        ((LimitPointOf:(?361878)topology->(?361878->bool)->?361878->bool)
         (alpha:(?361878)topology)
         (s:?361878->bool) SUBSET
         (s:?361878->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    simplify H1 closed_in;\n    ONCE_REWRITE_TAC OPEN_IN_SUBOPEN;\n    simplify H1 IN_LimitPointOf SUBSET IN_DIFF;\n    AP_TERM_TAC;\n    ABS_TAC;\n    fol OPEN_IN_SUBSET SUBSET;\n ";
|miz});;

let LimptEmpty = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1283:4:LimptEmpty:0" {miz|!(alpha:(?361912)topology) (x:?361912).
    (x:?361912) IN
    (topspace:(?361912)topology->?361912->bool)
    (alpha:(?361912)topology)
    ==> (x:?361912) NOTIN
        (LimitPointOf:(?361912)topology->(?361912->bool)->?361912->bool)
        (alpha:(?361912)topology)
        {} [1] by StepToTactic " fol EMPTY_SUBSET IN_LimitPointOf OPEN_IN_TOPSPACE NOT_IN_EMPTY NOTIN";
|miz});;

let NoLimitPointImpClosed = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1287:4:NoLimitPointImpClosed:0" {miz|!(alpha:(?361928)topology) (s:?361928->bool).
    (s:?361928->bool) SUBSET
    (topspace:(?361928)topology->?361928->bool)
    (alpha:(?361928)topology)
    ==> (!(x:?361928).
             (x:?361928) NOTIN
             (LimitPointOf:(?361928)topology->(?361928->bool)->?361928->bool)
             (alpha:(?361928)topology)
             (s:?361928->bool))
    ==> (closed_in:(?361928)topology->(?361928->bool)->bool)
        (alpha:(?361928)topology)
        (s:?361928->bool) [1] by StepToTactic " fol ClosedLimpt SUBSET NOTIN";
|miz});;

let LimitPointUnion = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1291:4:LimitPointUnion:0" {miz|!(alpha:(?361984)topology) (s:?361984->bool) (t:?361984->bool).
    (s:?361984->bool) UNION (t:?361984->bool) SUBSET
    (topspace:(?361984)topology->?361984->bool)
    (alpha:(?361984)topology)
    ==> (LimitPointOf:(?361984)topology->(?361984->bool)->?361984->bool)
        (alpha:(?361984)topology)
        ((s:?361984->bool) UNION (t:?361984->bool)) =
        (LimitPointOf:(?361984)topology->(?361984->bool)->?361984->bool)
        (alpha:(?361984)topology)
        (s:?361984->bool) UNION
        (LimitPointOf:(?361984)topology->(?361984->bool)->?361984->bool)
        (alpha:(?361984)topology)
        (t:?361984->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha     [stTop] by fol H1 UNION_SUBSET;\n    rewrite EXTENSION IN_UNION;\n    intro_TAC !x;\n    assume x IN topspace alpha     [xTop] by fol H1 stTop IN_LimitPointOf;\n    ONCE_REWRITE_TAC TAUT [!a b. (a <=> b)  <=>  (~a  <=> ~b)];\n    simplify GSYM NOTIN DE_MORGAN_THM H1 stTop NotLimitPointOf xTop;\n    eq_tac     [Left] by set;\n    MATCH_MP_TAC ExistsTensorInter;\n    simplify IN_INTER OPEN_IN_INTER;\n    set;\n ";
|miz});;

let Interior_DEF = NewDefinition `;
  ∀α s.  Interior α s =
    {x | s ⊂ topspace α  ∧  ∃t. open_in α t ∧ x ∈ t ∧ t ⊂ s}`;;

let Interior_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1314:4:Interior_THM:0" {miz|!(alpha:(?362111)topology) (s:?362111->bool).
    (s:?362111->bool) SUBSET
    (topspace:(?362111)topology->?362111->bool)
    (alpha:(?362111)topology)
    ==> (Interior:(?362111)topology->(?362111->bool)->?362111->bool)
        (alpha:(?362111)topology)
        (s:?362111->bool) =
        {(x:?362111) | (s:?362111->bool) SUBSET
                       (topspace:(?362111)topology->?362111->bool)
                       (alpha:(?362111)topology) /\
                       (?(t:?362111->bool).
                            (open_in:(?362111)topology->(?362111->bool)->bool)
                            (alpha:(?362111)topology)
                            (t:?362111->bool) /\
                            (x:?362111) IN (t:?362111->bool) /\
                            (t:?362111->bool) SUBSET (s:?362111->bool))} [1] by StepToTactic " fol Interior_DEF";
|miz});;

let IN_Interior = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1319:4:IN_Interior:0" {miz|!(alpha:(?362169)topology) (s:?362169->bool) (x:?362169).
    (s:?362169->bool) SUBSET
    (topspace:(?362169)topology->?362169->bool)
    (alpha:(?362169)topology)
    ==> ((x:?362169) IN
         (Interior:(?362169)topology->(?362169->bool)->?362169->bool)
         (alpha:(?362169)topology)
         (s:?362169->bool)) =
        (?(t:?362169->bool).
             (open_in:(?362169)topology->(?362169->bool)->bool)
             (alpha:(?362169)topology)
             (t:?362169->bool) /\
             (x:?362169) IN (t:?362169->bool) /\
             (t:?362169->bool) SUBSET (s:?362169->bool)) [1] by StepToTactic " simplify Interior_THM IN_ELIM_THM";
|miz});;

let InteriorEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1324:4:InteriorEq:0" {miz|!(alpha:(?362200)topology) (s:?362200->bool).
    (s:?362200->bool) SUBSET
    (topspace:(?362200)topology->?362200->bool)
    (alpha:(?362200)topology)
    ==> (open_in:(?362200)topology->(?362200->bool)->bool)
        (alpha:(?362200)topology)
        (s:?362200->bool) =
        (s:?362200->bool) =
        (Interior:(?362200)topology->(?362200->bool)->?362200->bool)
        (alpha:(?362200)topology)
        (s:?362200->bool) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    rewriteL OPEN_IN_SUBOPEN;\n    simplify EXTENSION H1 IN_Interior;\n    set;\n ";
|miz});;

let InteriorOpen = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1336:4:InteriorOpen:0" {miz|!(alpha:(?362214)topology) (s:?362214->bool).
    (open_in:(?362214)topology->(?362214->bool)->bool)
    (alpha:(?362214)topology)
    (s:?362214->bool)
    ==> (Interior:(?362214)topology->(?362214->bool)->?362214->bool)
        (alpha:(?362214)topology)
        (s:?362214->bool) =
        (s:?362214->bool) [1] by StepToTactic " fol OPEN_IN_SUBSET InteriorEq";
|miz});;

let InteriorEmpty = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1340:4:InteriorEmpty:0" {miz|!(alpha:(?362233)topology).
    (Interior:(?362233)topology->(?362233->bool)->?362233->bool)
    (alpha:(?362233)topology)
    {} =
    {} [1] by StepToTactic " fol OPEN_IN_EMPTY EMPTY_SUBSET InteriorOpen";
|miz});;

let InteriorUniv = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1344:4:InteriorUniv:0" {miz|!(alpha:(?362248)topology).
    (Interior:(?362248)topology->(?362248->bool)->?362248->bool)
    (alpha:(?362248)topology)
    ((topspace:(?362248)topology->?362248->bool)
    (alpha:(?362248)topology)) =
    (topspace:(?362248)topology->?362248->bool)
    (alpha:(?362248)topology) [1] by StepToTactic " simplify OpenInTopspace InteriorOpen";
|miz});;

let OpenInterior = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1348:4:OpenInterior:0" {miz|!(alpha:(?362270)topology) (s:?362270->bool).
    (s:?362270->bool) SUBSET
    (topspace:(?362270)topology->?362270->bool)
    (alpha:(?362270)topology)
    ==> (open_in:(?362270)topology->(?362270->bool)->bool)
        (alpha:(?362270)topology)
        ((Interior:(?362270)topology->(?362270->bool)->?362270->bool)
         (alpha:(?362270)topology)
        (s:?362270->bool)) [1] by StringToTactic "\n    ONCE_REWRITE_TAC OPEN_IN_SUBOPEN;\n    fol IN_Interior SUBSET;\n ";
|miz});;

let InteriorInterior = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1357:4:InteriorInterior:0" {miz|!(alpha:(?362298)topology) (s:?362298->bool).
    (s:?362298->bool) SUBSET
    (topspace:(?362298)topology->?362298->bool)
    (alpha:(?362298)topology)
    ==> (Interior:(?362298)topology->(?362298->bool)->?362298->bool)
        (alpha:(?362298)topology)
        ((Interior:(?362298)topology->(?362298->bool)->?362298->bool)
         (alpha:(?362298)topology)
        (s:?362298->bool)) =
        (Interior:(?362298)topology->(?362298->bool)->?362298->bool)
        (alpha:(?362298)topology)
        (s:?362298->bool) [1] by StepToTactic " fol OpenInterior InteriorOpen";
|miz});;

let InteriorSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1362:4:InteriorSubset:0" {miz|!(alpha:(?362314)topology) (s:?362314->bool).
    (s:?362314->bool) SUBSET
    (topspace:(?362314)topology->?362314->bool)
    (alpha:(?362314)topology)
    ==> (Interior:(?362314)topology->(?362314->bool)->?362314->bool)
        (alpha:(?362314)topology)
        (s:?362314->bool) SUBSET
        (s:?362314->bool) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    simplify SUBSET Interior_DEF IN_ELIM_THM;\n    fol H1 SUBSET;\n ";
|miz});;

let InteriorTopspace = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1372:4:InteriorTopspace:0" {miz|!(alpha:(?362344)topology) (s:?362344->bool).
    (s:?362344->bool) SUBSET
    (topspace:(?362344)topology->?362344->bool)
    (alpha:(?362344)topology)
    ==> (Interior:(?362344)topology->(?362344->bool)->?362344->bool)
        (alpha:(?362344)topology)
        (s:?362344->bool) SUBSET
        (topspace:(?362344)topology->?362344->bool)
        (alpha:(?362344)topology) [1] by StepToTactic " fol SUBSET_TRANS InteriorSubset";
|miz});;

let SubsetInterior = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1376:4:SubsetInterior:0" {miz|!(alpha:(?362378)topology) (s:?362378->bool) (t:?362378->bool).
    (t:?362378->bool) SUBSET
    (topspace:(?362378)topology->?362378->bool)
    (alpha:(?362378)topology)
    ==> (s:?362378->bool) SUBSET (t:?362378->bool)
    ==> (Interior:(?362378)topology->(?362378->bool)->?362378->bool)
        (alpha:(?362378)topology)
        (s:?362378->bool) SUBSET
        (Interior:(?362378)topology->(?362378->bool)->?362378->bool)
        (alpha:(?362378)topology)
        (t:?362378->bool) [1] by StepToTactic " fol SUBSET_TRANS SUBSET IN_Interior SUBSET";
|miz});;

let InteriorMaximal = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1381:4:InteriorMaximal:0" {miz|!(alpha:(?362414)topology) (s:?362414->bool) (t:?362414->bool).
    (s:?362414->bool) SUBSET
    (topspace:(?362414)topology->?362414->bool)
    (alpha:(?362414)topology)
    ==> (t:?362414->bool) SUBSET (s:?362414->bool) /\
        (open_in:(?362414)topology->(?362414->bool)->bool)
        (alpha:(?362414)topology)
        (t:?362414->bool)
    ==> (t:?362414->bool) SUBSET
        (Interior:(?362414)topology->(?362414->bool)->?362414->bool)
        (alpha:(?362414)topology)
        (s:?362414->bool) [1] by StepToTactic " fol SUBSET IN_Interior SUBSET";
|miz});;

let InteriorMaximalEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1386:4:InteriorMaximalEq:0" {miz|parameter alpha be (?362443)topology;
!(s:?362443->bool) (t:?362443->bool).
    (t:?362443->bool) SUBSET
    (topspace:(?362443)topology->?362443->bool)
    (alpha:(?362443)topology)
    ==> (open_in:(?362443)topology->(?362443->bool)->bool)
        (alpha:(?362443)topology)
        (s:?362443->bool)
    ==> ((s:?362443->bool) SUBSET
         (Interior:(?362443)topology->(?362443->bool)->?362443->bool)
         (alpha:(?362443)topology)
         (t:?362443->bool)) =
        ((s:?362443->bool) SUBSET (t:?362443->bool)) [1] by StepToTactic " fol InteriorMaximal SUBSET_TRANS InteriorSubset";
|miz});;

let InteriorUnique = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1391:4:InteriorUnique:0" {miz|!(alpha:(?362466)topology) (s:?362466->bool) (t:?362466->bool).
    (s:?362466->bool) SUBSET
    (topspace:(?362466)topology->?362466->bool)
    (alpha:(?362466)topology)
    ==> (t:?362466->bool) SUBSET (s:?362466->bool) /\
        (open_in:(?362466)topology->(?362466->bool)->bool)
        (alpha:(?362466)topology)
        (t:?362466->bool) /\
        (!(t':?362466->bool).
             (t':?362466->bool) SUBSET (s:?362466->bool) /\
             (open_in:(?362466)topology->(?362466->bool)->bool)
             (alpha:(?362466)topology)
             (t':?362466->bool)
             ==> (t':?362466->bool) SUBSET (t:?362466->bool))
    ==> (Interior:(?362466)topology->(?362466->bool)->?362466->bool)
        (alpha:(?362466)topology)
        (s:?362466->bool) =
        (t:?362466->bool) [1] by StepToTactic " fol SUBSET_ANTISYM InteriorSubset OpenInterior InteriorMaximal";
|miz});;

let OpenSubsetInterior = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1397:4:OpenSubsetInterior:0" {miz|!(alpha:(?362534)topology) (s:?362534->bool) (t:?362534->bool).
    (t:?362534->bool) SUBSET
    (topspace:(?362534)topology->?362534->bool)
    (alpha:(?362534)topology)
    ==> (open_in:(?362534)topology->(?362534->bool)->bool)
        (alpha:(?362534)topology)
        (s:?362534->bool)
    ==> ((s:?362534->bool) SUBSET
         (Interior:(?362534)topology->(?362534->bool)->?362534->bool)
         (alpha:(?362534)topology)
         (t:?362534->bool)) =
        ((s:?362534->bool) SUBSET (t:?362534->bool)) [1] by StepToTactic " fol InteriorMaximal InteriorSubset SUBSET_TRANS";
|miz});;

let InteriorInter = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1402:4:InteriorInter:0" {miz|!(alpha:(?362582)topology) (s:?362582->bool) (t:?362582->bool).
    (s:?362582->bool) SUBSET
    (topspace:(?362582)topology->?362582->bool)
    (alpha:(?362582)topology) /\
    (t:?362582->bool) SUBSET
    (topspace:(?362582)topology->?362582->bool)
    (alpha:(?362582)topology)
    ==> (Interior:(?362582)topology->(?362582->bool)->?362582->bool)
        (alpha:(?362582)topology)
        ((s:?362582->bool) INTER (t:?362582->bool)) =
        (Interior:(?362582)topology->(?362582->bool)->?362582->bool)
        (alpha:(?362582)topology)
        (s:?362582->bool) INTER
        (Interior:(?362582)topology->(?362582->bool)->?362582->bool)
        (alpha:(?362582)topology)
        (t:?362582->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, sTop tTop;\n    rewrite GSYM SUBSET_ANTISYM_EQ SUBSET_INTER;\n    conj_tac     [Left] by fol sTop tTop SubsetInterior INTER_SUBSET;\n    s INTER t SUBSET topspace alpha     [] by fol sTop INTER_SUBSET SUBSET_TRANS;\n    fol - sTop tTop OpenInterior OPEN_IN_INTER InteriorSubset InteriorMaximal INTER_TENSOR;\n ";
|miz});;

let InteriorFiniteInters = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1415:4:InteriorFiniteInters:0" {miz|!(alpha:(?362643)topology) (s:(?362643->bool)->bool).
    (FINITE:((?362643->bool)->bool)->bool) (s:(?362643->bool)->bool)
    ==> ~((s:(?362643->bool)->bool) = {})
    ==> (!(t:?362643->bool).
             (t:?362643->bool) IN (s:(?362643->bool)->bool)
             ==> (t:?362643->bool) SUBSET
                 (topspace:(?362643)topology->?362643->bool)
                 (alpha:(?362643)topology))
    ==> (Interior:(?362643)topology->(?362643->bool)->?362643->bool)
        (alpha:(?362643)topology)
        ((INTERS:((?362643->bool)->bool)->?362643->bool)
        (s:(?362643->bool)->bool)) =
        (INTERS:((?362643->bool)->bool)->?362643->bool)
        ((IMAGE:((?362643->bool)->?362643->bool)->((?362643->bool)->bool)->(?362643->bool)->bool)
         ((Interior:(?362643)topology->(?362643->bool)->?362643->bool)
         (alpha:(?362643)topology))
        (s:(?362643->bool)->bool)) [1] by StringToTactic "\n    intro_TAC !alpha;\n    MATCH_MP_TAC FINITE_INDUCT;\n    rewrite INTERS_INSERT IMAGE_CLAUSES IN_INSERT;\n    intro_TAC !x s, sCase, xsNonempty, sSetOfSubsets;\n    assume ~(s = {})     [sNonempty] by simplify INTERS_0 INTER_UNIV IMAGE_CLAUSES;\n    simplify INTERS_SUBSET  sSetOfSubsets InteriorInter sNonempty sSetOfSubsets sCase;\n ";
|miz});;

let InteriorIntersSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1429:4:InteriorIntersSubset:0" {miz|!(alpha:(?362697)topology) (f:(?362697->bool)->bool).
    ~((f:(?362697->bool)->bool) = {}) /\
    (!(t:?362697->bool).
         (t:?362697->bool) IN (f:(?362697->bool)->bool)
         ==> (t:?362697->bool) SUBSET
             (topspace:(?362697)topology->?362697->bool)
             (alpha:(?362697)topology))
    ==> (Interior:(?362697)topology->(?362697->bool)->?362697->bool)
        (alpha:(?362697)topology)
        ((INTERS:((?362697->bool)->bool)->?362697->bool)
        (f:(?362697->bool)->bool)) SUBSET
        (INTERS:((?362697->bool)->bool)->?362697->bool)
        ((IMAGE:((?362697->bool)->?362697->bool)->((?362697->bool)->bool)->(?362697->bool)->bool)
         ((Interior:(?362697)topology->(?362697->bool)->?362697->bool)
         (alpha:(?362697)topology))
        (f:(?362697->bool)->bool)) [1] by StringToTactic "\n    intro_TAC !alpha f, H1 H2;\n    INTERS f SUBSET topspace alpha     [] by set H1 H2;\n    simplify SUBSET IN_INTERS FORALL_IN_IMAGE - H2 IN_Interior;\n    fol;\n ";
|miz});;

let UnionInteriorSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1441:4:UnionInteriorSubset:0" {miz|!(alpha:(?362750)topology) (s:?362750->bool) (t:?362750->bool).
    (s:?362750->bool) SUBSET
    (topspace:(?362750)topology->?362750->bool)
    (alpha:(?362750)topology) /\
    (t:?362750->bool) SUBSET
    (topspace:(?362750)topology->?362750->bool)
    (alpha:(?362750)topology)
    ==> (Interior:(?362750)topology->(?362750->bool)->?362750->bool)
        (alpha:(?362750)topology)
        (s:?362750->bool) UNION
        (Interior:(?362750)topology->(?362750->bool)->?362750->bool)
        (alpha:(?362750)topology)
        (t:?362750->bool) SUBSET
        (Interior:(?362750)topology->(?362750->bool)->?362750->bool)
        (alpha:(?362750)topology)
        ((s:?362750->bool) UNION (t:?362750->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, sTop tTop;\n    s UNION t SUBSET topspace alpha     [] by fol sTop tTop UNION_SUBSET;\n    fol sTop tTop - OpenInterior OPEN_IN_UNION InteriorMaximal UNION_TENSOR InteriorSubset;\n ";
|miz});;

let InteriorEqEmpty = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1452:4:InteriorEqEmpty:0" {miz|!(alpha:(?362802)topology) (s:?362802->bool).
    (s:?362802->bool) SUBSET
    (topspace:(?362802)topology->?362802->bool)
    (alpha:(?362802)topology)
    ==> ((Interior:(?362802)topology->(?362802->bool)->?362802->bool)
         (alpha:(?362802)topology)
         (s:?362802->bool) =
         {}) =
        (!(t:?362802->bool).
             (open_in:(?362802)topology->(?362802->bool)->bool)
             (alpha:(?362802)topology)
             (t:?362802->bool) /\
             (t:?362802->bool) SUBSET (s:?362802->bool)
             ==> (t:?362802->bool) = {}) [1] by StepToTactic " fol InteriorMaximal SUBSET_EMPTY OpenInterior SUBSET_REFL InteriorSubset";
|miz});;

let InteriorEqEmptyAlt = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1457:4:InteriorEqEmptyAlt:0" {miz|!(alpha:(?362851)topology) (s:?362851->bool).
    (s:?362851->bool) SUBSET
    (topspace:(?362851)topology->?362851->bool)
    (alpha:(?362851)topology)
    ==> ((Interior:(?362851)topology->(?362851->bool)->?362851->bool)
         (alpha:(?362851)topology)
         (s:?362851->bool) =
         {}) =
        (!(t:?362851->bool).
             (open_in:(?362851)topology->(?362851->bool)->bool)
             (alpha:(?362851)topology)
             (t:?362851->bool) /\
             ~((t:?362851->bool) = {})
             ==> ~((t:?362851->bool) DIFF (s:?362851->bool) = {})) [1] by StringToTactic "\n    simplify InteriorEqEmpty;\n    set;\n ";
|miz});;

let InteriorUnionsOpenSubsets = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1467:4:InteriorUnionsOpenSubsets:0" {miz|!(alpha:(?362895)topology) (s:?362895->bool).
    (s:?362895->bool) SUBSET
    (topspace:(?362895)topology->?362895->bool)
    (alpha:(?362895)topology)
    ==> (UNIONS:((?362895->bool)->bool)->?362895->bool)
        {(t:?362895->bool) | (open_in:(?362895)topology->(?362895->bool)->bool)
                             (alpha:(?362895)topology)
                             (t:?362895->bool) /\
                             (t:?362895->bool) SUBSET (s:?362895->bool)} =
        (Interior:(?362895)topology->(?362895->bool)->?362895->bool)
        (alpha:(?362895)topology)
        (s:?362895->bool) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    consider t such that\n    t = UNIONS {f | open_in alpha f /\\  f SUBSET s}     [tDef] by fol;\n    t SUBSET s  /\\   !f. f SUBSET s /\\  open_in alpha f ==> f SUBSET t     [] by set tDef;\n    simplify H1 tDef - OPEN_IN_UNIONS IN_ELIM_THM InteriorUnique;\n ";
|miz});;

let InteriorClosedUnionEmptyInterior = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1479:4:InteriorClosedUnionEmptyInterior:0" {miz|!(alpha:(?363001)topology) (s:?363001->bool) (t:?363001->bool).
    (s:?363001->bool) SUBSET
    (topspace:(?363001)topology->?363001->bool)
    (alpha:(?363001)topology) /\
    (t:?363001->bool) SUBSET
    (topspace:(?363001)topology->?363001->bool)
    (alpha:(?363001)topology)
    ==> (closed_in:(?363001)topology->(?363001->bool)->bool)
        (alpha:(?363001)topology)
        (s:?363001->bool) /\
        (Interior:(?363001)topology->(?363001->bool)->?363001->bool)
        (alpha:(?363001)topology)
        (t:?363001->bool) =
        {}
    ==> (Interior:(?363001)topology->(?363001->bool)->?363001->bool)
        (alpha:(?363001)topology)
        ((s:?363001->bool) UNION (t:?363001->bool)) =
        (Interior:(?363001)topology->(?363001->bool)->?363001->bool)
        (alpha:(?363001)topology)
        (s:?363001->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1 H2, H3 H4;\n    s UNION t SUBSET topspace alpha     [stTop] by fol H1 H2 UNION_SUBSET;\n    Interior alpha (s UNION t) SUBSET s     []\n    proof\n      simplify SUBSET stTop IN_Interior LEFT_IMP_EXISTS_THM;\n      intro_TAC ![y] [O], openO yO Os_t;\n      consider O' such that O' = (topspace alpha DIFF s) INTER O     [O'def] by fol -;\n      O' SUBSET t     [O't] by set O'def Os_t;\n      assume y NOTIN s     [yNOTs] by fol NOTIN;\n      y IN topspace alpha DIFF s     [] by fol openO OPEN_IN_SUBSET yO SUBSET yNOTs IN_DIFF NOTIN;\n      y IN O'  /\\   open_in alpha O'     [] by fol O'def - yO IN_INTER H3 closed_in openO OPEN_IN_INTER;\n      fol O'def - O't H2 IN_Interior SUBSET MEMBER_NOT_EMPTY H4;\n    qed;\n    fol SUBSET_ANTISYM H1 stTop OpenInterior - InteriorMaximal SUBSET_UNION SubsetInterior;\n ";
|miz});;

let InteriorUnionEqEmpty = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1502:4:InteriorUnionEqEmpty:0" {miz|!(alpha:(?363123)topology) (s:?363123->bool) (t:?363123->bool).
    (s:?363123->bool) UNION (t:?363123->bool) SUBSET
    (topspace:(?363123)topology->?363123->bool)
    (alpha:(?363123)topology)
    ==> (closed_in:(?363123)topology->(?363123->bool)->bool)
        (alpha:(?363123)topology)
        (s:?363123->bool) \/
        (closed_in:(?363123)topology->(?363123->bool)->bool)
        (alpha:(?363123)topology)
        (t:?363123->bool)
    ==> ((Interior:(?363123)topology->(?363123->bool)->?363123->bool)
         (alpha:(?363123)topology)
         ((s:?363123->bool) UNION (t:?363123->bool)) =
         {}) =
        ((Interior:(?363123)topology->(?363123->bool)->?363123->bool)
         (alpha:(?363123)topology)
         (s:?363123->bool) =
         {} /\
         (Interior:(?363123)topology->(?363123->bool)->?363123->bool)
         (alpha:(?363123)topology)
         (t:?363123->bool) =
         {}) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1, H2;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha     [] by fol H1 UNION_SUBSET;\n    eq_tac     [Left] by fol - H1 SUBSET_UNION SubsetInterior SUBSET_EMPTY;\n    fol UNION_COMM - H2 InteriorClosedUnionEmptyInterior;\n ";
|miz});;

let Closure_DEF = NewDefinition `;
  ∀α s.  Closure α s  =  s ∪ LimitPointOf α s`;;

let Closure_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1518:4:Closure_THM:0" {miz|!(alpha:(?363184)topology) (s:?363184->bool).
    (s:?363184->bool) SUBSET
    (topspace:(?363184)topology->?363184->bool)
    (alpha:(?363184)topology)
    ==> (Closure:(?363184)topology->(?363184->bool)->?363184->bool)
        (alpha:(?363184)topology)
        (s:?363184->bool) =
        (s:?363184->bool) UNION
        (LimitPointOf:(?363184)topology->(?363184->bool)->?363184->bool)
        (alpha:(?363184)topology)
        (s:?363184->bool) [1] by StepToTactic " fol Closure_DEF";
|miz});;

let IN_Closure = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1522:4:IN_Closure:0" {miz|!(alpha:(?363244)topology) (s:?363244->bool) (x:?363244).
    (s:?363244->bool) SUBSET
    (topspace:(?363244)topology->?363244->bool)
    (alpha:(?363244)topology)
    ==> ((x:?363244) IN
         (Closure:(?363244)topology->(?363244->bool)->?363244->bool)
         (alpha:(?363244)topology)
         (s:?363244->bool)) =
        ((x:?363244) IN
         (topspace:(?363244)topology->?363244->bool)
         (alpha:(?363244)topology) /\
         (!(t:?363244->bool).
              (x:?363244) IN (t:?363244->bool) /\
              (open_in:(?363244)topology->(?363244->bool)->bool)
              (alpha:(?363244)topology)
              (t:?363244->bool)
              ==> (?(y:?363244).
                       (y:?363244) IN (s:?363244->bool) /\
                       (y:?363244) IN (t:?363244->bool)))) [1] by StringToTactic "\n    intro_TAC !alpha s x, H1;\n    simplify H1 Closure_THM IN_UNION IN_LimitPointOf;\n    fol H1 SUBSET;\n ";
|miz});;

let ClosureSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1534:4:ClosureSubset:0" {miz|!(alpha:(?363267)topology) (s:?363267->bool).
    (s:?363267->bool) SUBSET
    (topspace:(?363267)topology->?363267->bool)
    (alpha:(?363267)topology)
    ==> (s:?363267->bool) SUBSET
        (Closure:(?363267)topology->(?363267->bool)->?363267->bool)
        (alpha:(?363267)topology)
        (s:?363267->bool) [1] by StepToTactic " fol SUBSET IN_Closure";
|miz});;

let ClosureTopspace = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1538:4:ClosureTopspace:0" {miz|!(alpha:(?363291)topology) (s:?363291->bool).
    (s:?363291->bool) SUBSET
    (topspace:(?363291)topology->?363291->bool)
    (alpha:(?363291)topology)
    ==> (Closure:(?363291)topology->(?363291->bool)->?363291->bool)
        (alpha:(?363291)topology)
        (s:?363291->bool) SUBSET
        (topspace:(?363291)topology->?363291->bool)
        (alpha:(?363291)topology) [1] by StepToTactic " fol SUBSET IN_Closure";
|miz});;

let ClosureInterior = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1542:4:ClosureInterior:0" {miz|!(alpha:(?363326)topology) (s:?363326->bool).
    (s:?363326->bool) SUBSET
    (topspace:(?363326)topology->?363326->bool)
    (alpha:(?363326)topology)
    ==> (Closure:(?363326)topology->(?363326->bool)->?363326->bool)
        (alpha:(?363326)topology)
        (s:?363326->bool) =
        (topspace:(?363326)topology->?363326->bool)
        (alpha:(?363326)topology) DIFF
        (Interior:(?363326)topology->(?363326->bool)->?363326->bool)
        (alpha:(?363326)topology)
        ((topspace:(?363326)topology->?363326->bool)
         (alpha:(?363326)topology) DIFF
         (s:?363326->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    simplify H1 EXTENSION IN_Closure IN_DIFF IN_Interior SUBSET;\n    fol OPEN_IN_SUBSET SUBSET;\n ";
|miz});;

let InteriorClosure = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1553:4:InteriorClosure:0" {miz|!(alpha:(?363361)topology) (s:?363361->bool).
    (s:?363361->bool) SUBSET
    (topspace:(?363361)topology->?363361->bool)
    (alpha:(?363361)topology)
    ==> (Interior:(?363361)topology->(?363361->bool)->?363361->bool)
        (alpha:(?363361)topology)
        (s:?363361->bool) =
        (topspace:(?363361)topology->?363361->bool)
        (alpha:(?363361)topology) DIFF
        (Closure:(?363361)topology->(?363361->bool)->?363361->bool)
        (alpha:(?363361)topology)
        ((topspace:(?363361)topology->?363361->bool)
         (alpha:(?363361)topology) DIFF
         (s:?363361->bool)) [1] by StepToTactic " fol SUBSET_DIFF InteriorTopspace DIFF_REFL ClosureInterior";
|miz});;

let ClosedClosure = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1558:4:ClosedClosure:0" {miz|!(alpha:(?363383)topology) (s:?363383->bool).
    (s:?363383->bool) SUBSET
    (topspace:(?363383)topology->?363383->bool)
    (alpha:(?363383)topology)
    ==> (closed_in:(?363383)topology->(?363383->bool)->bool)
        (alpha:(?363383)topology)
        ((Closure:(?363383)topology->(?363383->bool)->?363383->bool)
         (alpha:(?363383)topology)
        (s:?363383->bool)) [1] by StepToTactic " fol closed_in ClosureInterior DIFF_REFL SUBSET_DIFF InteriorTopspace OpenInterior";
|miz});;

let SubsetClosure = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1562:4:SubsetClosure:0" {miz|!(alpha:(?363417)topology) (s:?363417->bool) (t:?363417->bool).
    (t:?363417->bool) SUBSET
    (topspace:(?363417)topology->?363417->bool)
    (alpha:(?363417)topology)
    ==> (s:?363417->bool) SUBSET (t:?363417->bool)
    ==> (Closure:(?363417)topology->(?363417->bool)->?363417->bool)
        (alpha:(?363417)topology)
        (s:?363417->bool) SUBSET
        (Closure:(?363417)topology->(?363417->bool)->?363417->bool)
        (alpha:(?363417)topology)
        (t:?363417->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, tSubset, st;\n    s SUBSET topspace alpha     [] by fol tSubset st SUBSET_TRANS;\n    simplify tSubset - Closure_THM st LimptSubset UNION_TENSOR;\n ";
|miz});;

let ClosureHull = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1572:4:ClosureHull:0" {miz|!(alpha:(?363450)topology) (s:?363450->bool).
    (s:?363450->bool) SUBSET
    (topspace:(?363450)topology->?363450->bool)
    (alpha:(?363450)topology)
    ==> (Closure:(?363450)topology->(?363450->bool)->?363450->bool)
        (alpha:(?363450)topology)
        (s:?363450->bool) =
        (closed_in:(?363450)topology->(?363450->bool)->bool)
        (alpha:(?363450)topology) hull
        (s:?363450->bool) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    MATCH_MP_TAC GSYM HULL_UNIQUE;\n    simplify H1 ClosureSubset ClosedClosure Closure_THM UNION_SUBSET;\n    fol LimptSubset CLOSED_IN_SUBSET ClosedLimpt SUBSET_TRANS;\n ";
|miz});;

let ClosureEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1583:4:ClosureEq:0" {miz|!(alpha:(?363466)topology) (s:?363466->bool).
    (s:?363466->bool) SUBSET
    (topspace:(?363466)topology->?363466->bool)
    (alpha:(?363466)topology)
    ==> ((Closure:(?363466)topology->(?363466->bool)->?363466->bool)
         (alpha:(?363466)topology)
         (s:?363466->bool) =
         (s:?363466->bool)) =
        (closed_in:(?363466)topology->(?363466->bool)->bool)
        (alpha:(?363466)topology)
        (s:?363466->bool) [1] by StepToTactic " fol ClosedClosure ClosedLimpt Closure_THM SUBSET_UNION_ABSORPTION UNION_COMM";
|miz});;

let ClosureClosed = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1587:4:ClosureClosed:0" {miz|!(alpha:(?363491)topology) (s:?363491->bool).
    (closed_in:(?363491)topology->(?363491->bool)->bool)
    (alpha:(?363491)topology)
    (s:?363491->bool)
    ==> (Closure:(?363491)topology->(?363491->bool)->?363491->bool)
        (alpha:(?363491)topology)
        (s:?363491->bool) =
        (s:?363491->bool) [1] by StepToTactic " fol closed_in ClosureEq";
|miz});;

let ClosureClosure = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1591:4:ClosureClosure:0" {miz|!(alpha:(?363525)topology) (s:?363525->bool).
    (s:?363525->bool) SUBSET
    (topspace:(?363525)topology->?363525->bool)
    (alpha:(?363525)topology)
    ==> (Closure:(?363525)topology->(?363525->bool)->?363525->bool)
        (alpha:(?363525)topology)
        ((Closure:(?363525)topology->(?363525->bool)->?363525->bool)
         (alpha:(?363525)topology)
        (s:?363525->bool)) =
        (Closure:(?363525)topology->(?363525->bool)->?363525->bool)
        (alpha:(?363525)topology)
        (s:?363525->bool) [1] by StepToTactic " fol ClosureTopspace ClosureHull HULL_HULL";
|miz});;

let ClosureUnion = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1595:4:ClosureUnion:0" {miz|!(alpha:(?363566)topology) (s:?363566->bool) (t:?363566->bool).
    (s:?363566->bool) UNION (t:?363566->bool) SUBSET
    (topspace:(?363566)topology->?363566->bool)
    (alpha:(?363566)topology)
    ==> (Closure:(?363566)topology->(?363566->bool)->?363566->bool)
        (alpha:(?363566)topology)
        ((s:?363566->bool) UNION (t:?363566->bool)) =
        (Closure:(?363566)topology->(?363566->bool)->?363566->bool)
        (alpha:(?363566)topology)
        (s:?363566->bool) UNION
        (Closure:(?363566)topology->(?363566->bool)->?363566->bool)
        (alpha:(?363566)topology)
        (t:?363566->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha     [stTop] by fol H1 UNION_SUBSET;\n    simplify H1 stTop Closure_THM LimitPointUnion;\n    set;\n ";
|miz});;

let ClosureInterSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1607:4:ClosureInterSubset:0" {miz|!(alpha:(?363624)topology) (s:?363624->bool) (t:?363624->bool).
    (s:?363624->bool) SUBSET
    (topspace:(?363624)topology->?363624->bool)
    (alpha:(?363624)topology) /\
    (t:?363624->bool) SUBSET
    (topspace:(?363624)topology->?363624->bool)
    (alpha:(?363624)topology)
    ==> (Closure:(?363624)topology->(?363624->bool)->?363624->bool)
        (alpha:(?363624)topology)
        ((s:?363624->bool) INTER (t:?363624->bool)) SUBSET
        (Closure:(?363624)topology->(?363624->bool)->?363624->bool)
        (alpha:(?363624)topology)
        (s:?363624->bool) INTER
        (Closure:(?363624)topology->(?363624->bool)->?363624->bool)
        (alpha:(?363624)topology)
        (t:?363624->bool) [1] by StepToTactic " fol SUBSET_INTER INTER_SUBSET SubsetClosure";
|miz});;

let ClosureIntersSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1612:4:ClosureIntersSubset:0" {miz|!(alpha:(?363665)topology) (f:(?363665->bool)->bool).
    (!(s:?363665->bool).
         (s:?363665->bool) IN (f:(?363665->bool)->bool)
         ==> (s:?363665->bool) SUBSET
             (topspace:(?363665)topology->?363665->bool)
             (alpha:(?363665)topology))
    ==> (Closure:(?363665)topology->(?363665->bool)->?363665->bool)
        (alpha:(?363665)topology)
        ((INTERS:((?363665->bool)->bool)->?363665->bool)
        (f:(?363665->bool)->bool)) SUBSET
        (INTERS:((?363665->bool)->bool)->?363665->bool)
        ((IMAGE:((?363665->bool)->?363665->bool)->((?363665->bool)->bool)->(?363665->bool)->bool)
         ((Closure:(?363665)topology->(?363665->bool)->?363665->bool)
         (alpha:(?363665)topology))
        (f:(?363665->bool)->bool)) [1] by StringToTactic "\n    intro_TAC !alpha f, H1;\n    rewrite SET_RULE [s SUBSET INTERS f <=> !t. t IN f ==> s SUBSET t] FORALL_IN_IMAGE;\n    intro_TAC ![s], sf;\n    s SUBSET topspace alpha  /\\   INTERS f SUBSET s  /\\   INTERS f SUBSET topspace alpha     [] by set H1 sf;\n    fol SubsetClosure -;\n ";
|miz});;

let ClosureMinimal = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1625:4:ClosureMinimal:0" {miz|!(alpha:(?363727)topology) (s:?363727->bool) (t:?363727->bool).
    (s:?363727->bool) SUBSET (t:?363727->bool) /\
    (closed_in:(?363727)topology->(?363727->bool)->bool)
    (alpha:(?363727)topology)
    (t:?363727->bool)
    ==> (Closure:(?363727)topology->(?363727->bool)->?363727->bool)
        (alpha:(?363727)topology)
        (s:?363727->bool) SUBSET
        (t:?363727->bool) [1] by StepToTactic " fol closed_in SubsetClosure ClosureClosed";
|miz});;

let ClosureMinimalEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1629:4:ClosureMinimalEq:0" {miz|!(alpha:(?363756)topology) (s:?363756->bool) (t:?363756->bool).
    (s:?363756->bool) SUBSET
    (topspace:(?363756)topology->?363756->bool)
    (alpha:(?363756)topology)
    ==> (closed_in:(?363756)topology->(?363756->bool)->bool)
        (alpha:(?363756)topology)
        (t:?363756->bool)
    ==> ((Closure:(?363756)topology->(?363756->bool)->?363756->bool)
         (alpha:(?363756)topology)
         (s:?363756->bool) SUBSET
         (t:?363756->bool)) =
        ((s:?363756->bool) SUBSET (t:?363756->bool)) [1] by StepToTactic " fol closed_in SUBSET_TRANS ClosureSubset ClosureMinimal";
|miz});;

let ClosureUnique = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1634:4:ClosureUnique:0" {miz|!(alpha:(?363792)topology) (s:?363792->bool) (t:?363792->bool).
    (s:?363792->bool) SUBSET (t:?363792->bool) /\
    (closed_in:(?363792)topology->(?363792->bool)->bool)
    (alpha:(?363792)topology)
    (t:?363792->bool) /\
    (!(u:?363792->bool).
         (s:?363792->bool) SUBSET (u:?363792->bool) /\
         (closed_in:(?363792)topology->(?363792->bool)->bool)
         (alpha:(?363792)topology)
         (u:?363792->bool)
         ==> (t:?363792->bool) SUBSET (u:?363792->bool))
    ==> (Closure:(?363792)topology->(?363792->bool)->?363792->bool)
        (alpha:(?363792)topology)
        (s:?363792->bool) =
        (t:?363792->bool) [1] by StepToTactic " fol closed_in SUBSET_ANTISYM_EQ ClosureMinimal SUBSET_TRANS ClosureSubset ClosedClosure";
|miz});;

let ClosureUniv = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1639:4:ClosureUniv:0" {miz|!(alpha:(?363835)topology).
    (Closure:(?363835)topology->(?363835->bool)->?363835->bool)
    (alpha:(?363835)topology)
    ((topspace:(?363835)topology->?363835->bool)
    (alpha:(?363835)topology)) =
    (topspace:(?363835)topology->?363835->bool)
    (alpha:(?363835)topology) [1] by StepToTactic " simplify SUBSET_REFL CLOSED_IN_TOPSPACE ClosureEq";
|miz});;

let ClosureEmpty = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1643:4:ClosureEmpty:0" {miz|parameter alpha be (?363844)topology;
(Closure:(?363844)topology->(?363844->bool)->?363844->bool)
(alpha:(?363844)topology)
{} =
{} [1] by StepToTactic " fol EMPTY_SUBSET CLOSED_IN_EMPTY ClosureClosed";
|miz});;

let ClosureUnions = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1647:4:ClosureUnions:0" {miz|!(alpha:(?363901)topology) (f:(?363901->bool)->bool).
    (FINITE:((?363901->bool)->bool)->bool) (f:(?363901->bool)->bool)
    ==> (!(t:?363901->bool).
             (t:?363901->bool) IN (f:(?363901->bool)->bool)
             ==> (t:?363901->bool) SUBSET
                 (topspace:(?363901)topology->?363901->bool)
                 (alpha:(?363901)topology))
    ==> (Closure:(?363901)topology->(?363901->bool)->?363901->bool)
        (alpha:(?363901)topology)
        ((UNIONS:((?363901->bool)->bool)->?363901->bool)
        (f:(?363901->bool)->bool)) =
        (UNIONS:((?363901->bool)->bool)->?363901->bool)
        {(Closure:(?363901)topology->(?363901->bool)->?363901->bool)
         (alpha:(?363901)topology)
         (t:?363901->bool) | (t:?363901->bool) IN
                             (f:(?363901->bool)->bool)} [1] by StringToTactic "\n    intro_TAC !alpha;\n    MATCH_MP_TAC FINITE_INDUCT;\n    rewrite UNIONS_0 SET_RULE [{f x | x IN {}} = {}] ClosureEmpty UNIONS_INSERT\n    SET_RULE [{f x | x IN a INSERT t} = (f a) INSERT {f x | x IN t}] IN_INSERT;\n    fol UNION_SUBSET UNIONS_SUBSET IN_UNIONS ClosureUnion;\n ";
|miz});;

let ClosureEqEmpty = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1660:4:ClosureEqEmpty:0" {miz|!(alpha:(?363995)topology) (s:?363995->bool).
    (s:?363995->bool) SUBSET
    (topspace:(?363995)topology->?363995->bool)
    (alpha:(?363995)topology)
    ==> ((Closure:(?363995)topology->(?363995->bool)->?363995->bool)
         (alpha:(?363995)topology)
         (s:?363995->bool) =
         {}) =
        (s:?363995->bool) =
        {} [1] by StepToTactic " fol ClosureEmpty ClosureSubset SUBSET_EMPTY";
|miz});;

let ClosureSubsetEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1664:4:ClosureSubsetEq:0" {miz|!(alpha:(?364011)topology) (s:?364011->bool).
    (s:?364011->bool) SUBSET
    (topspace:(?364011)topology->?364011->bool)
    (alpha:(?364011)topology)
    ==> ((Closure:(?364011)topology->(?364011->bool)->?364011->bool)
         (alpha:(?364011)topology)
         (s:?364011->bool) SUBSET
         (s:?364011->bool)) =
        (closed_in:(?364011)topology->(?364011->bool)->bool)
        (alpha:(?364011)topology)
        (s:?364011->bool) [1] by StepToTactic " fol ClosureEq ClosureSubset SUBSET_ANTISYM";
|miz});;

let OpenInterClosureEqEmpty = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1668:4:OpenInterClosureEqEmpty:0" {miz|!(alpha:(?364073)topology) (s:?364073->bool) (t:?364073->bool).
    (s:?364073->bool) SUBSET
    (topspace:(?364073)topology->?364073->bool)
    (alpha:(?364073)topology) /\
    (t:?364073->bool) SUBSET
    (topspace:(?364073)topology->?364073->bool)
    (alpha:(?364073)topology)
    ==> (open_in:(?364073)topology->(?364073->bool)->bool)
        (alpha:(?364073)topology)
        (s:?364073->bool)
    ==> ((s:?364073->bool) INTER
         (Closure:(?364073)topology->(?364073->bool)->?364073->bool)
         (alpha:(?364073)topology)
         (t:?364073->bool) =
         {}) =
        (s:?364073->bool) INTER (t:?364073->bool) =
        {} [1] by StringToTactic "\n    intro_TAC !alpha s t, H1 H2, H3;\n    eq_tac     [Left] by fol H2 ClosureSubset INTER_TENSOR SUBSET_REFL SUBSET_EMPTY;\n    intro_TAC stDisjoint;\n    s SUBSET Interior alpha (topspace alpha DIFF t)     [] by fol H2 SUBSET_DIFF H3 H1 H2 stDisjoint SUBSET_COMPLEMENT OpenSubsetInterior;\n    fol H1 H2 InteriorTopspace - COMPLEMENT_DISJOINT H2 ClosureInterior;\n ";
|miz});;

let OpenInterClosureSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1681:4:OpenInterClosureSubset:0" {miz|!(alpha:(?364125)topology) (s:?364125->bool) (t:?364125->bool).
    (t:?364125->bool) SUBSET
    (topspace:(?364125)topology->?364125->bool)
    (alpha:(?364125)topology)
    ==> (open_in:(?364125)topology->(?364125->bool)->bool)
        (alpha:(?364125)topology)
        (s:?364125->bool)
    ==> (s:?364125->bool) INTER
        (Closure:(?364125)topology->(?364125->bool)->?364125->bool)
        (alpha:(?364125)topology)
        (t:?364125->bool) SUBSET
        (Closure:(?364125)topology->(?364125->bool)->?364125->bool)
        (alpha:(?364125)topology)
        ((s:?364125->bool) INTER (t:?364125->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, tTop, sOpen;\n    s SUBSET topspace alpha     [sTop] by fol OPEN_IN_SUBSET sOpen;\n    s INTER t SUBSET topspace alpha     [stTop] by fol sTop sTop INTER_SUBSET SUBSET_TRANS;\n    simplify tTop - Closure_THM UNION_OVER_INTER SUBSET_UNION SUBSET_UNION;\n    s INTER LimitPointOf alpha t  SUBSET  LimitPointOf alpha (s INTER t)     []\n    proof\n      simplify SUBSET IN_INTER tTop stTop IN_LimitPointOf;\n      intro_TAC ![x], xs xTop xLIMt, ![O], xO Oopen;\n      x IN O INTER s  /\\   open_in alpha (O INTER s)     [xOsOpen] by fol xs xO IN_INTER Oopen sOpen OPEN_IN_INTER;\n      fol xOsOpen xLIMt IN_INTER;\n    qed;\n    simplify - UNION_TENSOR SUBSET_REFL;\n ";
|miz});;

let ClosureOpenInterSuperset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1701:4:ClosureOpenInterSuperset:0" {miz|!(alpha:(?364223)topology) (s:?364223->bool) (t:?364223->bool).
    (s:?364223->bool) SUBSET
    (topspace:(?364223)topology->?364223->bool)
    (alpha:(?364223)topology) /\
    (t:?364223->bool) SUBSET
    (topspace:(?364223)topology->?364223->bool)
    (alpha:(?364223)topology)
    ==> (open_in:(?364223)topology->(?364223->bool)->bool)
        (alpha:(?364223)topology)
        (s:?364223->bool) /\
        (s:?364223->bool) SUBSET
        (Closure:(?364223)topology->(?364223->bool)->?364223->bool)
        (alpha:(?364223)topology)
        (t:?364223->bool)
    ==> (Closure:(?364223)topology->(?364223->bool)->?364223->bool)
        (alpha:(?364223)topology)
        ((s:?364223->bool) INTER (t:?364223->bool)) =
        (Closure:(?364223)topology->(?364223->bool)->?364223->bool)
        (alpha:(?364223)topology)
        (s:?364223->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, sTop tTop, sOpen sSUBtC;\n    s INTER t SUBSET topspace alpha     [stTop] by fol INTER_SUBSET sTop SUBSET_TRANS;\n    MATCH_MP_TAC SUBSET_ANTISYM;\n    conj_tac     [Left] by fol sTop INTER_SUBSET SubsetClosure;\n    s  SUBSET  Closure alpha (s INTER t)     [] by fol tTop sOpen OpenInterClosureSubset SUBSET_REFL sSUBtC SUBSET_INTER SUBSET_TRANS;\n    fol stTop - ClosedClosure ClosureMinimal;\n ";
|miz});;

let ClosureComplement = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1715:4:ClosureComplement:0" {miz|!(alpha:(?364277)topology) (s:?364277->bool).
    (s:?364277->bool) SUBSET
    (topspace:(?364277)topology->?364277->bool)
    (alpha:(?364277)topology)
    ==> (Closure:(?364277)topology->(?364277->bool)->?364277->bool)
        (alpha:(?364277)topology)
        ((topspace:(?364277)topology->?364277->bool)
         (alpha:(?364277)topology) DIFF
         (s:?364277->bool)) =
        (topspace:(?364277)topology->?364277->bool)
        (alpha:(?364277)topology) DIFF
        (Interior:(?364277)topology->(?364277->bool)->?364277->bool)
        (alpha:(?364277)topology)
        (s:?364277->bool) [1] by StepToTactic " fol InteriorClosure SUBSET_DIFF ClosureTopspace DIFF_REFL";
|miz});;

let InteriorComplement = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1720:4:InteriorComplement:0" {miz|!(alpha:(?364312)topology) (s:?364312->bool).
    (s:?364312->bool) SUBSET
    (topspace:(?364312)topology->?364312->bool)
    (alpha:(?364312)topology)
    ==> (Interior:(?364312)topology->(?364312->bool)->?364312->bool)
        (alpha:(?364312)topology)
        ((topspace:(?364312)topology->?364312->bool)
         (alpha:(?364312)topology) DIFF
         (s:?364312->bool)) =
        (topspace:(?364312)topology->?364312->bool)
        (alpha:(?364312)topology) DIFF
        (Closure:(?364312)topology->(?364312->bool)->?364312->bool)
        (alpha:(?364312)topology)
        (s:?364312->bool) [1] by StepToTactic " fol SUBSET_DIFF InteriorTopspace DIFF_REFL ClosureInterior DIFF_REFL";
|miz});;

let ClosureInteriorComplement = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1725:4:ClosureInteriorComplement:0" {miz|!(alpha:(?364353)topology) (s:?364353->bool).
    (s:?364353->bool) SUBSET
    (topspace:(?364353)topology->?364353->bool)
    (alpha:(?364353)topology)
    ==> (topspace:(?364353)topology->?364353->bool)
        (alpha:(?364353)topology) DIFF
        (Closure:(?364353)topology->(?364353->bool)->?364353->bool)
        (alpha:(?364353)topology)
        ((Interior:(?364353)topology->(?364353->bool)->?364353->bool)
         (alpha:(?364353)topology)
        (s:?364353->bool)) =
        (Interior:(?364353)topology->(?364353->bool)->?364353->bool)
        (alpha:(?364353)topology)
        ((Closure:(?364353)topology->(?364353->bool)->?364353->bool)
         (alpha:(?364353)topology)
        ((topspace:(?364353)topology->?364353->bool)
         (alpha:(?364353)topology) DIFF
         (s:?364353->bool))) [1] by StepToTactic " fol InteriorTopspace InteriorComplement ClosureComplement";
|miz});;

let InteriorClosureComplement = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1731:4:InteriorClosureComplement:0" {miz|!(alpha:(?364394)topology) (s:?364394->bool).
    (s:?364394->bool) SUBSET
    (topspace:(?364394)topology->?364394->bool)
    (alpha:(?364394)topology)
    ==> (topspace:(?364394)topology->?364394->bool)
        (alpha:(?364394)topology) DIFF
        (Interior:(?364394)topology->(?364394->bool)->?364394->bool)
        (alpha:(?364394)topology)
        ((Closure:(?364394)topology->(?364394->bool)->?364394->bool)
         (alpha:(?364394)topology)
        (s:?364394->bool)) =
        (Closure:(?364394)topology->(?364394->bool)->?364394->bool)
        (alpha:(?364394)topology)
        ((Interior:(?364394)topology->(?364394->bool)->?364394->bool)
         (alpha:(?364394)topology)
        ((topspace:(?364394)topology->?364394->bool)
         (alpha:(?364394)topology) DIFF
         (s:?364394->bool))) [1] by StepToTactic " fol ClosureTopspace SUBSET_TRANS InteriorComplement ClosureComplement";
|miz});;

let ConnectedIntermediateClosure = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1737:4:ConnectedIntermediateClosure:0" {miz|!(alpha:(?364434)topology) (s:?364434->bool) (t:?364434->bool).
    (s:?364434->bool) SUBSET
    (topspace:(?364434)topology->?364434->bool)
    (alpha:(?364434)topology)
    ==> (Connected:(?364434)topology->bool)
        ((subtopology:(?364434)topology->(?364434->bool)->(?364434)topology)
         (alpha:(?364434)topology)
        (s:?364434->bool)) /\
        (s:?364434->bool) SUBSET (t:?364434->bool) /\
        (t:?364434->bool) SUBSET
        (Closure:(?364434)topology->(?364434->bool)->?364434->bool)
        (alpha:(?364434)topology)
        (s:?364434->bool)
    ==> (Connected:(?364434)topology->bool)
        ((subtopology:(?364434)topology->(?364434->bool)->(?364434)topology)
         (alpha:(?364434)topology)
        (t:?364434->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, sTop, sCon st tCs;\n    t SUBSET topspace alpha     [tTop] by fol tCs sTop ClosureTopspace SUBSET_TRANS;\n    simplify tTop ConnectedSubtopology_ALT;\n    intro_TAC ![u] [v], uOpen vOpen t_uv uvtEmpty;\n    u SUBSET topspace alpha  /\\   v SUBSET topspace alpha     [uvTop] by fol uOpen vOpen OPEN_IN_SUBSET;\n    u INTER s = {}  \\/  v INTER s = {}     [] by fol sTop uvTop uOpen vOpen st t_uv uvtEmpty SUBSET_TRANS SUBSET_REFL INTER_TENSOR SUBSET_EMPTY sCon ConnectedSubtopology_ALT;\n    s SUBSET topspace alpha DIFF u  \\/  s SUBSET topspace alpha DIFF v     [] by fol - sTop uvTop INTER_COMM SUBSET_COMPLEMENT;\n    t SUBSET topspace alpha DIFF u  \\/  t SUBSET topspace alpha DIFF v     [] by fol SUBSET_DIFF - uvTop uOpen vOpen OPEN_IN_CLOSED_IN ClosureMinimal tCs SUBSET_TRANS;\n    fol tTop uvTop - SUBSET_COMPLEMENT INTER_COMM;\n ";
|miz});;

let ConnectedClosure = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1755:4:ConnectedClosure:0" {miz|!(alpha:(?364544)topology) (s:?364544->bool).
    (s:?364544->bool) SUBSET
    (topspace:(?364544)topology->?364544->bool)
    (alpha:(?364544)topology)
    ==> (Connected:(?364544)topology->bool)
        ((subtopology:(?364544)topology->(?364544->bool)->(?364544)topology)
         (alpha:(?364544)topology)
        (s:?364544->bool))
    ==> (Connected:(?364544)topology->bool)
        ((subtopology:(?364544)topology->(?364544->bool)->(?364544)topology)
         (alpha:(?364544)topology)
        ((Closure:(?364544)topology->(?364544->bool)->?364544->bool)
         (alpha:(?364544)topology)
        (s:?364544->bool))) [1] by StepToTactic " fol ClosureTopspace ClosureSubset SUBSET_REFL ConnectedIntermediateClosure";
|miz});;

let ConnectedUnionStrong = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1760:4:ConnectedUnionStrong:0" {miz|!(alpha:(?364606)topology) (s:?364606->bool) (t:?364606->bool).
    (s:?364606->bool) SUBSET
    (topspace:(?364606)topology->?364606->bool)
    (alpha:(?364606)topology) /\
    (t:?364606->bool) SUBSET
    (topspace:(?364606)topology->?364606->bool)
    (alpha:(?364606)topology)
    ==> (Connected:(?364606)topology->bool)
        ((subtopology:(?364606)topology->(?364606->bool)->(?364606)topology)
         (alpha:(?364606)topology)
        (s:?364606->bool)) /\
        (Connected:(?364606)topology->bool)
        ((subtopology:(?364606)topology->(?364606->bool)->(?364606)topology)
         (alpha:(?364606)topology)
        (t:?364606->bool)) /\
        ~((Closure:(?364606)topology->(?364606->bool)->?364606->bool)
          (alpha:(?364606)topology)
          (s:?364606->bool) INTER
          (t:?364606->bool) =
          {})
    ==> (Connected:(?364606)topology->bool)
        ((subtopology:(?364606)topology->(?364606->bool)->(?364606)topology)
         (alpha:(?364606)topology)
        ((s:?364606->bool) UNION (t:?364606->bool))) [1] by StringToTactic "\n    intro_TAC !alpha s t, sTop tTop, H2 H3 H4;\n    consider p s' such that\n    p IN Closure alpha s  /\\   p IN t  /\\   s' = p INSERT s     [pCst] by fol H4 MEMBER_NOT_EMPTY IN_INTER;\n    s SUBSET s'  /\\   s' SUBSET Closure alpha s     [s_ps_Cs] by fol IN_INSERT SUBSET pCst sTop ClosureSubset INSERT_SUBSET;\n    Connected (subtopology alpha (s'))     [s'Con] by fol sTop H2 s_ps_Cs ConnectedIntermediateClosure;\n    s UNION t = s' UNION t  /\\   ~(s' INTER t = {})     [] by fol pCst INSERT_UNION IN_INSERT IN_INTER MEMBER_NOT_EMPTY;\n    fol s_ps_Cs sTop ClosureTopspace SUBSET_TRANS tTop - s'Con H3 ConnectedUnion;\n ";
|miz});;

let InteriorDiff = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1777:4:InteriorDiff:0" {miz|!(alpha:(?364717)topology) (s:?364717->bool) (t:?364717->bool).
    (s:?364717->bool) SUBSET
    (topspace:(?364717)topology->?364717->bool)
    (alpha:(?364717)topology) /\
    (t:?364717->bool) SUBSET
    (topspace:(?364717)topology->?364717->bool)
    (alpha:(?364717)topology)
    ==> (Interior:(?364717)topology->(?364717->bool)->?364717->bool)
        (alpha:(?364717)topology)
        ((s:?364717->bool) DIFF (t:?364717->bool)) =
        (Interior:(?364717)topology->(?364717->bool)->?364717->bool)
        (alpha:(?364717)topology)
        (s:?364717->bool) DIFF
        (Closure:(?364717)topology->(?364717->bool)->?364717->bool)
        (alpha:(?364717)topology)
        (t:?364717->bool) [1] by StepToTactic " fol ClosureTopspace InteriorTopspace COMPLEMENT_INTER_DIFF InteriorComplement SUBSET_DIFF InteriorInter";
|miz});;

let ClosedInLimpt = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1782:4:ClosedInLimpt:0" {miz|!(alpha:(?364739)topology) (s:?364739->bool) (t:?364739->bool).
    (s:?364739->bool) SUBSET
    (topspace:(?364739)topology->?364739->bool)
    (alpha:(?364739)topology) /\
    (t:?364739->bool) SUBSET
    (topspace:(?364739)topology->?364739->bool)
    (alpha:(?364739)topology)
    ==> (closed_in:(?364739)topology->(?364739->bool)->bool)
        ((subtopology:(?364739)topology->(?364739->bool)->(?364739)topology)
         (alpha:(?364739)topology)
        (t:?364739->bool))
        (s:?364739->bool) =
        ((s:?364739->bool) SUBSET (t:?364739->bool) /\
         (LimitPointOf:(?364739)topology->(?364739->bool)->?364739->bool)
         (alpha:(?364739)topology)
         (s:?364739->bool) INTER
         (t:?364739->bool) SUBSET
         (s:?364739->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1 H2;\n    simplify H2 ClosedInSubtopology;\n    eq_tac     [Right]\n    proof\n      intro_TAC sSUBt LIMstSUBs;\n      exists_TAC Closure alpha s;\n      simplify H1 ClosedClosure Closure_THM INTER_COMM UNION_OVER_INTER;\n      set sSUBt LIMstSUBs;\n    qed;\n    rewrite LEFT_IMP_EXISTS_THM;\n    intro_TAC ![D], Dexists;\n    LimitPointOf alpha (D INTER t) SUBSET D     [] by fol Dexists CLOSED_IN_SUBSET INTER_SUBSET LimptSubset ClosedLimpt SUBSET_TRANS;\n    fol Dexists INTER_SUBSET - SUBSET_REFL INTER_TENSOR;\n ";
|miz});;

let ClosedInLimpt_ALT = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1804:4:ClosedInLimpt_ALT:0" {miz|!(alpha:(?364839)topology) (s:?364839->bool) (t:?364839->bool).
    (s:?364839->bool) SUBSET
    (topspace:(?364839)topology->?364839->bool)
    (alpha:(?364839)topology) /\
    (t:?364839->bool) SUBSET
    (topspace:(?364839)topology->?364839->bool)
    (alpha:(?364839)topology)
    ==> (closed_in:(?364839)topology->(?364839->bool)->bool)
        ((subtopology:(?364839)topology->(?364839->bool)->(?364839)topology)
         (alpha:(?364839)topology)
        (t:?364839->bool))
        (s:?364839->bool) =
        ((s:?364839->bool) SUBSET (t:?364839->bool) /\
         (!(x:?364839).
              (x:?364839) IN
              (LimitPointOf:(?364839)topology->(?364839->bool)->?364839->bool)
              (alpha:(?364839)topology)
              (s:?364839->bool) /\
              (x:?364839) IN (t:?364839->bool)
              ==> (x:?364839) IN (s:?364839->bool))) [1] by StepToTactic " simplify SUBSET IN_INTER ClosedInLimpt";
|miz});;

let ClosedInInterClosure = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1810:4:ClosedInInterClosure:0" {miz|!(alpha:(?364884)topology) (s:?364884->bool) (t:?364884->bool).
    (s:?364884->bool) SUBSET
    (topspace:(?364884)topology->?364884->bool)
    (alpha:(?364884)topology) /\
    (t:?364884->bool) SUBSET
    (topspace:(?364884)topology->?364884->bool)
    (alpha:(?364884)topology)
    ==> (closed_in:(?364884)topology->(?364884->bool)->bool)
        ((subtopology:(?364884)topology->(?364884->bool)->(?364884)topology)
         (alpha:(?364884)topology)
        (s:?364884->bool))
        (t:?364884->bool) =
        (s:?364884->bool) INTER
        (Closure:(?364884)topology->(?364884->bool)->?364884->bool)
        (alpha:(?364884)topology)
        (t:?364884->bool) =
        (t:?364884->bool) [1] by StringToTactic "     simplify Closure_THM ClosedInLimpt;     set;    ";
|miz});;

let InteriorClosureIdemp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1817:4:InteriorClosureIdemp:0" {miz|!(alpha:(?364921)topology) (s:?364921->bool).
    (s:?364921->bool) SUBSET
    (topspace:(?364921)topology->?364921->bool)
    (alpha:(?364921)topology)
    ==> (Interior:(?364921)topology->(?364921->bool)->?364921->bool)
        (alpha:(?364921)topology)
        ((Closure:(?364921)topology->(?364921->bool)->?364921->bool)
         (alpha:(?364921)topology)
        ((Interior:(?364921)topology->(?364921->bool)->?364921->bool)
         (alpha:(?364921)topology)
        ((Closure:(?364921)topology->(?364921->bool)->?364921->bool)
         (alpha:(?364921)topology)
        (s:?364921->bool)))) =
        (Interior:(?364921)topology->(?364921->bool)->?364921->bool)
        (alpha:(?364921)topology)
        ((Closure:(?364921)topology->(?364921->bool)->?364921->bool)
         (alpha:(?364921)topology)
        (s:?364921->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    consider IC CIC such that\n    IC = Interior alpha (Closure alpha s)  /\\   CIC = Closure alpha IC     [CICdef] by fol;\n    Closure alpha s SUBSET topspace alpha     [Ctop] by fol H1 ClosureTopspace;\n    IC SUBSET topspace alpha     [ICtop] by fol CICdef - H1 InteriorTopspace;\n    CIC SUBSET topspace alpha     [CICtop] by fol CICdef - ClosureTopspace;\n    IC SUBSET CIC     [ICsubCIC] by fol CICdef ICtop ClosureSubset;\n    !u. u SUBSET CIC /\\  open_in alpha u ==> u SUBSET IC     [] by fol CICdef Ctop InteriorSubset SubsetClosure H1 ClosureClosure SUBSET_TRANS OpenSubsetInterior;\n    fol CICdef CICtop ICsubCIC Ctop OpenInterior - InteriorUnique;\n ";
|miz});;

let InteriorClosureIdemp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1835:4:InteriorClosureIdemp:0" {miz|!(alpha:(?365027)topology) (s:?365027->bool).
    (s:?365027->bool) SUBSET
    (topspace:(?365027)topology->?365027->bool)
    (alpha:(?365027)topology)
    ==> (Interior:(?365027)topology->(?365027->bool)->?365027->bool)
        (alpha:(?365027)topology)
        ((Closure:(?365027)topology->(?365027->bool)->?365027->bool)
         (alpha:(?365027)topology)
        ((Interior:(?365027)topology->(?365027->bool)->?365027->bool)
         (alpha:(?365027)topology)
        ((Closure:(?365027)topology->(?365027->bool)->?365027->bool)
         (alpha:(?365027)topology)
        (s:?365027->bool)))) =
        (Interior:(?365027)topology->(?365027->bool)->?365027->bool)
        (alpha:(?365027)topology)
        ((Closure:(?365027)topology->(?365027->bool)->?365027->bool)
         (alpha:(?365027)topology)
        (s:?365027->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    Closure alpha s SUBSET topspace alpha     [Ctop] by fol H1 ClosureTopspace;\n    consider IC CIC such that\n    IC = Interior alpha (Closure alpha s)  /\\   CIC = Closure alpha IC     [ICdefs] by fol;\n    IC SUBSET topspace alpha     [] by fol - Ctop H1 InteriorTopspace;\n    CIC SUBSET topspace alpha  /\\   IC SUBSET CIC  /\\   !u. u SUBSET CIC /\\  open_in alpha u ==> u SUBSET IC     [] by fol ICdefs Ctop - ClosureTopspace ClosureSubset InteriorSubset SubsetClosure H1 ClosureClosure SUBSET_TRANS OpenSubsetInterior;\n    fol ICdefs - Ctop OpenInterior InteriorUnique;\n ";
|miz});;

let ClosureInteriorIdemp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1851:4:ClosureInteriorIdemp:0" {miz|!(alpha:(?365135)topology) (s:?365135->bool).
    (s:?365135->bool) SUBSET
    (topspace:(?365135)topology->?365135->bool)
    (alpha:(?365135)topology)
    ==> (Closure:(?365135)topology->(?365135->bool)->?365135->bool)
        (alpha:(?365135)topology)
        ((Interior:(?365135)topology->(?365135->bool)->?365135->bool)
         (alpha:(?365135)topology)
        ((Closure:(?365135)topology->(?365135->bool)->?365135->bool)
         (alpha:(?365135)topology)
        ((Interior:(?365135)topology->(?365135->bool)->?365135->bool)
         (alpha:(?365135)topology)
        (s:?365135->bool)))) =
        (Closure:(?365135)topology->(?365135->bool)->?365135->bool)
        (alpha:(?365135)topology)
        ((Interior:(?365135)topology->(?365135->bool)->?365135->bool)
         (alpha:(?365135)topology)
        (s:?365135->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    consider t such that t = topspace alpha DIFF s     [tDef] by fol;\n    t SUBSET topspace alpha  /\\   s = topspace alpha DIFF t     [tProps] by fol - H1 SUBSET_DIFF DIFF_REFL;\n    Interior alpha (Closure alpha t) SUBSET topspace alpha     [] by fol - ClosureTopspace InteriorTopspace;\n    simplify tProps - GSYM InteriorClosureComplement InteriorClosureIdemp;\n ";
|miz});;

let InteriorClosureDiffSpaceEmpty = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1865:4:InteriorClosureDiffSpaceEmpty:0" {miz|!(alpha:(?365205)topology) (s:?365205->bool).
    (s:?365205->bool) SUBSET
    (topspace:(?365205)topology->?365205->bool)
    (alpha:(?365205)topology)
    ==> (Interior:(?365205)topology->(?365205->bool)->?365205->bool)
        (alpha:(?365205)topology)
        ((Closure:(?365205)topology->(?365205->bool)->?365205->bool)
         (alpha:(?365205)topology)
         (s:?365205->bool) DIFF
         (s:?365205->bool)) =
        {} [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    Closure alpha s DIFF s SUBSET topspace alpha     [Cs_sTop] by fol H1 ClosureTopspace SUBSET_DIFF SUBSET_TRANS;\n    assume ~(Interior alpha (Closure alpha s DIFF s) = {})     [Contradiction] by fol;\n    consider x such that\n    x IN (Interior alpha (Closure alpha s DIFF s))     [xExists] by fol - MEMBER_NOT_EMPTY;\n    consider t such that\n    open_in alpha t /\\  x IN t /\\  t SUBSET (s UNION LimitPointOf alpha s) DIFF s     [tProps] by fol - Cs_sTop IN_Interior Closure_DEF;\n    t SUBSET LimitPointOf alpha s /\\  s INTER (t DIFF {x}) = {}     [tSubLIMs] by set -;\n    x IN LimitPointOf alpha s /\\  x NOTIN s     [xLims] by fol tProps - SUBSET IN_DIFF NOTIN;\n    fol H1 xLims IN_LimitPointOf tProps tSubLIMs NotLimitPointOf NOTIN;\n ";
|miz});;

let NowhereDenseUnion = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1882:4:NowhereDenseUnion:0" {miz|!(alpha:(?365371)topology) (s:?365371->bool) (t:?365371->bool).
    (s:?365371->bool) UNION (t:?365371->bool) SUBSET
    (topspace:(?365371)topology->?365371->bool)
    (alpha:(?365371)topology)
    ==> ((Interior:(?365371)topology->(?365371->bool)->?365371->bool)
         (alpha:(?365371)topology)
         ((Closure:(?365371)topology->(?365371->bool)->?365371->bool)
          (alpha:(?365371)topology)
         ((s:?365371->bool) UNION (t:?365371->bool))) =
         {}) =
        ((Interior:(?365371)topology->(?365371->bool)->?365371->bool)
         (alpha:(?365371)topology)
         ((Closure:(?365371)topology->(?365371->bool)->?365371->bool)
          (alpha:(?365371)topology)
         (s:?365371->bool)) =
         {} /\
         (Interior:(?365371)topology->(?365371->bool)->?365371->bool)
         (alpha:(?365371)topology)
         ((Closure:(?365371)topology->(?365371->bool)->?365371->bool)
          (alpha:(?365371)topology)
         (t:?365371->bool)) =
         {}) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha     [] by fol H1 UNION_SUBSET;\n    simplify H1 - ClosureUnion ClosureTopspace UNION_SUBSET ClosedClosure InteriorUnionEqEmpty;\n ";
|miz});;

let NowhereDense = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1894:4:NowhereDense:0" {miz|!(alpha:(?365456)topology) (s:?365456->bool).
    (s:?365456->bool) SUBSET
    (topspace:(?365456)topology->?365456->bool)
    (alpha:(?365456)topology)
    ==> ((Interior:(?365456)topology->(?365456->bool)->?365456->bool)
         (alpha:(?365456)topology)
         ((Closure:(?365456)topology->(?365456->bool)->?365456->bool)
          (alpha:(?365456)topology)
         (s:?365456->bool)) =
         {}) =
        (!(t:?365456->bool).
             (open_in:(?365456)topology->(?365456->bool)->bool)
             (alpha:(?365456)topology)
             (t:?365456->bool) /\
             ~((t:?365456->bool) = {})
             ==> (?(u:?365456->bool).
                      (open_in:(?365456)topology->(?365456->bool)->bool)
                      (alpha:(?365456)topology)
                      (u:?365456->bool) /\
                      ~((u:?365456->bool) = {}) /\
                      (u:?365456->bool) SUBSET (t:?365456->bool) /\
                      (u:?365456->bool) INTER (s:?365456->bool) = {})) [1] by StringToTactic "\n    intro_TAC !alpha s, H1;\n    simplify H1 ClosureTopspace InteriorEqEmptyAlt;\n    eq_tac     [Left]\n    proof\n      intro_TAC H2, ![t], tOpen tNonempty;\n      exists_TAC t DIFF Closure alpha s;\n      fol tOpen H1 ClosedClosure OPEN_IN_DIFF tOpen tNonempty H2 SUBSET_DIFF H1 ClosureSubset\n      SET_RULE [!s t A.  s SUBSET t  ==>  (A DIFF t) INTER s = {}];\n    qed;\n    intro_TAC H2, ![t], tOpen tNonempty;\n    consider u such that\n    open_in alpha u /\\  ~(u = {}) /\\  u SUBSET t /\\  u INTER s = {}     [uExists] by simplify tOpen tNonempty H2;\n    MP_TAC ISPECL [alpha; u; s] OpenInterClosureEqEmpty;\n    simplify uExists OPEN_IN_SUBSET H1;\n    set uExists;\n ";
|miz});;

let InteriorClosureInterOpen = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1919:4:InteriorClosureInterOpen:0" {miz|!(alpha:(?365573)topology) (s:?365573->bool) (t:?365573->bool).
    (open_in:(?365573)topology->(?365573->bool)->bool)
    (alpha:(?365573)topology)
    (s:?365573->bool) /\
    (open_in:(?365573)topology->(?365573->bool)->bool)
    (alpha:(?365573)topology)
    (t:?365573->bool)
    ==> (Interior:(?365573)topology->(?365573->bool)->?365573->bool)
        (alpha:(?365573)topology)
        ((Closure:(?365573)topology->(?365573->bool)->?365573->bool)
         (alpha:(?365573)topology)
        ((s:?365573->bool) INTER (t:?365573->bool))) =
        (Interior:(?365573)topology->(?365573->bool)->?365573->bool)
        (alpha:(?365573)topology)
        ((Closure:(?365573)topology->(?365573->bool)->?365573->bool)
         (alpha:(?365573)topology)
        (s:?365573->bool)) INTER
        (Interior:(?365573)topology->(?365573->bool)->?365573->bool)
        (alpha:(?365573)topology)
        ((Closure:(?365573)topology->(?365573->bool)->?365573->bool)
         (alpha:(?365573)topology)
        (t:?365573->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, sOpen tOpen;\n    s SUBSET topspace alpha     [sTop] by fol sOpen OPEN_IN_SUBSET;\n    t SUBSET topspace alpha     [tTop] by fol tOpen OPEN_IN_SUBSET;\n    rewrite SET_RULE [!s t u. u = s INTER t  <=>  s INTER t SUBSET u /\\  u SUBSET s /\\  u SUBSET t];\n    simplify sTop tTop INTER_SUBSET SubsetClosure ClosureTopspace SubsetInterior;\n    s INTER t SUBSET topspace alpha     [stTop] by fol INTER_SUBSET sTop SUBSET_TRANS;\n    Closure alpha s SUBSET topspace alpha  /\\   Closure alpha t SUBSET topspace alpha     [CsCtTop] by fol sTop tTop ClosureTopspace;\n    Closure alpha s INTER Closure alpha t SUBSET topspace alpha     [CsIntCtTop] by fol - INTER_SUBSET SUBSET_TRANS;\n    Closure alpha s DIFF s UNION Closure alpha t DIFF t  SUBSET  topspace alpha     [Cs_sUNIONCt_tTop] by fol CsCtTop SUBSET_DIFF UNION_SUBSET SUBSET_TRANS;\n    simplify CsCtTop GSYM InteriorInter;\n    Interior alpha (Closure alpha s INTER Closure alpha t) SUBSET Closure alpha (s INTER t)     []\n    proof\n      simplify CsIntCtTop InteriorTopspace ISPECL [topspace alpha] COMPLEMENT_DISJOINT stTop ClosureTopspace GSYM ClosureComplement GSYM InteriorComplement CsIntCtTop SUBSET_DIFF GSYM InteriorInter;\n      closed_in alpha (Closure alpha s DIFF s) /\\  closed_in alpha (Closure alpha t DIFF t)     [] by fol sTop tTop ClosedClosure sOpen tOpen CLOSED_IN_DIFF;\n      Interior alpha (Closure alpha s DIFF s UNION Closure alpha t DIFF t) = {}     [IntEmpty] by fol Cs_sUNIONCt_tTop - sTop tTop InteriorClosureDiffSpaceEmpty InteriorUnionEqEmpty;\n      Closure alpha s INTER Closure alpha t INTER (topspace alpha DIFF (s INTER t))  SUBSET\n      Closure alpha s DIFF s UNION Closure alpha t DIFF t     [] by set;\n      fol Cs_sUNIONCt_tTop - SubsetInterior IntEmpty INTER_ACI SUBSET_EMPTY;\n    qed;\n    fol stTop ClosureTopspace - CsIntCtTop OpenInterior InteriorMaximal;\n ";
|miz});;

let ClosureInteriorUnionClosed = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1948:4:ClosureInteriorUnionClosed:0" {miz|!(alpha:(?365844)topology) (s:?365844->bool) (t:?365844->bool).
    (closed_in:(?365844)topology->(?365844->bool)->bool)
    (alpha:(?365844)topology)
    (s:?365844->bool) /\
    (closed_in:(?365844)topology->(?365844->bool)->bool)
    (alpha:(?365844)topology)
    (t:?365844->bool)
    ==> (Closure:(?365844)topology->(?365844->bool)->?365844->bool)
        (alpha:(?365844)topology)
        ((Interior:(?365844)topology->(?365844->bool)->?365844->bool)
         (alpha:(?365844)topology)
        ((s:?365844->bool) UNION (t:?365844->bool))) =
        (Closure:(?365844)topology->(?365844->bool)->?365844->bool)
        (alpha:(?365844)topology)
        ((Interior:(?365844)topology->(?365844->bool)->?365844->bool)
         (alpha:(?365844)topology)
        (s:?365844->bool)) UNION
        (Closure:(?365844)topology->(?365844->bool)->?365844->bool)
        (alpha:(?365844)topology)
        ((Interior:(?365844)topology->(?365844->bool)->?365844->bool)
         (alpha:(?365844)topology)
        (t:?365844->bool)) [1] by StringToTactic "\n    rewrite closed_in;\n    intro_TAC !alpha s t, sClosed tClosed;\n    simplify sClosed tClosed ClosureTopspace UNION_SUBSET InteriorTopspace ISPECL [topspace alpha] COMPLEMENT_DUALITY_UNION;\n    simplify sClosed tClosed UNION_SUBSET ClosureTopspace InteriorTopspace ClosureInteriorComplement DIFF_UNION SUBSET_DIFF InteriorClosureInterOpen;\n ";
|miz});;

let RegularOpenInter = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1961:4:RegularOpenInter:0" {miz|!(alpha:(?365911)topology) (s:?365911->bool) (t:?365911->bool).
    (s:?365911->bool) SUBSET
    (topspace:(?365911)topology->?365911->bool)
    (alpha:(?365911)topology) /\
    (t:?365911->bool) SUBSET
    (topspace:(?365911)topology->?365911->bool)
    (alpha:(?365911)topology)
    ==> (Interior:(?365911)topology->(?365911->bool)->?365911->bool)
        (alpha:(?365911)topology)
        ((Closure:(?365911)topology->(?365911->bool)->?365911->bool)
         (alpha:(?365911)topology)
        (s:?365911->bool)) =
        (s:?365911->bool) /\
        (Interior:(?365911)topology->(?365911->bool)->?365911->bool)
        (alpha:(?365911)topology)
        ((Closure:(?365911)topology->(?365911->bool)->?365911->bool)
         (alpha:(?365911)topology)
        (t:?365911->bool)) =
        (t:?365911->bool)
    ==> (Interior:(?365911)topology->(?365911->bool)->?365911->bool)
        (alpha:(?365911)topology)
        ((Closure:(?365911)topology->(?365911->bool)->?365911->bool)
         (alpha:(?365911)topology)
        ((s:?365911->bool) INTER (t:?365911->bool))) =
        (s:?365911->bool) INTER (t:?365911->bool) [1] by StepToTactic " fol ClosureTopspace OpenInterior InteriorClosureInterOpen";
|miz});;

let RegularClosedUnion = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1967:4:RegularClosedUnion:0" {miz|!(alpha:(?365975)topology) (s:?365975->bool) (t:?365975->bool).
    (s:?365975->bool) SUBSET
    (topspace:(?365975)topology->?365975->bool)
    (alpha:(?365975)topology) /\
    (t:?365975->bool) SUBSET
    (topspace:(?365975)topology->?365975->bool)
    (alpha:(?365975)topology)
    ==> (Closure:(?365975)topology->(?365975->bool)->?365975->bool)
        (alpha:(?365975)topology)
        ((Interior:(?365975)topology->(?365975->bool)->?365975->bool)
         (alpha:(?365975)topology)
        (s:?365975->bool)) =
        (s:?365975->bool) /\
        (Closure:(?365975)topology->(?365975->bool)->?365975->bool)
        (alpha:(?365975)topology)
        ((Interior:(?365975)topology->(?365975->bool)->?365975->bool)
         (alpha:(?365975)topology)
        (t:?365975->bool)) =
        (t:?365975->bool)
    ==> (Closure:(?365975)topology->(?365975->bool)->?365975->bool)
        (alpha:(?365975)topology)
        ((Interior:(?365975)topology->(?365975->bool)->?365975->bool)
         (alpha:(?365975)topology)
        ((s:?365975->bool) UNION (t:?365975->bool))) =
        (s:?365975->bool) UNION (t:?365975->bool) [1] by StepToTactic " fol InteriorTopspace ClosureInteriorUnionClosed ClosedClosure";
|miz});;

let DiffClosureSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1973:4:DiffClosureSubset:0" {miz|!(alpha:(?366020)topology) (s:?366020->bool) (t:?366020->bool).
    (s:?366020->bool) SUBSET
    (topspace:(?366020)topology->?366020->bool)
    (alpha:(?366020)topology) /\
    (t:?366020->bool) SUBSET
    (topspace:(?366020)topology->?366020->bool)
    (alpha:(?366020)topology)
    ==> (Closure:(?366020)topology->(?366020->bool)->?366020->bool)
        (alpha:(?366020)topology)
        (s:?366020->bool) DIFF
        (Closure:(?366020)topology->(?366020->bool)->?366020->bool)
        (alpha:(?366020)topology)
        (t:?366020->bool) SUBSET
        (Closure:(?366020)topology->(?366020->bool)->?366020->bool)
        (alpha:(?366020)topology)
        ((s:?366020->bool) DIFF (t:?366020->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, sTop tTop;\n    Closure alpha s DIFF Closure alpha t SUBSET Closure alpha (s DIFF Closure alpha t)     [] by fol sTop ClosureTopspace tTop ClosedClosure tTop closed_in OpenInterClosureSubset INTER_COMM COMPLEMENT_INTER_DIFF;\n    fol - tTop ClosureSubset SUBSET_DUALITY sTop SUBSET_DIFF SUBSET_TRANS SubsetClosure;\n ";
|miz});;

let Frontier_DEF = NewDefinition `;
  ∀α s.  Frontier α s = Closure α s ━ Interior α s`;;

let Frontier_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1987:4:Frontier_THM:0" {miz|!(alpha:(?366096)topology) (s:?366096->bool).
    (s:?366096->bool) SUBSET
    (topspace:(?366096)topology->?366096->bool)
    (alpha:(?366096)topology)
    ==> (Frontier:(?366096)topology->(?366096->bool)->?366096->bool)
        (alpha:(?366096)topology)
        (s:?366096->bool) =
        (Closure:(?366096)topology->(?366096->bool)->?366096->bool)
        (alpha:(?366096)topology)
        (s:?366096->bool) DIFF
        (Interior:(?366096)topology->(?366096->bool)->?366096->bool)
        (alpha:(?366096)topology)
        (s:?366096->bool) [1] by StepToTactic " fol Frontier_DEF";
|miz});;

let FrontierTopspace = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1991:4:FrontierTopspace:0" {miz|!(alpha:(?366120)topology) (s:?366120->bool).
    (s:?366120->bool) SUBSET
    (topspace:(?366120)topology->?366120->bool)
    (alpha:(?366120)topology)
    ==> (Frontier:(?366120)topology->(?366120->bool)->?366120->bool)
        (alpha:(?366120)topology)
        (s:?366120->bool) SUBSET
        (topspace:(?366120)topology->?366120->bool)
        (alpha:(?366120)topology) [1] by StepToTactic " fol Frontier_THM SUBSET_DIFF ClosureTopspace SUBSET_TRANS";
|miz});;

let FrontierClosed = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1995:4:FrontierClosed:0" {miz|!(alpha:(?366142)topology) (s:?366142->bool).
    (s:?366142->bool) SUBSET
    (topspace:(?366142)topology->?366142->bool)
    (alpha:(?366142)topology)
    ==> (closed_in:(?366142)topology->(?366142->bool)->bool)
        (alpha:(?366142)topology)
        ((Frontier:(?366142)topology->(?366142->bool)->?366142->bool)
         (alpha:(?366142)topology)
        (s:?366142->bool)) [1] by StepToTactic " simplify Frontier_THM ClosedClosure OpenInterior CLOSED_IN_DIFF";
|miz});;

let FrontierClosures = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:1999:4:FrontierClosures:0" {miz|parameter alpha be (?366174)topology;
!(s:?366174->bool).
    (s:?366174->bool) SUBSET
    (topspace:(?366174)topology->?366174->bool)
    (alpha:(?366174)topology)
    ==> (Frontier:(?366174)topology->(?366174->bool)->?366174->bool)
        (alpha:(?366174)topology)
        (s:?366174->bool) =
        (Closure:(?366174)topology->(?366174->bool)->?366174->bool)
        (alpha:(?366174)topology)
        (s:?366174->bool) INTER
        (Closure:(?366174)topology->(?366174->bool)->?366174->bool)
        (alpha:(?366174)topology)
        ((topspace:(?366174)topology->?366174->bool)
         (alpha:(?366174)topology) DIFF
         (s:?366174->bool)) [1] by StepToTactic " simplify SET_RULE [!A s t.  s SUBSET A /\\  t SUBSET A   ==>  s DIFF (A DIFF t) = s INTER t] Frontier_THM InteriorClosure ClosureTopspace SUBSET_DIFF";
|miz});;

let FrontierStraddle = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2004:4:FrontierStraddle:0" {miz|!(alpha:(?366284)topology) (a:?366284) (s:?366284->bool).
    (s:?366284->bool) SUBSET
    (topspace:(?366284)topology->?366284->bool)
    (alpha:(?366284)topology)
    ==> ((a:?366284) IN
         (Frontier:(?366284)topology->(?366284->bool)->?366284->bool)
         (alpha:(?366284)topology)
         (s:?366284->bool)) =
        ((a:?366284) IN
         (topspace:(?366284)topology->?366284->bool)
         (alpha:(?366284)topology) /\
         (!(t:?366284->bool).
              (open_in:(?366284)topology->(?366284->bool)->bool)
              (alpha:(?366284)topology)
              (t:?366284->bool) /\
              (a:?366284) IN (t:?366284->bool)
              ==> (?(x:?366284).
                       (x:?366284) IN (s:?366284->bool) /\
                       (x:?366284) IN (t:?366284->bool)) /\
                  (?(x:?366284).
                       ~((x:?366284) IN (s:?366284->bool)) /\
                       (x:?366284) IN (t:?366284->bool)))) [1] by StringToTactic "\n    simplify SUBSET_DIFF FrontierClosures IN_INTER SUBSET_DIFF IN_Closure IN_DIFF;\n    fol OPEN_IN_SUBSET SUBSET;\n ";
|miz});;

let FrontierSubsetClosed = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2015:4:FrontierSubsetClosed:0" {miz|!(alpha:(?366299)topology) (s:?366299->bool).
    (closed_in:(?366299)topology->(?366299->bool)->bool)
    (alpha:(?366299)topology)
    (s:?366299->bool)
    ==> (Frontier:(?366299)topology->(?366299->bool)->?366299->bool)
        (alpha:(?366299)topology)
        (s:?366299->bool) SUBSET
        (s:?366299->bool) [1] by StepToTactic " fol closed_in Frontier_THM ClosureClosed SUBSET_DIFF";
|miz});;

let FrontierEmpty = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2019:4:FrontierEmpty:0" {miz|!(alpha:(?366318)topology).
    (Frontier:(?366318)topology->(?366318->bool)->?366318->bool)
    (alpha:(?366318)topology)
    {} =
    {} [1] by StepToTactic " fol Frontier_THM EMPTY_SUBSET ClosureEmpty EMPTY_DIFF";
|miz});;

let FrontierUniv = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2023:4:FrontierUniv:0" {miz|!(alpha:(?366332)topology).
    (Frontier:(?366332)topology->(?366332->bool)->?366332->bool)
    (alpha:(?366332)topology)
    ((topspace:(?366332)topology->?366332->bool)
    (alpha:(?366332)topology)) =
    {} [1] by StepToTactic " fol Frontier_DEF ClosureUniv InteriorUniv DIFF_EQ_EMPTY";
|miz});;

let FrontierSubsetEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2027:4:FrontierSubsetEq:0" {miz|!(alpha:(?366348)topology) (s:?366348->bool).
    (s:?366348->bool) SUBSET
    (topspace:(?366348)topology->?366348->bool)
    (alpha:(?366348)topology)
    ==> ((Frontier:(?366348)topology->(?366348->bool)->?366348->bool)
         (alpha:(?366348)topology)
         (s:?366348->bool) SUBSET
         (s:?366348->bool)) =
        (closed_in:(?366348)topology->(?366348->bool)->bool)
        (alpha:(?366348)topology)
        (s:?366348->bool) [1] by StringToTactic "\n    intro_TAC !alpha s, sTop;\n    eq_tac     [Right] by fol FrontierSubsetClosed;\n    simplify sTop Frontier_THM ;\n    fol sTop InteriorSubset SET_RULE [!s t u. s DIFF t SUBSET u /\\  t SUBSET u ==> s SUBSET u] ClosureSubsetEq;\n ";
|miz});;

let FrontierComplement = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2038:4:FrontierComplement:0" {miz|!(alpha:(?366418)topology) (s:?366418->bool).
    (s:?366418->bool) SUBSET
    (topspace:(?366418)topology->?366418->bool)
    (alpha:(?366418)topology)
    ==> (Frontier:(?366418)topology->(?366418->bool)->?366418->bool)
        (alpha:(?366418)topology)
        ((topspace:(?366418)topology->?366418->bool)
         (alpha:(?366418)topology) DIFF
         (s:?366418->bool)) =
        (Frontier:(?366418)topology->(?366418->bool)->?366418->bool)
        (alpha:(?366418)topology)
        (s:?366418->bool) [1] by StringToTactic "\n    intro_TAC !alpha s, sTop;\n    simplify sTop SUBSET_DIFF Frontier_THM ClosureComplement InteriorComplement;\n    fol sTop InteriorTopspace ClosureTopspace SET_RULE [! Top Int Clo.\n    Int SUBSET Top /\\  Clo SUBSET Top  ==>  Top DIFF Int DIFF (Top DIFF Clo) = Clo DIFF Int];\n ";
|miz});;

let FrontierComplement = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2049:4:FrontierComplement:0" {miz|!(alpha:(?366486)topology) (s:?366486->bool).
    (s:?366486->bool) SUBSET
    (topspace:(?366486)topology->?366486->bool)
    (alpha:(?366486)topology)
    ==> (Frontier:(?366486)topology->(?366486->bool)->?366486->bool)
        (alpha:(?366486)topology)
        ((topspace:(?366486)topology->?366486->bool)
         (alpha:(?366486)topology) DIFF
         (s:?366486->bool)) =
        (Frontier:(?366486)topology->(?366486->bool)->?366486->bool)
        (alpha:(?366486)topology)
        (s:?366486->bool) [1] by StringToTactic "\n    intro_TAC !alpha s, sTop;\n    simplify sTop SUBSET_DIFF Frontier_THM ClosureComplement InteriorComplement;\n    fol sTop InteriorTopspace ClosureTopspace SET_RULE [! Top Int Clo.\n    Int SUBSET Top /\\  Clo SUBSET Top  ==>  Top DIFF Int DIFF (Top DIFF Clo) = Clo DIFF Int];\n ";
|miz});;

let FrontierDisjointEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2060:4:FrontierDisjointEq:0" {miz|!(alpha:(?366552)topology) (s:?366552->bool).
    (s:?366552->bool) SUBSET
    (topspace:(?366552)topology->?366552->bool)
    (alpha:(?366552)topology)
    ==> ((Frontier:(?366552)topology->(?366552->bool)->?366552->bool)
         (alpha:(?366552)topology)
         (s:?366552->bool) INTER
         (s:?366552->bool) =
         {}) =
        (open_in:(?366552)topology->(?366552->bool)->bool)
        (alpha:(?366552)topology)
        (s:?366552->bool) [1] by StringToTactic "\n    intro_TAC !alpha s, sTop;\n    topspace alpha DIFF s SUBSET topspace alpha     [COMPsTop] by fol sTop SUBSET_DIFF;\n    simplify sTop GSYM FrontierComplement OPEN_IN_CLOSED_IN;\n    fol COMPsTop GSYM FrontierSubsetEq FrontierTopspace SUBSET_COMPLEMENT;\n ";
|miz});;

let FrontierInterSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2071:4:FrontierInterSubset:0" {miz|!(alpha:(?366607)topology) (s:?366607->bool) (t:?366607->bool).
    (s:?366607->bool) UNION (t:?366607->bool) SUBSET
    (topspace:(?366607)topology->?366607->bool)
    (alpha:(?366607)topology)
    ==> (Frontier:(?366607)topology->(?366607->bool)->?366607->bool)
        (alpha:(?366607)topology)
        ((s:?366607->bool) INTER (t:?366607->bool)) SUBSET
        (Frontier:(?366607)topology->(?366607->bool)->?366607->bool)
        (alpha:(?366607)topology)
        (s:?366607->bool) UNION
        (Frontier:(?366607)topology->(?366607->bool)->?366607->bool)
        (alpha:(?366607)topology)
        (t:?366607->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha /\\  s INTER t SUBSET topspace alpha     [] by fol H1 SUBSET_UNION INTER_SUBSET SUBSET_TRANS;\n    simplify - Frontier_THM InteriorInter DIFF_INTER INTER_SUBSET SubsetClosure DIFF_SUBSET UNION_TENSOR;\n ";
|miz});;

let FrontierUnionSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2081:4:FrontierUnionSubset:0" {miz|!(alpha:(?366671)topology) (s:?366671->bool) (t:?366671->bool).
    (s:?366671->bool) UNION (t:?366671->bool) SUBSET
    (topspace:(?366671)topology->?366671->bool)
    (alpha:(?366671)topology)
    ==> (Frontier:(?366671)topology->(?366671->bool)->?366671->bool)
        (alpha:(?366671)topology)
        ((s:?366671->bool) UNION (t:?366671->bool)) SUBSET
        (Frontier:(?366671)topology->(?366671->bool)->?366671->bool)
        (alpha:(?366671)topology)
        (s:?366671->bool) UNION
        (Frontier:(?366671)topology->(?366671->bool)->?366671->bool)
        (alpha:(?366671)topology)
        (t:?366671->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha     [stTop] by fol H1 SUBSET_UNION SUBSET_TRANS;\n    simplify H1 - GSYM FrontierComplement DIFF_UNION;\n    topspace alpha DIFF s UNION topspace alpha DIFF t SUBSET topspace alpha     [] by fol SUBSET_DIFF UNION_SUBSET SUBSET_TRANS;\n    fol - FrontierInterSubset;\n ";
|miz});;

let FrontierInteriors = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2094:4:FrontierInteriors:0" {miz|!(alpha:(?366744)topology) (s:?366744->bool).
    (s:?366744->bool) SUBSET
    (topspace:(?366744)topology->?366744->bool)
    (alpha:(?366744)topology)
    ==> (Frontier:(?366744)topology->(?366744->bool)->?366744->bool)
        (alpha:(?366744)topology)
        (s:?366744->bool) =
        (topspace:(?366744)topology->?366744->bool)
        (alpha:(?366744)topology) DIFF
        (Interior:(?366744)topology->(?366744->bool)->?366744->bool)
        (alpha:(?366744)topology)
        (s:?366744->bool) DIFF
        (Interior:(?366744)topology->(?366744->bool)->?366744->bool)
        (alpha:(?366744)topology)
        ((topspace:(?366744)topology->?366744->bool)
         (alpha:(?366744)topology) DIFF
         (s:?366744->bool)) [1] by StepToTactic " simplify Frontier_THM ClosureInterior DOUBLE_DIFF_UNION UNION_COMM";
|miz});;

let FrontierFrontierSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2099:4:FrontierFrontierSubset:0" {miz|!(alpha:(?366772)topology) (s:?366772->bool).
    (s:?366772->bool) SUBSET
    (topspace:(?366772)topology->?366772->bool)
    (alpha:(?366772)topology)
    ==> (Frontier:(?366772)topology->(?366772->bool)->?366772->bool)
        (alpha:(?366772)topology)
        ((Frontier:(?366772)topology->(?366772->bool)->?366772->bool)
         (alpha:(?366772)topology)
        (s:?366772->bool)) SUBSET
        (Frontier:(?366772)topology->(?366772->bool)->?366772->bool)
        (alpha:(?366772)topology)
        (s:?366772->bool) [1] by StepToTactic " fol FrontierTopspace Frontier_THM FrontierClosed ClosureClosed SUBSET_DIFF";
|miz});;

let InteriorFrontier = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2103:4:InteriorFrontier:0" {miz|!(alpha:(?366812)topology) (s:?366812->bool).
    (s:?366812->bool) SUBSET
    (topspace:(?366812)topology->?366812->bool)
    (alpha:(?366812)topology)
    ==> (Interior:(?366812)topology->(?366812->bool)->?366812->bool)
        (alpha:(?366812)topology)
        ((Frontier:(?366812)topology->(?366812->bool)->?366812->bool)
         (alpha:(?366812)topology)
        (s:?366812->bool)) =
        (Interior:(?366812)topology->(?366812->bool)->?366812->bool)
        (alpha:(?366812)topology)
        ((Closure:(?366812)topology->(?366812->bool)->?366812->bool)
         (alpha:(?366812)topology)
        (s:?366812->bool)) DIFF
        (Closure:(?366812)topology->(?366812->bool)->?366812->bool)
        (alpha:(?366812)topology)
        ((Interior:(?366812)topology->(?366812->bool)->?366812->bool)
         (alpha:(?366812)topology)
        (s:?366812->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s, sTop;\n    Frontier alpha s = Closure alpha s INTER (topspace alpha DIFF Interior alpha s)     [] by fol sTop Frontier_THM ClosureTopspace COMPLEMENT_INTER_DIFF;\n    Interior alpha (Frontier alpha s)  =\n    Interior alpha (Closure alpha s) INTER (topspace alpha DIFF Closure alpha (Interior alpha s))     [] by fol - sTop ClosureTopspace InteriorTopspace SUBSET_DIFF InteriorInter InteriorComplement;\n    fol - sTop ClosureTopspace InteriorTopspace COMPLEMENT_INTER_DIFF;\n ";
|miz});;

let InteriorFrontierEmpty = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2116:4:InteriorFrontierEmpty:0" {miz|!(alpha:(?366892)topology) (s:?366892->bool).
    (open_in:(?366892)topology->(?366892->bool)->bool)
    (alpha:(?366892)topology)
    (s:?366892->bool) \/
    (closed_in:(?366892)topology->(?366892->bool)->bool)
    (alpha:(?366892)topology)
    (s:?366892->bool)
    ==> (Interior:(?366892)topology->(?366892->bool)->?366892->bool)
        (alpha:(?366892)topology)
        ((Frontier:(?366892)topology->(?366892->bool)->?366892->bool)
         (alpha:(?366892)topology)
        (s:?366892->bool)) =
        {} [1] by StepToTactic " fol InteriorFrontier SET_RULE [!s t. s DIFF t = {} <=> s SUBSET t] OPEN_IN_SUBSET closed_in\n  InteriorOpen ClosureTopspace InteriorSubset\n  ClosureClosed InteriorTopspace ClosureSubset";
|miz});;

let FrontierFrontier = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2122:4:FrontierFrontier:0" {miz|!(alpha:(?366944)topology) (s:?366944->bool).
    (open_in:(?366944)topology->(?366944->bool)->bool)
    (alpha:(?366944)topology)
    (s:?366944->bool) \/
    (closed_in:(?366944)topology->(?366944->bool)->bool)
    (alpha:(?366944)topology)
    (s:?366944->bool)
    ==> (Frontier:(?366944)topology->(?366944->bool)->?366944->bool)
        (alpha:(?366944)topology)
        ((Frontier:(?366944)topology->(?366944->bool)->?366944->bool)
         (alpha:(?366944)topology)
        (s:?366944->bool)) =
        (Frontier:(?366944)topology->(?366944->bool)->?366944->bool)
        (alpha:(?366944)topology)
        (s:?366944->bool) [1] by StringToTactic "\n    intro_TAC !alpha s, openORclosed;\n    s SUBSET topspace alpha     [sTop] by fol openORclosed OPEN_IN_SUBSET closed_in;\n    Frontier alpha (Frontier alpha s) = Closure alpha (Frontier alpha s)     [] by fol sTop FrontierTopspace Frontier_THM openORclosed InteriorFrontierEmpty DIFF_EMPTY;\n    fol - sTop FrontierClosed ClosureClosed;\n ";
|miz});;

let UnionFrontierPart1 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2134:4:UnionFrontierPart1:0" {miz|!(alpha:(?367007)topology) (s:?367007->bool) (t:?367007->bool).
    (s:?367007->bool) UNION (t:?367007->bool) SUBSET
    (topspace:(?367007)topology->?367007->bool)
    (alpha:(?367007)topology)
    ==> (Frontier:(?367007)topology->(?367007->bool)->?367007->bool)
        (alpha:(?367007)topology)
        (s:?367007->bool) INTER
        (Interior:(?367007)topology->(?367007->bool)->?367007->bool)
        (alpha:(?367007)topology)
        (t:?367007->bool) SUBSET
        (Frontier:(?367007)topology->(?367007->bool)->?367007->bool)
        (alpha:(?367007)topology)
        ((s:?367007->bool) INTER (t:?367007->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha /\\  s INTER t SUBSET topspace alpha     [stTop] by fol H1 SUBSET_UNION INTER_SUBSET SUBSET_TRANS;\n    rewrite SUBSET IN_INTER;\n    intro_TAC ![a], aFs aIt;\n    consider O such that\n    open_in alpha O /\\  a IN O /\\  O SUBSET t     [aOs] by fol aIt stTop IN_Interior;\n    a IN topspace alpha     [] by fol stTop aFs FrontierTopspace SUBSET;\n    simplify stTop FrontierStraddle -;\n    intro_TAC ![P], Popen aP;\n    a IN O INTER P /\\  open_in alpha (O INTER P)     [aOPopen] by fol aOs aP IN_INTER Popen OPEN_IN_INTER;\n    consider x y such that\n    x IN s /\\  x IN O INTER P /\\  ~(y IN s) /\\  y IN O INTER P     [xExists] by fol aOs Popen OPEN_IN_INTER aOPopen stTop aFs FrontierStraddle;\n    fol xExists aOs IN_INTER SUBSET;\n ";
|miz});;

let UnionFrontierPart2 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2155:4:UnionFrontierPart2:0" {miz|!(alpha:(?367153)topology) (s:?367153->bool) (t:?367153->bool).
    (s:?367153->bool) UNION (t:?367153->bool) SUBSET
    (topspace:(?367153)topology->?367153->bool)
    (alpha:(?367153)topology)
    ==> (Frontier:(?367153)topology->(?367153->bool)->?367153->bool)
        (alpha:(?367153)topology)
        (s:?367153->bool) DIFF
        (Frontier:(?367153)topology->(?367153->bool)->?367153->bool)
        (alpha:(?367153)topology)
        (t:?367153->bool) SUBSET
        (Frontier:(?367153)topology->(?367153->bool)->?367153->bool)
        (alpha:(?367153)topology)
        ((s:?367153->bool) INTER (t:?367153->bool)) UNION
        (Frontier:(?367153)topology->(?367153->bool)->?367153->bool)
        (alpha:(?367153)topology)
        ((s:?367153->bool) UNION (t:?367153->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t, stTop;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha     [] by fol stTop SUBSET_UNION INTER_SUBSET SUBSET_TRANS;\n    Frontier alpha s DIFF Frontier alpha t = Frontier alpha s INTER Interior alpha t  UNION\n    Frontier alpha (topspace alpha DIFF s) INTER Interior alpha (topspace alpha DIFF t)     [] by fol - FrontierTopspace FrontierInteriors FrontierComplement\n    SET_RULE [!A s t u. s SUBSET A  ==>  s DIFF (A DIFF t DIFF u) = s INTER t UNION s INTER u];\n    Frontier alpha s DIFF Frontier alpha t  SUBSET\n    Frontier alpha (s INTER t) UNION  Frontier alpha (topspace alpha DIFF (s UNION t))     [] by simplify - stTop UnionFrontierPart1 UNION_TENSOR SUBSET_DIFF UNION_SUBSET DIFF_UNION;\n    fol - stTop FrontierComplement;\n ";
|miz});;

let UnionFrontierPart3 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2172:4:UnionFrontierPart3:0" {miz|!(alpha:(?367349)topology) (s:?367349->bool) (t:?367349->bool) (a:?367349).
    (s:?367349->bool) UNION (t:?367349->bool) SUBSET
    (topspace:(?367349)topology->?367349->bool)
    (alpha:(?367349)topology)
    ==> (a:?367349) IN
        (Frontier:(?367349)topology->(?367349->bool)->?367349->bool)
        (alpha:(?367349)topology)
        (s:?367349->bool) /\
        (a:?367349) NOTIN
        (Frontier:(?367349)topology->(?367349->bool)->?367349->bool)
        (alpha:(?367349)topology)
        (t:?367349->bool)
    ==> (a:?367349) IN
        (Frontier:(?367349)topology->(?367349->bool)->?367349->bool)
        (alpha:(?367349)topology)
        ((s:?367349->bool) INTER (t:?367349->bool)) \/
        (a:?367349) IN
        (Frontier:(?367349)topology->(?367349->bool)->?367349->bool)
        (alpha:(?367349)topology)
        ((s:?367349->bool) UNION (t:?367349->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s t a, H1;\n    rewrite NOTIN GSYM IN_INTER GSYM IN_DIFF GSYM IN_UNION;\n    fol H1 UnionFrontierPart2 SUBSET;\n ";
|miz});;

let UnionFrontier = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2184:4:UnionFrontier:0" {miz|!(alpha:(?367411)topology) (s:?367411->bool) (t:?367411->bool).
    (s:?367411->bool) UNION (t:?367411->bool) SUBSET
    (topspace:(?367411)topology->?367411->bool)
    (alpha:(?367411)topology)
    ==> (Frontier:(?367411)topology->(?367411->bool)->?367411->bool)
        (alpha:(?367411)topology)
        (s:?367411->bool) UNION
        (Frontier:(?367411)topology->(?367411->bool)->?367411->bool)
        (alpha:(?367411)topology)
        (t:?367411->bool) =
        (Frontier:(?367411)topology->(?367411->bool)->?367411->bool)
        (alpha:(?367411)topology)
        ((s:?367411->bool) UNION (t:?367411->bool)) UNION
        (Frontier:(?367411)topology->(?367411->bool)->?367411->bool)
        (alpha:(?367411)topology)
        ((s:?367411->bool) INTER (t:?367411->bool)) UNION
        (Frontier:(?367411)topology->(?367411->bool)->?367411->bool)
        (alpha:(?367411)topology)
        (s:?367411->bool) INTER
        (Frontier:(?367411)topology->(?367411->bool)->?367411->bool)
        (alpha:(?367411)topology)
        (t:?367411->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha     [stTop] by fol H1 SUBSET_UNION INTER_SUBSET SUBSET_TRANS;\n    rewrite GSYM SUBSET_ANTISYM_EQ;\n    conj_tac     [Right] by fol SET_RULE [!s t. s INTER t SUBSET s UNION t] stTop FrontierUnionSubset UNION_SUBSET FrontierInterSubset;\n    rewrite SUBSET IN_INTER IN_UNION;\n    fol H1 UnionFrontierPart3 INTER_COMM UNION_COMM NOTIN;\n ";
|miz});;

let ConnectedInterFrontier = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2199:4:ConnectedInterFrontier:0" {miz|!(alpha:(?367503)topology) (s:?367503->bool) (t:?367503->bool).
    (s:?367503->bool) UNION (t:?367503->bool) SUBSET
    (topspace:(?367503)topology->?367503->bool)
    (alpha:(?367503)topology)
    ==> (Connected:(?367503)topology->bool)
        ((subtopology:(?367503)topology->(?367503->bool)->(?367503)topology)
         (alpha:(?367503)topology)
        (s:?367503->bool)) /\
        ~((s:?367503->bool) INTER (t:?367503->bool) = {}) /\
        ~((s:?367503->bool) DIFF (t:?367503->bool) = {})
    ==> ~((s:?367503->bool) INTER
          (Frontier:(?367503)topology->(?367503->bool)->?367503->bool)
          (alpha:(?367503)topology)
          (t:?367503->bool) =
          {}) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha     [stTop] by fol H1 SUBSET_UNION SUBSET_TRANS;\n    ONCE_REWRITE_TAC TAUT [!a b c d. a /\\  b /\\  c ==> ~d  <=>  b /\\  c /\\  d ==> ~a];\n    intro_TAC sINTERtNonempty sDIFFtNonempty sInterFtEmpty;\n    simplify stTop ConnectedOpenIn;\n    exists_TAC s INTER Interior alpha t;\n    exists_TAC s INTER Interior alpha (topspace alpha  DIFF  t);\n    simplify stTop SUBSET_DIFF OpenInterior OpenInOpenInter;\n    Interior alpha t SUBSET t  /\\   Interior alpha (topspace alpha DIFF t) SUBSET topspace alpha DIFF t     [IntSubs] by fol stTop SUBSET_DIFF InteriorSubset;\n    s  SUBSET  Interior alpha t UNION Interior alpha (topspace alpha DIFF t)     [] by fol stTop sInterFtEmpty FrontierInteriors DOUBLE_DIFF_UNION COMPLEMENT_DISJOINT;\n    set sDIFFtNonempty sINTERtNonempty IntSubs -;\n ";
|miz});;

let InteriorClosedEqEmptyAsFrontier = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2219:4:InteriorClosedEqEmptyAsFrontier:0" {miz|!(alpha:(?367656)topology) (s:?367656->bool).
    (s:?367656->bool) SUBSET
    (topspace:(?367656)topology->?367656->bool)
    (alpha:(?367656)topology)
    ==> ((closed_in:(?367656)topology->(?367656->bool)->bool)
         (alpha:(?367656)topology)
         (s:?367656->bool) /\
         (Interior:(?367656)topology->(?367656->bool)->?367656->bool)
         (alpha:(?367656)topology)
         (s:?367656->bool) =
         {}) =
        (?(t:?367656->bool).
             (open_in:(?367656)topology->(?367656->bool)->bool)
             (alpha:(?367656)topology)
             (t:?367656->bool) /\
             (s:?367656->bool) =
             (Frontier:(?367656)topology->(?367656->bool)->?367656->bool)
             (alpha:(?367656)topology)
             (t:?367656->bool)) [1] by StringToTactic "\n    intro_TAC !alpha s, sTop;\n    eq_tac     [Right] by fol OPEN_IN_SUBSET FrontierClosed InteriorFrontierEmpty;\n    intro_TAC sClosed sEmptyInt;\n    exists_TAC topspace alpha DIFF s;\n    fol sClosed closed_in sTop FrontierComplement Frontier_THM sEmptyInt DIFF_EMPTY ClosureClosed;\n ";
|miz});;

let ClosureUnionFrontier = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2232:4:ClosureUnionFrontier:0" {miz|!(alpha:(?367690)topology) (s:?367690->bool).
    (s:?367690->bool) SUBSET
    (topspace:(?367690)topology->?367690->bool)
    (alpha:(?367690)topology)
    ==> (Closure:(?367690)topology->(?367690->bool)->?367690->bool)
        (alpha:(?367690)topology)
        (s:?367690->bool) =
        (s:?367690->bool) UNION
        (Frontier:(?367690)topology->(?367690->bool)->?367690->bool)
        (alpha:(?367690)topology)
        (s:?367690->bool) [1] by StringToTactic "\n    intro_TAC !alpha s, sTop;\n    simplify sTop Frontier_THM;\n    s SUBSET Closure alpha s /\\  Interior alpha s SUBSET s     [] by fol sTop ClosureSubset InteriorSubset;\n    set -;\n ";
|miz});;

let FrontierInteriorSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2243:4:FrontierInteriorSubset:0" {miz|!(alpha:(?367733)topology) (s:?367733->bool).
    (s:?367733->bool) SUBSET
    (topspace:(?367733)topology->?367733->bool)
    (alpha:(?367733)topology)
    ==> (Frontier:(?367733)topology->(?367733->bool)->?367733->bool)
        (alpha:(?367733)topology)
        ((Interior:(?367733)topology->(?367733->bool)->?367733->bool)
         (alpha:(?367733)topology)
        (s:?367733->bool)) SUBSET
        (Frontier:(?367733)topology->(?367733->bool)->?367733->bool)
        (alpha:(?367733)topology)
        (s:?367733->bool) [1] by StepToTactic " simplify InteriorTopspace Frontier_THM InteriorInterior InteriorSubset SubsetClosure DIFF_SUBSET";
|miz});;

let FrontierClosureSubset = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2247:4:FrontierClosureSubset:0" {miz|!(alpha:(?367761)topology) (s:?367761->bool).
    (s:?367761->bool) SUBSET
    (topspace:(?367761)topology->?367761->bool)
    (alpha:(?367761)topology)
    ==> (Frontier:(?367761)topology->(?367761->bool)->?367761->bool)
        (alpha:(?367761)topology)
        ((Closure:(?367761)topology->(?367761->bool)->?367761->bool)
         (alpha:(?367761)topology)
        (s:?367761->bool)) SUBSET
        (Frontier:(?367761)topology->(?367761->bool)->?367761->bool)
        (alpha:(?367761)topology)
        (s:?367761->bool) [1] by StepToTactic " simplify ClosureTopspace Frontier_THM ClosureClosure ClosureTopspace ClosureSubset SubsetInterior SUBSET_DUALITY";
|miz});;

let SetDiffFrontier = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2251:4:SetDiffFrontier:0" {miz|!(alpha:(?367789)topology) (s:?367789->bool).
    (s:?367789->bool) SUBSET
    (topspace:(?367789)topology->?367789->bool)
    (alpha:(?367789)topology)
    ==> (s:?367789->bool) DIFF
        (Frontier:(?367789)topology->(?367789->bool)->?367789->bool)
        (alpha:(?367789)topology)
        (s:?367789->bool) =
        (Interior:(?367789)topology->(?367789->bool)->?367789->bool)
        (alpha:(?367789)topology)
        (s:?367789->bool) [1] by StringToTactic "\n    intro_TAC !alpha s, sTop;\n    simplify sTop Frontier_THM;\n    s SUBSET Closure alpha s /\\  Interior alpha s SUBSET s     [] by fol sTop ClosureSubset InteriorSubset;\n    set -;\n ";
|miz});;

let FrontierInterSubsetInter = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2262:4:FrontierInterSubsetInter:0" {miz|!(alpha:(?367857)topology) (s:?367857->bool) (t:?367857->bool).
    (s:?367857->bool) UNION (t:?367857->bool) SUBSET
    (topspace:(?367857)topology->?367857->bool)
    (alpha:(?367857)topology)
    ==> (Frontier:(?367857)topology->(?367857->bool)->?367857->bool)
        (alpha:(?367857)topology)
        ((s:?367857->bool) INTER (t:?367857->bool)) SUBSET
        (Closure:(?367857)topology->(?367857->bool)->?367857->bool)
        (alpha:(?367857)topology)
        (s:?367857->bool) INTER
        (Frontier:(?367857)topology->(?367857->bool)->?367857->bool)
        (alpha:(?367857)topology)
        (t:?367857->bool) UNION
        (Frontier:(?367857)topology->(?367857->bool)->?367857->bool)
        (alpha:(?367857)topology)
        (s:?367857->bool) INTER
        (Closure:(?367857)topology->(?367857->bool)->?367857->bool)
        (alpha:(?367857)topology)
        (t:?367857->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha /\\  s INTER t SUBSET topspace alpha     [stTop] by fol H1 SUBSET_UNION INTER_SUBSET SUBSET_TRANS;\n    simplify H1 stTop Frontier_THM InteriorInter;\n    Closure alpha (s INTER t) SUBSET Closure alpha s INTER Closure alpha t     [] by fol stTop ClosureInterSubset;\n    set -;\n ";
|miz});;

let FrontierUnionPart1 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2276:4:FrontierUnionPart1:0" {miz|!(alpha:(?367953)topology) (s:?367953->bool) (t:?367953->bool).
    (s:?367953->bool) UNION (t:?367953->bool) SUBSET
    (topspace:(?367953)topology->?367953->bool)
    (alpha:(?367953)topology)
    ==> (Closure:(?367953)topology->(?367953->bool)->?367953->bool)
        (alpha:(?367953)topology)
        (s:?367953->bool) INTER
        (Closure:(?367953)topology->(?367953->bool)->?367953->bool)
        (alpha:(?367953)topology)
        (t:?367953->bool) =
        {}
    ==> (Frontier:(?367953)topology->(?367953->bool)->?367953->bool)
        (alpha:(?367953)topology)
        (s:?367953->bool) INTER
        (Interior:(?367953)topology->(?367953->bool)->?367953->bool)
        (alpha:(?367953)topology)
        ((s:?367953->bool) UNION (t:?367953->bool)) =
        {} [1] by StringToTactic "\n    intro_TAC !alpha s t, H1, CsCtDisjoint;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha /\\  s INTER t SUBSET topspace alpha     [stTop] by fol H1 SUBSET_UNION INTER_SUBSET SUBSET_TRANS;\n    Frontier alpha s INTER Interior alpha (s UNION t)  SUBSET topspace alpha     [FIstTop] by fol stTop FrontierTopspace INTER_SUBSET SUBSET_TRANS;\n    Frontier alpha s INTER Interior alpha (s UNION t) INTER (topspace alpha DIFF Closure alpha t) = {}     []\n    proof\n      simplify stTop GSYM InteriorComplement H1 SUBSET_DIFF InteriorInter Frontier_THM;\n      Interior alpha (s UNION t) INTER Interior alpha (topspace alpha DIFF t)  SUBSET Interior alpha s     [] by\n      fol SET_RULE [!A s t. s SUBSET A  ==>  (s UNION t) INTER (A DIFF t) = s DIFF t] H1 SUBSET_DIFF InteriorInter stTop SubsetInterior;\n      set -;\n    qed;\n    Frontier alpha s INTER Interior alpha (s UNION t)  SUBSET  Closure alpha t     [] by fol H1 CsCtDisjoint - FIstTop COMPLEMENT_DISJOINT INTER_ACI;\n    fol SET_RULE [! s t F I. s INTER t = {} /\\  F SUBSET s /\\  F INTER I SUBSET t  ==>  F INTER I = {}] CsCtDisjoint stTop Frontier_THM SUBSET_DIFF  -;\n ";
|miz});;

let FrontierUnion = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2296:4:FrontierUnion:0" {miz|!(alpha:(?368201)topology) (s:?368201->bool) (t:?368201->bool).
    (s:?368201->bool) UNION (t:?368201->bool) SUBSET
    (topspace:(?368201)topology->?368201->bool)
    (alpha:(?368201)topology)
    ==> (Closure:(?368201)topology->(?368201->bool)->?368201->bool)
        (alpha:(?368201)topology)
        (s:?368201->bool) INTER
        (Closure:(?368201)topology->(?368201->bool)->?368201->bool)
        (alpha:(?368201)topology)
        (t:?368201->bool) =
        {}
    ==> (Frontier:(?368201)topology->(?368201->bool)->?368201->bool)
        (alpha:(?368201)topology)
        ((s:?368201->bool) UNION (t:?368201->bool)) =
        (Frontier:(?368201)topology->(?368201->bool)->?368201->bool)
        (alpha:(?368201)topology)
        (s:?368201->bool) UNION
        (Frontier:(?368201)topology->(?368201->bool)->?368201->bool)
        (alpha:(?368201)topology)
        (t:?368201->bool) [1] by StringToTactic "\n    intro_TAC !alpha s t, H1, CsCtDisjoint;\n    s SUBSET topspace alpha /\\  t SUBSET topspace alpha /\\  s INTER t SUBSET topspace alpha     [stTop] by fol H1 SUBSET_UNION INTER_SUBSET SUBSET_TRANS;\n    MATCH_MP_TAC SUBSET_ANTISYM;\n    simplify H1 FrontierUnionSubset Frontier_THM;\n    Frontier alpha s INTER Interior alpha (s UNION t)  =  {}  /\\ \n    Frontier alpha t INTER Interior alpha (s UNION t)  =  {}     [usePart1] by fol H1 CsCtDisjoint FrontierUnionPart1 INTER_COMM UNION_COMM;\n    Frontier alpha s SUBSET Closure alpha (s UNION t)  /\\   Frontier alpha t SUBSET Closure alpha (s UNION t)     [] by fol stTop Frontier_THM SUBSET_DIFF H1 SUBSET_UNION SubsetClosure SUBSET_TRANS;\n    set usePart1 -;\n ";
|miz});;

(* ------------------------------------------------------------------------- *)
(* The universal Euclidean versions are what we use most of the time.        *)
(* ------------------------------------------------------------------------- *)

let open_def = NewDefinition `;
  open s  ⇔  ∀x. x ∈ s ⇒ ∃e. &0 < e ∧ ∀x'. dist(x',x) < e ⇒ x' ∈ s`;;

let closed = NewDefinition `;
  closed s ⇔ open (UNIV ━ s)`;;

let euclidean = new_definition
 `euclidean = mk_topology (UNIV, open)`;;

let OPEN_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2325:4:OPEN_EMPTY:0" {miz|(open:(real^?368355->bool)->bool) {} [1] by StepToTactic " rewrite open_def NOT_IN_EMPTY";
|miz});;

let OPEN_UNIV = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2329:4:OPEN_UNIV:0" {miz|(open:(real^?368359->bool)->bool) (:real^?368359) [1] by StepToTactic " fol open_def IN_UNIV REAL_LT_01";
|miz});;

let OPEN_INTER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2333:4:OPEN_INTER:0" {miz|!(s:real^?368377->bool) (t:real^?368377->bool).
    (open:(real^?368377->bool)->bool) (s:real^?368377->bool) /\
    (open:(real^?368377->bool)->bool) (t:real^?368377->bool)
    ==> (open:(real^?368377->bool)->bool)
        ((s:real^?368377->bool) INTER (t:real^?368377->bool)) [1] by StringToTactic "\n    intro_TAC !s t, sOpen tOpen;\n    rewrite open_def IN_INTER;\n    intro_TAC !x, xs xt;\n    consider d1 such that\n    &0 < d1 /\\  !x'. dist (x',x) < d1 ==> x' IN s     [d1Exists] by fol sOpen xs open_def;\n    consider d2 such that\n    &0 < d2 /\\  !x'. dist (x',x) < d2 ==> x' IN t     [d2Exists] by fol tOpen xt open_def;\n    consider e such that &0 < e /\\ e < d1 /\\ e < d2     [eExists] by fol d1Exists d2Exists REAL_DOWN2;\n    fol - d1Exists d2Exists REAL_LT_TRANS;\n ";
|miz});;

let OPEN_UNIONS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2349:4:OPEN_UNIONS:0" {miz|parameter f be (real^?368480->bool)->bool;
(!(s:real^?368480->bool).
     (s:real^?368480->bool) IN (f:(real^?368480->bool)->bool)
     ==> (open:(real^?368480->bool)->bool) (s:real^?368480->bool))
==> (open:(real^?368480->bool)->bool)
    ((UNIONS:((real^?368480->bool)->bool)->real^?368480->bool)
    (f:(real^?368480->bool)->bool)) [1] by StepToTactic " fol open_def IN_UNIONS";
|miz});;

let IstopologyEuclidean = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2353:4:IstopologyEuclidean:0" {miz|(istopology:(real^?368493->bool)#((real^?368493->bool)->bool)->bool)
((:real^?368493),(open:(real^?368493->bool)->bool)) [1] by StepToTactic " simplify istopology IN IN_UNIV SUBSET OPEN_EMPTY OPEN_UNIV OPEN_INTER OPEN_UNIONS";
|miz});;

let OPEN_IN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2357:4:OPEN_IN:0" {miz|(open:(real^?368501->bool)->bool) =
(open_in:(real^?368501)topology->(real^?368501->bool)->bool)
(euclidean:(real^?368501)topology) [1] by StepToTactic " fol euclidean topology_tybij IstopologyEuclidean TopologyPAIR PAIR_EQ";
|miz});;

let TOPSPACE_EUCLIDEAN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2361:4:TOPSPACE_EUCLIDEAN:0" {miz|(topspace:(real^?368508)topology->real^?368508->bool)
(euclidean:(real^?368508)topology) =
(:real^?368508) [1] by StepToTactic " fol euclidean IstopologyEuclidean topology_tybij TopologyPAIR PAIR_EQ";
|miz});;

let OPEN_EXISTS_IN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2365:4:OPEN_EXISTS_IN:0" {miz|!(P:?368566->bool) (Q:?368566->real^?368529->bool).
    (!(a:?368566).
         (P:?368566->bool) (a:?368566)
         ==> (open:(real^?368529->bool)->bool)
             {(x:real^?368529) | (Q:?368566->real^?368529->bool)
                                 (a:?368566)
                                 (x:real^?368529)})
    ==> (open:(real^?368529->bool)->bool)
        {(x:real^?368529) | ?(a:?368566).
                                (P:?368566->bool) (a:?368566) /\
                                (Q:?368566->real^?368529->bool)
                                (a:?368566)
                                (x:real^?368529)} [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN OPEN_IN OPEN_IN_EXISTS_IN";
|miz});;

let OPEN_EXISTS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2369:4:OPEN_EXISTS:0" {miz|!(Q:?368613->real^?368579->bool).
    (!(a:?368613).
         (open:(real^?368579->bool)->bool)
         {(x:real^?368579) | (Q:?368613->real^?368579->bool)
                             (a:?368613)
                             (x:real^?368579)})
    ==> (open:(real^?368579->bool)->bool)
        {(x:real^?368579) | ?(a:?368613).
                                (Q:?368613->real^?368579->bool)
                                (a:?368613)
                                (x:real^?368579)} [1] by StringToTactic "\n    intro_TAC !Q;\n    (!a. T ==> open {x | Q a x}) ==> open {x | ?a. T /\\  Q a x}     [] by simplify OPEN_EXISTS_IN;\n    MP_TAC -;\n    fol;\n ";
|miz});;

let TOPSPACE_EUCLIDEAN_SUBTOPOLOGY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2380:4:TOPSPACE_EUCLIDEAN_SUBTOPOLOGY:0" {miz|!(s:real^?368674->bool).
    (topspace:(real^?368674)topology->real^?368674->bool)
    ((subtopology:(real^?368674)topology->(real^?368674->bool)->(real^?368674)topology)
     (euclidean:(real^?368674)topology)
    (s:real^?368674->bool)) =
    (s:real^?368674->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN TopspaceSubtopology";
|miz});;

let OPEN_IN_REFL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2384:4:OPEN_IN_REFL:0" {miz|!(s:real^?368686->bool).
    (open_in:(real^?368686)topology->(real^?368686->bool)->bool)
    ((subtopology:(real^?368686)topology->(real^?368686->bool)->(real^?368686)topology)
     (euclidean:(real^?368686)topology)
    (s:real^?368686->bool))
    (s:real^?368686->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN OpenInRefl";
|miz});;

let CLOSED_IN_REFL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2388:4:CLOSED_IN_REFL:0" {miz|!(s:real^?368698->bool).
    (closed_in:(real^?368698)topology->(real^?368698->bool)->bool)
    ((subtopology:(real^?368698)topology->(real^?368698->bool)->(real^?368698)topology)
     (euclidean:(real^?368698)topology)
    (s:real^?368698->bool))
    (s:real^?368698->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN ClosedInRefl";
|miz});;

let CLOSED_IN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2392:4:CLOSED_IN:0" {miz|!(s:?368703).
    (closed:(real^?368710->bool)->bool) =
    (closed_in:(real^?368710)topology->(real^?368710->bool)->bool)
    (euclidean:(real^?368710)topology) [1] by StepToTactic " fol closed closed_in TOPSPACE_EUCLIDEAN OPEN_IN SUBSET_UNIV EXTENSION IN";
|miz});;

let OPEN_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2396:4:OPEN_UNION:0" {miz|!(s:real^?368727->bool) (t:real^?368727->bool).
    (open:(real^?368727->bool)->bool) (s:real^?368727->bool) /\
    (open:(real^?368727->bool)->bool) (t:real^?368727->bool)
    ==> (open:(real^?368727->bool)->bool)
        ((s:real^?368727->bool) UNION (t:real^?368727->bool)) [1] by StepToTactic " fol OPEN_IN OPEN_IN_UNION";
|miz});;

let OPEN_SUBOPEN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2400:4:OPEN_SUBOPEN:0" {miz|!(s:real^?368758->bool).
    (open:(real^?368758->bool)->bool) (s:real^?368758->bool) =
    (!(x:real^?368758).
         (x:real^?368758) IN (s:real^?368758->bool)
         ==> (?(t:real^?368758->bool).
                  (open:(real^?368758->bool)->bool)
                  (t:real^?368758->bool) /\
                  (x:real^?368758) IN (t:real^?368758->bool) /\
                  (t:real^?368758->bool) SUBSET (s:real^?368758->bool))) [1] by StepToTactic " fol OPEN_IN OPEN_IN_SUBOPEN";
|miz});;

let CLOSED_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2404:4:CLOSED_EMPTY:0" {miz|(closed:(real^?368769->bool)->bool) {} [1] by StepToTactic " fol CLOSED_IN CLOSED_IN_EMPTY";
|miz});;

let CLOSED_UNIV = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2408:4:CLOSED_UNIV:0" {miz|(closed:(real^?368773->bool)->bool) (:real^?368773) [1] by StepToTactic " fol CLOSED_IN TOPSPACE_EUCLIDEAN CLOSED_IN_TOPSPACE";
|miz});;

let CLOSED_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2412:4:CLOSED_UNION:0" {miz|!(s:real^?368791->bool) (t:real^?368791->bool).
    (closed:(real^?368791->bool)->bool) (s:real^?368791->bool) /\
    (closed:(real^?368791->bool)->bool) (t:real^?368791->bool)
    ==> (closed:(real^?368791->bool)->bool)
        ((s:real^?368791->bool) UNION (t:real^?368791->bool)) [1] by StepToTactic " fol CLOSED_IN CLOSED_IN_UNION";
|miz});;

let CLOSED_INTER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2416:4:CLOSED_INTER:0" {miz|!(s:real^?368813->bool) (t:real^?368813->bool).
    (closed:(real^?368813->bool)->bool) (s:real^?368813->bool) /\
    (closed:(real^?368813->bool)->bool) (t:real^?368813->bool)
    ==> (closed:(real^?368813->bool)->bool)
        ((s:real^?368813->bool) INTER (t:real^?368813->bool)) [1] by StepToTactic " fol CLOSED_IN CLOSED_IN_INTER";
|miz});;

let CLOSED_INTERS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2420:4:CLOSED_INTERS:0" {miz|!(f:(real^?368836->bool)->bool).
    (!(s:real^?368836->bool).
         (s:real^?368836->bool) IN (f:(real^?368836->bool)->bool)
         ==> (closed:(real^?368836->bool)->bool) (s:real^?368836->bool))
    ==> (closed:(real^?368836->bool)->bool)
        ((INTERS:((real^?368836->bool)->bool)->real^?368836->bool)
        (f:(real^?368836->bool)->bool)) [1] by StepToTactic " fol CLOSED_IN CLOSED_IN_INTERS INTERS_0 CLOSED_UNIV";
|miz});;

let CLOSED_FORALL_IN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2424:4:CLOSED_FORALL_IN:0" {miz|!(P:?368897->bool) (Q:?368897->real^?368860->bool).
    (!(a:?368897).
         (P:?368897->bool) (a:?368897)
         ==> (closed:(real^?368860->bool)->bool)
             {(x:real^?368860) | (Q:?368897->real^?368860->bool)
                                 (a:?368897)
                                 (x:real^?368860)})
    ==> (closed:(real^?368860->bool)->bool)
        {(x:real^?368860) | !(a:?368897).
                                (P:?368897->bool) (a:?368897)
                                ==> (Q:?368897->real^?368860->bool)
                                    (a:?368897)
                                    (x:real^?368860)} [1] by StringToTactic "\n    intro_TAC !P Q;\n    case_split Pnonempty | Pempty by fol;\n    suppose ~(P = {});\n      simplify CLOSED_IN Pnonempty CLOSED_IN_FORALL_IN;\n    end;\n    suppose P = {};\n      {x | !a. P a ==> Q a x} = UNIV     [] by set Pempty;\n      simplify - CLOSED_UNIV;\n    end;\n ";
|miz});;

let CLOSED_FORALL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2441:4:CLOSED_FORALL:0" {miz|!(Q:?368982->real^?368948->bool).
    (!(a:?368982).
         (closed:(real^?368948->bool)->bool)
         {(x:real^?368948) | (Q:?368982->real^?368948->bool)
                             (a:?368982)
                             (x:real^?368948)})
    ==> (closed:(real^?368948->bool)->bool)
        {(x:real^?368948) | !(a:?368982).
                                (Q:?368982->real^?368948->bool)
                                (a:?368982)
                                (x:real^?368948)} [1] by StringToTactic "\n    intro_TAC !Q;\n    (!a. T ==> closed {x | Q a x}) ==> closed {x | !a. T ==> Q a x}     [] by simplify CLOSED_FORALL_IN;\n    MP_TAC -;\n    fol;\n ";
|miz});;

let OPEN_CLOSED = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2452:4:OPEN_CLOSED:0" {miz|!(s:real^?369038->bool).
    (open:(real^?369038->bool)->bool) (s:real^?369038->bool) =
    (closed:(real^?369038->bool)->bool)
    ((:real^?369038) DIFF (s:real^?369038->bool)) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN OPEN_IN CLOSED_IN OPEN_IN_CLOSED_IN";
|miz});;

let OPEN_DIFF = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2456:4:OPEN_DIFF:0" {miz|!(s:real^?369061->bool) (t:real^?369061->bool).
    (open:(real^?369061->bool)->bool) (s:real^?369061->bool) /\
    (closed:(real^?369061->bool)->bool) (t:real^?369061->bool)
    ==> (open:(real^?369061->bool)->bool)
        ((s:real^?369061->bool) DIFF (t:real^?369061->bool)) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN OPEN_IN CLOSED_IN OPEN_IN_DIFF";
|miz});;

let CLOSED_DIFF = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2460:4:CLOSED_DIFF:0" {miz|!(s:real^?369083->bool) (t:real^?369083->bool).
    (closed:(real^?369083->bool)->bool) (s:real^?369083->bool) /\
    (open:(real^?369083->bool)->bool) (t:real^?369083->bool)
    ==> (closed:(real^?369083->bool)->bool)
        ((s:real^?369083->bool) DIFF (t:real^?369083->bool)) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN OPEN_IN CLOSED_IN CLOSED_IN_DIFF";
|miz});;

let OPEN_INTERS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2464:4:OPEN_INTERS:0" {miz|!(s:(real^?369110->bool)->bool).
    (FINITE:((real^?369110->bool)->bool)->bool)
    (s:(real^?369110->bool)->bool) /\
    (!(t:real^?369110->bool).
         (t:real^?369110->bool) IN (s:(real^?369110->bool)->bool)
         ==> (open:(real^?369110->bool)->bool) (t:real^?369110->bool))
    ==> (open:(real^?369110->bool)->bool)
        ((INTERS:((real^?369110->bool)->bool)->real^?369110->bool)
        (s:(real^?369110->bool)->bool)) [1] by StepToTactic " fol OPEN_IN OPEN_IN_INTERS INTERS_0 OPEN_UNIV";
|miz});;

let CLOSED_UNIONS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2468:4:CLOSED_UNIONS:0" {miz|!(s:(real^?369136->bool)->bool).
    (FINITE:((real^?369136->bool)->bool)->bool)
    (s:(real^?369136->bool)->bool) /\
    (!(t:real^?369136->bool).
         (t:real^?369136->bool) IN (s:(real^?369136->bool)->bool)
         ==> (closed:(real^?369136->bool)->bool) (t:real^?369136->bool))
    ==> (closed:(real^?369136->bool)->bool)
        ((UNIONS:((real^?369136->bool)->bool)->real^?369136->bool)
        (s:(real^?369136->bool)->bool)) [1] by StepToTactic " fol CLOSED_IN CLOSED_IN_UNIONS";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Open and closed balls and spheres.                                        *)
(* ------------------------------------------------------------------------- *)

let ball = new_definition
  `ball(x,e) = {y | dist(x,y) < e}`;;

let cball = new_definition
  `cball(x,e) = {y | dist(x,y) <= e}`;;

let IN_BALL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2482:4:IN_BALL:0" {miz|!(x:real^?369224) (y:real^?369224) (e:real).
    ((y:real^?369224) IN
     (ball:real^?369224#real->real^?369224->bool)
     ((x:real^?369224),(e:real))) =
    (real_lt:real->real->bool)
    ((distance:real^?369224#real^?369224->real)
    ((x:real^?369224),(y:real^?369224)))
    (e:real) [1] by StepToTactic " rewrite ball IN_ELIM_THM";
|miz});;

let IN_CBALL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2486:4:IN_CBALL:0" {miz|!(x:real^?369259) (y:real^?369259) (e:real).
    ((y:real^?369259) IN
     (cball:real^?369259#real->real^?369259->bool)
     ((x:real^?369259),(e:real))) =
    (real_le:real->real->bool)
    ((distance:real^?369259#real^?369259->real)
    ((x:real^?369259),(y:real^?369259)))
    (e:real) [1] by StepToTactic " rewrite cball IN_ELIM_THM";
|miz});;

let BALL_SUBSET_CBALL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2490:4:BALL_SUBSET_CBALL:0" {miz|!(x:real^?369294) (e:real).
    (ball:real^?369294#real->real^?369294->bool)
    ((x:real^?369294),(e:real)) SUBSET
    (cball:real^?369294#real->real^?369294->bool)
    ((x:real^?369294),(e:real)) [1] by StringToTactic "\n     rewrite IN_BALL IN_CBALL SUBSET;\n     real_arithmetic;\n ";
|miz});;

let OPEN_BALL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2499:4:OPEN_BALL:0" {miz|!(x:real^?369311) (e:real).
    (open:(real^?369311->bool)->bool)
    ((ball:real^?369311#real->real^?369311->bool)
    ((x:real^?369311),(e:real))) [1] by StringToTactic "\n    rewrite open_def ball IN_ELIM_THM;\n    fol DIST_SYM REAL_SUB_LT REAL_LT_SUB_LADD REAL_ADD_SYM REAL_LET_TRANS DIST_TRIANGLE;\n ";
|miz});;

let CENTRE_IN_BALL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2508:4:CENTRE_IN_BALL:0" {miz|!(x:real^?369331) (e:real).
    ((x:real^?369331) IN
     (ball:real^?369331#real->real^?369331->bool)
     ((x:real^?369331),(e:real))) =
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) [1] by StepToTactic " fol IN_BALL DIST_REFL";
|miz});;

let OPEN_CONTAINS_BALL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2512:4:OPEN_CONTAINS_BALL:0" {miz|!(s:real^?369349->bool).
    (open:(real^?369349->bool)->bool) (s:real^?369349->bool) =
    (!(x:real^?369349).
         (x:real^?369349) IN (s:real^?369349->bool)
         ==> (?(e:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (e:real) /\
                  (ball:real^?369349#real->real^?369349->bool)
                  ((x:real^?369349),(e:real)) SUBSET
                  (s:real^?369349->bool))) [1] by StepToTactic " rewrite open_def SUBSET IN_BALL DIST_SYM";
|miz});;

let HALF_CBALL_IN_BALL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2516:4:HALF_CBALL_IN_BALL:0" {miz|parameter x be real^?369425;
!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_div:real->real->real) (e:real)
        ((real_of_num:num->real)2)) /\
        (real_lt:real->real->bool)
        ((real_div:real->real->real) (e:real)
        ((real_of_num:num->real)2))
        (e:real) /\
        (cball:real^?369425#real->real^?369425->bool)
        ((x:real^?369425),
         (real_div:real->real->real) (e:real)
         ((real_of_num:num->real)2)) SUBSET
        (ball:real^?369425#real->real^?369425->bool)
        ((x:real^?369425),(e:real)) [1] by StringToTactic "\n    intro_TAC !e, H1;\n     &0 < e/ &2  /\\   e / &2 < e     [] by real_arithmetic H1;\n     fol - SUBSET IN_CBALL IN_BALL REAL_LET_TRANS;\n ";
|miz});;

let OPEN_IN_CONTAINS_CBALL_LEMMA = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2526:4:OPEN_IN_CONTAINS_CBALL_LEMMA:0" {miz|!(t:real^?369487->bool) (s:real^?369487->bool) (x:real^?369487).
    (x:real^?369487) IN (s:real^?369487->bool)
    ==> (?(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) /\
             (ball:real^?369487#real->real^?369487->bool)
             ((x:real^?369487),(e:real)) INTER
             (t:real^?369487->bool) SUBSET
             (s:real^?369487->bool)) =
        (?(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) /\
             (cball:real^?369487#real->real^?369487->bool)
             ((x:real^?369487),(e:real)) INTER
             (t:real^?369487->bool) SUBSET
             (s:real^?369487->bool)) [1] by StepToTactic " fol BALL_SUBSET_CBALL HALF_CBALL_IN_BALL INTER_TENSOR SUBSET_REFL SUBSET_TRANS";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Basic "localization" results are handy for connectedness.                 *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_OPEN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2536:4:OPEN_IN_OPEN:0" {miz|!(s:real^?369540->bool) (u:real^?369540->bool).
    (open_in:(real^?369540)topology->(real^?369540->bool)->bool)
    ((subtopology:(real^?369540)topology->(real^?369540->bool)->(real^?369540)topology)
     (euclidean:(real^?369540)topology)
    (u:real^?369540->bool))
    (s:real^?369540->bool) =
    (?(t:real^?369540->bool).
         (open:(real^?369540->bool)->bool) (t:real^?369540->bool) /\
         (s:real^?369540->bool) =
         (u:real^?369540->bool) INTER (t:real^?369540->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN OPEN_IN OpenInSubtopology INTER_COMM";
|miz});;

let OPEN_IN_INTER_OPEN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2540:4:OPEN_IN_INTER_OPEN:0" {miz|!(s:real^?369572->bool) (t:real^?369572->bool) (u:real^?369572->bool).
    (open_in:(real^?369572)topology->(real^?369572->bool)->bool)
    ((subtopology:(real^?369572)topology->(real^?369572->bool)->(real^?369572)topology)
     (euclidean:(real^?369572)topology)
    (u:real^?369572->bool))
    (s:real^?369572->bool) /\
    (open:(real^?369572->bool)->bool) (t:real^?369572->bool)
    ==> (open_in:(real^?369572)topology->(real^?369572->bool)->bool)
        ((subtopology:(real^?369572)topology->(real^?369572->bool)->(real^?369572)topology)
         (euclidean:(real^?369572)topology)
        (u:real^?369572->bool))
        ((s:real^?369572->bool) INTER (t:real^?369572->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN OPEN_IN OpenInSubtopologyInterOpen";
|miz});;

let OPEN_IN_OPEN_INTER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2545:4:OPEN_IN_OPEN_INTER:0" {miz|!(u:real^?369595->bool) (s:real^?369595->bool).
    (open:(real^?369595->bool)->bool) (s:real^?369595->bool)
    ==> (open_in:(real^?369595)topology->(real^?369595->bool)->bool)
        ((subtopology:(real^?369595)topology->(real^?369595->bool)->(real^?369595)topology)
         (euclidean:(real^?369595)topology)
        (u:real^?369595->bool))
        ((u:real^?369595->bool) INTER (s:real^?369595->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN OPEN_IN OpenInOpenInter";
|miz});;

let OPEN_OPEN_IN_TRANS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2549:4:OPEN_OPEN_IN_TRANS:0" {miz|!(s:real^?369620->bool) (t:real^?369620->bool).
    (open:(real^?369620->bool)->bool) (s:real^?369620->bool) /\
    (open:(real^?369620->bool)->bool) (t:real^?369620->bool) /\
    (t:real^?369620->bool) SUBSET (s:real^?369620->bool)
    ==> (open_in:(real^?369620)topology->(real^?369620->bool)->bool)
        ((subtopology:(real^?369620)topology->(real^?369620->bool)->(real^?369620)topology)
         (euclidean:(real^?369620)topology)
        (s:real^?369620->bool))
        (t:real^?369620->bool) [1] by StepToTactic " fol OPEN_IN OpenOpenInTrans";
|miz});;

let OPEN_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2554:4:OPEN_SUBSET:0" {miz|!(s:real^?369659->bool) (t:real^?369659->bool).
    (s:real^?369659->bool) SUBSET (t:real^?369659->bool) /\
    (open:(real^?369659->bool)->bool) (s:real^?369659->bool)
    ==> (open_in:(real^?369659)topology->(real^?369659->bool)->bool)
        ((subtopology:(real^?369659)topology->(real^?369659->bool)->(real^?369659)topology)
         (euclidean:(real^?369659)topology)
        (t:real^?369659->bool))
        (s:real^?369659->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN OPEN_IN OpenSubset";
|miz});;

let CLOSED_IN_CLOSED = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2558:4:CLOSED_IN_CLOSED:0" {miz|!(s:real^?369685->bool) (u:real^?369685->bool).
    (closed_in:(real^?369685)topology->(real^?369685->bool)->bool)
    ((subtopology:(real^?369685)topology->(real^?369685->bool)->(real^?369685)topology)
     (euclidean:(real^?369685)topology)
    (u:real^?369685->bool))
    (s:real^?369685->bool) =
    (?(t:real^?369685->bool).
         (closed:(real^?369685->bool)->bool) (t:real^?369685->bool) /\
         (s:real^?369685->bool) =
         (u:real^?369685->bool) INTER (t:real^?369685->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN ClosedInSubtopology INTER_COMM";
|miz});;

let CLOSED_SUBSET_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2563:4:CLOSED_SUBSET_EQ:0" {miz|!(u:real^?369704->bool) (s:real^?369704->bool).
    (closed:(real^?369704->bool)->bool) (s:real^?369704->bool)
    ==> (closed_in:(real^?369704)topology->(real^?369704->bool)->bool)
        ((subtopology:(real^?369704)topology->(real^?369704->bool)->(real^?369704)topology)
         (euclidean:(real^?369704)topology)
        (u:real^?369704->bool))
        (s:real^?369704->bool) =
        ((s:real^?369704->bool) SUBSET (u:real^?369704->bool)) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN ClosedSubsetEq";
|miz});;

let CLOSED_IN_INTER_CLOSED = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2567:4:CLOSED_IN_INTER_CLOSED:0" {miz|!(s:real^?369742->bool) (t:real^?369742->bool) (u:real^?369742->bool).
    (closed_in:(real^?369742)topology->(real^?369742->bool)->bool)
    ((subtopology:(real^?369742)topology->(real^?369742->bool)->(real^?369742)topology)
     (euclidean:(real^?369742)topology)
    (u:real^?369742->bool))
    (s:real^?369742->bool) /\
    (closed:(real^?369742->bool)->bool) (t:real^?369742->bool)
    ==> (closed_in:(real^?369742)topology->(real^?369742->bool)->bool)
        ((subtopology:(real^?369742)topology->(real^?369742->bool)->(real^?369742)topology)
         (euclidean:(real^?369742)topology)
        (u:real^?369742->bool))
        ((s:real^?369742->bool) INTER (t:real^?369742->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN ClosedInInterClosed";
|miz});;

let CLOSED_IN_CLOSED_INTER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2572:4:CLOSED_IN_CLOSED_INTER:0" {miz|!(u:real^?369765->bool) (s:real^?369765->bool).
    (closed:(real^?369765->bool)->bool) (s:real^?369765->bool)
    ==> (closed_in:(real^?369765)topology->(real^?369765->bool)->bool)
        ((subtopology:(real^?369765)topology->(real^?369765->bool)->(real^?369765)topology)
         (euclidean:(real^?369765)topology)
        (u:real^?369765->bool))
        ((u:real^?369765->bool) INTER (s:real^?369765->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN ClosedInClosedInter";
|miz});;

let CLOSED_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2576:4:CLOSED_SUBSET:0" {miz|!(s:real^?369800->bool) (t:real^?369800->bool).
    (s:real^?369800->bool) SUBSET (t:real^?369800->bool) /\
    (closed:(real^?369800->bool)->bool) (s:real^?369800->bool)
    ==> (closed_in:(real^?369800)topology->(real^?369800->bool)->bool)
        ((subtopology:(real^?369800)topology->(real^?369800->bool)->(real^?369800)topology)
         (euclidean:(real^?369800)topology)
        (t:real^?369800->bool))
        (s:real^?369800->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN ClosedSubset";
|miz});;

let OPEN_IN_SUBSET_TRANS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2580:4:OPEN_IN_SUBSET_TRANS:0" {miz|!(s:real^?369839->bool) (t:real^?369839->bool) (u:real^?369839->bool).
    (open_in:(real^?369839)topology->(real^?369839->bool)->bool)
    ((subtopology:(real^?369839)topology->(real^?369839->bool)->(real^?369839)topology)
     (euclidean:(real^?369839)topology)
    (u:real^?369839->bool))
    (s:real^?369839->bool) /\
    (s:real^?369839->bool) SUBSET (t:real^?369839->bool) /\
    (t:real^?369839->bool) SUBSET (u:real^?369839->bool)
    ==> (open_in:(real^?369839)topology->(real^?369839->bool)->bool)
        ((subtopology:(real^?369839)topology->(real^?369839->bool)->(real^?369839)topology)
         (euclidean:(real^?369839)topology)
        (t:real^?369839->bool))
        (s:real^?369839->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN OpenInSubsetTrans";
|miz});;

let CLOSED_IN_SUBSET_TRANS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2585:4:CLOSED_IN_SUBSET_TRANS:0" {miz|!(s:real^?369878->bool) (t:real^?369878->bool) (u:real^?369878->bool).
    (closed_in:(real^?369878)topology->(real^?369878->bool)->bool)
    ((subtopology:(real^?369878)topology->(real^?369878->bool)->(real^?369878)topology)
     (euclidean:(real^?369878)topology)
    (u:real^?369878->bool))
    (s:real^?369878->bool) /\
    (s:real^?369878->bool) SUBSET (t:real^?369878->bool) /\
    (t:real^?369878->bool) SUBSET (u:real^?369878->bool)
    ==> (closed_in:(real^?369878)topology->(real^?369878->bool)->bool)
        ((subtopology:(real^?369878)topology->(real^?369878->bool)->(real^?369878)topology)
         (euclidean:(real^?369878)topology)
        (t:real^?369878->bool))
        (s:real^?369878->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN ClosedInSubsetTrans";
|miz});;

let OPEN_IN_CONTAINS_BALL_LEMMA = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2590:4:OPEN_IN_CONTAINS_BALL_LEMMA:0" {miz|!(t:real^?369906->bool) (s:real^?369906->bool) (x:real^?369906).
    (x:real^?369906) IN (s:real^?369906->bool)
    ==> (?(E:real^?369906->bool).
             (open:(real^?369906->bool)->bool) (E:real^?369906->bool) /\
             (x:real^?369906) IN (E:real^?369906->bool) /\
             (E:real^?369906->bool) INTER (t:real^?369906->bool) SUBSET
             (s:real^?369906->bool)) =
        (?(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) /\
             (ball:real^?369906#real->real^?369906->bool)
             ((x:real^?369906),(e:real)) INTER
             (t:real^?369906->bool) SUBSET
             (s:real^?369906->bool)) [1] by StringToTactic "\n    intro_TAC ! t s x, xs;\n    eq_tac     [Right] by fol CENTRE_IN_BALL OPEN_BALL;\n    intro_TAC H2;\n    consider a such that\n    open a /\\  x IN a /\\  a INTER t SUBSET s     [aExists] by fol H2;\n    consider e such that\n    &0 < e /\\  ball(x,e) SUBSET a     [eExists] by fol - OPEN_CONTAINS_BALL;\n    fol aExists - INTER_SUBSET GSYM SUBSET_INTER SUBSET_TRANS;\n ";
|miz});;

let OPEN_IN_CONTAINS_BALL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2607:4:OPEN_IN_CONTAINS_BALL:0" {miz|!(s:real^?369999->bool) (t:real^?369999->bool).
    (open_in:(real^?369999)topology->(real^?369999->bool)->bool)
    ((subtopology:(real^?369999)topology->(real^?369999->bool)->(real^?369999)topology)
     (euclidean:(real^?369999)topology)
    (t:real^?369999->bool))
    (s:real^?369999->bool) =
    ((s:real^?369999->bool) SUBSET (t:real^?369999->bool) /\
     (!(x:real^?369999).
          (x:real^?369999) IN (s:real^?369999->bool)
          ==> (?(e:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e:real) /\
                   (ball:real^?369999#real->real^?369999->bool)
                   ((x:real^?369999),(e:real)) INTER
                   (t:real^?369999->bool) SUBSET
                   (s:real^?369999->bool)))) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN SubtopologyOpenInSubopen GSYM OPEN_IN GSYM OPEN_IN_CONTAINS_BALL_LEMMA";
|miz});;

let OPEN_IN_CONTAINS_CBALL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2612:4:OPEN_IN_CONTAINS_CBALL:0" {miz|!(s:real^?370054->bool) (t:real^?370054->bool).
    (open_in:(real^?370054)topology->(real^?370054->bool)->bool)
    ((subtopology:(real^?370054)topology->(real^?370054->bool)->(real^?370054)topology)
     (euclidean:(real^?370054)topology)
    (t:real^?370054->bool))
    (s:real^?370054->bool) =
    ((s:real^?370054->bool) SUBSET (t:real^?370054->bool) /\
     (!(x:real^?370054).
          (x:real^?370054) IN (s:real^?370054->bool)
          ==> (?(e:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e:real) /\
                   (cball:real^?370054#real->real^?370054->bool)
                   ((x:real^?370054),(e:real)) INTER
                   (t:real^?370054->bool) SUBSET
                   (s:real^?370054->bool)))) [1] by StepToTactic " fol OPEN_IN_CONTAINS_BALL OPEN_IN_CONTAINS_CBALL_LEMMA";
|miz});;

let open_in = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2617:4:open_in:0" {miz|!(u:real^?370109->bool) (s:real^?370109->bool).
    (open_in:(real^?370109)topology->(real^?370109->bool)->bool)
    ((subtopology:(real^?370109)topology->(real^?370109->bool)->(real^?370109)topology)
     (euclidean:(real^?370109)topology)
    (u:real^?370109->bool))
    (s:real^?370109->bool) =
    ((s:real^?370109->bool) SUBSET (u:real^?370109->bool) /\
     (!(x:real^?370109).
          (x:real^?370109) IN (s:real^?370109->bool)
          ==> (?(e:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e:real) /\
                   (!(x':real^?370109).
                        (x':real^?370109) IN (u:real^?370109->bool) /\
                        (real_lt:real->real->bool)
                        ((distance:real^?370109#real^?370109->real)
                        ((x':real^?370109),(x:real^?370109)))
                        (e:real)
                        ==> (x':real^?370109) IN (s:real^?370109->bool))))) [1] by StepToTactic " rewrite OPEN_IN_CONTAINS_BALL IN_INTER SUBSET IN_BALL CONJ_SYM DIST_SYM";
|miz});;

(* ------------------------------------------------------------------------- *)
(* These "transitivity" results are handy too.                               *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_TRANS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2628:4:OPEN_IN_TRANS:0" {miz|!(s:real^?370197->bool) (t:real^?370197->bool) (u:real^?370197->bool).
    (open_in:(real^?370197)topology->(real^?370197->bool)->bool)
    ((subtopology:(real^?370197)topology->(real^?370197->bool)->(real^?370197)topology)
     (euclidean:(real^?370197)topology)
    (t:real^?370197->bool))
    (s:real^?370197->bool) /\
    (open_in:(real^?370197)topology->(real^?370197->bool)->bool)
    ((subtopology:(real^?370197)topology->(real^?370197->bool)->(real^?370197)topology)
     (euclidean:(real^?370197)topology)
    (u:real^?370197->bool))
    (t:real^?370197->bool)
    ==> (open_in:(real^?370197)topology->(real^?370197->bool)->bool)
        ((subtopology:(real^?370197)topology->(real^?370197->bool)->(real^?370197)topology)
         (euclidean:(real^?370197)topology)
        (u:real^?370197->bool))
        (s:real^?370197->bool) [1] by StringToTactic "\n    intro_TAC !s t u;\n    t SUBSET topspace euclidean  /\\   u SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    fol - OPEN_IN OpenInTrans;\n ";
|miz});;

let OPEN_IN_TRANS_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2640:4:OPEN_IN_TRANS_EQ:0" {miz|!(s:real^?370250->bool) (t:real^?370250->bool).
    (!(u:real^?370250->bool).
         (open_in:(real^?370250)topology->(real^?370250->bool)->bool)
         ((subtopology:(real^?370250)topology->(real^?370250->bool)->(real^?370250)topology)
          (euclidean:(real^?370250)topology)
         (t:real^?370250->bool))
         (u:real^?370250->bool)
         ==> (open_in:(real^?370250)topology->(real^?370250->bool)->bool)
             ((subtopology:(real^?370250)topology->(real^?370250->bool)->(real^?370250)topology)
              (euclidean:(real^?370250)topology)
             (s:real^?370250->bool))
             (t:real^?370250->bool)) =
    (open_in:(real^?370250)topology->(real^?370250->bool)->bool)
    ((subtopology:(real^?370250)topology->(real^?370250->bool)->(real^?370250)topology)
     (euclidean:(real^?370250)topology)
    (s:real^?370250->bool))
    (t:real^?370250->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN OpenInTransEq";
|miz});;

let OPEN_IN_OPEN_TRANS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2646:4:OPEN_IN_OPEN_TRANS:0" {miz|!(u:real^?370274->bool) (s:real^?370274->bool).
    (open_in:(real^?370274)topology->(real^?370274->bool)->bool)
    ((subtopology:(real^?370274)topology->(real^?370274->bool)->(real^?370274)topology)
     (euclidean:(real^?370274)topology)
    (u:real^?370274->bool))
    (s:real^?370274->bool) /\
    (open:(real^?370274->bool)->bool) (u:real^?370274->bool)
    ==> (open:(real^?370274->bool)->bool) (s:real^?370274->bool) [1] by StringToTactic "\n    intro_TAC !u s, H1;\n    u SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    fol - H1 OPEN_IN OpenInOpenTrans;\n ";
|miz});;

let CLOSED_IN_TRANS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2656:4:CLOSED_IN_TRANS:0" {miz|!(s:real^?370319->bool) (t:real^?370319->bool) (u:real^?370319->bool).
    (closed_in:(real^?370319)topology->(real^?370319->bool)->bool)
    ((subtopology:(real^?370319)topology->(real^?370319->bool)->(real^?370319)topology)
     (euclidean:(real^?370319)topology)
    (t:real^?370319->bool))
    (s:real^?370319->bool) /\
    (closed_in:(real^?370319)topology->(real^?370319->bool)->bool)
    ((subtopology:(real^?370319)topology->(real^?370319->bool)->(real^?370319)topology)
     (euclidean:(real^?370319)topology)
    (u:real^?370319->bool))
    (t:real^?370319->bool)
    ==> (closed_in:(real^?370319)topology->(real^?370319->bool)->bool)
        ((subtopology:(real^?370319)topology->(real^?370319->bool)->(real^?370319)topology)
         (euclidean:(real^?370319)topology)
        (u:real^?370319->bool))
        (s:real^?370319->bool) [1] by StringToTactic "\n    intro_TAC !s t u;\n    t SUBSET topspace euclidean /\\  u SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    fol - ClosedInSubtopologyTrans;\n ";
|miz});;

let CLOSED_IN_TRANS_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2668:4:CLOSED_IN_TRANS_EQ:0" {miz|!(s:real^?370372->bool) (t:real^?370372->bool).
    (!(u:real^?370372->bool).
         (closed_in:(real^?370372)topology->(real^?370372->bool)->bool)
         ((subtopology:(real^?370372)topology->(real^?370372->bool)->(real^?370372)topology)
          (euclidean:(real^?370372)topology)
         (t:real^?370372->bool))
         (u:real^?370372->bool)
         ==> (closed_in:(real^?370372)topology->(real^?370372->bool)->bool)
             ((subtopology:(real^?370372)topology->(real^?370372->bool)->(real^?370372)topology)
              (euclidean:(real^?370372)topology)
             (s:real^?370372->bool))
             (t:real^?370372->bool)) =
    (closed_in:(real^?370372)topology->(real^?370372->bool)->bool)
    ((subtopology:(real^?370372)topology->(real^?370372->bool)->(real^?370372)topology)
     (euclidean:(real^?370372)topology)
    (s:real^?370372->bool))
    (t:real^?370372->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN ClosedInSubtopologyTransEq";
|miz});;

let CLOSED_IN_CLOSED_TRANS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2674:4:CLOSED_IN_CLOSED_TRANS:0" {miz|!(s:real^?370396->bool) (u:real^?370396->bool).
    (closed_in:(real^?370396)topology->(real^?370396->bool)->bool)
    ((subtopology:(real^?370396)topology->(real^?370396->bool)->(real^?370396)topology)
     (euclidean:(real^?370396)topology)
    (u:real^?370396->bool))
    (s:real^?370396->bool) /\
    (closed:(real^?370396->bool)->bool) (u:real^?370396->bool)
    ==> (closed:(real^?370396->bool)->bool) (s:real^?370396->bool) [1] by StringToTactic "\n    intro_TAC !u s;\n    u SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    fol - CLOSED_IN ClosedInClosedTrans;\n ";
|miz});;

let OPEN_IN_SUBTOPOLOGY_INTER_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2684:4:OPEN_IN_SUBTOPOLOGY_INTER_SUBSET:0" {miz|!(s:real^?370440->bool) (u:real^?370440->bool) (v:real^?370440->bool).
    (open_in:(real^?370440)topology->(real^?370440->bool)->bool)
    ((subtopology:(real^?370440)topology->(real^?370440->bool)->(real^?370440)topology)
     (euclidean:(real^?370440)topology)
    (u:real^?370440->bool))
    ((u:real^?370440->bool) INTER (s:real^?370440->bool)) /\
    (v:real^?370440->bool) SUBSET (u:real^?370440->bool)
    ==> (open_in:(real^?370440)topology->(real^?370440->bool)->bool)
        ((subtopology:(real^?370440)topology->(real^?370440->bool)->(real^?370440)topology)
         (euclidean:(real^?370440)topology)
        (v:real^?370440->bool))
        ((v:real^?370440->bool) INTER (s:real^?370440->bool)) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN OpenInSubtopologyInterSubset";
|miz});;

let OPEN_IN_OPEN_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2689:4:OPEN_IN_OPEN_EQ:0" {miz|!(s:real^?370469->bool) (t:real^?370469->bool).
    (open:(real^?370469->bool)->bool) (s:real^?370469->bool)
    ==> (open_in:(real^?370469)topology->(real^?370469->bool)->bool)
        ((subtopology:(real^?370469)topology->(real^?370469->bool)->(real^?370469)topology)
         (euclidean:(real^?370469)topology)
        (s:real^?370469->bool))
        (t:real^?370469->bool) =
        ((open:(real^?370469->bool)->bool) (t:real^?370469->bool) /\
         (t:real^?370469->bool) SUBSET (s:real^?370469->bool)) [1] by StepToTactic " fol OPEN_IN SUBSET_UNIV TOPSPACE_EUCLIDEAN OpenInOpenEq";
|miz});;

let CLOSED_IN_CLOSED_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2693:4:CLOSED_IN_CLOSED_EQ:0" {miz|!(s:real^?370498->bool) (t:real^?370498->bool).
    (closed:(real^?370498->bool)->bool) (s:real^?370498->bool)
    ==> (closed_in:(real^?370498)topology->(real^?370498->bool)->bool)
        ((subtopology:(real^?370498)topology->(real^?370498->bool)->(real^?370498)topology)
         (euclidean:(real^?370498)topology)
        (s:real^?370498->bool))
        (t:real^?370498->bool) =
        ((closed:(real^?370498->bool)->bool) (t:real^?370498->bool) /\
         (t:real^?370498->bool) SUBSET (s:real^?370498->bool)) [1] by StepToTactic " fol CLOSED_IN SUBSET_UNIV TOPSPACE_EUCLIDEAN ClosedInClosedEq";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Also some invariance theorems for relative topology.                      *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_INJECTIVE_LINEAR_IMAGE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2702:4:OPEN_IN_INJECTIVE_LINEAR_IMAGE:0" {miz|!(f:real^?370563->real^?370521) (s:real^?370563->bool) (t:real^?370563->bool).
    (linear:(real^?370563->real^?370521)->bool)
    (f:real^?370563->real^?370521) /\
    (!(x:real^?370563) (y:real^?370563).
         (f:real^?370563->real^?370521) (x:real^?370563) =
         (f:real^?370563->real^?370521) (y:real^?370563)
         ==> (x:real^?370563) = (y:real^?370563))
    ==> (open_in:(real^?370521)topology->(real^?370521->bool)->bool)
        ((subtopology:(real^?370521)topology->(real^?370521->bool)->(real^?370521)topology)
         (euclidean:(real^?370521)topology)
        ((IMAGE:(real^?370563->real^?370521)->(real^?370563->bool)->real^?370521->bool)
         (f:real^?370563->real^?370521)
        (t:real^?370563->bool)))
        ((IMAGE:(real^?370563->real^?370521)->(real^?370563->bool)->real^?370521->bool)
         (f:real^?370563->real^?370521)
        (s:real^?370563->bool)) =
        (open_in:(real^?370563)topology->(real^?370563->bool)->bool)
        ((subtopology:(real^?370563)topology->(real^?370563->bool)->(real^?370563)topology)
         (euclidean:(real^?370563)topology)
        (t:real^?370563->bool))
        (s:real^?370563->bool) [1] by StringToTactic "\n    rewrite open_in FORALL_IN_IMAGE IMP_CONJ SUBSET;\n    intro_TAC !f s t, H1, H2;\n    !x s. f x IN IMAGE f s <=> x IN s     [fInjMap] by set H2;\n    rewrite -;\n    !x y. f x - f y = f (x - y)     [fSubLinear] by fol H1 LINEAR_SUB;\n    consider B1 such that\n    &0 < B1  /\\   !x. norm (f x) <= B1 * norm x     [B1exists] by fol H1 LINEAR_BOUNDED_POS;\n    consider B2 such that\n    &0 < B2  /\\   !x. norm x * B2 <= norm (f x)     [B2exists] by fol H1 H2 LINEAR_INJECTIVE_BOUNDED_BELOW_POS;\n    AP_TERM_TAC;\n    eq_tac     [Left]\n    proof\n      intro_TAC H3, !x, xs;\n      consider e such that\n      &0 < e  /\\   !x'. x' IN t ==> dist (f x',f x) < e ==> x' IN s     [eExists] by fol H3 xs;\n      exists_TAC e / B1;\n      simplify REAL_LT_DIV eExists B1exists;\n      intro_TAC !x', x't;\n      !x. norm(f x) <= B1 * norm(x)  /\\  norm(x) * B1 < e  ==>  norm(f x) < e     [normB1] by real_arithmetic;\n      simplify fSubLinear B1exists H3 eExists x't normB1 dist REAL_LT_RDIV_EQ;\n    qed;\n    intro_TAC H3, !x, xs;\n    consider e such that\n    &0 < e  /\\   !x'. x' IN t ==> dist (x',x) < e ==> x' IN s     [eExists] by fol H3 xs;\n    exists_TAC e * B2;\n    simplify REAL_LT_MUL eExists B2exists;\n    intro_TAC !x', x't;\n    !x. norm x <= norm (f x) / B2 /\\  norm(f x) / B2 < e  ==>  norm x < e     [normB2] by real_arithmetic;\n    simplify fSubLinear B2exists H3 eExists x't normB2 dist REAL_LE_RDIV_EQ REAL_LT_LDIV_EQ;\n ";
|miz});;

add_linear_invariants [OPEN_IN_INJECTIVE_LINEAR_IMAGE];;

let CLOSED_IN_INJECTIVE_LINEAR_IMAGE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2742:4:CLOSED_IN_INJECTIVE_LINEAR_IMAGE:0" {miz|!(f:real^?370907->real^?370865) (s:real^?370907->bool) (t:real^?370907->bool).
    (linear:(real^?370907->real^?370865)->bool)
    (f:real^?370907->real^?370865) /\
    (!(x:real^?370907) (y:real^?370907).
         (f:real^?370907->real^?370865) (x:real^?370907) =
         (f:real^?370907->real^?370865) (y:real^?370907)
         ==> (x:real^?370907) = (y:real^?370907))
    ==> (closed_in:(real^?370865)topology->(real^?370865->bool)->bool)
        ((subtopology:(real^?370865)topology->(real^?370865->bool)->(real^?370865)topology)
         (euclidean:(real^?370865)topology)
        ((IMAGE:(real^?370907->real^?370865)->(real^?370907->bool)->real^?370865->bool)
         (f:real^?370907->real^?370865)
        (t:real^?370907->bool)))
        ((IMAGE:(real^?370907->real^?370865)->(real^?370907->bool)->real^?370865->bool)
         (f:real^?370907->real^?370865)
        (s:real^?370907->bool)) =
        (closed_in:(real^?370907)topology->(real^?370907->bool)->bool)
        ((subtopology:(real^?370907)topology->(real^?370907->bool)->(real^?370907)topology)
         (euclidean:(real^?370907)topology)
        (t:real^?370907->bool))
        (s:real^?370907->bool) [1] by StringToTactic "\n    rewrite closed_in TOPSPACE_EUCLIDEAN_SUBTOPOLOGY;\n    GEOM_TRANSFORM_TAC[];\n ";
|miz});;

add_linear_invariants [CLOSED_IN_INJECTIVE_LINEAR_IMAGE];;

(* ------------------------------------------------------------------------- *)
(* Subspace topology results only proved for Euclidean space.                *)
(* ------------------------------------------------------------------------- *)

(* ISTOPLOGY_SUBTOPOLOGY can not be proved, as the definition of topology    *)
(* there is different from the one here.                                     *)

let OPEN_IN_SUBTOPOLOGY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2762:4:OPEN_IN_SUBTOPOLOGY:0" {miz|!(u:real^?370925->bool) (s:real^?370925->bool).
    (open_in:(real^?370925)topology->(real^?370925->bool)->bool)
    ((subtopology:(real^?370925)topology->(real^?370925->bool)->(real^?370925)topology)
     (euclidean:(real^?370925)topology)
    (u:real^?370925->bool))
    (s:real^?370925->bool) =
    (?(t:real^?370925->bool).
         (open_in:(real^?370925)topology->(real^?370925->bool)->bool)
         (euclidean:(real^?370925)topology)
         (t:real^?370925->bool) /\
         (s:real^?370925->bool) =
         (t:real^?370925->bool) INTER (u:real^?370925->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN OpenInSubtopology";
|miz});;

let TOPSPACE_SUBTOPOLOGY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2767:4:TOPSPACE_SUBTOPOLOGY:0" {miz|!(u:real^?370961->bool).
    (topspace:(real^?370961)topology->real^?370961->bool)
    ((subtopology:(real^?370961)topology->(real^?370961->bool)->(real^?370961)topology)
     (euclidean:(real^?370961)topology)
    (u:real^?370961->bool)) =
    (topspace:(real^?370961)topology->real^?370961->bool)
    (euclidean:(real^?370961)topology) INTER
    (u:real^?370961->bool) [1] by StringToTactic "\n    intro_TAC !u;\n    u SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    fol - TopspaceSubtopology INTER_COMM SUBSET_INTER_ABSORPTION;\n ";
|miz});;

let CLOSED_IN_SUBTOPOLOGY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2777:4:CLOSED_IN_SUBTOPOLOGY:0" {miz|!(u:real^?370986->bool) (s:real^?370986->bool).
    (closed_in:(real^?370986)topology->(real^?370986->bool)->bool)
    ((subtopology:(real^?370986)topology->(real^?370986->bool)->(real^?370986)topology)
     (euclidean:(real^?370986)topology)
    (u:real^?370986->bool))
    (s:real^?370986->bool) =
    (?(t:real^?370986->bool).
         (closed_in:(real^?370986)topology->(real^?370986->bool)->bool)
         (euclidean:(real^?370986)topology)
         (t:real^?370986->bool) /\
         (s:real^?370986->bool) =
         (t:real^?370986->bool) INTER (u:real^?370986->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closed_in ClosedInSubtopology";
|miz});;

let OPEN_IN_SUBTOPOLOGY_REFL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2782:4:OPEN_IN_SUBTOPOLOGY_REFL:0" {miz|!(u:real^?371022->bool).
    (open_in:(real^?371022)topology->(real^?371022->bool)->bool)
    ((subtopology:(real^?371022)topology->(real^?371022->bool)->(real^?371022)topology)
     (euclidean:(real^?371022)topology)
    (u:real^?371022->bool))
    (u:real^?371022->bool) =
    ((u:real^?371022->bool) SUBSET
     (topspace:(real^?371022)topology->real^?371022->bool)
     (euclidean:(real^?371022)topology)) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN OPEN_IN_REFL";
|miz});;

let CLOSED_IN_SUBTOPOLOGY_REFL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2786:4:CLOSED_IN_SUBTOPOLOGY_REFL:0" {miz|!(u:real^?371042->bool).
    (closed_in:(real^?371042)topology->(real^?371042->bool)->bool)
    ((subtopology:(real^?371042)topology->(real^?371042->bool)->(real^?371042)topology)
     (euclidean:(real^?371042)topology)
    (u:real^?371042->bool))
    (u:real^?371042->bool) =
    ((u:real^?371042->bool) SUBSET
     (topspace:(real^?371042)topology->real^?371042->bool)
     (euclidean:(real^?371042)topology)) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN_REFL";
|miz});;

let SUBTOPOLOGY_UNIV = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2790:4:SUBTOPOLOGY_UNIV:0" {miz|(subtopology:(real^?371052)topology->(real^?371052->bool)->(real^?371052)topology)
(euclidean:(real^?371052)topology)
(:real^?371052) =
(euclidean:(real^?371052)topology) [1] by StringToTactic "\n    rewrite GSYM Topology_Eq;\n    conj_tac     [Left] by fol TOPSPACE_EUCLIDEAN TOPSPACE_EUCLIDEAN_SUBTOPOLOGY;\n    rewrite GSYM OPEN_IN OPEN_IN_OPEN INTER_UNIV;\n    fol;\n ";
|miz});;

let SUBTOPOLOGY_SUPERSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2801:4:SUBTOPOLOGY_SUPERSET:0" {miz|!(s:real^?371073->bool).
    (topspace:(real^?371073)topology->real^?371073->bool)
    (euclidean:(real^?371073)topology) SUBSET
    (s:real^?371073->bool)
    ==> (subtopology:(real^?371073)topology->(real^?371073->bool)->(real^?371073)topology)
        (euclidean:(real^?371073)topology)
        (s:real^?371073->bool) =
        (euclidean:(real^?371073)topology) [1] by StepToTactic " simplify TOPSPACE_EUCLIDEAN UNIV_SUBSET SUBTOPOLOGY_UNIV";
|miz});;

let OPEN_IN_IMP_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2805:4:OPEN_IN_IMP_SUBSET:0" {miz|!(s:real^?371091->bool) (t:real^?371091->bool).
    (open_in:(real^?371091)topology->(real^?371091->bool)->bool)
    ((subtopology:(real^?371091)topology->(real^?371091->bool)->(real^?371091)topology)
     (euclidean:(real^?371091)topology)
    (s:real^?371091->bool))
    (t:real^?371091->bool)
    ==> (t:real^?371091->bool) SUBSET (s:real^?371091->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN OpenInImpSubset";
|miz});;

let CLOSED_IN_IMP_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2809:4:CLOSED_IN_IMP_SUBSET:0" {miz|!(s:real^?371112->bool) (t:real^?371112->bool).
    (closed_in:(real^?371112)topology->(real^?371112->bool)->bool)
    ((subtopology:(real^?371112)topology->(real^?371112->bool)->(real^?371112)topology)
     (euclidean:(real^?371112)topology)
    (s:real^?371112->bool))
    (t:real^?371112->bool)
    ==> (t:real^?371112->bool) SUBSET (s:real^?371112->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN ClosedInImpSubset";
|miz});;

let OPEN_IN_SUBTOPOLOGY_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2813:4:OPEN_IN_SUBTOPOLOGY_UNION:0" {miz|!(s:real^?371153->bool) (t:real^?371153->bool) (u:real^?371153->bool).
    (open_in:(real^?371153)topology->(real^?371153->bool)->bool)
    ((subtopology:(real^?371153)topology->(real^?371153->bool)->(real^?371153)topology)
     (euclidean:(real^?371153)topology)
    (t:real^?371153->bool))
    (s:real^?371153->bool) /\
    (open_in:(real^?371153)topology->(real^?371153->bool)->bool)
    ((subtopology:(real^?371153)topology->(real^?371153->bool)->(real^?371153)topology)
     (euclidean:(real^?371153)topology)
    (u:real^?371153->bool))
    (s:real^?371153->bool)
    ==> (open_in:(real^?371153)topology->(real^?371153->bool)->bool)
        ((subtopology:(real^?371153)topology->(real^?371153->bool)->(real^?371153)topology)
         (euclidean:(real^?371153)topology)
        ((t:real^?371153->bool) UNION (u:real^?371153->bool)))
        (s:real^?371153->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN OpenInSubtopologyUnion";
|miz});;

let CLOSED_IN_SUBTOPOLOGY_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2819:4:CLOSED_IN_SUBTOPOLOGY_UNION:0" {miz|!(s:real^?371194->bool) (t:real^?371194->bool) (u:real^?371194->bool).
    (closed_in:(real^?371194)topology->(real^?371194->bool)->bool)
    ((subtopology:(real^?371194)topology->(real^?371194->bool)->(real^?371194)topology)
     (euclidean:(real^?371194)topology)
    (t:real^?371194->bool))
    (s:real^?371194->bool) /\
    (closed_in:(real^?371194)topology->(real^?371194->bool)->bool)
    ((subtopology:(real^?371194)topology->(real^?371194->bool)->(real^?371194)topology)
     (euclidean:(real^?371194)topology)
    (u:real^?371194->bool))
    (s:real^?371194->bool)
    ==> (closed_in:(real^?371194)topology->(real^?371194->bool)->bool)
        ((subtopology:(real^?371194)topology->(real^?371194->bool)->(real^?371194)topology)
         (euclidean:(real^?371194)topology)
        ((t:real^?371194->bool) UNION (u:real^?371194->bool)))
        (s:real^?371194->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN ClosedInSubtopologyUnion";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Connectedness.                                                            *)
(* ------------------------------------------------------------------------- *)

let connected_DEF = NewDefinition `;
  connected s  ⇔  Connected (subtopology euclidean s)`;;

let connected = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2832:4:connected:0" {miz|!(s:real^?371233->bool).
    (connected:(real^?371233->bool)->bool) (s:real^?371233->bool) =
    ~(?(e1:real^?371233->bool) (e2:real^?371233->bool).
          (open:(real^?371233->bool)->bool) (e1:real^?371233->bool) /\
          (open:(real^?371233->bool)->bool) (e2:real^?371233->bool) /\
          (s:real^?371233->bool) SUBSET
          (e1:real^?371233->bool) UNION (e2:real^?371233->bool) /\
          (e1:real^?371233->bool) INTER
          (e2:real^?371233->bool) INTER
          (s:real^?371233->bool) =
          {} /\
          ~((e1:real^?371233->bool) INTER (s:real^?371233->bool) = {}) /\
          ~((e2:real^?371233->bool) INTER (s:real^?371233->bool) = {})) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN connected_DEF OPEN_IN ConnectedSubtopology";
|miz});;

let CONNECTED_CLOSED = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2838:4:CONNECTED_CLOSED:0" {miz|!(s:real^?371297->bool).
    (connected:(real^?371297->bool)->bool) (s:real^?371297->bool) =
    ~(?(e1:real^?371297->bool) (e2:real^?371297->bool).
          (closed:(real^?371297->bool)->bool) (e1:real^?371297->bool) /\
          (closed:(real^?371297->bool)->bool) (e2:real^?371297->bool) /\
          (s:real^?371297->bool) SUBSET
          (e1:real^?371297->bool) UNION (e2:real^?371297->bool) /\
          (e1:real^?371297->bool) INTER
          (e2:real^?371297->bool) INTER
          (s:real^?371297->bool) =
          {} /\
          ~((e1:real^?371297->bool) INTER (s:real^?371297->bool) = {}) /\
          ~((e2:real^?371297->bool) INTER (s:real^?371297->bool) = {})) [1] by StepToTactic " simplify connected_DEF CLOSED_IN SUBSET_UNIV TOPSPACE_EUCLIDEAN connected_DEF CLOSED_IN ConnectedClosedSubtopology";
|miz});;

let CONNECTED_OPEN_IN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2844:4:CONNECTED_OPEN_IN:0" {miz|!(s:real^?371344->bool).
    (connected:(real^?371344->bool)->bool) (s:real^?371344->bool) =
    ~(?(e1:real^?371344->bool) (e2:real^?371344->bool).
          (open_in:(real^?371344)topology->(real^?371344->bool)->bool)
          ((subtopology:(real^?371344)topology->(real^?371344->bool)->(real^?371344)topology)
           (euclidean:(real^?371344)topology)
          (s:real^?371344->bool))
          (e1:real^?371344->bool) /\
          (open_in:(real^?371344)topology->(real^?371344->bool)->bool)
          ((subtopology:(real^?371344)topology->(real^?371344->bool)->(real^?371344)topology)
           (euclidean:(real^?371344)topology)
          (s:real^?371344->bool))
          (e2:real^?371344->bool) /\
          (s:real^?371344->bool) SUBSET
          (e1:real^?371344->bool) UNION (e2:real^?371344->bool) /\
          (e1:real^?371344->bool) INTER (e2:real^?371344->bool) = {} /\
          ~((e1:real^?371344->bool) = {}) /\
          ~((e2:real^?371344->bool) = {})) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN connected_DEF OPEN_IN ConnectedOpenIn";
|miz});;

let CONNECTED_OPEN_IN_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2851:4:CONNECTED_OPEN_IN_EQ:0" {miz|!(s:real^?371409->bool).
    (connected:(real^?371409->bool)->bool) (s:real^?371409->bool) =
    ~(?(e1:real^?371409->bool) (e2:real^?371409->bool).
          (open_in:(real^?371409)topology->(real^?371409->bool)->bool)
          ((subtopology:(real^?371409)topology->(real^?371409->bool)->(real^?371409)topology)
           (euclidean:(real^?371409)topology)
          (s:real^?371409->bool))
          (e1:real^?371409->bool) /\
          (open_in:(real^?371409)topology->(real^?371409->bool)->bool)
          ((subtopology:(real^?371409)topology->(real^?371409->bool)->(real^?371409)topology)
           (euclidean:(real^?371409)topology)
          (s:real^?371409->bool))
          (e2:real^?371409->bool) /\
          (e1:real^?371409->bool) UNION (e2:real^?371409->bool) =
          (s:real^?371409->bool) /\
          (e1:real^?371409->bool) INTER (e2:real^?371409->bool) = {} /\
          ~((e1:real^?371409->bool) = {}) /\
          ~((e2:real^?371409->bool) = {})) [1] by StepToTactic " simplify connected_DEF Connected_DEF SUBSET_UNIV TOPSPACE_EUCLIDEAN TopspaceSubtopology EQ_SYM_EQ";
|miz});;

let CONNECTED_CLOSED_IN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2859:4:CONNECTED_CLOSED_IN:0" {miz|!(s:real^?371474->bool).
    (connected:(real^?371474->bool)->bool) (s:real^?371474->bool) =
    ~(?(e1:real^?371474->bool) (e2:real^?371474->bool).
          (closed_in:(real^?371474)topology->(real^?371474->bool)->bool)
          ((subtopology:(real^?371474)topology->(real^?371474->bool)->(real^?371474)topology)
           (euclidean:(real^?371474)topology)
          (s:real^?371474->bool))
          (e1:real^?371474->bool) /\
          (closed_in:(real^?371474)topology->(real^?371474->bool)->bool)
          ((subtopology:(real^?371474)topology->(real^?371474->bool)->(real^?371474)topology)
           (euclidean:(real^?371474)topology)
          (s:real^?371474->bool))
          (e2:real^?371474->bool) /\
          (s:real^?371474->bool) SUBSET
          (e1:real^?371474->bool) UNION (e2:real^?371474->bool) /\
          (e1:real^?371474->bool) INTER (e2:real^?371474->bool) = {} /\
          ~((e1:real^?371474->bool) = {}) /\
          ~((e2:real^?371474->bool) = {})) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN connected_DEF CLOSED_IN ConnectedClosedIn";
|miz});;

let CONNECTED_CLOSED_IN_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2866:4:CONNECTED_CLOSED_IN_EQ:0" {miz|!(s:real^?371539->bool).
    (connected:(real^?371539->bool)->bool) (s:real^?371539->bool) =
    ~(?(e1:real^?371539->bool) (e2:real^?371539->bool).
          (closed_in:(real^?371539)topology->(real^?371539->bool)->bool)
          ((subtopology:(real^?371539)topology->(real^?371539->bool)->(real^?371539)topology)
           (euclidean:(real^?371539)topology)
          (s:real^?371539->bool))
          (e1:real^?371539->bool) /\
          (closed_in:(real^?371539)topology->(real^?371539->bool)->bool)
          ((subtopology:(real^?371539)topology->(real^?371539->bool)->(real^?371539)topology)
           (euclidean:(real^?371539)topology)
          (s:real^?371539->bool))
          (e2:real^?371539->bool) /\
          (e1:real^?371539->bool) UNION (e2:real^?371539->bool) =
          (s:real^?371539->bool) /\
          (e1:real^?371539->bool) INTER (e2:real^?371539->bool) = {} /\
          ~((e1:real^?371539->bool) = {}) /\
          ~((e2:real^?371539->bool) = {})) [1] by StepToTactic " simplify connected_DEF ConnectedClosed SUBSET_UNIV TOPSPACE_EUCLIDEAN TopspaceSubtopology EQ_SYM_EQ";
|miz});;

let CONNECTED_CLOPEN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2873:4:CONNECTED_CLOPEN:0" {miz|!(s:real^?371604->bool).
    (connected:(real^?371604->bool)->bool) (s:real^?371604->bool) =
    (!(t:real^?371604->bool).
         (open_in:(real^?371604)topology->(real^?371604->bool)->bool)
         ((subtopology:(real^?371604)topology->(real^?371604->bool)->(real^?371604)topology)
          (euclidean:(real^?371604)topology)
         (s:real^?371604->bool))
         (t:real^?371604->bool) /\
         (closed_in:(real^?371604)topology->(real^?371604->bool)->bool)
         ((subtopology:(real^?371604)topology->(real^?371604->bool)->(real^?371604)topology)
          (euclidean:(real^?371604)topology)
         (s:real^?371604->bool))
         (t:real^?371604->bool)
         ==> (t:real^?371604->bool) = {} \/
             (t:real^?371604->bool) = (s:real^?371604->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN connected_DEF ConnectedClopen TopspaceSubtopology";
|miz});;

let CONNECTED_CLOSED_SET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2879:4:CONNECTED_CLOSED_SET:0" {miz|!(s:real^?371644->bool).
    (closed:(real^?371644->bool)->bool) (s:real^?371644->bool)
    ==> (connected:(real^?371644->bool)->bool) (s:real^?371644->bool) =
        ~(?(e1:real^?371644->bool) (e2:real^?371644->bool).
              (closed:(real^?371644->bool)->bool)
              (e1:real^?371644->bool) /\
              (closed:(real^?371644->bool)->bool)
              (e2:real^?371644->bool) /\
              ~((e1:real^?371644->bool) = {}) /\
              ~((e2:real^?371644->bool) = {}) /\
              (e1:real^?371644->bool) UNION (e2:real^?371644->bool) =
              (s:real^?371644->bool) /\
              (e1:real^?371644->bool) INTER (e2:real^?371644->bool) =
              {}) [1] by StepToTactic " simplify connected_DEF CLOSED_IN  closed_in ConnectedClosedSet";
|miz});;

let CONNECTED_OPEN_SET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2886:4:CONNECTED_OPEN_SET:0" {miz|!(s:real^?371703->bool).
    (open:(real^?371703->bool)->bool) (s:real^?371703->bool)
    ==> (connected:(real^?371703->bool)->bool) (s:real^?371703->bool) =
        ~(?(e1:real^?371703->bool) (e2:real^?371703->bool).
              (open:(real^?371703->bool)->bool) (e1:real^?371703->bool) /\
              (open:(real^?371703->bool)->bool) (e2:real^?371703->bool) /\
              ~((e1:real^?371703->bool) = {}) /\
              ~((e2:real^?371703->bool) = {}) /\
              (e1:real^?371703->bool) UNION (e2:real^?371703->bool) =
              (s:real^?371703->bool) /\
              (e1:real^?371703->bool) INTER (e2:real^?371703->bool) =
              {}) [1] by StepToTactic " simplify connected_DEF OPEN_IN ConnectedOpenSet";
|miz});;

let CONNECTED_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2893:4:CONNECTED_EMPTY:0" {miz|(connected:(real^?371756->bool)->bool) {} [1] by StepToTactic " rewrite connected_DEF ConnectedEmpty";
|miz});;

let CONNECTED_SING = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2897:4:CONNECTED_SING:0" {miz|!(a:real^?371764).
    (connected:(real^?371764->bool)->bool) {(a:real^?371764)} [1] by StringToTactic "\n    intro_TAC !a;\n    a IN topspace euclidean     [] by fol IN_UNIV TOPSPACE_EUCLIDEAN;\n    fol - ConnectedSing connected_DEF;\n ";
|miz});;

let CONNECTED_UNIONS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2907:4:CONNECTED_UNIONS:0" {miz|!(P:(real^?371795->bool)->bool).
    (!(s:real^?371795->bool).
         (s:real^?371795->bool) IN (P:(real^?371795->bool)->bool)
         ==> (connected:(real^?371795->bool)->bool)
             (s:real^?371795->bool)) /\
    ~((INTERS:((real^?371795->bool)->bool)->real^?371795->bool)
      (P:(real^?371795->bool)->bool) =
      {})
    ==> (connected:(real^?371795->bool)->bool)
        ((UNIONS:((real^?371795->bool)->bool)->real^?371795->bool)
        (P:(real^?371795->bool)->bool)) [1] by StringToTactic "\n    intro_TAC !P;\n    !s. s IN P ==> s SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    fol - connected_DEF ConnectedUnions;\n ";
|miz});;

let CONNECTED_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2918:4:CONNECTED_UNION:0" {miz|!(s:real^?371841->bool) (t:real^?371841->bool).
    (connected:(real^?371841->bool)->bool) (s:real^?371841->bool) /\
    (connected:(real^?371841->bool)->bool) (t:real^?371841->bool) /\
    ~((s:real^?371841->bool) INTER (t:real^?371841->bool) = {})
    ==> (connected:(real^?371841->bool)->bool)
        ((s:real^?371841->bool) UNION (t:real^?371841->bool)) [1] by StringToTactic "\n    intro_TAC !s t;\n    s SUBSET topspace euclidean  /\\   t SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    fol - connected_DEF ConnectedUnion;\n ";
|miz});;

let CONNECTED_DIFF_OPEN_FROM_CLOSED = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2929:4:CONNECTED_DIFF_OPEN_FROM_CLOSED:0" {miz|!(s:real^?371913->bool) (t:real^?371913->bool) (u:real^?371913->bool).
    (s:real^?371913->bool) SUBSET (t:real^?371913->bool) /\
    (t:real^?371913->bool) SUBSET (u:real^?371913->bool) /\
    (open:(real^?371913->bool)->bool) (s:real^?371913->bool) /\
    (closed:(real^?371913->bool)->bool) (t:real^?371913->bool) /\
    (connected:(real^?371913->bool)->bool) (u:real^?371913->bool) /\
    (connected:(real^?371913->bool)->bool)
    ((t:real^?371913->bool) DIFF (s:real^?371913->bool))
    ==> (connected:(real^?371913->bool)->bool)
        ((u:real^?371913->bool) DIFF (s:real^?371913->bool)) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN connected_DEF OPEN_IN CLOSED_IN ConnectedDiffOpenFromClosed";
|miz});;

let CONNECTED_DISJOINT_UNIONS_OPEN_UNIQUE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2935:4:CONNECTED_DISJOINT_UNIONS_OPEN_UNIQUE:0" {miz|!(f:(real^?371982->bool)->bool) (f':(real^?371982->bool)->bool).
    (pairwise:((real^?371982->bool)->(real^?371982->bool)->bool)->((real^?371982->bool)->bool)->bool)
    (DISJOINT:(real^?371982->bool)->(real^?371982->bool)->bool)
    (f:(real^?371982->bool)->bool) /\
    (pairwise:((real^?371982->bool)->(real^?371982->bool)->bool)->((real^?371982->bool)->bool)->bool)
    (DISJOINT:(real^?371982->bool)->(real^?371982->bool)->bool)
    (f':(real^?371982->bool)->bool) /\
    (!(s:real^?371982->bool).
         (s:real^?371982->bool) IN (f:(real^?371982->bool)->bool)
         ==> (open:(real^?371982->bool)->bool) (s:real^?371982->bool) /\
             (connected:(real^?371982->bool)->bool)
             (s:real^?371982->bool) /\
             ~((s:real^?371982->bool) = {})) /\
    (!(s:real^?371982->bool).
         (s:real^?371982->bool) IN (f':(real^?371982->bool)->bool)
         ==> (open:(real^?371982->bool)->bool) (s:real^?371982->bool) /\
             (connected:(real^?371982->bool)->bool)
             (s:real^?371982->bool) /\
             ~((s:real^?371982->bool) = {})) /\
    (UNIONS:((real^?371982->bool)->bool)->real^?371982->bool)
    (f:(real^?371982->bool)->bool) =
    (UNIONS:((real^?371982->bool)->bool)->real^?371982->bool)
    (f':(real^?371982->bool)->bool)
    ==> (f:(real^?371982->bool)->bool) =
        (f':(real^?371982->bool)->bool) [1] by StepToTactic " rewrite connected_DEF OPEN_IN ConnectedDisjointUnionsOpenUnique";
|miz});;

let CONNECTED_FROM_CLOSED_UNION_AND_INTER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2943:4:CONNECTED_FROM_CLOSED_UNION_AND_INTER:0" {miz|!(s:real^?372016->bool) (t:real^?372016->bool).
    (closed:(real^?372016->bool)->bool) (s:real^?372016->bool) /\
    (closed:(real^?372016->bool)->bool) (t:real^?372016->bool) /\
    (connected:(real^?372016->bool)->bool)
    ((s:real^?372016->bool) UNION (t:real^?372016->bool)) /\
    (connected:(real^?372016->bool)->bool)
    ((s:real^?372016->bool) INTER (t:real^?372016->bool))
    ==> (connected:(real^?372016->bool)->bool) (s:real^?372016->bool) /\
        (connected:(real^?372016->bool)->bool) (t:real^?372016->bool) [1] by StringToTactic "\n    intro_TAC !s t;\n    s UNION t SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    fol -  connected_DEF CLOSED_IN ConnectedFromClosedUnionAndInter;\n ";
|miz});;

let CONNECTED_FROM_OPEN_UNION_AND_INTER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2954:4:CONNECTED_FROM_OPEN_UNION_AND_INTER:0" {miz|!(s:real^?372063->bool) (t:real^?372063->bool).
    (open:(real^?372063->bool)->bool) (s:real^?372063->bool) /\
    (open:(real^?372063->bool)->bool) (t:real^?372063->bool) /\
    (connected:(real^?372063->bool)->bool)
    ((s:real^?372063->bool) UNION (t:real^?372063->bool)) /\
    (connected:(real^?372063->bool)->bool)
    ((s:real^?372063->bool) INTER (t:real^?372063->bool))
    ==> (connected:(real^?372063->bool)->bool) (s:real^?372063->bool) /\
        (connected:(real^?372063->bool)->bool) (t:real^?372063->bool) [1] by StringToTactic "\n    intro_TAC !s t;\n    s UNION t SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    fol -  connected_DEF OPEN_IN ConnectedFromOpenUnionAndInter;\n ";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Sort of induction principle for connected sets.                           *)
(* ------------------------------------------------------------------------- *)

let CONNECTED_INDUCTION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2969:4:CONNECTED_INDUCTION:0" {miz|!(P:real^?372110->bool) (Q:real^?372110->bool) (s:real^?372110->bool).
    (connected:(real^?372110->bool)->bool) (s:real^?372110->bool) /\
    (!(t:real^?372110->bool) (a:real^?372110).
         (open_in:(real^?372110)topology->(real^?372110->bool)->bool)
         ((subtopology:(real^?372110)topology->(real^?372110->bool)->(real^?372110)topology)
          (euclidean:(real^?372110)topology)
         (s:real^?372110->bool))
         (t:real^?372110->bool) /\
         (a:real^?372110) IN (t:real^?372110->bool)
         ==> (?(z:real^?372110).
                  (z:real^?372110) IN (t:real^?372110->bool) /\
                  (P:real^?372110->bool) (z:real^?372110))) /\
    (!(a:real^?372110).
         (a:real^?372110) IN (s:real^?372110->bool)
         ==> (?(t:real^?372110->bool).
                  (open_in:(real^?372110)topology->(real^?372110->bool)->bool)
                  ((subtopology:(real^?372110)topology->(real^?372110->bool)->(real^?372110)topology)
                   (euclidean:(real^?372110)topology)
                  (s:real^?372110->bool))
                  (t:real^?372110->bool) /\
                  (a:real^?372110) IN (t:real^?372110->bool) /\
                  (!(x:real^?372110) (y:real^?372110).
                       (x:real^?372110) IN (t:real^?372110->bool) /\
                       (y:real^?372110) IN (t:real^?372110->bool) /\
                       (P:real^?372110->bool) (x:real^?372110) /\
                       (P:real^?372110->bool) (y:real^?372110) /\
                       (Q:real^?372110->bool) (x:real^?372110)
                       ==> (Q:real^?372110->bool) (y:real^?372110))))
    ==> (!(a:real^?372110) (b:real^?372110).
             (a:real^?372110) IN (s:real^?372110->bool) /\
             (b:real^?372110) IN (s:real^?372110->bool) /\
             (P:real^?372110->bool) (a:real^?372110) /\
             (P:real^?372110->bool) (b:real^?372110) /\
             (Q:real^?372110->bool) (a:real^?372110)
             ==> (Q:real^?372110->bool) (b:real^?372110)) [1] by StringToTactic "\n    intro_TAC !P Q s;\n    s SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    MP_TAC -;\n    rewrite connected_DEF ConnectedInduction;\n ";
|miz});;

let CONNECTED_EQUIVALENCE_RELATION_GEN_LEMMA = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:2984:4:CONNECTED_EQUIVALENCE_RELATION_GEN_LEMMA:0" {miz|!(P:real^?372253->bool) (R:real^?372253->real^?372253->bool) (s:real^?372253->bool).
    (connected:(real^?372253->bool)->bool) (s:real^?372253->bool) /\
    (!(x:real^?372253) (y:real^?372253) (z:real^?372253).
         (R:real^?372253->real^?372253->bool) (x:real^?372253)
         (y:real^?372253) /\
         (R:real^?372253->real^?372253->bool) (y:real^?372253)
         (z:real^?372253)
         ==> (R:real^?372253->real^?372253->bool) (x:real^?372253)
             (z:real^?372253)) /\
    (!(t:real^?372253->bool) (a:real^?372253).
         (open_in:(real^?372253)topology->(real^?372253->bool)->bool)
         ((subtopology:(real^?372253)topology->(real^?372253->bool)->(real^?372253)topology)
          (euclidean:(real^?372253)topology)
         (s:real^?372253->bool))
         (t:real^?372253->bool) /\
         (a:real^?372253) IN (t:real^?372253->bool)
         ==> (?(z:real^?372253).
                  (z:real^?372253) IN (t:real^?372253->bool) /\
                  (P:real^?372253->bool) (z:real^?372253))) /\
    (!(a:real^?372253).
         (a:real^?372253) IN (s:real^?372253->bool)
         ==> (?(t:real^?372253->bool).
                  (open_in:(real^?372253)topology->(real^?372253->bool)->bool)
                  ((subtopology:(real^?372253)topology->(real^?372253->bool)->(real^?372253)topology)
                   (euclidean:(real^?372253)topology)
                  (s:real^?372253->bool))
                  (t:real^?372253->bool) /\
                  (a:real^?372253) IN (t:real^?372253->bool) /\
                  (!(x:real^?372253) (y:real^?372253).
                       (x:real^?372253) IN (t:real^?372253->bool) /\
                       (y:real^?372253) IN (t:real^?372253->bool) /\
                       (P:real^?372253->bool) (x:real^?372253) /\
                       (P:real^?372253->bool) (y:real^?372253)
                       ==> (R:real^?372253->real^?372253->bool)
                           (x:real^?372253)
                           (y:real^?372253))))
    ==> (!(a:real^?372253) (b:real^?372253).
             (a:real^?372253) IN (s:real^?372253->bool) /\
             (b:real^?372253) IN (s:real^?372253->bool) /\
             (P:real^?372253->bool) (a:real^?372253) /\
             (P:real^?372253->bool) (b:real^?372253)
             ==> (R:real^?372253->real^?372253->bool) (a:real^?372253)
                 (b:real^?372253)) [1] by StringToTactic "\n    intro_TAC !P R s;\n    s SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    MP_TAC -;\n    rewrite connected_DEF ConnectedEquivalenceRelationGen;\n ";
|miz});;

let CONNECTED_EQUIVALENCE_RELATION_GEN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3003:4:CONNECTED_EQUIVALENCE_RELATION_GEN:0" {miz|!(P:real^?372416->bool) (R:real^?372416->real^?372416->bool) (s:real^?372416->bool).
    (connected:(real^?372416->bool)->bool) (s:real^?372416->bool) /\
    (!(x:real^?372416) (y:real^?372416).
         (R:real^?372416->real^?372416->bool) (x:real^?372416)
         (y:real^?372416)
         ==> (R:real^?372416->real^?372416->bool) (y:real^?372416)
             (x:real^?372416)) /\
    (!(x:real^?372416) (y:real^?372416) (z:real^?372416).
         (R:real^?372416->real^?372416->bool) (x:real^?372416)
         (y:real^?372416) /\
         (R:real^?372416->real^?372416->bool) (y:real^?372416)
         (z:real^?372416)
         ==> (R:real^?372416->real^?372416->bool) (x:real^?372416)
             (z:real^?372416)) /\
    (!(t:real^?372416->bool) (a:real^?372416).
         (open_in:(real^?372416)topology->(real^?372416->bool)->bool)
         ((subtopology:(real^?372416)topology->(real^?372416->bool)->(real^?372416)topology)
          (euclidean:(real^?372416)topology)
         (s:real^?372416->bool))
         (t:real^?372416->bool) /\
         (a:real^?372416) IN (t:real^?372416->bool)
         ==> (?(z:real^?372416).
                  (z:real^?372416) IN (t:real^?372416->bool) /\
                  (P:real^?372416->bool) (z:real^?372416))) /\
    (!(a:real^?372416).
         (a:real^?372416) IN (s:real^?372416->bool)
         ==> (?(t:real^?372416->bool).
                  (open_in:(real^?372416)topology->(real^?372416->bool)->bool)
                  ((subtopology:(real^?372416)topology->(real^?372416->bool)->(real^?372416)topology)
                   (euclidean:(real^?372416)topology)
                  (s:real^?372416->bool))
                  (t:real^?372416->bool) /\
                  (a:real^?372416) IN (t:real^?372416->bool) /\
                  (!(x:real^?372416) (y:real^?372416).
                       (x:real^?372416) IN (t:real^?372416->bool) /\
                       (y:real^?372416) IN (t:real^?372416->bool) /\
                       (P:real^?372416->bool) (x:real^?372416) /\
                       (P:real^?372416->bool) (y:real^?372416)
                       ==> (R:real^?372416->real^?372416->bool)
                           (x:real^?372416)
                           (y:real^?372416))))
    ==> (!(a:real^?372416) (b:real^?372416).
             (a:real^?372416) IN (s:real^?372416->bool) /\
             (b:real^?372416) IN (s:real^?372416->bool) /\
             (P:real^?372416->bool) (a:real^?372416) /\
             (P:real^?372416->bool) (b:real^?372416)
             ==> (R:real^?372416->real^?372416->bool) (a:real^?372416)
                 (b:real^?372416)) [1] by StringToTactic "\n    intro_TAC !P R s;\n    MP_TAC ISPECL [P; R; s] CONNECTED_EQUIVALENCE_RELATION_GEN_LEMMA;\n    fol;\n ";
|miz});;

let CONNECTED_INDUCTION_SIMPLE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3022:4:CONNECTED_INDUCTION_SIMPLE:0" {miz|!(P:real^?372587->bool) (s:real^?372587->bool).
    (connected:(real^?372587->bool)->bool) (s:real^?372587->bool) /\
    (!(a:real^?372587).
         (a:real^?372587) IN (s:real^?372587->bool)
         ==> (?(t:real^?372587->bool).
                  (open_in:(real^?372587)topology->(real^?372587->bool)->bool)
                  ((subtopology:(real^?372587)topology->(real^?372587->bool)->(real^?372587)topology)
                   (euclidean:(real^?372587)topology)
                  (s:real^?372587->bool))
                  (t:real^?372587->bool) /\
                  (a:real^?372587) IN (t:real^?372587->bool) /\
                  (!(x:real^?372587) (y:real^?372587).
                       (x:real^?372587) IN (t:real^?372587->bool) /\
                       (y:real^?372587) IN (t:real^?372587->bool) /\
                       (P:real^?372587->bool) (x:real^?372587)
                       ==> (P:real^?372587->bool) (y:real^?372587))))
    ==> (!(a:real^?372587) (b:real^?372587).
             (a:real^?372587) IN (s:real^?372587->bool) /\
             (b:real^?372587) IN (s:real^?372587->bool) /\
             (P:real^?372587->bool) (a:real^?372587)
             ==> (P:real^?372587->bool) (b:real^?372587)) [1] by StringToTactic "\n    intro_TAC !P s;\n    s SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    MP_TAC -;\n    rewrite connected_DEF ConnectedInductionSimple;\n ";
|miz});;

let CONNECTED_EQUIVALENCE_RELATION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3036:4:CONNECTED_EQUIVALENCE_RELATION:0" {miz|!(R:real^?372680->real^?372680->bool) (s:real^?372680->bool).
    (connected:(real^?372680->bool)->bool) (s:real^?372680->bool) /\
    (!(x:real^?372680) (y:real^?372680).
         (R:real^?372680->real^?372680->bool) (x:real^?372680)
         (y:real^?372680)
         ==> (R:real^?372680->real^?372680->bool) (y:real^?372680)
             (x:real^?372680)) /\
    (!(x:real^?372680) (y:real^?372680) (z:real^?372680).
         (R:real^?372680->real^?372680->bool) (x:real^?372680)
         (y:real^?372680) /\
         (R:real^?372680->real^?372680->bool) (y:real^?372680)
         (z:real^?372680)
         ==> (R:real^?372680->real^?372680->bool) (x:real^?372680)
             (z:real^?372680)) /\
    (!(a:real^?372680).
         (a:real^?372680) IN (s:real^?372680->bool)
         ==> (?(t:real^?372680->bool).
                  (open_in:(real^?372680)topology->(real^?372680->bool)->bool)
                  ((subtopology:(real^?372680)topology->(real^?372680->bool)->(real^?372680)topology)
                   (euclidean:(real^?372680)topology)
                  (s:real^?372680->bool))
                  (t:real^?372680->bool) /\
                  (a:real^?372680) IN (t:real^?372680->bool) /\
                  (!(x:real^?372680).
                       (x:real^?372680) IN (t:real^?372680->bool)
                       ==> (R:real^?372680->real^?372680->bool)
                           (a:real^?372680)
                           (x:real^?372680))))
    ==> (!(a:real^?372680) (b:real^?372680).
             (a:real^?372680) IN (s:real^?372680->bool) /\
             (b:real^?372680) IN (s:real^?372680->bool)
             ==> (R:real^?372680->real^?372680->bool) (a:real^?372680)
                 (b:real^?372680)) [1] by StringToTactic "\n    intro_TAC !R s;\n    s SUBSET topspace euclidean     [] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN;\n    MP_TAC -;\n    rewrite connected_DEF ConnectedEquivalenceRelation;\n ";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Limit points.                                                             *)
(* ------------------------------------------------------------------------- *)

parse_as_infix ("limit_point_of",(12,"right"));;

let limit_point_of_DEF = NewDefinition `;
  x limit_point_of s  ⇔  x ∈ LimitPointOf euclidean s`;;

let limit_point_of = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3060:4:limit_point_of:0" {miz|parameter x be real^?372816;
parameter s be real^?372816->bool;
((x:real^?372816) limit_point_of (s:real^?372816->bool)) =
(!(t:real^?372816->bool).
     (x:real^?372816) IN (t:real^?372816->bool) /\
     (open:(real^?372816->bool)->bool) (t:real^?372816->bool)
     ==> (?(y:real^?372816).
              ~((y:real^?372816) = (x:real^?372816)) /\
              (y:real^?372816) IN (s:real^?372816->bool) /\
              (y:real^?372816) IN (t:real^?372816->bool))) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN IN_UNIV IN_LimitPointOf limit_point_of_DEF OPEN_IN";
|miz});;

let LIMPT_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3065:4:LIMPT_SUBSET:0" {miz|!(x:real^?372854) (s:real^?372854->bool) (t:real^?372854->bool).
    (x:real^?372854) limit_point_of (s:real^?372854->bool) /\
    (s:real^?372854->bool) SUBSET (t:real^?372854->bool)
    ==> (x:real^?372854) limit_point_of (t:real^?372854->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN limit_point_of_DEF LimptSubset SUBSET";
|miz});;

let CLOSED_LIMPT = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3069:4:CLOSED_LIMPT:0" {miz|!(s:real^?372869->bool).
    (closed:(real^?372869->bool)->bool) (s:real^?372869->bool) =
    (!(x:real^?372869).
         (x:real^?372869) limit_point_of (s:real^?372869->bool)
         ==> (x:real^?372869) IN (s:real^?372869->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN IN_UNIV limit_point_of_DEF CLOSED_IN ClosedLimpt SUBSET";
|miz});;

let LIMPT_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3073:4:LIMPT_EMPTY:0" {miz|!(x:real^?372890). ~((x:real^?372890) limit_point_of {}) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN IN_UNIV limit_point_of_DEF GSYM NOTIN LimptEmpty";
|miz});;

let NO_LIMIT_POINT_IMP_CLOSED = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3077:4:NO_LIMIT_POINT_IMP_CLOSED:0" {miz|!(s:real^?372906->bool).
    ~(?(x:real^?372906).
          (x:real^?372906) limit_point_of (s:real^?372906->bool))
    ==> (closed:(real^?372906->bool)->bool) (s:real^?372906->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN IN_UNIV limit_point_of_DEF CLOSED_IN NoLimitPointImpClosed NOT_EXISTS_THM NOTIN";
|miz});;

let LIMIT_POINT_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3081:4:LIMIT_POINT_UNION:0" {miz|!(s:real^?372926->bool) (t:real^?372926->bool) (x:real^?372926).
    ((x:real^?372926) limit_point_of
     (s:real^?372926->bool) UNION (t:real^?372926->bool)) =
    ((x:real^?372926) limit_point_of (s:real^?372926->bool) \/
     (x:real^?372926) limit_point_of (t:real^?372926->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN IN_UNIV limit_point_of_DEF LimitPointUnion EXTENSION IN_UNION";
|miz});;

let LimitPointOf_euclidean = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3086:4:LimitPointOf_euclidean:0" {miz|!(s:real^?372964->bool).
    (LimitPointOf:(real^?372964)topology->(real^?372964->bool)->real^?372964->bool)
    (euclidean:(real^?372964)topology)
    (s:real^?372964->bool) =
    {(x:real^?372964) | (x:real^?372964) limit_point_of
                        (s:real^?372964->bool)} [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN IN_UNIV limit_point_of_DEF LimitPointOf IN_ELIM_THM EXTENSION";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Interior of a set.                                                        *)
(* ------------------------------------------------------------------------- *)

let interior_DEF = NewDefinition `;
  interior = Interior euclidean`;;

let interior = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3097:4:interior:0" {miz|!(s:real^?372981->bool).
    (interior:(real^?372981->bool)->real^?372981->bool)
    (s:real^?372981->bool) =
    {(x:real^?372981) | ?(t:real^?372981->bool).
                            (open:(real^?372981->bool)->bool)
                            (t:real^?372981->bool) /\
                            (x:real^?372981) IN (t:real^?372981->bool) /\
                            (t:real^?372981->bool) SUBSET
                            (s:real^?372981->bool)} [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN interior_DEF Interior_DEF OPEN_IN";
|miz});;

let INTERIOR_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3101:4:INTERIOR_EQ:0" {miz|!(s:real^?373021->bool).
    ((interior:(real^?373021->bool)->real^?373021->bool)
     (s:real^?373021->bool) =
     (s:real^?373021->bool)) =
    (open:(real^?373021->bool)->bool) (s:real^?373021->bool) [1] by StepToTactic " simplify interior_DEF OPEN_IN SUBSET_UNIV TOPSPACE_EUCLIDEAN InteriorEq EQ_SYM_EQ";
|miz});;

let INTERIOR_OPEN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3105:4:INTERIOR_OPEN:0" {miz|!(s:real^?373032->bool).
    (open:(real^?373032->bool)->bool) (s:real^?373032->bool)
    ==> (interior:(real^?373032->bool)->real^?373032->bool)
        (s:real^?373032->bool) =
        (s:real^?373032->bool) [1] by StepToTactic " fol interior_DEF OPEN_IN InteriorOpen";
|miz});;

let INTERIOR_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3109:4:INTERIOR_EMPTY:0" {miz|(interior:(real^?373043->bool)->real^?373043->bool) {} = {} [1] by StepToTactic " fol interior_DEF OPEN_IN InteriorEmpty";
|miz});;

let INTERIOR_UNIV = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3113:4:INTERIOR_UNIV:0" {miz|(interior:(real^?373051->bool)->real^?373051->bool) (:real^?373051) =
(:real^?373051) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN interior_DEF InteriorUniv";
|miz});;

let OPEN_INTERIOR = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3117:4:OPEN_INTERIOR:0" {miz|!(s:real^?373062->bool).
    (open:(real^?373062->bool)->bool)
    ((interior:(real^?373062->bool)->real^?373062->bool)
    (s:real^?373062->bool)) [1] by StepToTactic " simplify interior_DEF OPEN_IN SUBSET_UNIV TOPSPACE_EUCLIDEAN  OpenInterior";
|miz});;

let INTERIOR_INTERIOR = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3121:4:INTERIOR_INTERIOR:0" {miz|!(s:real^?373076->bool).
    (interior:(real^?373076->bool)->real^?373076->bool)
    ((interior:(real^?373076->bool)->real^?373076->bool)
    (s:real^?373076->bool)) =
    (interior:(real^?373076->bool)->real^?373076->bool)
    (s:real^?373076->bool) [1] by StepToTactic " simplify interior_DEF OPEN_IN SUBSET_UNIV TOPSPACE_EUCLIDEAN  InteriorInterior";
|miz});;

let INTERIOR_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3125:4:INTERIOR_SUBSET:0" {miz|!(s:real^?373086->bool).
    (interior:(real^?373086->bool)->real^?373086->bool)
    (s:real^?373086->bool) SUBSET
    (s:real^?373086->bool) [1] by StepToTactic " simplify interior_DEF OPEN_IN SUBSET_UNIV TOPSPACE_EUCLIDEAN  InteriorSubset";
|miz});;

let SUBSET_INTERIOR = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3129:4:SUBSET_INTERIOR:0" {miz|!(s:real^?373107->bool) (t:real^?373107->bool).
    (s:real^?373107->bool) SUBSET (t:real^?373107->bool)
    ==> (interior:(real^?373107->bool)->real^?373107->bool)
        (s:real^?373107->bool) SUBSET
        (interior:(real^?373107->bool)->real^?373107->bool)
        (t:real^?373107->bool) [1] by StepToTactic " simplify interior_DEF OPEN_IN SUBSET_UNIV TOPSPACE_EUCLIDEAN SubsetInterior";
|miz});;

let INTERIOR_MAXIMAL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3133:4:INTERIOR_MAXIMAL:0" {miz|!(s:real^?373130->bool) (t:real^?373130->bool).
    (t:real^?373130->bool) SUBSET (s:real^?373130->bool) /\
    (open:(real^?373130->bool)->bool) (t:real^?373130->bool)
    ==> (t:real^?373130->bool) SUBSET
        (interior:(real^?373130->bool)->real^?373130->bool)
        (s:real^?373130->bool) [1] by StepToTactic " simplify interior_DEF OPEN_IN SUBSET_UNIV TOPSPACE_EUCLIDEAN InteriorMaximal";
|miz});;

let INTERIOR_MAXIMAL_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3137:4:INTERIOR_MAXIMAL_EQ:0" {miz|!(s:real^?373150->bool) (t:real^?373150->bool).
    (open:(real^?373150->bool)->bool) (s:real^?373150->bool)
    ==> ((s:real^?373150->bool) SUBSET
         (interior:(real^?373150->bool)->real^?373150->bool)
         (t:real^?373150->bool)) =
        ((s:real^?373150->bool) SUBSET (t:real^?373150->bool)) [1] by StepToTactic " simplify interior_DEF OPEN_IN SUBSET_UNIV TOPSPACE_EUCLIDEAN InteriorMaximalEq";
|miz});;

let INTERIOR_UNIQUE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3141:4:INTERIOR_UNIQUE:0" {miz|!(s:real^?373194->bool) (t:real^?373194->bool).
    (t:real^?373194->bool) SUBSET (s:real^?373194->bool) /\
    (open:(real^?373194->bool)->bool) (t:real^?373194->bool) /\
    (!(t':real^?373194->bool).
         (t':real^?373194->bool) SUBSET (s:real^?373194->bool) /\
         (open:(real^?373194->bool)->bool) (t':real^?373194->bool)
         ==> (t':real^?373194->bool) SUBSET (t:real^?373194->bool))
    ==> (interior:(real^?373194->bool)->real^?373194->bool)
        (s:real^?373194->bool) =
        (t:real^?373194->bool) [1] by StepToTactic " simplify interior_DEF OPEN_IN SUBSET_UNIV TOPSPACE_EUCLIDEAN InteriorUnique";
|miz});;

let IN_INTERIOR = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3146:4:IN_INTERIOR:0" {miz|!(x:real^?373210) (s:real^?373210->bool).
    ((x:real^?373210) IN
     (interior:(real^?373210->bool)->real^?373210->bool)
     (s:real^?373210->bool)) =
    (?(e:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
         (ball:real^?373210#real->real^?373210->bool)
         ((x:real^?373210),(e:real)) SUBSET
         (s:real^?373210->bool)) [1] by StringToTactic "\n    simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN interior_DEF IN_Interior GSYM OPEN_IN;\n    fol OPEN_CONTAINS_BALL SUBSET_TRANS CENTRE_IN_BALL OPEN_BALL;\n ";
|miz});;

let OPEN_SUBSET_INTERIOR = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3155:4:OPEN_SUBSET_INTERIOR:0" {miz|!(s:real^?373250->bool) (t:real^?373250->bool).
    (open:(real^?373250->bool)->bool) (s:real^?373250->bool)
    ==> ((s:real^?373250->bool) SUBSET
         (interior:(real^?373250->bool)->real^?373250->bool)
         (t:real^?373250->bool)) =
        ((s:real^?373250->bool) SUBSET (t:real^?373250->bool)) [1] by StepToTactic " fol interior_DEF OPEN_IN SUBSET_UNIV TOPSPACE_EUCLIDEAN OpenSubsetInterior";
|miz});;

let INTERIOR_INTER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3159:4:INTERIOR_INTER:0" {miz|!(s:real^?373277->bool) (t:real^?373277->bool).
    (interior:(real^?373277->bool)->real^?373277->bool)
    ((s:real^?373277->bool) INTER (t:real^?373277->bool)) =
    (interior:(real^?373277->bool)->real^?373277->bool)
    (s:real^?373277->bool) INTER
    (interior:(real^?373277->bool)->real^?373277->bool)
    (t:real^?373277->bool) [1] by StepToTactic " simplify interior_DEF SUBSET_UNIV TOPSPACE_EUCLIDEAN InteriorInter";
|miz});;

let INTERIOR_FINITE_INTERS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3163:4:INTERIOR_FINITE_INTERS:0" {miz|!(s:(real^?373300->bool)->bool).
    (FINITE:((real^?373300->bool)->bool)->bool)
    (s:(real^?373300->bool)->bool)
    ==> (interior:(real^?373300->bool)->real^?373300->bool)
        ((INTERS:((real^?373300->bool)->bool)->real^?373300->bool)
        (s:(real^?373300->bool)->bool)) =
        (INTERS:((real^?373300->bool)->bool)->real^?373300->bool)
        ((IMAGE:((real^?373300->bool)->real^?373300->bool)->((real^?373300->bool)->bool)->(real^?373300->bool)->bool)
         (interior:(real^?373300->bool)->real^?373300->bool)
        (s:(real^?373300->bool)->bool)) [1] by StringToTactic "\n  intro_TAC !s, H1;\n  assume ~(s = {})     [sNonempty] by simplify INTERS_0 IMAGE_CLAUSES INTERIOR_UNIV;\n      simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN H1 sNonempty interior_DEF InteriorFiniteInters;\n ";
|miz});;

let INTERIOR_FINITE_INTERS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3173:4:INTERIOR_FINITE_INTERS:0" {miz|!(s:(real^?373329->bool)->bool).
    (FINITE:((real^?373329->bool)->bool)->bool)
    (s:(real^?373329->bool)->bool)
    ==> (interior:(real^?373329->bool)->real^?373329->bool)
        ((INTERS:((real^?373329->bool)->bool)->real^?373329->bool)
        (s:(real^?373329->bool)->bool)) =
        (INTERS:((real^?373329->bool)->bool)->real^?373329->bool)
        ((IMAGE:((real^?373329->bool)->real^?373329->bool)->((real^?373329->bool)->bool)->(real^?373329->bool)->bool)
         (interior:(real^?373329->bool)->real^?373329->bool)
        (s:(real^?373329->bool)->bool)) [1] by StringToTactic "\n  intro_TAC !s, H1;\n  assume s = {}     [sEmpty] by simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN H1 interior_DEF InteriorFiniteInters;\n  rewrite INTERS_0 IMAGE_CLAUSES sEmpty INTERIOR_UNIV;\n ";
|miz});;

let INTERIOR_INTERS_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3183:4:INTERIOR_INTERS_SUBSET:0" {miz|!(f:(real^?373353->bool)->bool).
    (interior:(real^?373353->bool)->real^?373353->bool)
    ((INTERS:((real^?373353->bool)->bool)->real^?373353->bool)
    (f:(real^?373353->bool)->bool)) SUBSET
    (INTERS:((real^?373353->bool)->bool)->real^?373353->bool)
    ((IMAGE:((real^?373353->bool)->real^?373353->bool)->((real^?373353->bool)->bool)->(real^?373353->bool)->bool)
     (interior:(real^?373353->bool)->real^?373353->bool)
    (f:(real^?373353->bool)->bool)) [1] by StringToTactic "\n    intro_TAC !f;\n    assume f = {}     [fEmpty] by fol SUBSET_UNIV TOPSPACE_EUCLIDEAN interior_DEF InteriorIntersSubset;\n    rewrite INTERS_0 IMAGE_CLAUSES - INTERIOR_UNIV SUBSET_REFL;\n ";
|miz});;

let UNION_INTERIOR_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3193:4:UNION_INTERIOR_SUBSET:0" {miz|!(s:real^?373379->bool) (t:real^?373379->bool).
    (interior:(real^?373379->bool)->real^?373379->bool)
    (s:real^?373379->bool) UNION
    (interior:(real^?373379->bool)->real^?373379->bool)
    (t:real^?373379->bool) SUBSET
    (interior:(real^?373379->bool)->real^?373379->bool)
    ((s:real^?373379->bool) UNION (t:real^?373379->bool)) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN interior_DEF UnionInteriorSubset";
|miz});;

let INTERIOR_EQ_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3197:4:INTERIOR_EQ_EMPTY:0" {miz|!(s:real^?373394->bool).
    ((interior:(real^?373394->bool)->real^?373394->bool)
     (s:real^?373394->bool) =
     {}) =
    (!(t:real^?373394->bool).
         (open:(real^?373394->bool)->bool) (t:real^?373394->bool) /\
         (t:real^?373394->bool) SUBSET (s:real^?373394->bool)
         ==> (t:real^?373394->bool) = {}) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN interior_DEF OPEN_IN InteriorEqEmpty";
|miz});;

let INTERIOR_EQ_EMPTY_ALT = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3201:4:INTERIOR_EQ_EMPTY_ALT:0" {miz|!(s:real^?373424->bool).
    ((interior:(real^?373424->bool)->real^?373424->bool)
     (s:real^?373424->bool) =
     {}) =
    (!(t:real^?373424->bool).
         (open:(real^?373424->bool)->bool) (t:real^?373424->bool) /\
         ~((t:real^?373424->bool) = {})
         ==> ~((t:real^?373424->bool) DIFF (s:real^?373424->bool) = {})) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN interior_DEF OPEN_IN InteriorEqEmptyAlt";
|miz});;

let INTERIOR_UNIONS_OPEN_SUBSETS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3205:4:INTERIOR_UNIONS_OPEN_SUBSETS:0" {miz|!(s:real^?373479->bool).
    (UNIONS:((real^?373479->bool)->bool)->real^?373479->bool)
    {(t:real^?373479->bool) | (open:(real^?373479->bool)->bool)
                              (t:real^?373479->bool) /\
                              (t:real^?373479->bool) SUBSET
                              (s:real^?373479->bool)} =
    (interior:(real^?373479->bool)->real^?373479->bool)
    (s:real^?373479->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN interior_DEF OPEN_IN InteriorUnionsOpenSubsets";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Closure of a set.                                                         *)
(* ------------------------------------------------------------------------- *)

let closure_DEF = NewDefinition `;
  closure = Closure euclidean`;;

let closure = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3216:4:closure:0" {miz|!(s:real^?373496->bool).
    (closure:(real^?373496->bool)->real^?373496->bool)
    (s:real^?373496->bool) =
    (s:real^?373496->bool) UNION
    {(x:real^?373496) | (x:real^?373496) limit_point_of
                        (s:real^?373496->bool)} [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF LimitPointOf_euclidean Closure_THM";
|miz});;

let CLOSURE_INTERIOR = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3220:4:CLOSURE_INTERIOR:0" {miz|!(s:real^?373530->bool).
    (closure:(real^?373530->bool)->real^?373530->bool)
    (s:real^?373530->bool) =
    (:real^?373530) DIFF
    (interior:(real^?373530->bool)->real^?373530->bool)
    ((:real^?373530) DIFF (s:real^?373530->bool)) [1] by StringToTactic "\n    rewrite closure_DEF GSYM TOPSPACE_EUCLIDEAN interior_DEF;\n    simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN ClosureInterior;\n ";
|miz});;

let INTERIOR_CLOSURE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3229:4:INTERIOR_CLOSURE:0" {miz|!(s:real^?373550->bool).
    (interior:(real^?373550->bool)->real^?373550->bool)
    (s:real^?373550->bool) =
    (:real^?373550) DIFF
    (closure:(real^?373550->bool)->real^?373550->bool)
    ((:real^?373550) DIFF (s:real^?373550->bool)) [1] by StringToTactic "\n    rewrite closure_DEF GSYM TOPSPACE_EUCLIDEAN  interior_DEF;\n    simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN InteriorClosure;\n ";
|miz});;

let CLOSED_CLOSURE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3238:4:CLOSED_CLOSURE:0" {miz|!(s:real^?373563->bool).
    (closed:(real^?373563->bool)->bool)
    ((closure:(real^?373563->bool)->real^?373563->bool)
    (s:real^?373563->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN closure_DEF ClosedClosure";
|miz});;

let CLOSURE_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3242:4:CLOSURE_SUBSET:0" {miz|!(s:real^?373573->bool).
    (s:real^?373573->bool) SUBSET
    (closure:(real^?373573->bool)->real^?373573->bool)
    (s:real^?373573->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN closure_DEF ClosureSubset";
|miz});;

let SUBSET_CLOSURE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3246:4:SUBSET_CLOSURE:0" {miz|!(s:real^?373594->bool) (t:real^?373594->bool).
    (s:real^?373594->bool) SUBSET (t:real^?373594->bool)
    ==> (closure:(real^?373594->bool)->real^?373594->bool)
        (s:real^?373594->bool) SUBSET
        (closure:(real^?373594->bool)->real^?373594->bool)
        (t:real^?373594->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF SubsetClosure";
|miz});;

let CLOSURE_HULL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3250:4:CLOSURE_HULL:0" {miz|!(s:real^?373608->bool).
    (closure:(real^?373608->bool)->real^?373608->bool)
    (s:real^?373608->bool) =
    (closed:(real^?373608->bool)->bool) hull (s:real^?373608->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN closure_DEF ClosureHull";
|miz});;

let CLOSURE_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3254:4:CLOSURE_EQ:0" {miz|!(s:real^?373620->bool).
    ((closure:(real^?373620->bool)->real^?373620->bool)
     (s:real^?373620->bool) =
     (s:real^?373620->bool)) =
    (closed:(real^?373620->bool)->bool) (s:real^?373620->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN closure_DEF ClosureEq";
|miz});;

let CLOSURE_CLOSED = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3258:4:CLOSURE_CLOSED:0" {miz|!(s:real^?373631->bool).
    (closed:(real^?373631->bool)->bool) (s:real^?373631->bool)
    ==> (closure:(real^?373631->bool)->real^?373631->bool)
        (s:real^?373631->bool) =
        (s:real^?373631->bool) [1] by StepToTactic " fol CLOSED_IN closure_DEF ClosureClosed";
|miz});;

let CLOSURE_CLOSURE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3262:4:CLOSURE_CLOSURE:0" {miz|!(s:real^?373650->bool).
    (closure:(real^?373650->bool)->real^?373650->bool)
    ((closure:(real^?373650->bool)->real^?373650->bool)
    (s:real^?373650->bool)) =
    (closure:(real^?373650->bool)->real^?373650->bool)
    (s:real^?373650->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN closure_DEF ClosureClosure";
|miz});;

let CLOSURE_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3266:4:CLOSURE_UNION:0" {miz|!(s:real^?373674->bool) (t:real^?373674->bool).
    (closure:(real^?373674->bool)->real^?373674->bool)
    ((s:real^?373674->bool) UNION (t:real^?373674->bool)) =
    (closure:(real^?373674->bool)->real^?373674->bool)
    (s:real^?373674->bool) UNION
    (closure:(real^?373674->bool)->real^?373674->bool)
    (t:real^?373674->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN closure_DEF ClosureUnion";
|miz});;

let CLOSURE_INTER_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3270:4:CLOSURE_INTER_SUBSET:0" {miz|!(s:real^?373698->bool) (t:real^?373698->bool).
    (closure:(real^?373698->bool)->real^?373698->bool)
    ((s:real^?373698->bool) INTER (t:real^?373698->bool)) SUBSET
    (closure:(real^?373698->bool)->real^?373698->bool)
    (s:real^?373698->bool) INTER
    (closure:(real^?373698->bool)->real^?373698->bool)
    (t:real^?373698->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN closure_DEF ClosureInterSubset";
|miz});;

let CLOSURE_INTERS_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3274:4:CLOSURE_INTERS_SUBSET:0" {miz|!(f:(real^?373717->bool)->bool).
    (closure:(real^?373717->bool)->real^?373717->bool)
    ((INTERS:((real^?373717->bool)->bool)->real^?373717->bool)
    (f:(real^?373717->bool)->bool)) SUBSET
    (INTERS:((real^?373717->bool)->bool)->real^?373717->bool)
    ((IMAGE:((real^?373717->bool)->real^?373717->bool)->((real^?373717->bool)->bool)->(real^?373717->bool)->bool)
     (closure:(real^?373717->bool)->real^?373717->bool)
    (f:(real^?373717->bool)->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN closure_DEF ClosureIntersSubset";
|miz});;

let CLOSURE_MINIMAL = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3278:4:CLOSURE_MINIMAL:0" {miz|!(s:real^?373740->bool) (t:real^?373740->bool).
    (s:real^?373740->bool) SUBSET (t:real^?373740->bool) /\
    (closed:(real^?373740->bool)->bool) (t:real^?373740->bool)
    ==> (closure:(real^?373740->bool)->real^?373740->bool)
        (s:real^?373740->bool) SUBSET
        (t:real^?373740->bool) [1] by StepToTactic " fol CLOSED_IN closure_DEF ClosureMinimal";
|miz});;

let CLOSURE_MINIMAL_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3282:4:CLOSURE_MINIMAL_EQ:0" {miz|!(s:real^?373753->bool) (t:real^?373753->bool).
    (closed:(real^?373753->bool)->bool) (t:real^?373753->bool)
    ==> ((closure:(real^?373753->bool)->real^?373753->bool)
         (s:real^?373753->bool) SUBSET
         (t:real^?373753->bool)) =
        ((s:real^?373753->bool) SUBSET (t:real^?373753->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN closure_DEF ClosureMinimalEq";
|miz});;

let CLOSURE_UNIQUE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3286:4:CLOSURE_UNIQUE:0" {miz|!(s:real^?373804->bool) (t:real^?373804->bool).
    (s:real^?373804->bool) SUBSET (t:real^?373804->bool) /\
    (closed:(real^?373804->bool)->bool) (t:real^?373804->bool) /\
    (!(t':real^?373804->bool).
         (s:real^?373804->bool) SUBSET (t':real^?373804->bool) /\
         (closed:(real^?373804->bool)->bool) (t':real^?373804->bool)
         ==> (t:real^?373804->bool) SUBSET (t':real^?373804->bool))
    ==> (closure:(real^?373804->bool)->real^?373804->bool)
        (s:real^?373804->bool) =
        (t:real^?373804->bool) [1] by StepToTactic " fol CLOSED_IN closure_DEF ClosureUnique";
|miz});;


let CLOSURE_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3292:4:CLOSURE_EMPTY:0" {miz|(closure:(real^?373810->bool)->real^?373810->bool) {} = {} [1] by StepToTactic " fol closure_DEF ClosureEmpty";
|miz});;

let CLOSURE_UNIV = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3296:4:CLOSURE_UNIV:0" {miz|(closure:(real^?373818->bool)->real^?373818->bool) (:real^?373818) =
(:real^?373818) [1] by StepToTactic " fol TOPSPACE_EUCLIDEAN closure_DEF ClosureUniv";
|miz});;

let CLOSURE_UNIONS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3300:4:CLOSURE_UNIONS:0" {miz|!(f:(real^?373855->bool)->bool).
    (FINITE:((real^?373855->bool)->bool)->bool)
    (f:(real^?373855->bool)->bool)
    ==> (closure:(real^?373855->bool)->real^?373855->bool)
        ((UNIONS:((real^?373855->bool)->bool)->real^?373855->bool)
        (f:(real^?373855->bool)->bool)) =
        (UNIONS:((real^?373855->bool)->bool)->real^?373855->bool)
        {(closure:(real^?373855->bool)->real^?373855->bool)
         (s:real^?373855->bool) | (s:real^?373855->bool) IN
                                  (f:(real^?373855->bool)->bool)} [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF ClosureUnions";
|miz});;

let CLOSURE_EQ_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3304:4:CLOSURE_EQ_EMPTY:0" {miz|!(s:real^?373867->bool).
    ((closure:(real^?373867->bool)->real^?373867->bool)
     (s:real^?373867->bool) =
     {}) =
    (s:real^?373867->bool) =
    {} [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF ClosureEqEmpty";
|miz});;

let CLOSURE_SUBSET_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3308:4:CLOSURE_SUBSET_EQ:0" {miz|!(s:real^?373884->bool).
    ((closure:(real^?373884->bool)->real^?373884->bool)
     (s:real^?373884->bool) SUBSET
     (s:real^?373884->bool)) =
    (closed:(real^?373884->bool)->bool) (s:real^?373884->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF CLOSED_IN ClosureSubsetEq";
|miz});;

let OPEN_INTER_CLOSURE_EQ_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3312:4:OPEN_INTER_CLOSURE_EQ_EMPTY:0" {miz|!(s:real^?373909->bool) (t:real^?373909->bool).
    (open:(real^?373909->bool)->bool) (s:real^?373909->bool)
    ==> ((s:real^?373909->bool) INTER
         (closure:(real^?373909->bool)->real^?373909->bool)
         (t:real^?373909->bool) =
         {}) =
        (s:real^?373909->bool) INTER (t:real^?373909->bool) =
        {} [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF OPEN_IN OpenInterClosureEqEmpty";
|miz});;

let OPEN_INTER_CLOSURE_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3316:4:OPEN_INTER_CLOSURE_SUBSET:0" {miz|!(s:real^?373940->bool) (t:real^?373940->bool).
    (open:(real^?373940->bool)->bool) (s:real^?373940->bool)
    ==> (s:real^?373940->bool) INTER
        (closure:(real^?373940->bool)->real^?373940->bool)
        (t:real^?373940->bool) SUBSET
        (closure:(real^?373940->bool)->real^?373940->bool)
        ((s:real^?373940->bool) INTER (t:real^?373940->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF OPEN_IN OpenInterClosureSubset";
|miz});;

let CLOSURE_OPEN_INTER_SUPERSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3320:4:CLOSURE_OPEN_INTER_SUPERSET:0" {miz|!(s:real^?373973->bool) (t:real^?373973->bool).
    (open:(real^?373973->bool)->bool) (s:real^?373973->bool) /\
    (s:real^?373973->bool) SUBSET
    (closure:(real^?373973->bool)->real^?373973->bool)
    (t:real^?373973->bool)
    ==> (closure:(real^?373973->bool)->real^?373973->bool)
        ((s:real^?373973->bool) INTER (t:real^?373973->bool)) =
        (closure:(real^?373973->bool)->real^?373973->bool)
        (s:real^?373973->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF OPEN_IN ClosureOpenInterSuperset";
|miz});;

let CLOSURE_COMPLEMENT = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3324:4:CLOSURE_COMPLEMENT:0" {miz|!(s:real^?373993->bool).
    (closure:(real^?373993->bool)->real^?373993->bool)
    ((:real^?373993) DIFF (s:real^?373993->bool)) =
    (:real^?373993) DIFF
    (interior:(real^?373993->bool)->real^?373993->bool)
    (s:real^?373993->bool) [1] by StringToTactic "\n    rewrite closure_DEF GSYM TOPSPACE_EUCLIDEAN  interior_DEF;\n    simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN ClosureComplement;\n ";
|miz});;

let INTERIOR_COMPLEMENT = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3333:4:INTERIOR_COMPLEMENT:0" {miz|!(s:real^?374013->bool).
    (interior:(real^?374013->bool)->real^?374013->bool)
    ((:real^?374013) DIFF (s:real^?374013->bool)) =
    (:real^?374013) DIFF
    (closure:(real^?374013->bool)->real^?374013->bool)
    (s:real^?374013->bool) [1] by StringToTactic "\n    rewrite closure_DEF GSYM TOPSPACE_EUCLIDEAN  interior_DEF;\n    simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN InteriorComplement;\n ";
|miz});;

let CONNECTED_INTERMEDIATE_CLOSURE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3342:4:CONNECTED_INTERMEDIATE_CLOSURE:0" {miz|!(s:real^?374040->bool) (t:real^?374040->bool).
    (connected:(real^?374040->bool)->bool) (s:real^?374040->bool) /\
    (s:real^?374040->bool) SUBSET (t:real^?374040->bool) /\
    (t:real^?374040->bool) SUBSET
    (closure:(real^?374040->bool)->real^?374040->bool)
    (s:real^?374040->bool)
    ==> (connected:(real^?374040->bool)->bool) (t:real^?374040->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF connected_DEF ConnectedIntermediateClosure";
|miz});;

let CONNECTED_CLOSURE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3346:4:CONNECTED_CLOSURE:0" {miz|!(s:real^?374049->bool).
    (connected:(real^?374049->bool)->bool) (s:real^?374049->bool)
    ==> (connected:(real^?374049->bool)->bool)
        ((closure:(real^?374049->bool)->real^?374049->bool)
        (s:real^?374049->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF connected_DEF ConnectedClosure";
|miz});;

let CONNECTED_UNION_STRONG = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3350:4:CONNECTED_UNION_STRONG:0" {miz|!(s:real^?374072->bool) (t:real^?374072->bool).
    (connected:(real^?374072->bool)->bool) (s:real^?374072->bool) /\
    (connected:(real^?374072->bool)->bool) (t:real^?374072->bool) /\
    ~((closure:(real^?374072->bool)->real^?374072->bool)
      (s:real^?374072->bool) INTER
      (t:real^?374072->bool) =
      {})
    ==> (connected:(real^?374072->bool)->bool)
        ((s:real^?374072->bool) UNION (t:real^?374072->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF connected_DEF ConnectedUnionStrong";
|miz});;

let INTERIOR_DIFF = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3355:4:INTERIOR_DIFF:0" {miz|!(s:real^?374111->bool) (t:real^?374111->bool).
    (interior:(real^?374111->bool)->real^?374111->bool)
    ((s:real^?374111->bool) DIFF (t:real^?374111->bool)) =
    (interior:(real^?374111->bool)->real^?374111->bool)
    (s:real^?374111->bool) DIFF
    (closure:(real^?374111->bool)->real^?374111->bool)
    (t:real^?374111->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF interior_DEF InteriorDiff";
|miz});;

let CLOSED_IN_LIMPT = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3359:4:CLOSED_IN_LIMPT:0" {miz|!(s:real^?374145->bool) (t:real^?374145->bool).
    (closed_in:(real^?374145)topology->(real^?374145->bool)->bool)
    ((subtopology:(real^?374145)topology->(real^?374145->bool)->(real^?374145)topology)
     (euclidean:(real^?374145)topology)
    (t:real^?374145->bool))
    (s:real^?374145->bool) =
    ((s:real^?374145->bool) SUBSET (t:real^?374145->bool) /\
     (!(x:real^?374145).
          (x:real^?374145) limit_point_of (s:real^?374145->bool) /\
          (x:real^?374145) IN (t:real^?374145->bool)
          ==> (x:real^?374145) IN (s:real^?374145->bool))) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF limit_point_of_DEF ClosedInLimpt_ALT";
|miz});;

let CLOSED_IN_INTER_CLOSURE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3364:4:CLOSED_IN_INTER_CLOSURE:0" {miz|!(s:real^?374177->bool) (t:real^?374177->bool).
    (closed_in:(real^?374177)topology->(real^?374177->bool)->bool)
    ((subtopology:(real^?374177)topology->(real^?374177->bool)->(real^?374177)topology)
     (euclidean:(real^?374177)topology)
    (s:real^?374177->bool))
    (t:real^?374177->bool) =
    (s:real^?374177->bool) INTER
    (closure:(real^?374177->bool)->real^?374177->bool)
    (t:real^?374177->bool) =
    (t:real^?374177->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF limit_point_of_DEF ClosedInInterClosure";
|miz});;

let INTERIOR_CLOSURE_IDEMP = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3368:4:INTERIOR_CLOSURE_IDEMP:0" {miz|!(s:real^?374197->bool).
    (interior:(real^?374197->bool)->real^?374197->bool)
    ((closure:(real^?374197->bool)->real^?374197->bool)
    ((interior:(real^?374197->bool)->real^?374197->bool)
    ((closure:(real^?374197->bool)->real^?374197->bool)
    (s:real^?374197->bool)))) =
    (interior:(real^?374197->bool)->real^?374197->bool)
    ((closure:(real^?374197->bool)->real^?374197->bool)
    (s:real^?374197->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF interior_DEF InteriorClosureIdemp";
|miz});;

let CLOSURE_INTERIOR_IDEMP = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3372:4:CLOSURE_INTERIOR_IDEMP:0" {miz|!(s:real^?374217->bool).
    (closure:(real^?374217->bool)->real^?374217->bool)
    ((interior:(real^?374217->bool)->real^?374217->bool)
    ((closure:(real^?374217->bool)->real^?374217->bool)
    ((interior:(real^?374217->bool)->real^?374217->bool)
    (s:real^?374217->bool)))) =
    (closure:(real^?374217->bool)->real^?374217->bool)
    ((interior:(real^?374217->bool)->real^?374217->bool)
    (s:real^?374217->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF interior_DEF ClosureInteriorIdemp";
|miz});;

let INTERIOR_CLOSED_UNION_EMPTY_INTERIOR = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3376:4:INTERIOR_CLOSED_UNION_EMPTY_INTERIOR:0" {miz|!(s:real^?374248->bool) (t:real^?374248->bool).
    (closed:(real^?374248->bool)->bool) (s:real^?374248->bool) /\
    (interior:(real^?374248->bool)->real^?374248->bool)
    (t:real^?374248->bool) =
    {}
    ==> (interior:(real^?374248->bool)->real^?374248->bool)
        ((s:real^?374248->bool) UNION (t:real^?374248->bool)) =
        (interior:(real^?374248->bool)->real^?374248->bool)
        (s:real^?374248->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN interior_DEF InteriorClosedUnionEmptyInterior";
|miz});;

let INTERIOR_UNION_EQ_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3380:4:INTERIOR_UNION_EQ_EMPTY:0" {miz|!(s:real^?374265->bool) (t:real^?374265->bool).
    (closed:(real^?374265->bool)->bool) (s:real^?374265->bool) \/
    (closed:(real^?374265->bool)->bool) (t:real^?374265->bool)
    ==> ((interior:(real^?374265->bool)->real^?374265->bool)
         ((s:real^?374265->bool) UNION (t:real^?374265->bool)) =
         {}) =
        ((interior:(real^?374265->bool)->real^?374265->bool)
         (s:real^?374265->bool) =
         {} /\
         (interior:(real^?374265->bool)->real^?374265->bool)
         (t:real^?374265->bool) =
         {}) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN interior_DEF InteriorUnionEqEmpty";
|miz});;

let NOWHERE_DENSE_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3385:4:NOWHERE_DENSE_UNION:0" {miz|!(s:real^?374329->bool) (t:real^?374329->bool).
    ((interior:(real^?374329->bool)->real^?374329->bool)
     ((closure:(real^?374329->bool)->real^?374329->bool)
     ((s:real^?374329->bool) UNION (t:real^?374329->bool))) =
     {}) =
    ((interior:(real^?374329->bool)->real^?374329->bool)
     ((closure:(real^?374329->bool)->real^?374329->bool)
     (s:real^?374329->bool)) =
     {} /\
     (interior:(real^?374329->bool)->real^?374329->bool)
     ((closure:(real^?374329->bool)->real^?374329->bool)
     (t:real^?374329->bool)) =
     {}) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF interior_DEF NowhereDenseUnion";
|miz});;

let NOWHERE_DENSE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3390:4:NOWHERE_DENSE:0" {miz|!(s:real^?374344->bool).
    ((interior:(real^?374344->bool)->real^?374344->bool)
     ((closure:(real^?374344->bool)->real^?374344->bool)
     (s:real^?374344->bool)) =
     {}) =
    (!(t:real^?374344->bool).
         (open:(real^?374344->bool)->bool) (t:real^?374344->bool) /\
         ~((t:real^?374344->bool) = {})
         ==> (?(u:real^?374344->bool).
                  (open:(real^?374344->bool)->bool)
                  (u:real^?374344->bool) /\
                  ~((u:real^?374344->bool) = {}) /\
                  (u:real^?374344->bool) SUBSET (t:real^?374344->bool) /\
                  (u:real^?374344->bool) INTER (s:real^?374344->bool) =
                  {})) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN interior_DEF closure_DEF OPEN_IN NowhereDense";
|miz});;

let INTERIOR_CLOSURE_INTER_OPEN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3395:4:INTERIOR_CLOSURE_INTER_OPEN:0" {miz|!(s:real^?374425->bool) (t:real^?374425->bool).
    (open:(real^?374425->bool)->bool) (s:real^?374425->bool) /\
    (open:(real^?374425->bool)->bool) (t:real^?374425->bool)
    ==> (interior:(real^?374425->bool)->real^?374425->bool)
        ((closure:(real^?374425->bool)->real^?374425->bool)
        ((s:real^?374425->bool) INTER (t:real^?374425->bool))) =
        (interior:(real^?374425->bool)->real^?374425->bool)
        ((closure:(real^?374425->bool)->real^?374425->bool)
        (s:real^?374425->bool)) INTER
        (interior:(real^?374425->bool)->real^?374425->bool)
        ((closure:(real^?374425->bool)->real^?374425->bool)
        (t:real^?374425->bool)) [1] by StepToTactic " simplify interior_DEF closure_DEF OPEN_IN InteriorClosureInterOpen";
|miz});;

let CLOSURE_INTERIOR_UNION_CLOSED = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3400:4:CLOSURE_INTERIOR_UNION_CLOSED:0" {miz|!(s:real^?374463->bool) (t:real^?374463->bool).
    (closed:(real^?374463->bool)->bool) (s:real^?374463->bool) /\
    (closed:(real^?374463->bool)->bool) (t:real^?374463->bool)
    ==> (closure:(real^?374463->bool)->real^?374463->bool)
        ((interior:(real^?374463->bool)->real^?374463->bool)
        ((s:real^?374463->bool) UNION (t:real^?374463->bool))) =
        (closure:(real^?374463->bool)->real^?374463->bool)
        ((interior:(real^?374463->bool)->real^?374463->bool)
        (s:real^?374463->bool)) UNION
        (closure:(real^?374463->bool)->real^?374463->bool)
        ((interior:(real^?374463->bool)->real^?374463->bool)
        (t:real^?374463->bool)) [1] by StepToTactic " simplify interior_DEF closure_DEF CLOSED_IN ClosureInteriorUnionClosed";
|miz});;

let REGULAR_OPEN_INTER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3405:4:REGULAR_OPEN_INTER:0" {miz|!(s:real^?374490->bool) (t:real^?374490->bool).
    (interior:(real^?374490->bool)->real^?374490->bool)
    ((closure:(real^?374490->bool)->real^?374490->bool)
    (s:real^?374490->bool)) =
    (s:real^?374490->bool) /\
    (interior:(real^?374490->bool)->real^?374490->bool)
    ((closure:(real^?374490->bool)->real^?374490->bool)
    (t:real^?374490->bool)) =
    (t:real^?374490->bool)
    ==> (interior:(real^?374490->bool)->real^?374490->bool)
        ((closure:(real^?374490->bool)->real^?374490->bool)
        ((s:real^?374490->bool) INTER (t:real^?374490->bool))) =
        (s:real^?374490->bool) INTER (t:real^?374490->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN interior_DEF closure_DEF RegularOpenInter";
|miz});;

let REGULAR_CLOSED_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3410:4:REGULAR_CLOSED_UNION:0" {miz|!(s:real^?374530->bool) (t:real^?374530->bool).
    (closure:(real^?374530->bool)->real^?374530->bool)
    ((interior:(real^?374530->bool)->real^?374530->bool)
    (s:real^?374530->bool)) =
    (s:real^?374530->bool) /\
    (closure:(real^?374530->bool)->real^?374530->bool)
    ((interior:(real^?374530->bool)->real^?374530->bool)
    (t:real^?374530->bool)) =
    (t:real^?374530->bool)
    ==> (closure:(real^?374530->bool)->real^?374530->bool)
        ((interior:(real^?374530->bool)->real^?374530->bool)
        ((s:real^?374530->bool) UNION (t:real^?374530->bool))) =
        (s:real^?374530->bool) UNION (t:real^?374530->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN interior_DEF closure_DEF RegularClosedUnion";
|miz});;

let DIFF_CLOSURE_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3415:4:DIFF_CLOSURE_SUBSET:0" {miz|!(s:real^?374564->bool) (t:real^?374564->bool).
    (closure:(real^?374564->bool)->real^?374564->bool)
    (s:real^?374564->bool) DIFF
    (closure:(real^?374564->bool)->real^?374564->bool)
    (t:real^?374564->bool) SUBSET
    (closure:(real^?374564->bool)->real^?374564->bool)
    ((s:real^?374564->bool) DIFF (t:real^?374564->bool)) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF DiffClosureSubset";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Frontier (aka boundary).                                                  *)
(* ------------------------------------------------------------------------- *)

let frontier_DEF = NewDefinition `;
  frontier = Frontier euclidean`;;

let frontier = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3426:4:frontier:0" {miz|!(s:real^?374591->bool).
    (frontier:(real^?374591->bool)->real^?374591->bool)
    (s:real^?374591->bool) =
    (closure:(real^?374591->bool)->real^?374591->bool)
    (s:real^?374591->bool) DIFF
    (interior:(real^?374591->bool)->real^?374591->bool)
    (s:real^?374591->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF closure_DEF interior_DEF Frontier_THM";
|miz});;

let FRONTIER_CLOSED = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3430:4:FRONTIER_CLOSED:0" {miz|!(s:real^?374600->bool).
    (closed:(real^?374600->bool)->bool)
    ((frontier:(real^?374600->bool)->real^?374600->bool)
    (s:real^?374600->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF CLOSED_IN FrontierClosed";
|miz});;

let FRONTIER_CLOSURES = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3434:4:FRONTIER_CLOSURES:0" {miz|!(s:real^?374617->bool).
    (frontier:(real^?374617->bool)->real^?374617->bool)
    (s:real^?374617->bool) =
    (closure:(real^?374617->bool)->real^?374617->bool)
    (s:real^?374617->bool) INTER
    (closure:(real^?374617->bool)->real^?374617->bool)
    ((:real^?374617) DIFF (s:real^?374617->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF closure_DEF FrontierClosures";
|miz});;

let FRONTIER_STRADDLE = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3438:4:FRONTIER_STRADDLE:0" {miz|!(a:real^?374637) (s:real^?374637->bool).
    ((a:real^?374637) IN
     (frontier:(real^?374637->bool)->real^?374637->bool)
     (s:real^?374637->bool)) =
    (!(e:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
         ==> (?(x:real^?374637).
                  (x:real^?374637) IN (s:real^?374637->bool) /\
                  (real_lt:real->real->bool)
                  ((distance:real^?374637#real^?374637->real)
                  ((a:real^?374637),(x:real^?374637)))
                  (e:real)) /\
             (?(x:real^?374637).
                  ~((x:real^?374637) IN (s:real^?374637->bool)) /\
                  (real_lt:real->real->bool)
                  ((distance:real^?374637#real^?374637->real)
                  ((a:real^?374637),(x:real^?374637)))
                  (e:real))) [1] by StringToTactic "\n    simplify SUBSET_UNIV IN_UNIV TOPSPACE_EUCLIDEAN frontier_DEF closure_DEF FrontierStraddle GSYM OPEN_IN;\n    fol IN_BALL SUBSET OPEN_CONTAINS_BALL CENTRE_IN_BALL OPEN_BALL;\n ";
|miz});;

let FRONTIER_SUBSET_CLOSED = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3448:4:FRONTIER_SUBSET_CLOSED:0" {miz|!(s:real^?374700->bool).
    (closed:(real^?374700->bool)->bool) (s:real^?374700->bool)
    ==> (frontier:(real^?374700->bool)->real^?374700->bool)
        (s:real^?374700->bool) SUBSET
        (s:real^?374700->bool) [1] by StepToTactic " fol frontier_DEF CLOSED_IN FrontierSubsetClosed";
|miz});;

let FRONTIER_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3452:4:FRONTIER_EMPTY:0" {miz|(frontier:(real^?374711->bool)->real^?374711->bool) {} = {} [1] by StepToTactic " fol frontier_DEF FrontierEmpty";
|miz});;

let FRONTIER_UNIV = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3456:4:FRONTIER_UNIV:0" {miz|(frontier:(real^?374719->bool)->real^?374719->bool) (:real^?374719) =
{} [1] by StepToTactic " fol frontier_DEF TOPSPACE_EUCLIDEAN FrontierUniv";
|miz});;

let FRONTIER_SUBSET_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3460:4:FRONTIER_SUBSET_EQ:0" {miz|!(s:real^?374733->bool).
    ((frontier:(real^?374733->bool)->real^?374733->bool)
     (s:real^?374733->bool) SUBSET
     (s:real^?374733->bool)) =
    (closed:(real^?374733->bool)->bool) (s:real^?374733->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF CLOSED_IN FrontierSubsetEq";
|miz});;

let FRONTIER_COMPLEMENT = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3464:4:FRONTIER_COMPLEMENT:0" {miz|!(s:real^?374751->bool).
    (frontier:(real^?374751->bool)->real^?374751->bool)
    ((:real^?374751) DIFF (s:real^?374751->bool)) =
    (frontier:(real^?374751->bool)->real^?374751->bool)
    (s:real^?374751->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF FrontierComplement";
|miz});;

let FRONTIER_DISJOINT_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3468:4:FRONTIER_DISJOINT_EQ:0" {miz|!(s:real^?374766->bool).
    ((frontier:(real^?374766->bool)->real^?374766->bool)
     (s:real^?374766->bool) INTER
     (s:real^?374766->bool) =
     {}) =
    (open:(real^?374766->bool)->bool) (s:real^?374766->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF OPEN_IN FrontierDisjointEq";
|miz});;

let FRONTIER_INTER_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3472:4:FRONTIER_INTER_SUBSET:0" {miz|!(s:real^?374793->bool) (t:real^?374793->bool).
    (frontier:(real^?374793->bool)->real^?374793->bool)
    ((s:real^?374793->bool) INTER (t:real^?374793->bool)) SUBSET
    (frontier:(real^?374793->bool)->real^?374793->bool)
    (s:real^?374793->bool) UNION
    (frontier:(real^?374793->bool)->real^?374793->bool)
    (t:real^?374793->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF FrontierInterSubset";
|miz});;

let FRONTIER_UNION_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3476:4:FRONTIER_UNION_SUBSET:0" {miz|!(s:real^?374817->bool) (t:real^?374817->bool).
    (frontier:(real^?374817->bool)->real^?374817->bool)
    ((s:real^?374817->bool) UNION (t:real^?374817->bool)) SUBSET
    (frontier:(real^?374817->bool)->real^?374817->bool)
    (s:real^?374817->bool) UNION
    (frontier:(real^?374817->bool)->real^?374817->bool)
    (t:real^?374817->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF FrontierUnionSubset";
|miz});;

let FRONTIER_INTERIORS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3480:4:FRONTIER_INTERIORS:0" {miz|parameter s be real^?374834->bool;
(frontier:(real^?374834->bool)->real^?374834->bool)
(s:real^?374834->bool) =
(:real^?374834) DIFF
(interior:(real^?374834->bool)->real^?374834->bool)
(s:real^?374834->bool) DIFF
(interior:(real^?374834->bool)->real^?374834->bool)
((:real^?374834) DIFF (s:real^?374834->bool)) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF interior_DEF FrontierInteriors";
|miz});;

let FRONTIER_FRONTIER_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3484:4:FRONTIER_FRONTIER_SUBSET:0" {miz|!(s:real^?374852->bool).
    (frontier:(real^?374852->bool)->real^?374852->bool)
    ((frontier:(real^?374852->bool)->real^?374852->bool)
    (s:real^?374852->bool)) SUBSET
    (frontier:(real^?374852->bool)->real^?374852->bool)
    (s:real^?374852->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF FrontierFrontierSubset";
|miz});;

let INTERIOR_FRONTIER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3488:4:INTERIOR_FRONTIER:0" {miz|!(s:real^?374875->bool).
    (interior:(real^?374875->bool)->real^?374875->bool)
    ((frontier:(real^?374875->bool)->real^?374875->bool)
    (s:real^?374875->bool)) =
    (interior:(real^?374875->bool)->real^?374875->bool)
    ((closure:(real^?374875->bool)->real^?374875->bool)
    (s:real^?374875->bool)) DIFF
    (closure:(real^?374875->bool)->real^?374875->bool)
    ((interior:(real^?374875->bool)->real^?374875->bool)
    (s:real^?374875->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN interior_DEF frontier_DEF closure_DEF InteriorFrontier";
|miz});;

let INTERIOR_FRONTIER_EMPTY = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3492:4:INTERIOR_FRONTIER_EMPTY:0" {miz|!(s:real^?374886->bool).
    (open:(real^?374886->bool)->bool) (s:real^?374886->bool) \/
    (closed:(real^?374886->bool)->bool) (s:real^?374886->bool)
    ==> (interior:(real^?374886->bool)->real^?374886->bool)
        ((frontier:(real^?374886->bool)->real^?374886->bool)
        (s:real^?374886->bool)) =
        {} [1] by StepToTactic " fol OPEN_IN CLOSED_IN interior_DEF frontier_DEF InteriorFrontierEmpty";
|miz});;

let UNION_FRONTIER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3496:4:UNION_FRONTIER:0" {miz|!(s:real^?374938->bool) (t:real^?374938->bool).
    (frontier:(real^?374938->bool)->real^?374938->bool)
    (s:real^?374938->bool) UNION
    (frontier:(real^?374938->bool)->real^?374938->bool)
    (t:real^?374938->bool) =
    (frontier:(real^?374938->bool)->real^?374938->bool)
    ((s:real^?374938->bool) UNION (t:real^?374938->bool)) UNION
    (frontier:(real^?374938->bool)->real^?374938->bool)
    ((s:real^?374938->bool) INTER (t:real^?374938->bool)) UNION
    (frontier:(real^?374938->bool)->real^?374938->bool)
    (s:real^?374938->bool) INTER
    (frontier:(real^?374938->bool)->real^?374938->bool)
    (t:real^?374938->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF UnionFrontier";
|miz});;

let CONNECTED_INTER_FRONTIER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3501:4:CONNECTED_INTER_FRONTIER:0" {miz|!(s:real^?374980->bool) (t:real^?374980->bool).
    (connected:(real^?374980->bool)->bool) (s:real^?374980->bool) /\
    ~((s:real^?374980->bool) INTER (t:real^?374980->bool) = {}) /\
    ~((s:real^?374980->bool) DIFF (t:real^?374980->bool) = {})
    ==> ~((s:real^?374980->bool) INTER
          (frontier:(real^?374980->bool)->real^?374980->bool)
          (t:real^?374980->bool) =
          {}) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN connected_DEF frontier_DEF ConnectedInterFrontier";
|miz});;

let INTERIOR_CLOSED_EQ_EMPTY_AS_FRONTIER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3506:4:INTERIOR_CLOSED_EQ_EMPTY_AS_FRONTIER:0" {miz|!(s:real^?375006->bool).
    ((closed:(real^?375006->bool)->bool) (s:real^?375006->bool) /\
     (interior:(real^?375006->bool)->real^?375006->bool)
     (s:real^?375006->bool) =
     {}) =
    (?(t:real^?375006->bool).
         (open:(real^?375006->bool)->bool) (t:real^?375006->bool) /\
         (s:real^?375006->bool) =
         (frontier:(real^?375006->bool)->real^?375006->bool)
         (t:real^?375006->bool)) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN CLOSED_IN interior_DEF OPEN_IN frontier_DEF InteriorClosedEqEmptyAsFrontier";
|miz});;

let FRONTIER_UNION = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3510:4:FRONTIER_UNION:0" {miz|!(s:real^?375048->bool) (t:real^?375048->bool).
    (closure:(real^?375048->bool)->real^?375048->bool)
    (s:real^?375048->bool) INTER
    (closure:(real^?375048->bool)->real^?375048->bool)
    (t:real^?375048->bool) =
    {}
    ==> (frontier:(real^?375048->bool)->real^?375048->bool)
        ((s:real^?375048->bool) UNION (t:real^?375048->bool)) =
        (frontier:(real^?375048->bool)->real^?375048->bool)
        (s:real^?375048->bool) UNION
        (frontier:(real^?375048->bool)->real^?375048->bool)
        (t:real^?375048->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF closure_DEF FrontierUnion";
|miz});;

let CLOSURE_UNION_FRONTIER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3515:4:CLOSURE_UNION_FRONTIER:0" {miz|!(s:real^?375063->bool).
    (closure:(real^?375063->bool)->real^?375063->bool)
    (s:real^?375063->bool) =
    (s:real^?375063->bool) UNION
    (frontier:(real^?375063->bool)->real^?375063->bool)
    (s:real^?375063->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN closure_DEF frontier_DEF ClosureUnionFrontier";
|miz});;

let FRONTIER_INTERIOR_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3519:4:FRONTIER_INTERIOR_SUBSET:0" {miz|!(s:real^?375077->bool).
    (frontier:(real^?375077->bool)->real^?375077->bool)
    ((interior:(real^?375077->bool)->real^?375077->bool)
    (s:real^?375077->bool)) SUBSET
    (frontier:(real^?375077->bool)->real^?375077->bool)
    (s:real^?375077->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF interior_DEF FrontierInteriorSubset";
|miz});;

let FRONTIER_CLOSURE_SUBSET = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3523:4:FRONTIER_CLOSURE_SUBSET:0" {miz|!(s:real^?375091->bool).
    (frontier:(real^?375091->bool)->real^?375091->bool)
    ((closure:(real^?375091->bool)->real^?375091->bool)
    (s:real^?375091->bool)) SUBSET
    (frontier:(real^?375091->bool)->real^?375091->bool)
    (s:real^?375091->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF closure_DEF FrontierClosureSubset";
|miz});;

let SET_DIFF_FRONTIER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3527:4:SET_DIFF_FRONTIER:0" {miz|!(s:real^?375106->bool).
    (s:real^?375106->bool) DIFF
    (frontier:(real^?375106->bool)->real^?375106->bool)
    (s:real^?375106->bool) =
    (interior:(real^?375106->bool)->real^?375106->bool)
    (s:real^?375106->bool) [1] by StepToTactic " simplify SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF interior_DEF SetDiffFrontier";
|miz});;

let FRONTIER_INTER_SUBSET_INTER = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/Topology.ml:3531:4:FRONTIER_INTER_SUBSET_INTER:0" {miz|!(s:real^?375140->bool) (t:real^?375140->bool).
    (frontier:(real^?375140->bool)->real^?375140->bool)
    ((s:real^?375140->bool) INTER (t:real^?375140->bool)) SUBSET
    (closure:(real^?375140->bool)->real^?375140->bool)
    (s:real^?375140->bool) INTER
    (frontier:(real^?375140->bool)->real^?375140->bool)
    (t:real^?375140->bool) UNION
    (frontier:(real^?375140->bool)->real^?375140->bool)
    (s:real^?375140->bool) INTER
    (closure:(real^?375140->bool)->real^?375140->bool)
    (t:real^?375140->bool) [1] by StepToTactic " fol SUBSET_UNIV TOPSPACE_EUCLIDEAN frontier_DEF closure_DEF FrontierInterSubsetInter";
|miz});;

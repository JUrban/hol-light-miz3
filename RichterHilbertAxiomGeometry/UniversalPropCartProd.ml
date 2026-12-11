(*                (c) Copyright, Bill Richter 2013                           *)
(*          Distributed under the same license as HOL Light                  *)
(*                                                                           *)
(* Definitions of FunctionSpace and FunctionComposition.   A proof that the  *)
(* Cartesian product satisfies the universal property that given functions   *)
(* α ∈ M → A and β ∈ M → B, there is a unique γ ∈ M → A ∏ B whose            *)
(* projections to A and B are f and g.                                       *)

needs "RichterHilbertAxiomGeometry/readable.ml";;

ParseAsInfix("∉",(11, "right"));;
ParseAsInfix("∏",(20, "right"));;
ParseAsInfix("∘",(20, "right"));;
ParseAsInfix("→",(13,"right"));;

(*
∉ |- ∀a l. a ∉ l ⇔ ¬(a ∈ l)

CartesianProduct
  |- ∀X Y. X ∏ Y = {x,y | x ∈ X ∧ y ∈ Y}

FUNCTION |- ∀α. FUNCTION α ⇔
             (∃f s t.  α = t,f,s ∧
                  (∀x. x ∈ s ⇒ f x ∈ t) ∧ (∀x. x ∉ s ⇒ f x = (@y. T)))

SOURCE |- ∀α. SOURCE α = SND (SND α)

FUN |- ∀α. FUN α = FST (SND α)

TARGET |- ∀α. TARGET α = FST α

FunctionSpace
  |- ∀s t.  s → t = {α | FUNCTION α ∧ s = SOURCE α ∧ t = TARGET α}

makeFunction
  |- ∀t f s. makeFunction t f s = t,(λx. if x ∈ s then f x else @y. T),s

Projection1Function
  |- ∀X Y. Pi1 X Y = makeFunction X FST (X ∏ Y)

Projection2Function
  |- ∀X Y. Pi2 X Y = makeFunction Y SND (X ∏ Y)

FunctionComposition
  |- ∀α β.  α ∘ β = makeFunction (TARGET α) (FUN α o FUN β) (SOURCE β)

IN_CartesianProduct
  |- ∀X Y x y. x,y ∈ X ∏ Y ⇔ x ∈ X ∧ y ∈ Y

CartesianFstSnd
  |- ∀pair. pair ∈ X ∏ Y ⇒ FST pair ∈ X ∧ SND pair ∈ Y

FUNCTION_EQ
  |- ∀α β.  FUNCTION α ∧ FUNCTION β ∧ SOURCE α = SOURCE β ∧ FUN α = FUN β ∧
        TARGET α = TARGET β  ⇒  α = β

IN_FunctionSpace
  |- ∀s t α.  α ∈ s → t ⇔
         FUNCTION α ∧ s = SOURCE α ∧ t = TARGET α

makeFunction_EQ
  |- ∀f g s t.  (∀x. x ∈ s ⇒ f x = g x)
         ⇒ makeFunction t f s = makeFunction t g s

makeFunctionyieldsFUN
  |- ∀α g t f s.  α = makeFunction t f s ∧ g = FUN α
         ⇒ ∀x. x ∈ s ⇒ f x = g x

makeFunctionEq
  |- ∀α β f g s t.
         α = makeFunction t f s ∧ β = makeFunction t g s ∧
         (∀x. x ∈ s ⇒ f x = g x)  ⇒  α = β

FunctionSpaceOnSource
  |- ∀α f s t.  α ∈ s → t ∧ f = FUN α  ⇒  (∀x. x ∈ s ⇒ f x ∈ t)

FunctionSpaceOnOffSource
  |- ∀α f s t.  α ∈ s → t ∧ f = FUN α
         ⇒ (∀x. x ∈ s ⇒ f x ∈ t) ∧ (∀x. x ∉ s ⇒ f x = (@y. T))

ImpliesTruncatedFunctionSpace
  |- ∀α s t f.
         α = makeFunction t f s ∧ (∀x. x ∈ s ⇒ f x ∈ t)
         ⇒ α ∈ s → t

FunFunctionSpaceImplyFunction
  |- ∀α s t f.  α ∈ s → t ∧ f = FUN α  ⇒  α = makeFunction t f s

UseFunctionComposition
  |- ∀α β u f t g s.
         α = makeFunction u f t ∧ β = makeFunction t g s ∧ β ∈ s → t
         ⇒ α ∘ β = makeFunction u (f o g) s

PairProjectionFunctions
  |- ∀X Y. Pi1 X Y ∈ X ∏ Y → X ∧ Pi2 X Y ∈ X ∏ Y → Y

UniversalPropertyProduct
  |- ∀M A B α β.  α ∈ M → A ∧ β ∈ M → B
                    ⇒ (∃!γ. γ ∈ M → A ∏ B ∧
                       Pi1 A B ∘ γ = α ∧ Pi2 A B ∘ γ = β)

*)

let NOTIN = NewDefinition `;
  ∀a l. a ∉ l ⇔ ¬(a ∈ l)`;;

let CartesianProduct = NewDefinition `;
  ∀X Y. X ∏ Y = {x,y | x ∈ X ∧ y ∈ Y}`;;

let FUNCTION = NewDefinition `;
  FUNCTION α  ⇔  ∃f s t. α = (t, f, s)  ∧
    (∀x. x IN s ⇒ f x  IN t) ∧ ∀x. x ∉ s ⇒ f x  = @y. T`;;

let SOURCE = NewDefinition `;
  SOURCE α = SND (SND α)`;;

let FUN = NewDefinition `;
  FUN α = FST (SND α)`;;

let TARGET = NewDefinition `;
  TARGET α = FST α`;;

let FunctionSpace = NewDefinition `;
  ∀s t. s → t = {α | FUNCTION α  ∧  s = SOURCE α  ∧ t = TARGET α}`;;

let makeFunction = NewDefinition `;
  ∀t f s. makeFunction t f s = (t, (λx. if x ∈ s then f x else @y. T), s)`;;

let Projection1Function = NewDefinition `;
  Pi1 X Y = makeFunction X FST (X ∏ Y)`;;

let Projection2Function = NewDefinition `;
  Pi2 X Y = makeFunction Y SND (X ∏ Y)`;;

let FunctionComposition = NewDefinition `;
  ∀α β.  α ∘ β = makeFunction (TARGET α) (FUN α o FUN β) (SOURCE β)`;;

let IN_CartesianProduct = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:138:4:IN_CartesianProduct:0" {miz|!(X:?143777->bool) (Y:?143780->bool) (x:?143777) (y:?143780).
    ((x:?143777),(y:?143780) IN
     (X:?143777->bool) prod (Y:?143780->bool)) =
    ((x:?143777) IN (X:?143777->bool) /\
     (y:?143780) IN (Y:?143780->bool)) [1] by StringToTactic "\n    rewrite IN_ELIM_THM CartesianProduct;     fol PAIR_EQ;    ";
|miz});;

let IN_CartesianProduct = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:145:4:IN_CartesianProduct:0" {miz|!(X:?143815->bool) (Y:?143818->bool) (x:?143815) (y:?143818).
    ((x:?143815),(y:?143818) IN
     (X:?143815->bool) prod (Y:?143818->bool)) =
    ((x:?143815) IN (X:?143815->bool) /\
     (y:?143818) IN (Y:?143818->bool)) [1] by StringToTactic "\n    rewrite IN_ELIM_THM CartesianProduct;     fol PAIR_EQ;    ";
|miz});;

let CartesianFstSnd = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:152:4:CartesianFstSnd:0" {miz|parameter X be ?143832->bool;
parameter Y be ?143833->bool;
!(pair:?143832#?143833).
    (pair:?143832#?143833) IN (X:?143832->bool) prod (Y:?143833->bool)
    ==> (FST:?143832#?143833->?143832) (pair:?143832#?143833) IN
        (X:?143832->bool) /\
        (SND:?143832#?143833->?143833) (pair:?143832#?143833) IN
        (Y:?143833->bool) [1] by StepToTactic " rewrite FORALL_PAIR_THM PAIR_EQ IN_CartesianProduct";
|miz});;

let FUNCTION_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:156:4:FUNCTION_EQ:0" {miz|!(alpha:(?143867->bool)#(?143868->?143867)#(?143868->bool)) (beta:(?143867->bool)#(?143868->?143867)#(?143868->bool)).
    (FUNCTION:(?143867->bool)#(?143868->?143867)#(?143868->bool)->bool)
    (alpha:(?143867->bool)#(?143868->?143867)#(?143868->bool)) /\
    (FUNCTION:(?143867->bool)#(?143868->?143867)#(?143868->bool)->bool)
    (beta:(?143867->bool)#(?143868->?143867)#(?143868->bool)) /\
    (SOURCE:(?143867->bool)#(?143868->?143867)#(?143868->bool)->?143868->bool)
    (alpha:(?143867->bool)#(?143868->?143867)#(?143868->bool)) =
    (SOURCE:(?143867->bool)#(?143868->?143867)#(?143868->bool)->?143868->bool)
    (beta:(?143867->bool)#(?143868->?143867)#(?143868->bool)) /\
    (FUN:(?143867->bool)#(?143868->?143867)#(?143868->bool)->?143868->?143867)
    (alpha:(?143867->bool)#(?143868->?143867)#(?143868->bool)) =
    (FUN:(?143867->bool)#(?143868->?143867)#(?143868->bool)->?143868->?143867)
    (beta:(?143867->bool)#(?143868->?143867)#(?143868->bool)) /\
    (TARGET:(?143867->bool)#(?143868->?143867)#(?143868->bool)->?143867->bool)
    (alpha:(?143867->bool)#(?143868->?143867)#(?143868->bool)) =
    (TARGET:(?143867->bool)#(?143868->?143867)#(?143868->bool)->?143867->bool)
    (beta:(?143867->bool)#(?143868->?143867)#(?143868->bool))
    ==> (alpha:(?143867->bool)#(?143868->?143867)#(?143868->bool)) =
        (beta:(?143867->bool)#(?143868->?143867)#(?143868->bool)) [1] by StepToTactic " simplify FORALL_PAIR_THM FUNCTION SOURCE TARGET FUN PAIR_EQ";
|miz});;

let IN_FunctionSpace = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:162:4:IN_FunctionSpace:0" {miz|!(s:?143928->bool) (t:?143927->bool) (alpha:(?143927->bool)#(?143928->?143927)#(?143928->bool)).
    ((alpha:(?143927->bool)#(?143928->?143927)#(?143928->bool)) IN
     (s:?143928->bool) ---> (t:?143927->bool)) =
    ((FUNCTION:(?143927->bool)#(?143928->?143927)#(?143928->bool)->bool)
     (alpha:(?143927->bool)#(?143928->?143927)#(?143928->bool)) /\
     (s:?143928->bool) =
     (SOURCE:(?143927->bool)#(?143928->?143927)#(?143928->bool)->?143928->bool)
     (alpha:(?143927->bool)#(?143928->?143927)#(?143928->bool)) /\
     (t:?143927->bool) =
     (TARGET:(?143927->bool)#(?143928->?143927)#(?143928->bool)->?143927->bool)
     (alpha:(?143927->bool)#(?143928->?143927)#(?143928->bool))) [1] by StepToTactic " rewrite IN_ELIM_THM FunctionSpace";
|miz});;

let makeFunction_EQ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:167:4:makeFunction_EQ:0" {miz|!(f:?143996->?143995) (g:?143996->?143995) (s:?143996->bool) (t:?143993).
    (!(x:?143996).
         (x:?143996) IN (s:?143996->bool)
         ==> (f:?143996->?143995) (x:?143996) =
             (g:?143996->?143995) (x:?143996))
    ==> (makeFunction:?143993->(?143996->?143995)->(?143996->bool)->?143993#(?143996->?143995)#(?143996->bool))
        (t:?143993)
        (f:?143996->?143995)
        (s:?143996->bool) =
        (makeFunction:?143993->(?143996->?143995)->(?143996->bool)->?143993#(?143996->?143995)#(?143996->bool))
        (t:?143993)
        (g:?143996->?143995)
        (s:?143996->bool) [1] by StepToTactic " simplify makeFunction NOTIN FUN_EQ_THM";
|miz});;

let makeFunctionyieldsFUN = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:172:4:makeFunctionyieldsFUN:0" {miz|!(alpha:?144027#(?144051->?144047)#(?144051->bool)) (g:?144051->?144047) 
    (t:?144027) (f:?144051->?144047) (s:?144051->bool).
    (alpha:?144027#(?144051->?144047)#(?144051->bool)) =
    (makeFunction:?144027->(?144051->?144047)->(?144051->bool)->?144027#(?144051->?144047)#(?144051->bool))
    (t:?144027)
    (f:?144051->?144047)
    (s:?144051->bool) /\
    (g:?144051->?144047) =
    (FUN:?144027#(?144051->?144047)#(?144051->bool)->?144051->?144047)
    (alpha:?144027#(?144051->?144047)#(?144051->bool))
    ==> (!(x:?144051).
             (x:?144051) IN (s:?144051->bool)
             ==> (f:?144051->?144047) (x:?144051) =
                 (g:?144051->?144047) (x:?144051)) [1] by StepToTactic " simplify makeFunction FORALL_PAIR_THM FUN PAIR_EQ";
|miz});;

let makeFunctionEq = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:177:4:makeFunctionEq:0" {miz|!(alpha:?144097#(?144114->?144110)#(?144114->bool)) (beta:?144097#(?144114->?144110)#(?144114->bool)) 
    (f:?144114->?144110) (g:?144114->?144110) (s:?144114->bool) (t:?144097).
    (alpha:?144097#(?144114->?144110)#(?144114->bool)) =
    (makeFunction:?144097->(?144114->?144110)->(?144114->bool)->?144097#(?144114->?144110)#(?144114->bool))
    (t:?144097)
    (f:?144114->?144110)
    (s:?144114->bool) /\
    (beta:?144097#(?144114->?144110)#(?144114->bool)) =
    (makeFunction:?144097->(?144114->?144110)->(?144114->bool)->?144097#(?144114->?144110)#(?144114->bool))
    (t:?144097)
    (g:?144114->?144110)
    (s:?144114->bool) /\
    (!(x:?144114).
         (x:?144114) IN (s:?144114->bool)
         ==> (f:?144114->?144110) (x:?144114) =
             (g:?144114->?144110) (x:?144114))
    ==> (alpha:?144097#(?144114->?144110)#(?144114->bool)) =
        (beta:?144097#(?144114->?144110)#(?144114->bool)) [1] by StepToTactic " simplify FORALL_PAIR_THM makeFunction PAIR_EQ";
|miz});;

let FunctionSpaceOnSource = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:182:4:FunctionSpaceOnSource:0" {miz|!(alpha:(?144163->bool)#(?144165->?144163)#(?144165->bool)) (f:?144165->?144163) 
    (s:?144165->bool) (t:?144163->bool).
    (alpha:(?144163->bool)#(?144165->?144163)#(?144165->bool)) IN
    (s:?144165->bool) ---> (t:?144163->bool) /\
    (f:?144165->?144163) =
    (FUN:(?144163->bool)#(?144165->?144163)#(?144165->bool)->?144165->?144163)
    (alpha:(?144163->bool)#(?144165->?144163)#(?144165->bool))
    ==> (!(x:?144165).
             (x:?144165) IN (s:?144165->bool)
             ==> (f:?144165->?144163) (x:?144165) IN (t:?144163->bool)) [1] by StringToTactic "\n    rewrite FORALL_PAIR_THM IN_FunctionSpace FUNCTION SOURCE TARGET PAIR_EQ FUN;\n    fol;    ";
|miz});;

let FunctionSpaceOnOffSource = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:191:4:FunctionSpaceOnOffSource:0" {miz|!(alpha:(?144232->bool)#(?144228->?144232)#(?144228->bool)) (f:?144228->?144232) 
    (s:?144228->bool) (t:?144232->bool).
    (alpha:(?144232->bool)#(?144228->?144232)#(?144228->bool)) IN
    (s:?144228->bool) ---> (t:?144232->bool) /\
    (f:?144228->?144232) =
    (FUN:(?144232->bool)#(?144228->?144232)#(?144228->bool)->?144228->?144232)
    (alpha:(?144232->bool)#(?144228->?144232)#(?144228->bool))
    ==> (!(x:?144228).
             (x:?144228) IN (s:?144228->bool)
             ==> (f:?144228->?144232) (x:?144228) IN (t:?144232->bool)) /\
        (!(x:?144228).
             (x:?144228) NOTIN (s:?144228->bool)
             ==> (f:?144228->?144232) (x:?144228) =
                 (@(y:?144232). (T:bool))) [1] by StringToTactic "\n    rewrite FORALL_PAIR_THM IN_FunctionSpace FUNCTION SOURCE TARGET PAIR_EQ FUN;\n    fol;    ";
|miz});;

let ImpliesTruncatedFunctionSpace = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:200:4:ImpliesTruncatedFunctionSpace:0" {miz|!(alpha:(?144281->bool)#(?144282->?144281)#(?144282->bool)) (s:?144282->bool) 
    (t:?144281->bool) (f:?144282->?144281).
    (alpha:(?144281->bool)#(?144282->?144281)#(?144282->bool)) =
    (makeFunction:(?144281->bool)->(?144282->?144281)->(?144282->bool)->(?144281->bool)#(?144282->?144281)#(?144282->bool))
    (t:?144281->bool)
    (f:?144282->?144281)
    (s:?144282->bool) /\
    (!(x:?144282).
         (x:?144282) IN (s:?144282->bool)
         ==> (f:?144282->?144281) (x:?144282) IN (t:?144281->bool))
    ==> (alpha:(?144281->bool)#(?144282->?144281)#(?144282->bool)) IN
        (s:?144282->bool) ---> (t:?144281->bool) [1] by StringToTactic "\n    rewrite FORALL_PAIR_THM IN_FunctionSpace makeFunction FUNCTION SOURCE TARGET NOTIN PAIR_EQ;\n    fol;\n ";
|miz});;

let FunFunctionSpaceImplyFunction = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:210:4:FunFunctionSpaceImplyFunction:0" {miz|!(alpha:(?144325->bool)#(?144326->?144325)#(?144326->bool)) (s:?144326->bool) 
    (t:?144325->bool) (f:?144326->?144325).
    (alpha:(?144325->bool)#(?144326->?144325)#(?144326->bool)) IN
    (s:?144326->bool) ---> (t:?144325->bool) /\
    (f:?144326->?144325) =
    (FUN:(?144325->bool)#(?144326->?144325)#(?144326->bool)->?144326->?144325)
    (alpha:(?144325->bool)#(?144326->?144325)#(?144326->bool))
    ==> (alpha:(?144325->bool)#(?144326->?144325)#(?144326->bool)) =
        (makeFunction:(?144325->bool)->(?144326->?144325)->(?144326->bool)->(?144325->bool)#(?144326->?144325)#(?144326->bool))
        (t:?144325->bool)
        (f:?144326->?144325)
        (s:?144326->bool) [1] by StringToTactic "\n    rewrite FORALL_PAIR_THM IN_FunctionSpace makeFunction FUNCTION SOURCE TARGET FUN NOTIN PAIR_EQ;\n    fol FUN_EQ_THM;\n ";
|miz});;

let UseFunctionComposition = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:219:4:UseFunctionComposition:0" {miz|!(alpha:?144400#(?144385->?144408)#(?144385->bool)) (beta:(?144385->bool)#(?144407->?144385)#(?144407->bool)) 
    (u:?144400) (f:?144385->?144408) (t:?144385->bool) (g:?144407->?144385) 
    (s:?144407->bool).
    (alpha:?144400#(?144385->?144408)#(?144385->bool)) =
    (makeFunction:?144400->(?144385->?144408)->(?144385->bool)->?144400#(?144385->?144408)#(?144385->bool))
    (u:?144400)
    (f:?144385->?144408)
    (t:?144385->bool) /\
    (beta:(?144385->bool)#(?144407->?144385)#(?144407->bool)) =
    (makeFunction:(?144385->bool)->(?144407->?144385)->(?144407->bool)->(?144385->bool)#(?144407->?144385)#(?144407->bool))
    (t:?144385->bool)
    (g:?144407->?144385)
    (s:?144407->bool) /\
    (beta:(?144385->bool)#(?144407->?144385)#(?144407->bool)) IN
    (s:?144407->bool) ---> (t:?144385->bool)
    ==> (alpha:?144400#(?144385->?144408)#(?144385->bool)) _o_
        (beta:(?144385->bool)#(?144407->?144385)#(?144407->bool)) =
        (makeFunction:?144400->(?144407->?144408)->(?144407->bool)->?144400#(?144407->?144408)#(?144407->bool))
        (u:?144400)
        ((f:?144385->?144408) o (g:?144407->?144385))
        (s:?144407->bool) [1] by StringToTactic "\n    rewrite FORALL_PAIR_THM makeFunction FunctionComposition SOURCE TARGET FUN BETA_THM o_THM IN_FunctionSpace FUNCTION SOURCE TARGET NOTIN PAIR_EQ;\n    intro_TAC ![u'] [f'] [t'] [t1] [g1] [s1] [u] [f] [t] [g] [s],\n    Halpha Hbeta Hbeta_st Hs Ht;\n    (!x. x IN s ==> g x IN t)     [g_st] by fol Hbeta_st Hbeta;\n    simplify Halpha GSYM Hs Hbeta g_st;\n ";
|miz});;

let PairProjectionFunctions = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:233:4:PairProjectionFunctions:0" {miz|!(X:?144462->bool) (Y:?144463->bool).
    (Pi1:(?144462->bool)->(?144463->bool)->(?144462->bool)#(?144462#?144463->?144462)#(?144462#?144463->bool))
    (X:?144462->bool)
    (Y:?144463->bool) IN
    (X:?144462->bool) prod (Y:?144463->bool) ---> (X:?144462->bool) /\
    (Pi2:(?144462->bool)->(?144463->bool)->(?144463->bool)#(?144462#?144463->?144463)#(?144462#?144463->bool))
    (X:?144462->bool)
    (Y:?144463->bool) IN
    (X:?144462->bool) prod (Y:?144463->bool) ---> (Y:?144463->bool) [1] by StringToTactic "\n    intro_TAC !X Y;\n    !pair. pair IN X prod Y  ==>  FST pair IN X  /\\  SND pair IN Y     [] by fol CartesianFstSnd;\n    fol Projection1Function Projection2Function - ImpliesTruncatedFunctionSpace;\n ";
|miz});;

let UniversalPropertyProduct = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/UniversalPropCartProd.ml:243:4:UniversalPropertyProduct:0" {miz|!(M:?144523->bool) (A:?144522->bool) (B:?144529->bool) (alpha:(?144522->bool)#(?144523->?144522)#(?144523->bool)) 
    (beta:(?144529->bool)#(?144523->?144529)#(?144523->bool)).
    (alpha:(?144522->bool)#(?144523->?144522)#(?144523->bool)) IN
    (M:?144523->bool) ---> (A:?144522->bool) /\
    (beta:(?144529->bool)#(?144523->?144529)#(?144523->bool)) IN
    (M:?144523->bool) ---> (B:?144529->bool)
    ==> (?!(gamma:(?144522#?144529->bool)#(?144523->?144522#?144529)#(?144523->bool)).
             (gamma:(?144522#?144529->bool)#(?144523->?144522#?144529)#(?144523->bool)) IN
             (M:?144523->bool) --->
             (A:?144522->bool) prod (B:?144529->bool) /\
             (Pi1:(?144522->bool)->(?144529->bool)->(?144522->bool)#(?144522#?144529->?144522)#(?144522#?144529->bool))
             (A:?144522->bool)
             (B:?144529->bool) _o_
             (gamma:(?144522#?144529->bool)#(?144523->?144522#?144529)#(?144523->bool)) =
             (alpha:(?144522->bool)#(?144523->?144522)#(?144523->bool)) /\
             (Pi2:(?144522->bool)->(?144529->bool)->(?144529->bool)#(?144522#?144529->?144529)#(?144522#?144529->bool))
             (A:?144522->bool)
             (B:?144529->bool) _o_
             (gamma:(?144522#?144529->bool)#(?144523->?144522#?144529)#(?144523->bool)) =
             (beta:(?144529->bool)#(?144523->?144529)#(?144523->bool))) [1] by StringToTactic "\n    intro_TAC !M A B alpha beta, H1;\n    consider f g such that f = FUN alpha /\\  g = FUN beta     [fgExist] by fol;\n    consider h such that h = \\ x. (f x,g x)     [hExists] by fol;\n    !x. x IN M  ==>  h x IN A prod B     [hProd] by fol hExists IN_CartesianProduct H1 fgExist FunctionSpaceOnSource;\n    consider gamma such that gamma = makeFunction (A prod B) h  M     [gammaExists] by fol;\n    gamma IN M ---> A prod B     [gammaFunSpace] by fol - hProd ImpliesTruncatedFunctionSpace;\n    !x. x IN M  ==>  (FST o h) x = f x  /\\   (SND o h) x = g x     [h_fg] by simplify hExists PAIR o_THM;\n    Pi1 A B _o_ gamma = makeFunction A (FST o h) M  /\\ \n    Pi2 A B _o_ gamma = makeFunction B (SND o h) M     [] by fol Projection1Function Projection2Function gammaExists  gammaFunSpace UseFunctionComposition;\n    Pi1 A B _o_ gamma = alpha  /\\   Pi2 A B _o_ gamma = beta     [gammaWorks] by fol - h_fg makeFunction_EQ H1 fgExist FunFunctionSpaceImplyFunction;\n   !theta.  theta IN M ---> A prod B  /\\   Pi1 A B _o_ theta = alpha  /\\   Pi2 A B _o_ theta = beta  ==> theta = gamma     []\n     proof\n      intro_TAC !theta, thetaWorks;\n      consider k such that k = FUN theta     [kExists] by fol;\n      theta = makeFunction (A prod B) k M     [thetaFUNk] by fol thetaWorks - FunFunctionSpaceImplyFunction;\n      alpha = makeFunction A (FST o k) M  /\\   beta = makeFunction B (SND o k) M     [] by fol Projection1Function Projection2Function thetaFUNk thetaWorks UseFunctionComposition;\n      !x. x IN M  ==>  f x = (FST o k) x /\\  g x = (SND o k) x     [fg_k] by fol ISPECL [alpha; f; A; (FST o k); M] makeFunctionyieldsFUN ISPECL [beta; g; B; (SND o k); M] makeFunctionyieldsFUN - fgExist;\n      !x. x IN M ==> k x = ((FST o k) x, (SND o k) x)     [] by fol PAIR o_THM;\n      !x. x IN M ==> k x = (f x, g x)     [] by fol - fg_k PAIR_EQ;\n      fol hExists thetaFUNk gammaExists  - makeFunctionEq;\n     qed;\n     fol gammaFunSpace gammaWorks - EXISTS_UNIQUE_THM;\n ";
|miz});;

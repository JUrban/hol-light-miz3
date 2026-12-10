(* ========================================================================= *)
(* General "reduction" properties of binary relations,                       *)
(* ========================================================================= *)

needs "Library/rstc.ml";;

(* ------------------------------------------------------------------------- *)
(* Field of a binary relation.                                               *)
(* ------------------------------------------------------------------------- *)

let fld = new_definition
  `fld(R) = {x | ?y. R x y \/ R y x}`;;

(* ------------------------------------------------------------------------ *)
(* Normality of a term w.r.t. a reduction relation                          *)
(* ------------------------------------------------------------------------ *)

let NORMAL = new_definition
  `NORMAL(R:A->A->bool) x <=> ~(?y. R x y)`;;

(* ------------------------------------------------------------------------ *)
(* Full Church-Rosser property.                                             *)
(*                                                                          *)
(* Note that we deviate from most term rewriting literature which call this *)
(* the "diamond property" and calls a relation "Church-Rosser" iff its RTC  *)
(* has the diamond property. But this seems simpler and more natural.       *)
(* ------------------------------------------------------------------------ *)

let CR = new_definition
  `CR(R:A->A->bool) <=> !x y1 y2. R x y1 /\ R x y2 ==> ?z. R y1 z /\ R y2 z`;;

(* ------------------------------------------------------------------------ *)
(* Weak Church-Rosser property, i.e. the rejoining may take several steps.  *)
(* ------------------------------------------------------------------------ *)

let WCR = new_definition
  `WCR(R:A->A->bool) <=>
   !x y1 y2. R x y1 /\ R x y2 ==> ?z. RTC R y1 z /\ RTC R y2 z`;;

(* ------------------------------------------------------------------------ *)
(* (Weak) normalization: every term has a normal form.                      *)
(* ------------------------------------------------------------------------ *)

let WN = new_definition
  `WN(R:A->A->bool) <=> !x. ?y. RTC R x y /\ NORMAL(R) y`;;

(* ------------------------------------------------------------------------ *)
(* Strong normalization: every reduction sequence terminates (Noetherian)   *)
(* ------------------------------------------------------------------------ *)

let SN = new_definition
  `SN(R:A->A->bool) <=> ~(?seq. !n. R (seq n) (seq (SUC n)))`;;

(* ------------------------------------------------------------------------- *)
(* Definition of a tree.                                                     *)
(* ------------------------------------------------------------------------- *)

let TREE = new_definition
  `TREE(R:A->A->bool) <=>
        (!y. ~(TC R y y)) /\
        ?a. a IN fld(R) /\
            !y. y IN fld(R) ==> (y = a) \/ TC R a y /\ ?!x. R x y`;;

(* ------------------------------------------------------------------------- *)
(* Local finiteness (finitely branching).                                    *)
(* ------------------------------------------------------------------------- *)

let LF = new_definition
  `LF(R:A->A->bool) <=> !x. FINITE {y | R x y}`;;

(* ------------------------------------------------------------------------- *)
(* Wellfoundedness apparatus for SN relations.                               *)
(* ------------------------------------------------------------------------- *)

let SN_WF = Miz3_inline.prove
 (`!R:A->A->bool. SN(R) <=> WF(INV R)`,
  ("@binding:Examples/reduct.ml:75:4:SN_WF:0", {miz|!(R:A->A->bool).
    (SN:(A->A->bool)->bool) (R:A->A->bool) =
    (WF:(A->A->bool)->bool)
    ((INV:(A->A->bool)->A->A->bool) (R:A->A->bool)) [1] by REWRITE_TAC [SN; WF_DCHAIN; INV];
|miz}));;

let SN_PRESERVE = Miz3_inline.prove
 (`!R:A->A->bool. SN(R) <=> !P. (!x. P x ==> ?y. P y /\ R x y) ==> ~(?x. P x)`,
  ("@binding:Examples/reduct.ml:79:4:SN_PRESERVE:0", {miz|!(R:A->A->bool).
    (SN:(A->A->bool)->bool) (R:A->A->bool) =
    (!(P:A->bool).
         (!(x:A).
              (P:A->bool) (x:A)
              ==> (?(y:A).
                       (P:A->bool) (y:A) /\ (R:A->A->bool) (x:A) (y:A)))
         ==> ~(?(x:A). (P:A->bool) (x:A))) [1]
proof
  !(R:A->A->bool).
      (!(P:A->bool).
           (?(x:A). (P:A->bool) (x:A))
           ==> (?(x:A).
                    (P:A->bool) (x:A) /\
                    (!(y:A).
                         (R:A->A->bool) (x:A) (y:A)
                         ==> ~(P:A->bool) (y:A)))) =
      (!(P:A->bool).
           (!(x:A).
                (P:A->bool) (x:A)
                ==> (?(y:A).
                         (P:A->bool) (y:A) /\
                         (R:A->A->bool) (x:A) (y:A)))
           ==> ~(?(x:A). (P:A->bool) (x:A))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SN_WF; WF; INV]),2;
|miz}));;

let SN_NOETHERIAN = Miz3_inline.prove
 (`!R:A->A->bool. SN(R) <=> !P. (!x. (!y. R x y ==> P y) ==> P x) ==> !x. P x`,
  ("@binding:Examples/reduct.ml:83:4:SN_NOETHERIAN:0", {miz|!(R:A->A->bool).
    (SN:(A->A->bool)->bool) (R:A->A->bool) =
    (!(P:A->bool).
         (!(x:A).
              (!(y:A).
                   (R:A->A->bool) (x:A) (y:A) ==> (P:A->bool) (y:A))
              ==> (P:A->bool) (x:A))
         ==> (!(x:A). (P:A->bool) (x:A))) [1] by REWRITE_TAC [WF_IND; SN_WF; INV];
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Normality, weak or strong normalization preserved by transitive closure. *)
(* ------------------------------------------------------------------------ *)

let NORMAL_TC = Miz3_inline.prove
 (`!R:A->A->bool. NORMAL(TC R) x <=> NORMAL(R) x`,
  ("@binding:Examples/reduct.ml:91:4:NORMAL_TC:0", {miz|parameter x be A;
!(R:A->A->bool).
    (NORMAL:(A->A->bool)->A->bool)
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
    (x:A) =
    (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (x:A) [1]
proof
  !(R:A->A->bool).
      ~(?(y:A).
            (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) =
      ~(?(y:A). (R:A->A->bool) (x:A) (y:A)) [2]
    by MESON_TAC [TC_CASES_R; TC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NORMAL]),2;
|miz}));;

let NORMAL_RTC = Miz3_inline.prove
 (`!R:A->A->bool. NORMAL(R) x ==> !y. RTC R x y <=> (x = y)`,
  ("@binding:Examples/reduct.ml:95:4:NORMAL_RTC:0", {miz|parameter x be A;
!(R:A->A->bool).
    (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (x:A)
    ==> (!(y:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
             (x:A) =
             (y:A)) [1]
proof
  !(R:A->A->bool).
      ~(?(y:A).
            (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A))
      ==> (!(y:A).
               ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                (y:A) \/
                (x:A) = (y:A)) =
               (x:A) =
               (y:A)) [2] by MESON_TAC [];
  !(R:A->A->bool).
      (NORMAL:(A->A->bool)->A->bool)
      ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (x:A)
      ==> (!(y:A).
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y:A) =
               (x:A) =
               (y:A)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NORMAL; RTC; RC_EXPLICIT]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM NORMAL_TC]),3;
|miz}));;

let WN_TC = Miz3_inline.prove
 (`!R:A->A->bool. WN(TC R) <=> WN R`,
  ("@binding:Examples/reduct.ml:100:4:WN_TC:0", {miz|!(R:A->A->bool).
    (WN:(A->A->bool)->bool)
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (WN:(A->A->bool)->bool) (R:A->A->bool) [1] by REWRITE_TAC [WN; NORMAL_TC; RTC; TC_IDEMP];
|miz}));;

let SN_TC = Miz3_inline.prove
 (`!R:A->A->bool. SN(TC R) <=> SN R`,
  ("@binding:Examples/reduct.ml:104:4:SN_TC:0", {miz|!(R:A->A->bool).
    (SN:(A->A->bool)->bool)
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (SN:(A->A->bool)->bool) (R:A->A->bool) [1]
proof
  let R be A->A->bool;
qed by REWRITE_TAC [SN_WF; GSYM TC_INV; WF_TC];
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Strong normalization implies normalization                               *)
(* ------------------------------------------------------------------------ *)

let SN_WN = Miz3_inline.prove
 (`!R:A->A->bool. SN(R) ==> WN(R)`,
  ("@binding:Examples/reduct.ml:112:4:SN_WN:0", {miz|!(R:A->A->bool).
    (SN:(A->A->bool)->bool) (R:A->A->bool)
    ==> (WN:(A->A->bool)->bool) (R:A->A->bool) [1]
proof
  let R be A->A->bool;
  (!(P:A->bool).
       (?(x:A). (P:A->bool) (x:A))
       ==> (?(x:A).
                (P:A->bool) (x:A) /\
                (!(y:A).
                     (INV:(A->A->bool)->A->A->bool) (R:A->A->bool)
                     (y:A)
                     (x:A)
                     ==> ~(P:A->bool) (y:A))))
  ==> (!(x:A).
           ?(y:A).
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y:A) /\
               (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)) [2]
  proof
    assume !(P:A->bool).
               (?(x:A). (P:A->bool) (x:A))
               ==> (?(x:A).
                        (P:A->bool) (x:A) /\
                        (!(y:A).
                             (INV:(A->A->bool)->A->A->bool)
                             (R:A->A->bool)
                             (y:A)
                             (x:A)
                             ==> ~(P:A->bool) (y:A))) [3];
    !(a:A).
        ?(y:A).
            (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (y:A) /\
            (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A) [4]
    proof
      let a be A;
      ((?(x:A).
            (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (x:A))
       ==> (?(x:A).
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A)
                (x:A) /\
                (!(y:A).
                     (R:A->A->bool) (x:A) (y:A)
                     ==> ~(RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                          (a:A)
                          (y:A))))
      ==> (?(y:A).
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A)
               (y:A) /\
               ~(?(y':A). (R:A->A->bool) (y:A) (y':A))) [5]
        by MESON_TAC [RTC_REFL; RTC_TRANS_L];
      ((?(x:A).
            (\(y:A).
                 (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A)
                 (y:A))
            (x:A))
       ==> (?(x:A).
                (\(y:A).
                     (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                     (a:A)
                     (y:A))
                (x:A) /\
                (!(y:A).
                     (INV:(A->A->bool)->A->A->bool) (R:A->A->bool)
                     (y:A)
                     (x:A)
                     ==> ~(\(y:A).
                               (RTC:(A->A->bool)->A->A->bool)
                               (R:A->A->bool)
                               (a:A)
                               (y:A))
                          (y:A))))
      ==> (?(y:A).
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A)
               (y:A) /\
               (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)) [6]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INV; NORMAL])),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (SPEC (parse_term "\\y:A. RTC R a y")))),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "a:A")),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SN_WF; WF; WN]),2;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Reflexive closure preserves Church-Rosser property (pretty trivial)      *)
(* ------------------------------------------------------------------------ *)

let RC_CR = Miz3_inline.prove
 (`!R:A->A->bool. CR(R) ==> CR(RC R)`,
  ("@binding:Examples/reduct.ml:122:4:RC_CR:0", {miz|!(R:A->A->bool).
    (CR:(A->A->bool)->bool) (R:A->A->bool)
    ==> (CR:(A->A->bool)->bool)
        ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [1]
proof
  !(R:A->A->bool).
      (!(x:A) (y1:A) (y2:A).
           (R:A->A->bool) (x:A) (y1:A) /\ (R:A->A->bool) (x:A) (y2:A)
           ==> (?(z:A).
                    (R:A->A->bool) (y1:A) (z:A) /\
                    (R:A->A->bool) (y2:A) (z:A)))
      ==> (!(x:A) (y1:A) (y2:A).
               ((R:A->A->bool) (x:A) (y1:A) \/ (x:A) = (y1:A)) /\
               ((R:A->A->bool) (x:A) (y2:A) \/ (x:A) = (y2:A))
               ==> (?(z:A).
                        ((R:A->A->bool) (y1:A) (z:A) \/ (y1:A) = (z:A)) /\
                        ((R:A->A->bool) (y2:A) (z:A) \/ (y2:A) = (z:A)))) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CR; RC_EXPLICIT]),2;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* The strip lemma leads us halfway to the fact that transitive        x    *)
(* closure preserves the Church-Rosser property. It's no harder       / \   *)
(* to prove it for two separate reduction relations. This then       /   y2 *)
(* allows us to prove the desired theorem simply by using the       /    /  *)
(* strip lemma twice with a bit of conjunct-swapping.              y1   /   *)
(*                                                                   \ /    *)
(* The diagram on the right shows the use of the variables.           z     *)
(* ------------------------------------------------------------------------ *)

let STRIP_LEMMA = Miz3_inline.prove
 (`!R S. (!x y1 y2.    R x y1 /\ S x y2 ==> ?z:A. S y1 z /\    R y2 z) ==>
         (!x y1 y2. TC R x y1 /\ S x y2 ==> ?z:A. S y1 z /\ TC R y2 z)`,
  ("@binding:Examples/reduct.ml:136:4:STRIP_LEMMA:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (!(x:A) (y1:A) (y2:A).
         (R:A->A->bool) (x:A) (y1:A) /\ (S:A->A->bool) (x:A) (y2:A)
         ==> (?(z:A).
                  (S:A->A->bool) (y1:A) (z:A) /\
                  (R:A->A->bool) (y2:A) (z:A)))
    ==> (!(x:A) (y1:A) (y2:A).
             (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
             (S:A->A->bool) (x:A) (y2:A)
             ==> (?(z:A).
                      (S:A->A->bool) (y1:A) (z:A) /\
                      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (y2:A)
                      (z:A))) [1]
proof
  !(S:A->A->bool) (R:A->A->bool).
      (!(x:A) (y1:A) (y2:A).
           (R:A->A->bool) (x:A) (y1:A) /\ (S:A->A->bool) (x:A) (y2:A)
           ==> (?(z:A).
                    (S:A->A->bool) (y1:A) (z:A) /\
                    (R:A->A->bool) (y2:A) (z:A)))
      ==> (!(x:A) (y1:A) (y2:A).
               (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y1:A) /\
               (S:A->A->bool) (x:A) (y2:A)
               ==> (?(z:A).
                        (S:A->A->bool) (y1:A) (z:A) /\
                        (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (y2:A)
                        (z:A))) [2]
  proof
    let S R be A->A->bool;
    (!(x:A) (y1:A) (y2:A).
         (R:A->A->bool) (x:A) (y1:A) /\ (S:A->A->bool) (x:A) (y2:A)
         ==> (?(z:A).
                  (S:A->A->bool) (y1:A) (z:A) /\
                  (R:A->A->bool) (y2:A) (z:A)))
    ==> (!(x:A) (y1:A) (y2:A).
             (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
             (S:A->A->bool) (x:A) (y2:A)
             ==> (?(z:A).
                      (S:A->A->bool) (y1:A) (z:A) /\
                      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (y2:A)
                      (z:A))) [3]
    proof
      assume !(x:A) (y1:A) (y2:A).
                 (R:A->A->bool) (x:A) (y1:A) /\
                 (S:A->A->bool) (x:A) (y2:A)
                 ==> (?(z:A).
                          (S:A->A->bool) (y1:A) (z:A) /\
                          (R:A->A->bool) (y2:A) (z:A)) [4];
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A)
           ==> (!(y2:A).
                    (S:A->A->bool) (x:A) (y2:A)
                    ==> (?(z:A).
                             (S:A->A->bool) (y:A) (z:A) /\
                             (TC:(A->A->bool)->A->A->bool)
                             (R:A->A->bool)
                             (y2:A)
                             (z:A)))) /\
      (!(x:A) (y:A) (z:A).
           (!(y2:A).
                (S:A->A->bool) (x:A) (y2:A)
                ==> (?(z:A).
                         (S:A->A->bool) (y:A) (z:A) /\
                         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                         (y2:A)
                         (z:A))) /\
           (!(y2:A).
                (S:A->A->bool) (y:A) (y2:A)
                ==> (?(z':A).
                         (S:A->A->bool) (z:A) (z':A) /\
                         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                         (y2:A)
                         (z':A)))
           ==> (!(y2:A).
                    (S:A->A->bool) (x:A) (y2:A)
                    ==> (?(z':A).
                             (S:A->A->bool) (z:A) (z':A) /\
                             (TC:(A->A->bool)->A->A->bool)
                             (R:A->A->bool)
                             (y2:A)
                             (z':A)))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [TC_INC; TC_TRANS]),4;
      !(x:A) (y1:A).
          (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A)
          ==> (!(y2:A).
                   (S:A->A->bool) (x:A) (y2:A)
                   ==> (?(z:A).
                            (S:A->A->bool) (y1:A) (z:A) /\
                            (TC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            (y2:A)
                            (z:A))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC TC_INDUCT),4,5;
      !(x:A) (y1:A) (y2:A).
          (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A)
          ==> (S:A->A->bool) (x:A) (y2:A)
          ==> (?(z:A).
                   (S:A->A->bool) (y1:A) (z:A) /\
                   (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y2:A)
                   (z:A)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM RIGHT_IMP_FORALL_THM]),4,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "a /\\ b ==> c <=> a ==> (b ==> c)")]),4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Transitive closure preserves Church-Rosser property.                     *)
(* ------------------------------------------------------------------------ *)

let TC_CR = Miz3_inline.prove
 (`!R:A->A->bool. CR(R) ==> CR(TC R)`,
  ("@binding:Examples/reduct.ml:148:4:TC_CR:0", {miz|!(R:A->A->bool).
    (CR:(A->A->bool)->bool) (R:A->A->bool)
    ==> (CR:(A->A->bool)->bool)
        ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [1]
proof
  let R be A->A->bool;
  (!(x:A) (y1:A) (y2:A).
       (R:A->A->bool) (x:A) (y1:A) /\ (R:A->A->bool) (x:A) (y2:A)
       ==> (?(z:A).
                (R:A->A->bool) (y1:A) (z:A) /\
                (R:A->A->bool) (y2:A) (z:A)))
  ==> (!(x:A) (y1:A) (y2:A).
           (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
           (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A)
           ==> (?(z:A).
                    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y1:A)
                    (z:A) /\
                    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y2:A)
                    (z:A))) [2]
  proof
    assume !(x:A) (y1:A) (y2:A).
               (R:A->A->bool) (x:A) (y1:A) /\
               (R:A->A->bool) (x:A) (y2:A)
               ==> (?(z:A).
                        (R:A->A->bool) (y1:A) (z:A) /\
                        (R:A->A->bool) (y2:A) (z:A)) [3];
    !(x:A) (y1:A) (y2:A).
        (R:A->A->bool) (x:A) (y1:A) /\
        (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A)
        ==> (?(z:A).
                 (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y1:A)
                 (z:A) /\
                 (R:A->A->bool) (y2:A) (z:A)) [4]
    proof
      let x y1 y2 be A;
      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A) /\
      (R:A->A->bool) (x:A) (y1:A)
      ==> (?(z:A).
               (R:A->A->bool) (y2:A) (z:A) /\
               (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y1:A)
               (z:A)) [5]
        by MIZ3_HOL_BRANCHES [""] 1 (RULE_INDUCT_TAC STRIP_LEMMA),3,3;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC STRIP_LEMMA),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CR]),2;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Reflexive transitive closure preserves Church-Rosser property.           *)
(* ------------------------------------------------------------------------ *)

let RTC_CR = Miz3_inline.prove
 (`!R:A->A->bool. CR(R) ==> CR(RTC R)`,
  ("@binding:Examples/reduct.ml:159:4:RTC_CR:0", {miz|!(R:A->A->bool).
    (CR:(A->A->bool)->bool) (R:A->A->bool)
    ==> (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [1]
proof
  !(R:A->A->bool).
      (CR:(A->A->bool)->bool) (R:A->A->bool)
      ==> (CR:(A->A->bool)->bool)
          ((RC:(A->A->bool)->A->A->bool)
          ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))) [2]
    by MESON_TAC [RC_CR; TC_CR];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC]),2;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Equivalent `Church-Rosser` property for the equivalence relation.        *)
(* ------------------------------------------------------------------------ *)

let STC_CR = Miz3_inline.prove
 (`!R:A->A->bool. CR(RTC R) <=>
        !x y. RSTC R x y ==> ?z:A. RTC R x z /\ RTC R y z`,
  ("@binding:Examples/reduct.ml:167:4:STC_CR:0", {miz|!(R:A->A->bool).
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (!(x:A) (y:A).
         (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
         ==> (?(z:A).
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                  (z:A) /\
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                  (z:A))) [1]
proof
  let R be A->A->bool;
  (!(x:A) (y1:A) (y2:A).
       (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
       (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A)
       ==> (?(z:A).
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y1:A)
                (z:A) /\
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y2:A)
                (z:A)))
  ==> (!(x:A) (y:A).
           (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
           ==> (?(z:A).
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                    (z:A) /\
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                    (z:A))) [2]
  proof
    assume !(x:A) (y1:A) (y2:A).
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y1:A) /\
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y2:A)
               ==> (?(z:A).
                        (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (y1:A)
                        (z:A) /\
                        (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (y2:A)
                        (z:A)) [3];
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (?(z:A).
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                  (z:A) /\
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                  (z:A))) /\
    (!(x:A).
         ?(z:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) /\
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A)) /\
    (!(x:A) (y:A).
         (?(z:A).
              (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) /\
              (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A))
         ==> (?(z:A).
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                  (z:A) /\
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                  (z:A))) /\
    (!(x:A) (y:A) (z:A).
         (?(z:A).
              (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) /\
              (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)) /\
         (?(z':A).
              (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
              (z':A) /\
              (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A)
              (z':A))
         ==> (?(z':A).
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                  (z':A) /\
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A)
                  (z':A))) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [RTC_REFL; RTC_INC; RTC_TRANS]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC RSTC_INDUCT),3,4;
  (!(x:A) (y:A).
       (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
       ==> (?(z:A).
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                (z:A) /\
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                (z:A)))
  ==> (!(x:A) (y1:A) (y2:A).
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A)
           ==> (?(z:A).
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                    (y1:A)
                    (z:A) /\
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                    (y2:A)
                    (z:A))) [5]
    by MESON_TAC [RSTC_INC_RTC; RSTC_SYM; RSTC_TRANS];
  (!(x:A) (y1:A) (y2:A).
       (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
       (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A)
       ==> (?(z:A).
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y1:A)
                (z:A) /\
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y2:A)
                (z:A))) =
  (!(x:A) (y:A).
       (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
       ==> (?(z:A).
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                (z:A) /\
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                (z:A))) [6] by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CR]),6;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Under normalization, Church-Rosser is equivalent to uniqueness of NF     *)
(* ------------------------------------------------------------------------ *)

let NORM_CR = Miz3_inline.prove
 (`!R:A->A->bool. WN(R) ==>
     (CR(RTC R) <=> (!x y1 y2. RTC R x y1 /\ NORMAL(R) y1 /\
                               RTC R x y2 /\ NORMAL(R) y2 ==> (y1 = y2)))`,
  ("@binding:Examples/reduct.ml:179:4:NORM_CR:0", {miz|!(R:A->A->bool).
    (WN:(A->A->bool)->bool) (R:A->A->bool)
    ==> (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
        (!(x:A) (y1:A) (y2:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
             (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y1:A) /\
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A) /\
             (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y2:A)
             ==> (y1:A) = (y2:A)) [1]
proof
  let R be A->A->bool;
  (!(x:A).
       ?(y:A).
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
           (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A))
  ==> (!(x:A) (y1:A) (y2:A).
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A)
           ==> (?(z:A).
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                    (y1:A)
                    (z:A) /\
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                    (y2:A)
                    (z:A))) =
      (!(x:A) (y1:A) (y2:A).
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
           (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y1:A) /\
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A) /\
           (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y2:A)
           ==> (y1:A) = (y2:A)) [2]
  proof
    assume !(x:A).
               ?(y:A).
                   (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A) /\
                   (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A) [3];
    (!(x:A) (y1:A) (y2:A).
         (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
         (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A)
         ==> (?(z:A).
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y1:A)
                  (z:A) /\
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y2:A)
                  (z:A)))
    ==> (!(x:A) (y1:A) (y2:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
             (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y1:A) /\
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A) /\
             (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y2:A)
             ==> (y1:A) = (y2:A)) [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [NORMAL_RTC]),3;
    (!(x:A) (y1:A) (y2:A).
         (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
         (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y1:A) /\
         (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A) /\
         (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y2:A)
         ==> (y1:A) = (y2:A))
    ==> (!(x:A) (y1:A) (y2:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A)
             ==> (?(z:A).
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (y1:A)
                      (z:A) /\
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (y2:A)
                      (z:A))) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [RTC_TRANS]),3;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CR; WN]),2;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Normalizing and Church-Rosser iff every term has a unique normal form    *)
(* ------------------------------------------------------------------------ *)

let CR_NORM = Miz3_inline.prove
 (`!R:A->A->bool. WN(R) /\ CR(RTC R) <=> !x. ?!y. RTC R x y /\ NORMAL(R) y`,
  ("@binding:Examples/reduct.ml:190:4:CR_NORM:0", {miz|!(R:A->A->bool).
    ((WN:(A->A->bool)->bool) (R:A->A->bool) /\
     (CR:(A->A->bool)->bool)
     ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool))) =
    (!(x:A).
         ?!(y:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
             (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)) [1]
proof
  let R be A->A->bool;
  (!(x:A) (y1:A) (y2:A).
       (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
       (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y1:A) /\
       (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A) /\
       (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y2:A)
       ==> (y1:A) = (y2:A)) =
  (!(x:A) (y:A) (x':A).
       ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
        (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)) /\
       (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) /\
       (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (x':A)
       ==> (y:A) = (x':A)) [2] by REWRITE_TAC [CONJ_ASSOC];
  (WN:(A->A->bool)->bool) (R:A->A->bool)
  ==> (CR:(A->A->bool)->bool)
      ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
      (!(x:A) (y:A) (x':A).
           ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
            (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)) /\
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) /\
           (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (x':A)
           ==> (y:A) = (x':A)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP NORM_CR th])),2;
  ((WN:(A->A->bool)->bool) (R:A->A->bool) /\
   (CR:(A->A->bool)->bool)
   ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool))) =
  ((WN:(A->A->bool)->bool) (R:A->A->bool) /\
   (!(x:A) (y:A) (x':A).
        ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
         (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)) /\
        (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) /\
        (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (x':A)
        ==> (y:A) = (x':A))) [4] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> (a /\\ b <=> a /\\ c)"))),3;
  ((WN:(A->A->bool)->bool) (R:A->A->bool) /\
   (CR:(A->A->bool)->bool)
   ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool))) =
  (!(x:A).
       (?(y:A).
            (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
            (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)) /\
       (!(y:A) (x':A).
            ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
             (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)) /\
            (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) /\
            (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (x':A)
            ==> (y:A) = (x':A))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_AND_THM; GSYM WN]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [EXISTS_UNIQUE_THM]),5;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Newman's lemma: weak Church-Rosser plus                   x              *)
(* strong normalization implies full Church-                / \             *)
(* Rosser. By the above (and SN ==> WN) it                 z1 z2            *)
(* is sufficient to show normal forms are                 / | | \           *)
(* unique. We use the Noetherian induction               /  \ /  \          *)
(* form of SN, so we need only prove that if            /    z    \         *)
(* some term has multiple normal forms, so             /     |     \        *)
(* does a `successor`. See the diagram on the         /      |      \       *)
(* right for the use of variables.                   y1      w       y2     *)
(* ------------------------------------------------------------------------ *)

let NEWMAN_LEMMA = Miz3_inline.prove
 (`!R:A->A->bool. SN(R) /\ WCR(R) ==> CR(RTC R)`,
  ("@binding:Examples/reduct.ml:210:4:NEWMAN_LEMMA:0", {miz|!(R:A->A->bool).
    (SN:(A->A->bool)->bool) (R:A->A->bool) /\
    (WCR:(A->A->bool)->bool) (R:A->A->bool)
    ==> (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [1]
proof
  let R be A->A->bool;
  (WCR:(A->A->bool)->bool) (R:A->A->bool)
  ==> (SN:(A->A->bool)->bool) (R:A->A->bool)
  ==> (CR:(A->A->bool)->bool)
      ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [2]
  proof
    assume (WCR:(A->A->bool)->bool) (R:A->A->bool) [3];
    assume (SN:(A->A->bool)->bool) (R:A->A->bool) [4];
    (!(x:A).
         ?(y:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
             (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A))
    ==> (WN:(A->A->bool)->bool) (R:A->A->bool)
    ==> (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [5]
    proof
      assume !(x:A).
                 ?(y:A).
                     (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                     (x:A)
                     (y:A) /\
                     (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool)
                     (y:A) [6];
      !(x:A).
          (!(y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (!(y1:A) (y2:A).
                        (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (y:A)
                        (y1:A) /\
                        (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool)
                        (y1:A) /\
                        (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (y:A)
                        (y2:A) /\
                        (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool)
                        (y2:A)
                        ==> (y1:A) = (y2:A)))
          ==> (!(y1:A) (y2:A).
                   (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y1:A) /\
                   (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y1:A) /\
                   (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y2:A) /\
                   (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y2:A)
                   ==> (y1:A) = (y2:A)) [7]
      proof
        let x be A;
        !(y1:A) (y2:A).
            (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y2:A)
            ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                (y2:A)
            ==> (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y1:A)
            ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                (y1:A)
            ==> (!(y:A).
                     (R:A->A->bool) (x:A) (y:A)
                     ==> (!(y1:A) (y2:A).
                              (RTC:(A->A->bool)->A->A->bool)
                              (R:A->A->bool)
                              (y:A)
                              (y1:A) /\
                              (NORMAL:(A->A->bool)->A->bool)
                              (R:A->A->bool)
                              (y1:A) /\
                              (RTC:(A->A->bool)->A->A->bool)
                              (R:A->A->bool)
                              (y:A)
                              (y2:A) /\
                              (NORMAL:(A->A->bool)->A->bool)
                              (R:A->A->bool)
                              (y2:A)
                              ==> (y1:A) = (y2:A)))
            ==> (y1:A) = (y2:A) [8]
        proof
          let y1 y2 be A;
          assume (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y2:A) [9];
          assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (y2:A) [10];
          assume (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y1:A) [11];
          assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (y1:A) [12];
          assume !(y:A).
                     (R:A->A->bool) (x:A) (y:A)
                     ==> (!(y1:A) (y2:A).
                              (RTC:(A->A->bool)->A->A->bool)
                              (R:A->A->bool)
                              (y:A)
                              (y1:A) /\
                              (NORMAL:(A->A->bool)->A->bool)
                              (R:A->A->bool)
                              (y1:A) /\
                              (RTC:(A->A->bool)->A->A->bool)
                              (R:A->A->bool)
                              (y:A)
                              (y2:A) /\
                              (NORMAL:(A->A->bool)->A->bool)
                              (R:A->A->bool)
                              (y2:A)
                              ==> (y1:A) = (y2:A)) [13];
          (x:A) = (y2:A)
          ==> (x:A) = (y1:A) \/
              (?(y:A).
                   (R:A->A->bool) (x:A) (y:A) /\
                   (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                   (y1:A))
          ==> (y1:A) = (y2:A) [14]
          proof
            assume (x:A) = (y2:A) [15];
            (x:A) = (y1:A) ==> (y1:A) = (y2:A) [16]
            proof
              assume (x:A) = (y1:A) [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,6,13,11,9,15,17;
            !(z1:A).
                (R:A->A->bool) (x:A) (z1:A) /\
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z1:A)
                (y1:A)
                ==> (y1:A) = (y2:A) [18]
            proof
              let z1 be A;
              assume (R:A->A->bool) (x:A) (z1:A) /\
                     (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                     (z1:A)
                     (y1:A) [19];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NORMAL]),4,3,6,13,11,9,15,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_TAC (parse_term "z1:A")))),4,3,6,13,11,9,15,16,18;
          !(z2:A).
              (R:A->A->bool) (x:A) (z2:A) /\
              (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z2:A)
              (y2:A)
              ==> (x:A) = (y1:A) \/
                  (?(y:A).
                       (R:A->A->bool) (x:A) (y:A) /\
                       (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (y:A)
                       (y1:A))
              ==> (y1:A) = (y2:A) [20]
          proof
            let z2 be A;
            assume (R:A->A->bool) (x:A) (z2:A) /\
                   (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z2:A)
                   (y2:A) [21];
            (x:A) = (y1:A) ==> (y1:A) = (y2:A) [22]
            proof
              assume (x:A) = (y1:A) [23];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NORMAL]),4,3,6,13,11,9,21,23;
            !(z1:A).
                (R:A->A->bool) (x:A) (z1:A) /\
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z1:A)
                (y1:A)
                ==> (y1:A) = (y2:A) [24]
            proof
              let z1 be A;
              assume (R:A->A->bool) (x:A) (z1:A) /\
                     (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                     (z1:A)
                     (y1:A) [25];
              (!(x:A) (y1:A) (y2:A).
                   (R:A->A->bool) (x:A) (y1:A) /\
                   (R:A->A->bool) (x:A) (y2:A)
                   ==> (?(z:A).
                            (RTC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            (y1:A)
                            (z:A) /\
                            (RTC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            (y2:A)
                            (z:A)))
              ==> (y1:A) = (y2:A) [26]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RTC_TRANS]),4,3,6,13,11,9,21,25;
              (y1:A) = (y2:A) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [WCR]))),4,3,6,13,11,9,21,25,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,6,13,11,9,21,25,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_TAC (parse_term "z1:A")))),4,3,6,13,11,9,21,22,24;
          (x:A) = (y2:A) \/
          (?(y:A).
               (R:A->A->bool) (x:A) (y:A) /\
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
               (y2:A))
          ==> (x:A) = (y1:A) \/
              (?(y:A).
                   (R:A->A->bool) (x:A) (y:A) /\
                   (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                   (y1:A))
          ==> (y1:A) = (y2:A) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_TAC (parse_term "z2:A")))),4,3,6,13,11,9,14,20;
          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A)
          ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
              (y1:A)
          ==> (y1:A) = (y2:A) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),4,3,6,13,11,9,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "RTC R (x:A) y1"; parse_term "RTC R (x:A) y2"]),4,3,6,13,12,11,10,9,29;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,6,8;
      !(x:A).
          (!(y:A).
               (INV:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
               (x:A)
               ==> (!(y1:A) (y2:A).
                        (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (y:A)
                        (y1:A) /\
                        (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool)
                        (y1:A) /\
                        (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (y:A)
                        (y2:A) /\
                        (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool)
                        (y2:A)
                        ==> (y1:A) = (y2:A)))
          ==> (!(y1:A) (y2:A).
                   (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y1:A) /\
                   (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y1:A) /\
                   (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y2:A) /\
                   (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y2:A)
                   ==> (y1:A) = (y2:A)) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INV]),4,3,6,7;
      !(x:A) (y1:A) (y2:A).
          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
          (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y1:A) /\
          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A) /\
          (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y2:A)
          ==> (y1:A) = (y2:A) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [WF_IND; SN_WF]))),4,3,6,30;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP NORM_CR th])),4,3,6,31;
    (WN:(A->A->bool)->bool) (R:A->A->bool)
    ==> (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [32]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC (REWRITE_RULE [WN] th)) (MP_TAC th))),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP SN_WN))),4,3,32;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A variant of Koenig's lemma.                                              *)
(* ------------------------------------------------------------------------- *)

let LF_TC_FINITE = Miz3_inline.prove
 (`!R. LF(R) /\ SN(R) ==> !x:A. FINITE {y | TC(R) x y}`,
  ("@binding:Examples/reduct.ml:229:4:LF_TC_FINITE:0", {miz|!(R:A->A->bool).
    (LF:(A->A->bool)->bool) (R:A->A->bool) /\
    (SN:(A->A->bool)->bool) (R:A->A->bool)
    ==> (!(x:A).
             (FINITE:(A->bool)->bool)
             {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (x:A)
                      (y:A)}) [1]
proof
  let R be A->A->bool;
  (SN:(A->A->bool)->bool) (R:A->A->bool)
  ==> (!(x:A).
           (FINITE:(A->bool)->bool)
           {(y:A) | (R:A->A->bool) (x:A) (y:A)})
  ==> (!(x:A).
           (FINITE:(A->bool)->bool)
           {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                    (y:A)}) [2]
  proof
    assume (SN:(A->A->bool)->bool) (R:A->A->bool) [3];
    assume !(x:A).
               (FINITE:(A->bool)->bool)
               {(y:A) | (R:A->A->bool) (x:A) (y:A)} [4];
    !(x:A).
        (!(y:A).
             (R:A->A->bool) (x:A) (y:A)
             ==> (FINITE:(A->bool)->bool)
                 {(y':A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                           (y:A)
                           (y':A)})
        ==> (FINITE:(A->bool)->bool)
            {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                     (y:A)} [5]
    proof
      let x be A;
      (!(y:A).
           (R:A->A->bool) (x:A) (y:A)
           ==> (FINITE:(A->bool)->bool)
               {(y':A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                         (y:A)
                         (y':A)})
      ==> (FINITE:(A->bool)->bool)
          {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A)} [6]
      proof
        assume !(y:A).
                   (R:A->A->bool) (x:A) (y:A)
                   ==> (FINITE:(A->bool)->bool)
                       {(y':A) | (TC:(A->A->bool)->A->A->bool)
                                 (R:A->A->bool)
                                 (y:A)
                                 (y':A)} [7];
        !(x':A).
            (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) =
            ((R:A->A->bool) (x:A) (x':A) \/
             (?(t:A->bool).
                  (?(z:A).
                       (R:A->A->bool) (x:A) (z:A) /\
                       (!(x:A).
                            (t:A->bool) (x:A) =
                            (TC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            (z:A)
                            (x:A))) /\
                  (t:A->bool) (x':A))) [8]
        proof
          let x' be A;
          !(y:A).
              (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (x':A)
              ==> (R:A->A->bool) (x:A) (y:A)
              ==> (?(t:A->bool).
                       (?(z:A).
                            (R:A->A->bool) (x:A) (z:A) /\
                            (!(x:A).
                                 (t:A->bool) (x:A) =
                                 (TC:(A->A->bool)->A->A->bool)
                                 (R:A->A->bool)
                                 (z:A)
                                 (x:A))) /\
                       (t:A->bool) (x':A)) [9]
          proof
            let y be A;
            assume (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                   (x':A) [10];
            assume (R:A->A->bool) (x:A) (y:A) [11];
            ?(t:A->bool).
                (?(z:A).
                     (R:A->A->bool) (x:A) (z:A) /\
                     (!(x:A).
                          (t:A->bool) (x:A) =
                          (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                          (z:A)
                          (x:A))) /\
                (t:A->bool) (x':A) [12]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,11,10;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,11,10,12;
          (?(y:A).
               (R:A->A->bool) (x:A) (y:A) /\
               (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
               (x':A))
          ==> (?(t:A->bool).
                   (?(z:A).
                        (R:A->A->bool) (x:A) (z:A) /\
                        (!(x:A).
                             (t:A->bool) (x:A) =
                             (TC:(A->A->bool)->A->A->bool)
                             (R:A->A->bool)
                             (z:A)
                             (x:A))) /\
                   (t:A->bool) (x':A)) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,3,7,9;
          !(t:A->bool) (z:A).
              (t:A->bool) (x':A)
              ==> (!(x:A).
                       (t:A->bool) (x:A) =
                       (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (z:A)
                       (x:A))
              ==> (R:A->A->bool) (x:A) (z:A)
              ==> (?(y:A).
                       (R:A->A->bool) (x:A) (y:A) /\
                       (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (y:A)
                       (x':A)) [14]
          proof
            let t be A->bool;
            let z be A;
            assume (t:A->bool) (x':A) [15];
            assume !(x:A).
                       (t:A->bool) (x:A) =
                       (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (z:A)
                       (x:A) [16];
            assume (R:A->A->bool) (x:A) (z:A) [17];
            ?(y:A).
                (R:A->A->bool) (x:A) (y:A) /\
                (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                (x':A) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,17,16,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,17,16,15,18;
          (?(t:A->bool).
               (?(z:A).
                    (R:A->A->bool) (x:A) (z:A) /\
                    (!(x:A).
                         (t:A->bool) (x:A) =
                         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                         (z:A)
                         (x:A))) /\
               (t:A->bool) (x':A))
          ==> (?(y:A).
                   (R:A->A->bool) (x:A) (y:A) /\
                   (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                   (x':A)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,3,7,14;
          (?(y:A).
               (R:A->A->bool) (x:A) (y:A) /\
               (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
               (x':A)) =
          (?(t:A->bool).
               (?(z:A).
                    (R:A->A->bool) (x:A) (z:A) /\
                    (!(x:A).
                         (t:A->bool) (x:A) =
                         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                         (z:A)
                         (x:A))) /\
               (t:A->bool) (x':A)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),4,3,7,13,19;
          ((R:A->A->bool) (x:A) (x':A) \/
           (?(y:A).
                (R:A->A->bool) (x:A) (y:A) /\
                (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                (x':A))) =
          ((R:A->A->bool) (x:A) (x':A) \/
           (?(t:A->bool).
                (?(z:A).
                     (R:A->A->bool) (x:A) (z:A) /\
                     (!(x:A).
                          (t:A->bool) (x:A) =
                          (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                          (z:A)
                          (x:A))) /\
                (t:A->bool) (x':A))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),4,3,7,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [TC_CASES_R]),4,3,7,21;
        !(x':A).
            (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) =
            ((R:A->A->bool) (x:A) (x':A) \/
             (?(t:A->bool).
                  (?(z:A).
                       (R:A->A->bool) (x:A) (z:A) /\
                       (!(x:A).
                            ((x:A) IN (t:A->bool)) =
                            (TC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            (z:A)
                            (x:A))) /\
                  (x':A) IN (t:A->bool))) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN]),4,3,7,8;
        !(x':A).
            ((x':A) IN
             {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (x:A)
                      (y:A)}) =
            ((x':A) IN {(y:A) | (R:A->A->bool) (x:A) (y:A)} \/
             (?(t:A->bool).
                  (t:A->bool) IN
                  {(s:A->bool) | ?(z:A).
                                     (R:A->A->bool) (x:A) (z:A) /\
                                     (!(x:A).
                                          ((x:A) IN (s:A->bool)) =
                                          ((x:A) IN
                                           {(y:A) | (TC:(A->A->bool)->A->A->bool)
                                                    (R:A->A->bool)
                                                    (z:A)
                                                    (y:A)}))} /\
                  (x':A) IN (t:A->bool))) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),4,3,7,22;
        {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (y:A)} =
        {(y:A) | (R:A->A->bool) (x:A) (y:A)} UNION
        (UNIONS:((A->bool)->bool)->A->bool)
        {(s:A->bool) | ?(z:A).
                           (R:A->A->bool) (x:A) (z:A) /\
                           (s:A->bool) =
                           {(y:A) | (TC:(A->A->bool)->A->A->bool)
                                    (R:A->A->bool)
                                    (z:A)
                                    (y:A)}} [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_UNION; IN_UNIONS]),4,3,7,23;
        (FINITE:((A->bool)->bool)->bool)
        {(y:A->bool) | ?(x':A).
                           (x':A) IN
                           {(z:A) | (R:A->A->bool) (x:A) (z:A)} /\
                           (y:A->bool) =
                           {(y:A) | (TC:(A->A->bool)->A->A->bool)
                                    (R:A->A->bool)
                                    (x':A)
                                    (y:A)}}
        ==> (FINITE:((A->bool)->bool)->bool)
            {(s:A->bool) | ?(z:A).
                               (R:A->A->bool) (x:A) (z:A) /\
                               (s:A->bool) =
                               {(y:A) | (TC:(A->A->bool)->A->A->bool)
                                        (R:A->A->bool)
                                        (z:A)
                                        (y:A)}} [25]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [IN; IN_ELIM_THM]),4,3,7;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            ((FINITE :(A->bool)->bool)
             ((GSPEC :(A->bool)->A->bool)
              (\(v :A).
               (((?) :(A->bool)->bool)
                (\(z :A).
                 ((((SETSPEC :A->bool->A->bool) (v :A))
                   (((R :A->A->bool) (x :A)) (z :A))) (z :A))))))))
           ((FINITE :((A->bool)->bool)->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(y :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  (((?) :(A->bool)->bool)
                   (\(x' :A).
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x' :A))
                       ((GSPEC :(A->bool)->A->bool)
                        (\(v :A).
                         (((?) :(A->bool)->bool)
                          (\(z :A).
                           ((((SETSPEC :A->bool->A->bool) (v :A))
                             (((R :A->A->bool) (x :A)) (z :A))) (z :A))))))))
                     ((((=) :(A->bool)->(A->bool)->bool) (y :A->bool))
                      ((\(z :A).
                        ((GSPEC :(A->bool)->A->bool)
                         (\(v :A).
                          (((?) :(A->bool)->bool)
                           (\(y :A).
                            ((((SETSPEC :A->bool->A->bool) (v :A))
                              ((((TC :(A->A->bool)->A->A->bool)
                                 (R :A->A->bool)) (z :A)) (y :A)))
                             (y :A))))))) (x' :A))))))) (y :A->bool)))))))))
         ((FINITE :((A->bool)->bool)->bool)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(s :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                (((?) :(A->bool)->bool)
                 (\(z :A).
                  ((((/\) :bool->bool->bool)
                    (((R :A->A->bool) (x :A)) (z :A)))
                   ((((=) :(A->bool)->(A->bool)->bool) (s :A->bool))
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(y :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          ((((TC :(A->A->bool)->A->A->bool)
                             (R :A->A->bool)) (z :A)) (y :A))) (y :A)))))))))))
               (s :A->bool)))))))) [26]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [])),4,3,7,25;
        (FINITE:((A->bool)->bool)->bool)
        {(s:A->bool) | ?(z:A).
                           (R:A->A->bool) (x:A) (z:A) /\
                           (s:A->bool) =
                           {(y:A) | (TC:(A->A->bool)->A->A->bool)
                                    (R:A->A->bool)
                                    (z:A)
                                    (y:A)}} [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\z:A. {y | TC R z y}";
     parse_term "{z | (R:A->A->bool) x z}"] FINITE_IMAGE_EXPAND)),4,3,7,26;
        !(t:A->bool).
            (t:A->bool) IN
            {(s:A->bool) | ?(z:A).
                               (R:A->A->bool) (x:A) (z:A) /\
                               (s:A->bool) =
                               {(y:A) | (TC:(A->A->bool)->A->A->bool)
                                        (R:A->A->bool)
                                        (z:A)
                                        (y:A)}}
            ==> (FINITE:(A->bool)->bool) (t:A->bool) [28]
        proof
          let t be A->bool;
          !(z:A).
              (t:A->bool) =
              {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (z:A)
                       (y:A)}
              ==> (R:A->A->bool) (x:A) (z:A)
              ==> (FINITE:(A->bool)->bool) (t:A->bool) [29]
          proof
            let z be A;
            assume (t:A->bool) =
                   {(y:A) | (TC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            (z:A)
                            (y:A)} [30];
            assume (R:A->A->bool) (x:A) (z:A) [31];
            (FINITE:(A->bool)->bool)
            {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A)
                     (y:A)} [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,7,31,30,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,31,30,32;
          (?(z:A).
               (R:A->A->bool) (x:A) (z:A) /\
               (t:A->bool) =
               {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (z:A)
                        (y:A)})
          ==> (FINITE:(A->bool)->bool) (t:A->bool) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,3,7,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM]),4,3,7,33;
        ((((/\) :bool->bool->bool)
          ((FINITE :((A->bool)->bool)->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(s :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 (((?) :(A->bool)->bool)
                  (\(z :A).
                   ((((/\) :bool->bool->bool)
                     (((R :A->A->bool) (x :A)) (z :A)))
                    ((((=) :(A->bool)->(A->bool)->bool) (s :A->bool))
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(y :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           ((((TC :(A->A->bool)->A->A->bool)
                              (R :A->A->bool)) (z :A)) (y :A))) (y :A)))))))))))
                (s :A->bool))))))))
         (((!) :((A->bool)->bool)->bool)
          (\(t :A->bool).
           ((((==>) :bool->bool->bool)
             ((((IN) :(A->bool)->((A->bool)->bool)->bool) (t :A->bool))
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(s :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    (((?) :(A->bool)->bool)
                     (\(z :A).
                      ((((/\) :bool->bool->bool)
                        (((R :A->A->bool) (x :A)) (z :A)))
                       ((((=) :(A->bool)->(A->bool)->bool)
                         (s :A->bool))
                        ((GSPEC :(A->bool)->A->bool)
                         (\(v :A).
                          (((?) :(A->bool)->bool)
                           (\(y :A).
                            ((((SETSPEC :A->bool->A->bool) (v :A))
                              ((((TC :(A->A->bool)->A->A->bool)
                                 (R :A->A->bool)) (z :A)) (y :A)))
                             (y :A))))))))))) (s :A->bool))))))))
            ((FINITE :(A->bool)->bool) (t :A->bool)))))) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,7,27,28;
        (FINITE:(A->bool)->bool)
        ({(y:A) | (R:A->A->bool) (x:A) (y:A)} UNION
         (UNIONS:((A->bool)->bool)->A->bool)
         {(s:A->bool) | ?(z:A).
                            (R:A->A->bool) (x:A) (z:A) /\
                            (s:A->bool) =
                            {(y:A) | (TC:(A->A->bool)->A->A->bool)
                                     (R:A->A->bool)
                                     (z:A)
                                     (y:A)}}) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_UNION; FINITE_UNIONS]),4,3,7,34;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{y:A | TC(R) x y} = {y | R x y} UNION\n                         (UNIONS { s | ?z. R x z /\\ (s = {y | TC(R) z y})})")
  SUBST1_TAC),4,3,7,24,35;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [WF_IND; SN_WF; INV]))),4,3,5;
  (!(x:A).
       (FINITE:(A->bool)->bool) {(y:A) | (R:A->A->bool) (x:A) (y:A)}) /\
  (SN:(A->A->bool)->bool) (R:A->A->bool)
  ==> (!(x:A).
           (FINITE:(A->bool)->bool)
           {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                    (y:A)}) [36] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LF]),36;
|miz}));;

let SN_NOLOOP = Miz3_inline.prove
 (`!R:A->A->bool. SN(R) ==> !z. ~(TC(R) z z)`,
  ("@binding:Examples/reduct.ml:250:4:SN_NOLOOP:0", {miz|!(R:A->A->bool).
    (SN:(A->A->bool)->bool) (R:A->A->bool)
    ==> (!(z:A).
             ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (z:A)) [1]
proof
  let R be A->A->bool;
  !(R:A->A->bool).
      (SN:(A->A->bool)->bool) (R:A->A->bool)
      ==> (!(z:A). ~(R:A->A->bool) (z:A) (z:A)) [2]
  proof
    let R be A->A->bool;
    !(z:A).
        (!(P:A->bool).
             (?(x:A). (P:A->bool) (x:A))
             ==> (?(x:A).
                      (P:A->bool) (x:A) /\
                      (!(y:A).
                           (R:A->A->bool) (x:A) (y:A)
                           ==> ~(P:A->bool) (y:A))))
        ==> ~(R:A->A->bool) (z:A) (z:A) [3]
    proof
      let z be A;
      ((?(x:A). (x:A) = (z:A))
       ==> (?(x:A).
                (x:A) = (z:A) /\
                (!(y:A).
                     (R:A->A->bool) (x:A) (y:A) ==> ~((y:A) = (z:A)))))
      ==> ~(R:A->A->bool) (z:A) (z:A) [4] by MESON_TAC [];
      ((?(x:A). (\(x:A). (x:A) = (z:A)) (x:A))
       ==> (?(x:A).
                (\(x:A). (x:A) = (z:A)) (x:A) /\
                (!(y:A).
                     (R:A->A->bool) (x:A) (y:A)
                     ==> ~(\(x:A). (x:A) = (z:A)) (y:A))))
      ==> ~(R:A->A->bool) (z:A) (z:A) [5]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),4;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\x:A. x = z")))),5;
    (!(P:A->bool).
         (?(x:A). (P:A->bool) (x:A))
         ==> (?(x:A).
                  (P:A->bool) (x:A) /\
                  (!(y:A).
                       (R:A->A->bool) (x:A) (y:A)
                       ==> ~(P:A->bool) (y:A))))
    ==> (!(z:A). ~(R:A->A->bool) (z:A) (z:A)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ GEN_TAC (MP_TAC th))),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SN_WF; INV; WF]),6;
  (SN:(A->A->bool)->bool)
  ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
  ==> (!(z:A).
           ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (z:A)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "TC(R:A->A->bool)"), (parse_term "R:A->A->bool"))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM SN_TC]),7;
|miz}));;

let RELPOW_RTC = Miz3_inline.prove
 (`!R:A->A->bool. !n x y. RELPOW n R x y ==> RTC(R) x y`,
  ("@binding:Examples/reduct.ml:259:4:RELPOW_RTC:0", {miz|!(R:A->A->bool) (n:num) (x:A) (y:A).
    (RELPOW:num->(A->A->bool)->A->A->bool) (n:num) (R:A->A->bool) (x:A)
    (y:A)
    ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1]
proof
  let R be A->A->bool;
  !(x:A) (y:A).
      (x:A) = (y:A)
      ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [2]
    by ASM_MESON_TAC [RTC_REFL; RTC_TRANS_L];
  !(x:A) (y:A).
      (RELPOW:num->(A->A->bool)->A->A->bool) 0 (R:A->A->bool) (x:A)
      (y:A)
      ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RELPOW]),2;
  !(n:num).
      (!(x:A) (y:A).
           (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
           (R:A->A->bool)
           (x:A)
           (y:A)
           ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y:A))
      ==> (!(x:A) (y:A).
               (RELPOW:num->(A->A->bool)->A->A->bool)
               ((SUC:num->num) (n:num))
               (R:A->A->bool)
               (x:A)
               (y:A)
               ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A)) [4]
  proof
    let n be num;
    assume !(x:A) (y:A).
               (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
               (R:A->A->bool)
               (x:A)
               (y:A)
               ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A) [5];
    !(x:A) (y:A).
        (?(z:A).
             (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
             (R:A->A->bool)
             (x:A)
             (z:A) /\
             (R:A->A->bool) (z:A) (y:A))
        ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [RTC_REFL; RTC_TRANS_L]),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RELPOW]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let RTC_TC_LEMMA = Miz3_inline.prove
 (`!R x:A. {y:A | RTC(R) x y} = x INSERT {y:A | TC(R) x y}`,
  ("@binding:Examples/reduct.ml:264:4:RTC_TC_LEMMA:0", {miz|!(R:A->A->bool) (x:A).
    {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)} =
    (x:A) INSERT
    {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)} [1]
proof
  !(R:A->A->bool) (x:A) (x':A).
      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) =
      ((x':A) = (x:A) \/
       (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A)) [2]
    by REWRITE_TAC [RTC; RC_EXPLICIT; DISJ_ACI; EQ_SYM_EQ];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT]),2;
|miz}));;

let HAS_SIZE_SUBSET = Miz3_inline.prove
 (`!s:A->bool t m n. s HAS_SIZE m /\ t HAS_SIZE n /\ s SUBSET t ==> m <= n`,
  ("@binding:Examples/reduct.ml:269:4:HAS_SIZE_SUBSET:0", {miz|!(s:A->bool) (t:A->bool) (m:num) (n:num).
    (s:A->bool) HAS_SIZE (m:num) /\
    (t:A->bool) HAS_SIZE (n:num) /\
    (s:A->bool) SUBSET (t:A->bool)
    ==> (m:num) <= (n:num) [1]
proof
  !(s:A->bool) (t:A->bool) (m:num) (n:num).
      ((FINITE:(A->bool)->bool) (s:A->bool) /\
       (CARD:(A->bool)->num) (s:A->bool) = (m:num)) /\
      ((FINITE:(A->bool)->bool) (t:A->bool) /\
       (CARD:(A->bool)->num) (t:A->bool) = (n:num)) /\
      (s:A->bool) SUBSET (t:A->bool)
      ==> (m:num) <= (n:num) [2] by MESON_TAC [CARD_SUBSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE]),2;
|miz}));;

let FC_FINITE_BOUND_LEMMA = Miz3_inline.prove
 (`!R. (!z. ~(TC R z z))
       ==> !n. {y:A | RTC(R) x y} HAS_SIZE n
               ==> !m y. RELPOW m R x y ==> m <= n`,
  ("@binding:Examples/reduct.ml:273:4:FC_FINITE_BOUND_LEMMA:0", {miz|parameter x be A;
!(R:A->A->bool).
    (!(z:A). ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (z:A))
    ==> (!(n:num).
             {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (x:A)
                      (y:A)} HAS_SIZE
             (n:num)
             ==> (!(m:num) (y:A).
                      (RELPOW:num->(A->A->bool)->A->A->bool) (m:num)
                      (R:A->A->bool)
                      (x:A)
                      (y:A)
                      ==> (m:num) <= (n:num))) [1]
proof
  !(y:A) (R:A->A->bool) (m:num) (n:num).
      (RELPOW:num->(A->A->bool)->A->A->bool) (m:num) (R:A->A->bool)
      (x:A)
      (y:A)
      ==> {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A)} HAS_SIZE
          (n:num)
      ==> (!(z:A).
               ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A)
                (z:A))
      ==> (m:num) <= (n:num) [2]
  proof
    let y be A;
    let R be A->A->bool;
    let m n be num;
    assume (RELPOW:num->(A->A->bool)->A->A->bool) (m:num)
           (R:A->A->bool)
           (x:A)
           (y:A) [3];
    assume {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                    (y:A)} HAS_SIZE
           (n:num) [4];
    assume !(z:A).
               ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A)
                (z:A) [5];
    !(f:num->A).
        (!(i:num).
             (i:num) < (m:num)
             ==> (R:A->A->bool) ((f:num->A) (i:num))
                 ((f:num->A) ((SUC:num->num) (i:num))))
        ==> (f:num->A) (m:num) = (y:A)
        ==> (f:num->A) 0 = (x:A)
        ==> (m:num) <= (n:num) [6]
    proof
      let f be num->A;
      assume !(i:num).
                 (i:num) < (m:num)
                 ==> (R:A->A->bool) ((f:num->A) (i:num))
                     ((f:num->A) ((SUC:num->num) (i:num))) [7];
      assume (f:num->A) (m:num) = (y:A) [8];
      assume (f:num->A) 0 = (x:A) [9];
      0 <= (m:num)
      ==> (RELPOW:num->(A->A->bool)->A->A->bool) 0 (R:A->A->bool) (x:A)
          ((f:num->A) 0) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [RELPOW]),5,4,3,9,8,7;
      !(i:num).
          ((i:num) <= (m:num)
           ==> (RELPOW:num->(A->A->bool)->A->A->bool) (i:num)
               (R:A->A->bool)
               (x:A)
               ((f:num->A) (i:num)))
          ==> (SUC:num->num) (i:num) <= (m:num)
          ==> (RELPOW:num->(A->A->bool)->A->A->bool)
              ((SUC:num->num) (i:num))
              (R:A->A->bool)
              (x:A)
              ((f:num->A) ((SUC:num->num) (i:num))) [11]
      proof
        let i be num;
        assume (i:num) <= (m:num)
               ==> (RELPOW:num->(A->A->bool)->A->A->bool) (i:num)
                   (R:A->A->bool)
                   (x:A)
                   ((f:num->A) (i:num)) [12];
        (i:num) < (m:num)
        ==> (?(z:A).
                 (RELPOW:num->(A->A->bool)->A->A->bool) (i:num)
                 (R:A->A->bool)
                 (x:A)
                 (z:A) /\
                 (R:A->A->bool) (z:A)
                 ((f:num->A) ((SUC:num->num) (i:num)))) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_IMP_LE]),5,4,3,9,8,7,12;
        (SUC:num->num) (i:num) <= (m:num)
        ==> (?(z:A).
                 (RELPOW:num->(A->A->bool)->A->A->bool) (i:num)
                 (R:A->A->bool)
                 (x:A)
                 (z:A) /\
                 (R:A->A->bool) (z:A)
                 ((f:num->A) ((SUC:num->num) (i:num)))) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_SUC_LT]),5,4,3,9,8,7,12,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RELPOW]),5,4,3,9,8,7,12,14;
      !(i:num).
          (i:num) <= (m:num)
          ==> (RELPOW:num->(A->A->bool)->A->A->bool) (i:num)
              (R:A->A->bool)
              (x:A)
              ((f:num->A) (i:num)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,3,9,8,7,10,11;
      (!(i:num).
           (i:num) <= (m:num)
           ==> (RELPOW:num->(A->A->bool)->A->A->bool) (i:num)
               (R:A->A->bool)
               (x:A)
               ((f:num->A) (i:num)))
      ==> (m:num) <= (n:num) [16]
      proof
        assume !(i:num).
                   (i:num) <= (m:num)
                   ==> (RELPOW:num->(A->A->bool)->A->A->bool) (i:num)
                       (R:A->A->bool)
                       (x:A)
                       ((f:num->A) (i:num)) [17];
        !(x':A).
            (?(i:num).
                 (i:num) < (m:num) /\ (x':A) = (f:num->A) (i:num))
            ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                (x':A) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RELPOW_RTC; LT_IMP_LE]),5,4,3,9,8,7,17;
        {(z:A) | ?(i:num).
                     (i:num) < (m:num) /\ (z:A) = (f:num->A) (i:num)} SUBSET
        {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (y:A)} [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),5,4,3,9,8,7,17,18;
        {(z:A) | ?(i:num).
                     (i:num) < (m:num) /\ (z:A) = (f:num->A) (i:num)} SUBSET
        {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (y:A)}
        ==> (m:num) <= (n:num) [20]
        proof
          assume {(z:A) | ?(i:num).
                              (i:num) < (m:num) /\
                              (z:A) = (f:num->A) (i:num)} SUBSET
                 {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                          (x:A)
                          (y:A)} [21];
          0 <= (m:num)
          ==> {(z:A) | ?(i:num).
                           (i:num) < 0 /\ (z:A) = (f:num->A) (i:num)} HAS_SIZE
              0 [22]
          proof
            assume 0 <= (m:num) [23];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [HAS_SIZE_0; EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; LT]),5,4,3,9,8,7,17,21,23;
          !(p:num).
              ((p:num) <= (m:num)
               ==> {(z:A) | ?(i:num).
                                (i:num) < (p:num) /\
                                (z:A) = (f:num->A) (i:num)} HAS_SIZE
                   (p:num))
              ==> (SUC:num->num) (p:num) <= (m:num)
              ==> {(z:A) | ?(i:num).
                               (i:num) < (SUC:num->num) (p:num) /\
                               (z:A) = (f:num->A) (i:num)} HAS_SIZE
                  (SUC:num->num) (p:num) [24]
          proof
            let p be num;
            assume (p:num) <= (m:num)
                   ==> {(z:A) | ?(i:num).
                                    (i:num) < (p:num) /\
                                    (z:A) = (f:num->A) (i:num)} HAS_SIZE
                       (p:num) [25];
            (SUC:num->num) (p:num) <= (m:num)
            ==> {(z:A) | ?(i:num).
                             (i:num) < (SUC:num->num) (p:num) /\
                             (z:A) = (f:num->A) (i:num)} HAS_SIZE
                (SUC:num->num) (p:num) [26]
            proof
              assume (SUC:num->num) (p:num) <= (m:num) [27];
              !(x:A).
                  (?(i:num).
                       ((i:num) = (p:num) \/ (i:num) < (p:num)) /\
                       (x:A) = (f:num->A) (i:num)) =
                  ((x:A) = (f:num->A) (p:num) \/
                   (?(i:num).
                        (i:num) < (p:num) /\ (x:A) = (f:num->A) (i:num))) [28]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),5,4,3,9,8,7,17,21,25,27;
              !(x:A).
                  (?(i:num).
                       (i:num) < (SUC:num->num) (p:num) /\
                       (x:A) = (f:num->A) (i:num)) =
                  ((x:A) = (f:num->A) (p:num) \/
                   (?(i:num).
                        (i:num) < (p:num) /\ (x:A) = (f:num->A) (i:num))) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT]),5,4,3,9,8,7,17,21,25,27,28;
              {(z:A) | ?(i:num).
                           (i:num) < (SUC:num->num) (p:num) /\
                           (z:A) = (f:num->A) (i:num)} =
              (f:num->A) (p:num) INSERT
              {(z:A) | ?(i:num).
                           (i:num) < (p:num) /\
                           (z:A) = (f:num->A) (i:num)} [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INSERT; IN_ELIM_THM]),5,4,3,9,8,7,17,21,25,27,29;
              (SUC:num->num) (p:num) <= (m:num) ==> (p:num) <= (m:num) [31]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,9,8,7,17,21,25;
              (p:num) <= (m:num) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "SUC p <= m")),5,4,3,9,8,7,17,21,25,27,31;
              {(z:A) | ?(i:num).
                           (i:num) < (p:num) /\
                           (z:A) = (f:num->A) (i:num)} HAS_SIZE
              (p:num) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,9,8,7,17,21,25,27,32;
              ((((==>) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((CARD :(A->bool)->num)
                   ((GSPEC :(A->bool)->A->bool)
                    (\(v :A).
                     (((?) :(A->bool)->bool)
                      (\(z :A).
                       ((((SETSPEC :A->bool->A->bool) (v :A))
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (i :num))
                              (p :num)))
                            ((((=) :A->A->bool) (z :A))
                             ((f :num->A) (i :num))))))) (z :A))))))))
                 (p :num)))
               ((((==>) :bool->bool->bool)
                 ((FINITE :(A->bool)->bool)
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(z :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (i :num)) (p :num)))
                           ((((=) :A->A->bool) (z :A))
                            ((f :num->A) (i :num))))))) (z :A))))))))
                ((((/\) :bool->bool->bool)
                  ((FINITE :(A->bool)->bool)
                   ((((INSERT) :A->(A->bool)->A->bool)
                     ((f :num->A) (p :num)))
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(z :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (i :num))
                               (p :num)))
                             ((((=) :A->A->bool) (z :A))
                              ((f :num->A) (i :num))))))) (z :A)))))))))
                 ((((=) :num->num->bool)
                   ((CARD :(A->bool)->num)
                    ((((INSERT) :A->(A->bool)->A->bool)
                      ((f :num->A) (p :num)))
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(z :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((/\) :bool->bool->bool)
                               ((((<) :num->num->bool) (i :num))
                                (p :num)))
                              ((((=) :A->A->bool) (z :A))
                               ((f :num->A) (i :num))))))) (z :A)))))))))
                  ((SUC :num->num) (p :num)))))) [34]
              proof
                assume (CARD:(A->bool)->num)
                       {(z:A) | ?(i:num).
                                    (i:num) < (p:num) /\
                                    (z:A) = (f:num->A) (i:num)} =
                       (p:num) [35];
                assume (FINITE:(A->bool)->bool)
                       {(z:A) | ?(i:num).
                                    (i:num) < (p:num) /\
                                    (z:A) = (f:num->A) (i:num)} [36];
                ((((==>) :bool->bool->bool)
                  ((((IN) :A->(A->bool)->bool) ((f :num->A) (p :num)))
                   ((GSPEC :(A->bool)->A->bool)
                    (\(v :A).
                     (((?) :(A->bool)->bool)
                      (\(z :A).
                       ((((SETSPEC :A->bool->A->bool) (v :A))
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (i :num))
                              (p :num)))
                            ((((=) :A->A->bool) (z :A))
                             ((f :num->A) (i :num))))))) (z :A))))))))
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(A->bool)->bool)
                    ((((INSERT) :A->(A->bool)->A->bool)
                      ((f :num->A) (p :num)))
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(z :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((/\) :bool->bool->bool)
                               ((((<) :num->num->bool) (i :num))
                                (p :num)))
                              ((((=) :A->A->bool) (z :A))
                               ((f :num->A) (i :num))))))) (z :A)))))))))
                  ((((=) :num->num->bool)
                    ((CARD :(A->bool)->num)
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(z :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((/\) :bool->bool->bool)
                               ((((<) :num->num->bool) (i :num))
                                (p :num)))
                              ((((=) :A->A->bool) (z :A))
                               ((f :num->A) (i :num))))))) (z :A))))))))
                   ((SUC :num->num) (p :num))))) [37]
                proof
                  assume (f:num->A) (p:num) IN
                         {(z:A) | ?(i:num).
                                      (i:num) < (p:num) /\
                                      (z:A) = (f:num->A) (i:num)} [38];
                  ~((p:num) = (SUC:num->num) (p:num))
                  ==> ~((f:num->A) (p:num) IN
                        {(z:A) | ?(i:num).
                                     (i:num) < (p:num) /\
                                     (z:A) = (f:num->A) (i:num)}) [39]
                  proof
                    assume ~((p:num) = (SUC:num->num) (p:num)) [40];
                    !(q:num).
                        ~((q:num) < (p:num) /\
                          (f:num->A) (p:num) = (f:num->A) (q:num)) [41]
                    proof
                      let q be num;
                      (q:num) < (p:num)
                      ==> (f:num->A) (p:num) = (f:num->A) (q:num)
                      ==> (F:bool) [42]
                      proof
                        assume (q:num) < (p:num) [43];
                        !(d:num).
                            (SUC:num->num)
                            ((q:num) + (SUC:num->num) (d:num)) <=
                            (m:num)
                            ==> (TC:(A->A->bool)->A->A->bool)
                                (R:A->A->bool)
                                ((f:num->A) (q:num))
                                ((f:num->A)
                                ((q:num) + (SUC:num->num) (d:num))) [44]
                        proof
                          let d be num;
                          (SUC:num->num) ((SUC:num->num) (q:num)) <=
                          (m:num)
                          ==> (TC:(A->A->bool)->A->A->bool)
                              (R:A->A->bool)
                              ((f:num->A) (q:num))
                              ((f:num->A) ((SUC:num->num) (q:num))) [45]
                          proof
                            assume (SUC:num->num)
                                   ((SUC:num->num) (q:num)) <=
                                   (m:num) [46];
                            (SUC:num->num) ((SUC:num->num) (q:num)) <=
                            (m:num)
                            ==> (q:num) < (m:num) [47]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,9,8,7,17,21,25,36,35,40;
                            (q:num) < (m:num) [48]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "SUC (SUC q) <= m")),5,4,3,9,8,7,17,21,25,36,35,40,46,47;
                            (R:A->A->bool) ((f:num->A) (q:num))
                            ((f:num->A) ((SUC:num->num) (q:num))) [49]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,9,8,7,17,21,25,36,35,40,46,48;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TC_INC),5,4,3,9,8,7,17,21,25,36,35,40,46,49;
                          (SUC:num->num) ((q:num) + (SUC:num->num) 0) <=
                          (m:num)
                          ==> (TC:(A->A->bool)->A->A->bool)
                              (R:A->A->bool)
                              ((f:num->A) (q:num))
                              ((f:num->A) ((q:num) + (SUC:num->num) 0)) [50]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),5,4,3,9,8,7,17,21,25,36,35,40,45;
                          !(d:num).
                              ((SUC:num->num)
                               ((q:num) + (SUC:num->num) (d:num)) <=
                               (m:num)
                               ==> (TC:(A->A->bool)->A->A->bool)
                                   (R:A->A->bool)
                                   ((f:num->A) (q:num))
                                   ((f:num->A)
                                   ((q:num) + (SUC:num->num) (d:num))))
                              ==> (SUC:num->num)
                                  ((q:num) +
                                   (SUC:num->num)
                                   ((SUC:num->num) (d:num))) <=
                                  (m:num)
                              ==> (TC:(A->A->bool)->A->A->bool)
                                  (R:A->A->bool)
                                  ((f:num->A) (q:num))
                                  ((f:num->A)
                                  ((q:num) +
                                   (SUC:num->num)
                                   ((SUC:num->num) (d:num)))) [51]
                          proof
                            let d be num;
                            assume (SUC:num->num)
                                   ((q:num) + (SUC:num->num) (d:num)) <=
                                   (m:num)
                                   ==> (TC:(A->A->bool)->A->A->bool)
                                       (R:A->A->bool)
                                       ((f:num->A) (q:num))
                                       ((f:num->A)
                                       ((q:num) +
                                        (SUC:num->num) (d:num))) [52];
                            (SUC:num->num)
                            ((q:num) +
                             (SUC:num->num) ((SUC:num->num) (d:num))) <=
                            (m:num)
                            ==> (TC:(A->A->bool)->A->A->bool)
                                (R:A->A->bool)
                                ((f:num->A) (q:num))
                                ((f:num->A)
                                ((q:num) +
                                 (SUC:num->num)
                                 ((SUC:num->num) (d:num)))) [53]
                            proof
                              assume (SUC:num->num)
                                     ((q:num) +
                                      (SUC:num->num)
                                      ((SUC:num->num) (d:num))) <=
                                     (m:num) [54];
                              (SUC:num->num)
                              ((q:num) +
                               (SUC:num->num) ((SUC:num->num) (d:num))) <=
                              (m:num)
                              ==> (SUC:num->num)
                                  ((q:num) + (SUC:num->num) (d:num)) <=
                                  (m:num) [55]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,9,8,7,17,21,25,36,35,40,52;
                              (SUC:num->num)
                              ((q:num) + (SUC:num->num) (d:num)) <=
                              (m:num) [56]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "SUC (q + SUC (SUC d)) <= m")),5,4,3,9,8,7,17,21,25,36,35,40,52,54,55;
                              (TC:(A->A->bool)->A->A->bool)
                              (R:A->A->bool)
                              ((f:num->A) (q:num))
                              ((f:num->A)
                              ((q:num) + (SUC:num->num) (d:num))) [57]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,9,8,7,17,21,25,36,35,40,52,54,56;
                              (SUC:num->num)
                              ((q:num) +
                               (SUC:num->num) ((SUC:num->num) (d:num))) <=
                              (m:num)
                              ==> (SUC:num->num) ((q:num) + (d:num)) <
                                  (m:num) [58]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,9,8,7,17,21,25,36,35,40,52;
                              (SUC:num->num) ((q:num) + (d:num)) <
                              (m:num) [59]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "SUC (q + SUC (SUC d)) <= m")),5,4,3,9,8,7,17,21,25,36,35,40,52,54,58;
                              (R:A->A->bool)
                              ((f:num->A)
                              ((SUC:num->num) ((q:num) + (d:num))))
                              ((f:num->A)
                              ((SUC:num->num)
                              ((SUC:num->num) ((q:num) + (d:num))))) [60]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,9,8,7,17,21,25,36,35,40,52,54,59;
                              (R:A->A->bool)
                              ((f:num->A)
                              ((q:num) + (SUC:num->num) (d:num)))
                              ((f:num->A)
                              ((q:num) +
                               (SUC:num->num) ((SUC:num->num) (d:num)))) [61]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),5,4,3,9,8,7,17,21,25,36,35,40,52,54,60;
                              (TC:(A->A->bool)->A->A->bool)
                              (R:A->A->bool)
                              ((f:num->A) (q:num))
                              ((f:num->A)
                              ((q:num) + (SUC:num->num) (d:num))) /\
                              (R:A->A->bool)
                              ((f:num->A)
                              ((q:num) + (SUC:num->num) (d:num)))
                              ((f:num->A)
                              ((q:num) +
                               (SUC:num->num) ((SUC:num->num) (d:num)))) [62]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,8,7,17,21,25,36,35,40,52,54,57,61;
                              ?(y:A).
                                  (TC:(A->A->bool)->A->A->bool)
                                  (R:A->A->bool)
                                  ((f:num->A) (q:num))
                                  (y:A) /\
                                  (R:A->A->bool) (y:A)
                                  ((f:num->A)
                                  ((q:num) +
                                   (SUC:num->num)
                                   ((SUC:num->num) (d:num)))) [63]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(f:num->A)(q + SUC d)")),5,4,3,9,8,7,17,21,25,36,35,40,52,54,62;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TC_TRANS_L),5,4,3,9,8,7,17,21,25,36,35,40,52,54,63;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,9,8,7,17,21,25,36,35,40,52,53;
                          !(d:num).
                              (SUC:num->num)
                              ((q:num) + (SUC:num->num) (d:num)) <=
                              (m:num)
                              ==> (TC:(A->A->bool)->A->A->bool)
                                  (R:A->A->bool)
                                  ((f:num->A) (q:num))
                                  ((f:num->A)
                                  ((q:num) + (SUC:num->num) (d:num))) [64]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,3,9,8,7,17,21,25,36,35,40,50,51;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),5,4,3,9,8,7,17,21,25,36,35,40,64;
                        (?(d:num).
                             (p:num) = (q:num) + (SUC:num->num) (d:num))
                        ==> (SUC:num->num) (p:num) <= (m:num)
                        ==> (TC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            ((f:num->A) (q:num))
                            ((f:num->A) (p:num)) [65]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),5,4,3,9,8,7,17,21,25,36,35,40,44;
                        (q:num) < (p:num)
                        ==> (SUC:num->num) (p:num) <= (m:num)
                        ==> (TC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            ((f:num->A) (q:num))
                            ((f:num->A) (p:num)) [66]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT_EXISTS]),5,4,3,9,8,7,17,21,25,36,35,40,65;
                        (SUC:num->num) (p:num) <= (m:num)
                        ==> (TC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            ((f:num->A) (q:num))
                            ((f:num->A) (p:num)) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "q < p")),5,4,3,9,8,7,17,21,25,36,35,40,43,66;
                        (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        ((f:num->A) (q:num))
                        ((f:num->A) (p:num)) [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "SUC p <= m")),5,4,3,9,8,7,17,21,25,27,36,35,40,43,67;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "TC(R) ((f:num->A) q) (f p)")
  (fun th -> ASM_MESON_TAC [th])),5,4,3,9,8,7,17,21,25,27,36,35,40,43,68;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),5,4,3,9,8,7,17,21,25,27,36,35,40,42;
                    !(i:num).
                        ~((i:num) < (p:num) /\
                          (f:num->A) (p:num) = (f:num->A) (i:num)) [69]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num")),5,4,3,9,8,7,17,21,25,27,36,35,40,41;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; NOT_EXISTS_THM]),5,4,3,9,8,7,17,21,25,27,36,35,40,69;
                  (f:num->A) (p:num) IN
                  {(z:A) | ?(i:num).
                               (i:num) < (p:num) /\
                               (z:A) = (f:num->A) (i:num)}
                  ==> (p:num) = (SUC:num->num) (p:num) [70]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),5,4,3,9,8,7,17,21,25,27,36,35,39;
                  (p:num) = (SUC:num->num) (p:num) [71]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "f p IN {z:A | ?i:num. i < p /\\ (z = f i)}")),5,4,3,9,8,7,17,21,25,27,36,35,38,70;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_INSERT]),5,4,3,9,8,7,17,21,25,27,36,35,38,71;
                ((((==>) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((IN) :A->(A->bool)->bool) ((f :num->A) (p :num)))
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(z :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (i :num))
                               (p :num)))
                             ((((=) :A->A->bool) (z :A))
                              ((f :num->A) (i :num))))))) (z :A)))))))))
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(A->bool)->bool)
                    ((((INSERT) :A->(A->bool)->A->bool)
                      ((f :num->A) (p :num)))
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(z :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((/\) :bool->bool->bool)
                               ((((<) :num->num->bool) (i :num))
                                (p :num)))
                              ((((=) :A->A->bool) (z :A))
                               ((f :num->A) (i :num))))))) (z :A)))))))))
                  ((((=) :num->num->bool)
                    ((SUC :num->num)
                     ((CARD :(A->bool)->num)
                      ((GSPEC :(A->bool)->A->bool)
                       (\(v :A).
                        (((?) :(A->bool)->bool)
                         (\(z :A).
                          ((((SETSPEC :A->bool->A->bool) (v :A))
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((/\) :bool->bool->bool)
                                ((((<) :num->num->bool) (i :num))
                                 (p :num)))
                               ((((=) :A->A->bool) (z :A))
                                ((f :num->A) (i :num))))))) (z :A)))))))))
                   ((SUC :num->num) (p :num))))) [72]
                proof
                  assume ~((f:num->A) (p:num) IN
                           {(z:A) | ?(i:num).
                                        (i:num) < (p:num) /\
                                        (z:A) = (f:num->A) (i:num)}) [73];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [FINITE_INSERT]),5,4,3,9,8,7,17,21,25,27,36,35,73;
                ((((/\) :bool->bool->bool)
                  ((FINITE :(A->bool)->bool)
                   ((((INSERT) :A->(A->bool)->A->bool)
                     ((f :num->A) (p :num)))
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(z :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (i :num))
                               (p :num)))
                             ((((=) :A->A->bool) (z :A))
                              ((f :num->A) (i :num))))))) (z :A)))))))))
                 ((((=) :num->num->bool)
                   ((((COND :bool->num->num->num)
                      ((((IN) :A->(A->bool)->bool)
                        ((f :num->A) (p :num)))
                       ((GSPEC :(A->bool)->A->bool)
                        (\(v :A).
                         (((?) :(A->bool)->bool)
                          (\(z :A).
                           ((((SETSPEC :A->bool->A->bool) (v :A))
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((/\) :bool->bool->bool)
                                 ((((<) :num->num->bool) (i :num))
                                  (p :num)))
                                ((((=) :A->A->bool) (z :A))
                                 ((f :num->A) (i :num))))))) (z :A))))))))
                     ((CARD :(A->bool)->num)
                      ((GSPEC :(A->bool)->A->bool)
                       (\(v :A).
                        (((?) :(A->bool)->bool)
                         (\(z :A).
                          ((((SETSPEC :A->bool->A->bool) (v :A))
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((/\) :bool->bool->bool)
                                ((((<) :num->num->bool) (i :num))
                                 (p :num)))
                               ((((=) :A->A->bool) (z :A))
                                ((f :num->A) (i :num))))))) (z :A))))))))
                    ((SUC :num->num)
                     ((CARD :(A->bool)->num)
                      ((GSPEC :(A->bool)->A->bool)
                       (\(v :A).
                        (((?) :(A->bool)->bool)
                         (\(z :A).
                          ((((SETSPEC :A->bool->A->bool) (v :A))
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((/\) :bool->bool->bool)
                                ((((<) :num->num->bool) (i :num))
                                 (p :num)))
                               ((((=) :A->A->bool) (z :A))
                                ((f :num->A) (i :num))))))) (z :A))))))))))
                  ((SUC :num->num) (p :num)))) [74]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,9,8,7,17,21,25,27,36,35,37,72;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP (CONJUNCT2 CARD_CLAUSES) th])),5,4,3,9,8,7,17,21,25,27,36,35,74;
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((FINITE :(A->bool)->bool)
                   ((GSPEC :(A->bool)->A->bool)
                    (\(v :A).
                     (((?) :(A->bool)->bool)
                      (\(z :A).
                       ((((SETSPEC :A->bool->A->bool) (v :A))
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (i :num))
                              (p :num)))
                            ((((=) :A->A->bool) (z :A))
                             ((f :num->A) (i :num))))))) (z :A))))))))
                 ((((=) :num->num->bool)
                   ((CARD :(A->bool)->num)
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(z :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (i :num))
                               (p :num)))
                             ((((=) :A->A->bool) (z :A))
                              ((f :num->A) (i :num))))))) (z :A))))))))
                  (p :num))))
               ((((/\) :bool->bool->bool)
                 ((FINITE :(A->bool)->bool)
                  ((((INSERT) :A->(A->bool)->A->bool)
                    ((f :num->A) (p :num)))
                   ((GSPEC :(A->bool)->A->bool)
                    (\(v :A).
                     (((?) :(A->bool)->bool)
                      (\(z :A).
                       ((((SETSPEC :A->bool->A->bool) (v :A))
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (i :num))
                              (p :num)))
                            ((((=) :A->A->bool) (z :A))
                             ((f :num->A) (i :num))))))) (z :A)))))))))
                ((((=) :num->num->bool)
                  ((CARD :(A->bool)->num)
                   ((((INSERT) :A->(A->bool)->A->bool)
                     ((f :num->A) (p :num)))
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(z :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (i :num))
                               (p :num)))
                             ((((=) :A->A->bool) (z :A))
                              ((f :num->A) (i :num))))))) (z :A)))))))))
                 ((SUC :num->num) (p :num))))) [75]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,9,8,7,17,21,25,27,34;
              ((((==>) :bool->bool->bool)
                ((((HAS_SIZE) :(A->bool)->num->bool)
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(z :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (i :num)) (p :num)))
                           ((((=) :A->A->bool) (z :A))
                            ((f :num->A) (i :num))))))) (z :A)))))))
                 (p :num)))
               ((((/\) :bool->bool->bool)
                 ((FINITE :(A->bool)->bool)
                  ((((INSERT) :A->(A->bool)->A->bool)
                    ((f :num->A) (p :num)))
                   ((GSPEC :(A->bool)->A->bool)
                    (\(v :A).
                     (((?) :(A->bool)->bool)
                      (\(z :A).
                       ((((SETSPEC :A->bool->A->bool) (v :A))
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (i :num))
                              (p :num)))
                            ((((=) :A->A->bool) (z :A))
                             ((f :num->A) (i :num))))))) (z :A)))))))))
                ((((=) :num->num->bool)
                  ((CARD :(A->bool)->num)
                   ((((INSERT) :A->(A->bool)->A->bool)
                     ((f :num->A) (p :num)))
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(z :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((/\) :bool->bool->bool)
                              ((((<) :num->num->bool) (i :num))
                               (p :num)))
                             ((((=) :A->A->bool) (z :A))
                              ((f :num->A) (i :num))))))) (z :A)))))))))
                 ((SUC :num->num) (p :num))))) [76]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE]),5,4,3,9,8,7,17,21,25,27,75;
              ((((/\) :bool->bool->bool)
                ((FINITE :(A->bool)->bool)
                 ((((INSERT) :A->(A->bool)->A->bool)
                   ((f :num->A) (p :num)))
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(z :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (i :num)) (p :num)))
                           ((((=) :A->A->bool) (z :A))
                            ((f :num->A) (i :num))))))) (z :A)))))))))
               ((((=) :num->num->bool)
                 ((CARD :(A->bool)->num)
                  ((((INSERT) :A->(A->bool)->A->bool)
                    ((f :num->A) (p :num)))
                   ((GSPEC :(A->bool)->A->bool)
                    (\(v :A).
                     (((?) :(A->bool)->bool)
                      (\(z :A).
                       ((((SETSPEC :A->bool->A->bool) (v :A))
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((/\) :bool->bool->bool)
                             ((((<) :num->num->bool) (i :num))
                              (p :num)))
                            ((((=) :A->A->bool) (z :A))
                             ((f :num->A) (i :num))))))) (z :A)))))))))
                ((SUC :num->num) (p :num)))) [77]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "{z:A | ?i. i < p /\\ (z = f i)} HAS_SIZE p") MP_TAC),5,4,3,9,8,7,17,21,25,27,33,76;
              (f:num->A) (p:num) INSERT
              {(z:A) | ?(i:num).
                           (i:num) < (p:num) /\
                           (z:A) = (f:num->A) (i:num)} HAS_SIZE
              (SUC:num->num) (p:num) [78]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE; CARD_CLAUSES; SUC_INJ]),5,4,3,9,8,7,17,21,25,27,77;
              {(z:A) | ?(i:num).
                           (i:num) < (SUC:num->num) (p:num) /\
                           (z:A) = (f:num->A) (i:num)} HAS_SIZE
              (SUC:num->num) (p:num) [79] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{z:A | ?i. i < SUC p /\\ (z = f i)} =\n                f(p) INSERT {z | ?i. i < p /\\ (z = f i)}")
  SUBST1_TAC),5,4,3,9,8,7,17,21,25,27,30,78;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,9,8,7,17,21,25,27,79;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,9,8,7,17,21,25,26;
          !(p:num).
              (p:num) <= (m:num)
              ==> {(z:A) | ?(i:num).
                               (i:num) < (p:num) /\
                               (z:A) = (f:num->A) (i:num)} HAS_SIZE
                  (p:num) [80]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,3,9,8,7,17,21,22,24;
          {(z:A) | ?(i:num).
                       (i:num) < (m:num) /\ (z:A) = (f:num->A) (i:num)} HAS_SIZE
          (m:num)
          ==> (m:num) <= (n:num) [81]
          proof
            assume {(z:A) | ?(i:num).
                                (i:num) < (m:num) /\
                                (z:A) = (f:num->A) (i:num)} HAS_SIZE
                   (m:num) [82];
            ((((/\) :bool->bool->bool)
              ((((HAS_SIZE) :(A->bool)->num->bool)
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(z :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool) (i :num)) (m :num)))
                         ((((=) :A->A->bool) (z :A))
                          ((f :num->A) (i :num))))))) (z :A)))))))
               (m :num)))
             ((((/\) :bool->bool->bool)
               ((((HAS_SIZE) :(A->bool)->num->bool)
                 ((GSPEC :(A->bool)->A->bool)
                  (\(v :A).
                   (((?) :(A->bool)->bool)
                    (\(y :A).
                     ((((SETSPEC :A->bool->A->bool) (v :A))
                       ((((RTC :(A->A->bool)->A->A->bool)
                          (R :A->A->bool)) (x :A)) (y :A))) (y :A)))))))
                (n :num)))
              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(z :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((/\) :bool->bool->bool)
                          ((((<) :num->num->bool) (i :num)) (m :num)))
                         ((((=) :A->A->bool) (z :A))
                          ((f :num->A) (i :num))))))) (z :A)))))))
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(y :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     ((((RTC :(A->A->bool)->A->A->bool)
                        (R :A->A->bool)) (x :A)) (y :A))) (y :A))))))))) [83]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,9,8,7,17,21,82;
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((/\) :bool->bool->bool)
                ((((HAS_SIZE) :(A->bool)->num->bool)
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(z :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (i :num)) (m :num)))
                           ((((=) :A->A->bool) (z :A))
                            ((f :num->A) (i :num))))))) (z :A)))))))
                 (m :num)))
               ((((/\) :bool->bool->bool)
                 ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                  (n :num)))
                ((((SUBSET) :(A->bool)->(A->bool)->bool)
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(z :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((/\) :bool->bool->bool)
                            ((((<) :num->num->bool) (i :num)) (m :num)))
                           ((((=) :A->A->bool) (z :A))
                            ((f :num->A) (i :num))))))) (z :A)))))))
                 (t :A->bool)))))) [84]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{y:A | RTC(R) x y}")),5,4,3,9,8,7,17,21,82,83;
            ?(s:A->bool) (t:A->bool).
                (s:A->bool) HAS_SIZE (m:num) /\
                (t:A->bool) HAS_SIZE (n:num) /\
                (s:A->bool) SUBSET (t:A->bool) [85]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{z:A | ?i. i < m /\\ (z = f i)}")),5,4,3,9,8,7,17,21,82,84;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_SUBSET),5,4,3,9,8,7,17,21,82,85;
          (m:num) <= (n:num) [86]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!p. p <= m ==> {z:A | ?i. i < p /\\ (z = f i)} HAS_SIZE p")
  (fun th -> ASSUME_TAC (MATCH_MP th (SPEC (parse_term "m:num") LE_REFL)))),5,4,3,9,8,7,17,21,80,81;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,9,8,7,17,21,86;
        (m:num) <= (n:num) [87] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "{z:A | ?i:num. i < m /\\ (z = f i)} SUBSET {y | RTC R x y}")
  ASSUME_TAC),5,4,3,9,8,7,17,19,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,9,8,7,17,87;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!i. i <= m ==> RELPOW i R (x:A) (f i)") ASSUME_TAC),5,4,3,9,8,7,15,16;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "f:num->A") STRIP_ASSUME_TAC)
     (REWRITE_RULE [RELPOW_SEQUENCE]))),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FC_FINITE_BOUND = Miz3_inline.prove
 (`!R (x:A). FINITE {y | RTC(R) x y} /\
             (!z. ~(TC R z z))
             ==> ?N. !n y. RELPOW n R x y ==> n <= N`,
  ("@binding:Examples/reduct.ml:327:4:FC_FINITE_BOUND:0", {miz|!(R:A->A->bool) (x:A).
    (FINITE:(A->bool)->bool)
    {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)} /\
    (!(z:A). ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (z:A))
    ==> (?(N:num).
             !(n:num) (y:A).
                 (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                 (R:A->A->bool)
                 (x:A)
                 (y:A)
                 ==> (n:num) <= (N:num)) [1]
proof
  let R be A->A->bool;
  let x be A;
  (!(z:A). ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (z:A))
  ==> (FINITE:(A->bool)->bool)
      {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y:A)}
  ==> (?(N:num).
           !(n:num) (y:A).
               (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
               (R:A->A->bool)
               (x:A)
               (y:A)
               ==> (n:num) <= (N:num)) [2]
  proof
    assume !(z:A).
               ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A)
                (z:A) [3];
    (FINITE:(A->bool)->bool)
    {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)}
    ==> (?(N:num).
             !(n:num) (y:A).
                 (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                 (R:A->A->bool)
                 (x:A)
                 (y:A)
                 ==> (n:num) <= (N:num)) [4]
    proof
      assume (FINITE:(A->bool)->bool)
             {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (x:A)
                      (y:A)} [5];
      ((((HAS_SIZE) :(A->bool)->num->bool)
        ((GSPEC :(A->bool)->A->bool)
         (\(v :A).
          (((?) :(A->bool)->bool)
           (\(y :A).
            ((((SETSPEC :A->bool->A->bool) (v :A))
              ((((RTC :(A->A->bool)->A->A->bool) (R :A->A->bool))
                (x :A)) (y :A))) (y :A)))))))
       ((CARD :(A->bool)->num)
        ((GSPEC :(A->bool)->A->bool)
         (\(v :A).
          (((?) :(A->bool)->bool)
           (\(y :A).
            ((((SETSPEC :A->bool->A->bool) (v :A))
              ((((RTC :(A->A->bool)->A->A->bool) (R :A->A->bool))
                (x :A)) (y :A))) (y :A)))))))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [HAS_SIZE]),3,5;
      !(n:num) (y:A).
          (RELPOW:num->(A->A->bool)->A->A->bool) (n:num) (R:A->A->bool)
          (x:A)
          (y:A)
          ==> (n:num) <=
              (CARD:(A->bool)->num)
              {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (x:A)
                       (y:A)} [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP FC_FINITE_BOUND_LEMMA))),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "CARD {y:A | RTC(R) x y}")),3,5,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),2;
|miz}));;

let BOUND_SN = Miz3_inline.prove
 (`!R. (!x:A. ?N. !n y. RELPOW n R x y ==> n <= N) ==> SN(R)`,
  ("@binding:Examples/reduct.ml:336:4:BOUND_SN:0", {miz|!(R:A->A->bool).
    (!(x:A).
         ?(N:num).
             !(n:num) (y:A).
                 (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                 (R:A->A->bool)
                 (x:A)
                 (y:A)
                 ==> (n:num) <= (N:num))
    ==> (SN:(A->A->bool)->bool) (R:A->A->bool) [1]
proof
  let R be A->A->bool;
  (!(x:A).
       ?(N:num).
           !(n:num) (y:A).
               (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
               (R:A->A->bool)
               (x:A)
               (y:A)
               ==> (n:num) <= (N:num))
  ==> (SN:(A->A->bool)->bool) (R:A->A->bool) [2]
  proof
    assume !(x:A).
               ?(N:num).
                   !(n:num) (y:A).
                       (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                       (R:A->A->bool)
                       (x:A)
                       (y:A)
                       ==> (n:num) <= (N:num) [3];
    !(f:num->A).
        (!(n:num).
             (R:A->A->bool) ((f:num->A) (n:num))
             ((f:num->A) ((SUC:num->num) (n:num))))
        ==> (F:bool) [4]
    proof
      let f be num->A;
      assume !(n:num).
                 (R:A->A->bool) ((f:num->A) (n:num))
                 ((f:num->A) ((SUC:num->num) (n:num))) [5];
      !(N:num).
          ((RELPOW:num->(A->A->bool)->A->A->bool)
           ((SUC:num->num) (N:num))
           (R:A->A->bool)
           ((f:num->A) 0)
           ((f:num->A) ((SUC:num->num) (N:num)))
           ==> (SUC:num->num) (N:num) <= (N:num))
          ==> (F:bool) [6]
      proof
        let N be num;
        (RELPOW:num->(A->A->bool)->A->A->bool) 0 (R:A->A->bool)
        ((f:num->A) 0)
        ((f:num->A) 0) [7]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [RELPOW]),5;
        !(n:num).
            (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
            (R:A->A->bool)
            ((f:num->A) 0)
            ((f:num->A) (n:num))
            ==> (RELPOW:num->(A->A->bool)->A->A->bool)
                ((SUC:num->num) (n:num))
                (R:A->A->bool)
                ((f:num->A) 0)
                ((f:num->A) ((SUC:num->num) (n:num))) [8]
        proof
          let n be num;
          assume (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                 (R:A->A->bool)
                 ((f:num->A) 0)
                 ((f:num->A) (n:num)) [9];
          ?(z:A).
              (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
              (R:A->A->bool)
              ((f:num->A) 0)
              (z:A) /\
              (R:A->A->bool) (z:A)
              ((f:num->A) ((SUC:num->num) (n:num))) [10]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),5,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [RELPOW]),5,9,10;
        !(n:num).
            (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
            (R:A->A->bool)
            ((f:num->A) 0)
            ((f:num->A) (n:num)) [11]
          by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),5,7,8;
        (RELPOW:num->(A->A->bool)->A->A->bool) ((SUC:num->num) (N:num))
        (R:A->A->bool)
        ((f:num->A) 0)
        ((f:num->A) ((SUC:num->num) (N:num))) [12] by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN (parse_term "!n. RELPOW n R (f 0 :A) (f n)")
  (fun th -> REWRITE_TAC [th])),5,11;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM NOT_LT; LT]),5,12;
      (?(N:num).
           !(n:num) (y:A).
               (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
               (R:A->A->bool)
               ((f:num->A) 0)
               (y:A)
               ==> (n:num) <= (N:num))
      ==> (F:bool) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "N:num")
     ((o) MP_TAC (SPECL [parse_term "SUC N"; parse_term "f(SUC N):A"])))),5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(f:num->A) 0")))),3,5,13;
    ~(?(s:num->A).
          !(n:num).
              (R:A->A->bool) ((s:num->A) (n:num))
              ((s:num->A) ((SUC:num->num) (n:num)))) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "f:num->A"))),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SN_WF; WF_DCHAIN; INV]),3,14;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let LF_SN_BOUND = Miz3_inline.prove
 (`!R. LF(R) ==> (SN(R) <=> !x:A. ?N. !n y. RELPOW n R x y ==> n <= N)`,
  ("@binding:Examples/reduct.ml:347:4:LF_SN_BOUND:0", {miz|!(R:A->A->bool).
    (LF:(A->A->bool)->bool) (R:A->A->bool)
    ==> (SN:(A->A->bool)->bool) (R:A->A->bool) =
        (!(x:A).
             ?(N:num).
                 !(n:num) (y:A).
                     (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                     (R:A->A->bool)
                     (x:A)
                     (y:A)
                     ==> (n:num) <= (N:num)) [1]
proof
  let R be A->A->bool;
  (LF:(A->A->bool)->bool) (R:A->A->bool)
  ==> (SN:(A->A->bool)->bool) (R:A->A->bool) =
      (!(x:A).
           ?(N:num).
               !(n:num) (y:A).
                   (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                   (R:A->A->bool)
                   (x:A)
                   (y:A)
                   ==> (n:num) <= (N:num)) [2]
  proof
    assume (LF:(A->A->bool)->bool) (R:A->A->bool) [3];
    (SN:(A->A->bool)->bool) (R:A->A->bool)
    ==> (!(x:A).
             ?(N:num).
                 !(n:num) (y:A).
                     (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                     (R:A->A->bool)
                     (x:A)
                     (y:A)
                     ==> (n:num) <= (N:num)) [4]
    proof
      assume (SN:(A->A->bool)->bool) (R:A->A->bool) [5];
      !(x:A).
          ?(N:num).
              !(n:num) (y:A).
                  (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                  (R:A->A->bool)
                  (x:A)
                  (y:A)
                  ==> (n:num) <= (N:num) [6]
      proof
        let x be A;
        (LF:(A->A->bool)->bool) (R:A->A->bool) /\
        (SN:(A->A->bool)->bool) (R:A->A->bool) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,5;
        !(x:A).
            (FINITE:(A->bool)->bool)
            {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                     (y:A)} [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LF_TC_FINITE),3,5,7;
        !(x:A).
            (FINITE:(A->bool)->bool)
            {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                     (x:A)
                     (y:A)} [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RTC_TC_LEMMA; FINITE_INSERT]),3,5,8;
        (FINITE:(A->bool)->bool)
        {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (y:A)} [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "x:A"), (parse_term "x:A"))),3,5,9;
        !(z:A).
            ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (z:A) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SN_NOLOOP),3,5,5;
        (FINITE:(A->bool)->bool)
        {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (y:A)} /\
        (!(z:A).
             ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (z:A)) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),3,5,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FC_FINITE_BOUND),3,5,12;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),3,5,6;
    (!(x:A).
         ?(N:num).
             !(n:num) (y:A).
                 (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                 (R:A->A->bool)
                 (x:A)
                 (y:A)
                 ==> (n:num) <= (N:num))
    ==> (SN:(A->A->bool)->bool) (R:A->A->bool) [13]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [BOUND_SN]),3;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,4,13;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Koenig's lemma.                                                           *)
(* ------------------------------------------------------------------------- *)

let TREE_FLD = Miz3_inline.prove
 (`!R. TREE(R) ==> ?a:A. fld(R) = {y | RTC(R) a y}`,
  ("@binding:Examples/reduct.ml:359:4:TREE_FLD:0", {miz|!(R:A->A->bool).
    (TREE:(A->A->bool)->bool) (R:A->A->bool)
    ==> (?(a:A).
             (fld:(A->A->bool)->A->bool) (R:A->A->bool) =
             {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (a:A)
                      (y:A)}) [1]
proof
  let R be A->A->bool;
  !(a:A).
      (!(y:A).
           (y:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool)
           ==> (y:A) = (a:A) \/
               (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (y:A) /\
               (?!(x:A). (R:A->A->bool) (x:A) (y:A)))
      ==> (a:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool)
      ==> (!(y:A).
               ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                (y:A))
      ==> (?(a:A).
               (fld:(A->A->bool)->A->bool) (R:A->A->bool) =
               {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (a:A)
                        (y:A)}) [2]
  proof
    let a be A;
    assume !(y:A).
               (y:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool)
               ==> (y:A) = (a:A) \/
                   (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A)
                   (y:A) /\
                   (?!(x:A). (R:A->A->bool) (x:A) (y:A)) [3];
    assume (a:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool) [4];
    assume !(y:A).
               ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                (y:A) [5];
    !(x:A).
        ((x:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool)) =
        (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (x:A) [6]
    proof
      let x be A;
      (x:A) = (a:A) \/
      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (x:A) /\
      (?!(x':A). (R:A->A->bool) (x':A) (x:A))
      ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (x:A) \/
          (a:A) = (x:A) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),5,4,3;
      (x:A) = (a:A) \/
      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (x:A) /\
      (?!(x':A). (R:A->A->bool) (x':A) (x:A))
      ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (x:A) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RTC; RC_EXPLICIT]),5,4,3,7;
      (x:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool)
      ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (x:A) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),5,4,3,8;
      ((((==>) :bool->bool->bool)
        (((!) :(A->bool)->bool)
         (\(y :A).
          (((~) :bool->bool)
           ((((TC :(A->A->bool)->A->A->bool) (R :A->A->bool)) (y :A))
            (y :A))))))
       ((((==>) :bool->bool->bool)
         ((((IN) :A->(A->bool)->bool) (a :A))
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(x :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                (((?) :(A->bool)->bool)
                 (\(y :A).
                  ((((\/) :bool->bool->bool)
                    (((R :A->A->bool) (x :A)) (y :A)))
                   (((R :A->A->bool) (y :A)) (x :A)))))) (x :A))))))))
        ((((==>) :bool->bool->bool)
          (((!) :(A->bool)->bool)
           (\(y :A).
            ((((==>) :bool->bool->bool)
              ((((IN) :A->(A->bool)->bool) (y :A))
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(x :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     (((?) :(A->bool)->bool)
                      (\(y :A).
                       ((((\/) :bool->bool->bool)
                         (((R :A->A->bool) (x :A)) (y :A)))
                        (((R :A->A->bool) (y :A)) (x :A)))))) (x :A))))))))
             ((((\/) :bool->bool->bool)
               ((((=) :A->A->bool) (y :A)) (a :A)))
              ((((/\) :bool->bool->bool)
                ((((TC :(A->A->bool)->A->A->bool) (R :A->A->bool))
                  (a :A)) (y :A)))
               (((?!) :(A->bool)->bool)
                (\(x :A). (((R :A->A->bool) (x :A)) (y :A))))))))))
         ((((==>) :bool->bool->bool)
           ((((\/) :bool->bool->bool)
             ((((=) :A->A->bool) (a :A)) (x :A)))
            (((?) :(A->bool)->bool)
             (\(y :A).
              ((((/\) :bool->bool->bool)
                ((((RTC :(A->A->bool)->A->A->bool) (R :A->A->bool))
                  (a :A)) (y :A))) (((R :A->A->bool) (y :A)) (x :A)))))))
          ((((IN) :A->(A->bool)->bool) (x :A))
           ((GSPEC :(A->bool)->A->bool)
            (\(v :A).
             (((?) :(A->bool)->bool)
              (\(x :A).
               ((((SETSPEC :A->bool->A->bool) (v :A))
                 (((?) :(A->bool)->bool)
                  (\(y :A).
                   ((((\/) :bool->bool->bool)
                     (((R :A->A->bool) (x :A)) (y :A)))
                    (((R :A->A->bool) (y :A)) (x :A)))))) (x :A))))))))))) [10]
        by SET_TAC [];
      (!(y:A).
           ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (y:A))
      ==> (a:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool)
      ==> (!(y:A).
               (y:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool)
               ==> (y:A) = (a:A) \/
                   (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A)
                   (y:A) /\
                   (?!(x:A). (R:A->A->bool) (x:A) (y:A)))
      ==> (a:A) = (x:A) \/
          (?(y:A).
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A)
               (y:A) /\
               (R:A->A->bool) (y:A) (x:A))
      ==> (x:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool) [11]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fld]),10;
      (a:A) = (x:A) \/
      (?(y:A).
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (y:A) /\
           (R:A->A->bool) (y:A) (x:A))
      ==> (x:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),5,4,3,11;
      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (x:A)
      ==> (x:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_L]),5,4,3,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),5,4,3,9,13;
    (fld:(A->A->bool)->A->bool) (R:A->A->bool) =
    {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (y:A)} [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "a:A")),5,4,3,14;
  (!(y:A). ~(TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (y:A)) /\
  (?(a:A).
       (a:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool) /\
       (!(y:A).
            (y:A) IN (fld:(A->A->bool)->A->bool) (R:A->A->bool)
            ==> (y:A) = (a:A) \/
                (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A)
                (y:A) /\
                (?!(x:A). (R:A->A->bool) (x:A) (y:A))))
  ==> (?(a:A).
           (fld:(A->A->bool)->A->bool) (R:A->A->bool) =
           {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A)
                    (y:A)}) [15] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN (parse_term "a:A") STRIP_ASSUME_TAC))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TREE]),15;
|miz}));;

let KOENIG_LEMMA = Miz3_inline.prove
 (`!R:A->A->bool. TREE(R) /\ LF(R) /\ SN(R) ==> FINITE (fld R)`,
  ("@binding:Examples/reduct.ml:371:4:KOENIG_LEMMA:0", {miz|!(R:A->A->bool).
    (TREE:(A->A->bool)->bool) (R:A->A->bool) /\
    (LF:(A->A->bool)->bool) (R:A->A->bool) /\
    (SN:(A->A->bool)->bool) (R:A->A->bool)
    ==> (FINITE:(A->bool)->bool)
        ((fld:(A->A->bool)->A->bool) (R:A->A->bool)) [1]
proof
  let R be A->A->bool;
  (SN:(A->A->bool)->bool) (R:A->A->bool)
  ==> (LF:(A->A->bool)->bool) (R:A->A->bool)
  ==> (TREE:(A->A->bool)->bool) (R:A->A->bool)
  ==> (FINITE:(A->bool)->bool)
      ((fld:(A->A->bool)->A->bool) (R:A->A->bool)) [2]
  proof
    assume (SN:(A->A->bool)->bool) (R:A->A->bool) [3];
    assume (LF:(A->A->bool)->bool) (R:A->A->bool) [4];
    !(a:A).
        (FINITE:(A->bool)->bool)
        {(y:A) | (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A)
                 (y:A)} [5]
    proof
      let a be A;
      (LF:(A->A->bool)->bool) (R:A->A->bool) /\
      (SN:(A->A->bool)->bool) (R:A->A->bool) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
      !(a:A).
          (FINITE:(A->bool)->bool)
          {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A)
                   (y:A)} [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LF_TC_FINITE),4,3,6;
      (FINITE:(A->bool)->bool)
      {(y:A) | (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (a:A) (y:A)} [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "a:A"), (parse_term "a:A"))),4,3,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RTC_TC_LEMMA; FINITE_INSERT]),4,3,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "a:A") SUBST1_TAC) (MATCH_MP TREE_FLD))),4,3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Rephrasing in terms of joinability.                                       *)
(* ------------------------------------------------------------------------- *)

let JOINABLE = new_definition
  `JOINABLE R s t <=> ?u. RTC R s u /\ RTC R t u`;;

let JOINABLE_REFL = Miz3_inline.prove
 (`!R t. JOINABLE R t t`,
  ("@binding:Examples/reduct.ml:386:4:JOINABLE_REFL:0", {miz|!(R:?183709->?183709->bool) (t:?183709).
    (JOINABLE:(?183709->?183709->bool)->?183709->?183709->bool)
    (R:?183709->?183709->bool)
    (t:?183709)
    (t:?183709) [1]
proof
  !(R:?183709->?183709->bool) (t:?183709).
      ?(u:?183709).
          (RTC:(?183709->?183709->bool)->?183709->?183709->bool)
          (R:?183709->?183709->bool)
          (t:?183709)
          (u:?183709) [2] by MESON_TAC [RTC_CASES];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [JOINABLE]),2;
|miz}));;

let JOINABLE_SYM = Miz3_inline.prove
 (`!R s t. JOINABLE R s t <=> JOINABLE R t s`,
  ("@binding:Examples/reduct.ml:390:4:JOINABLE_SYM:0", {miz|!(R:?183728->?183728->bool) (s:?183728) (t:?183728).
    (JOINABLE:(?183728->?183728->bool)->?183728->?183728->bool)
    (R:?183728->?183728->bool)
    (s:?183728)
    (t:?183728) =
    (JOINABLE:(?183728->?183728->bool)->?183728->?183728->bool)
    (R:?183728->?183728->bool)
    (t:?183728)
    (s:?183728) [1]
proof
  !(R:?183728->?183728->bool) (s:?183728) (t:?183728).
      (?(u:?183728).
           (RTC:(?183728->?183728->bool)->?183728->?183728->bool)
           (R:?183728->?183728->bool)
           (s:?183728)
           (u:?183728) /\
           (RTC:(?183728->?183728->bool)->?183728->?183728->bool)
           (R:?183728->?183728->bool)
           (t:?183728)
           (u:?183728)) =
      (?(u:?183728).
           (RTC:(?183728->?183728->bool)->?183728->?183728->bool)
           (R:?183728->?183728->bool)
           (t:?183728)
           (u:?183728) /\
           (RTC:(?183728->?183728->bool)->?183728->?183728->bool)
           (R:?183728->?183728->bool)
           (s:?183728)
           (u:?183728)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [JOINABLE]),2;
|miz}));;

let JOINABLE_TRANS_R = Miz3_inline.prove
 (`!R s t u. R s t /\ JOINABLE R t u ==> JOINABLE R s u`,
  ("@binding:Examples/reduct.ml:394:4:JOINABLE_TRANS_R:0", {miz|!(R:?183757->?183757->bool) (s:?183757) (t:?183757) (u:?183757).
    (R:?183757->?183757->bool) (s:?183757) (t:?183757) /\
    (JOINABLE:(?183757->?183757->bool)->?183757->?183757->bool)
    (R:?183757->?183757->bool)
    (t:?183757)
    (u:?183757)
    ==> (JOINABLE:(?183757->?183757->bool)->?183757->?183757->bool)
        (R:?183757->?183757->bool)
        (s:?183757)
        (u:?183757) [1]
proof
  !(R:?183757->?183757->bool) (s:?183757) (t:?183757) (u:?183757).
      (R:?183757->?183757->bool) (s:?183757) (t:?183757) /\
      (?(u':?183757).
           (RTC:(?183757->?183757->bool)->?183757->?183757->bool)
           (R:?183757->?183757->bool)
           (t:?183757)
           (u':?183757) /\
           (RTC:(?183757->?183757->bool)->?183757->?183757->bool)
           (R:?183757->?183757->bool)
           (u:?183757)
           (u':?183757))
      ==> (?(u':?183757).
               (RTC:(?183757->?183757->bool)->?183757->?183757->bool)
               (R:?183757->?183757->bool)
               (s:?183757)
               (u':?183757) /\
               (RTC:(?183757->?183757->bool)->?183757->?183757->bool)
               (R:?183757->?183757->bool)
               (u:?183757)
               (u':?183757)) [2] by MESON_TAC [RTC_CASES_R];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [JOINABLE]),2;
|miz}));;

let CR_RSTC_JOINABLE = Miz3_inline.prove
 (`!R. CR(RTC R) ==> !x:A y. RSTC(R) x y <=> JOINABLE(R) x y`,
  ("@binding:Examples/reduct.ml:398:4:CR_RSTC_JOINABLE:0", {miz|!(R:A->A->bool).
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool))
    ==> (!(x:A) (y:A).
             (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
             (JOINABLE:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
             (y:A)) [1]
proof
  let R be A->A->bool;
  (!(x:A) (y:A).
       (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
       ==> (?(z:A).
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                (z:A) /\
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                (z:A)))
  ==> (!(x:A) (y:A).
           (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
           (?(u:A).
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                (u:A) /\
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                (u:A))) [2]
    by ASM_MESON_TAC [RSTC_TRANS; RSTC_SYM; RSTC_INC_RTC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STC_CR; JOINABLE]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* CR is equivalent to transitivity of joinability.                          *)
(* ------------------------------------------------------------------------- *)

let JOINABLE_TRANS = Miz3_inline.prove
 (`!R. CR(RTC R) <=>
       !x y z. JOINABLE(R) x y /\ JOINABLE(R) y z ==> JOINABLE(R) x z`,
  ("@binding:Examples/reduct.ml:407:4:JOINABLE_TRANS:0", {miz|!(R:?183806->?183806->bool).
    (CR:(?183806->?183806->bool)->bool)
    ((RTC:(?183806->?183806->bool)->?183806->?183806->bool)
    (R:?183806->?183806->bool)) =
    (!(x:?183806) (y:?183806) (z:?183806).
         (JOINABLE:(?183806->?183806->bool)->?183806->?183806->bool)
         (R:?183806->?183806->bool)
         (x:?183806)
         (y:?183806) /\
         (JOINABLE:(?183806->?183806->bool)->?183806->?183806->bool)
         (R:?183806->?183806->bool)
         (y:?183806)
         (z:?183806)
         ==> (JOINABLE:(?183806->?183806->bool)->?183806->?183806->bool)
             (R:?183806->?183806->bool)
             (x:?183806)
             (z:?183806)) [1]
proof
  !(R:?183806->?183806->bool).
      (!(x:?183806) (y1:?183806) (y2:?183806).
           (RTC:(?183806->?183806->bool)->?183806->?183806->bool)
           (R:?183806->?183806->bool)
           (x:?183806)
           (y1:?183806) /\
           (RTC:(?183806->?183806->bool)->?183806->?183806->bool)
           (R:?183806->?183806->bool)
           (x:?183806)
           (y2:?183806)
           ==> (?(z:?183806).
                    (RTC:(?183806->?183806->bool)->?183806->?183806->bool)
                    (R:?183806->?183806->bool)
                    (y1:?183806)
                    (z:?183806) /\
                    (RTC:(?183806->?183806->bool)->?183806->?183806->bool)
                    (R:?183806->?183806->bool)
                    (y2:?183806)
                    (z:?183806))) =
      (!(x:?183806) (y:?183806) (z:?183806).
           (?(u:?183806).
                (RTC:(?183806->?183806->bool)->?183806->?183806->bool)
                (R:?183806->?183806->bool)
                (x:?183806)
                (u:?183806) /\
                (RTC:(?183806->?183806->bool)->?183806->?183806->bool)
                (R:?183806->?183806->bool)
                (y:?183806)
                (u:?183806)) /\
           (?(u:?183806).
                (RTC:(?183806->?183806->bool)->?183806->?183806->bool)
                (R:?183806->?183806->bool)
                (y:?183806)
                (u:?183806) /\
                (RTC:(?183806->?183806->bool)->?183806->?183806->bool)
                (R:?183806->?183806->bool)
                (z:?183806)
                (u:?183806))
           ==> (?(u:?183806).
                    (RTC:(?183806->?183806->bool)->?183806->?183806->bool)
                    (R:?183806->?183806->bool)
                    (x:?183806)
                    (u:?183806) /\
                    (RTC:(?183806->?183806->bool)->?183806->?183806->bool)
                    (R:?183806->?183806->bool)
                    (z:?183806)
                    (u:?183806))) [2]
    by MESON_TAC [RTC_REFL; RTC_TRANS; RTC_SYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CR; JOINABLE]),2;
|miz}));;

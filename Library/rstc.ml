(* ========================================================================= *)
(* All you wanted to know about reflexive symmetric and transitive closures. *)
(* ========================================================================= *)

prioritize_num();;

let RULE_INDUCT_TAC =
  MATCH_MP_TAC o DISCH_ALL o SPEC_ALL o UNDISCH o SPEC_ALL;;

(* ------------------------------------------------------------------------- *)
(* Little lemmas about equivalent forms of symmetry and transitivity.        *)
(* ------------------------------------------------------------------------- *)

let SYM_ALT = Miz3_inline.prove
 (`!R:A->A->bool. (!x y. R x y ==> R y x) <=> (!x y. R x y <=> R y x)`,
  ("@binding:Library/rstc.ml:14:4:SYM_ALT:0", {miz|!(R:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) =
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) = (R:A->A->bool) (y:A) (x:A)) [1]
proof
  let R be A->A->bool;
  !(y:A) (x:A).
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A))
      ==> (R:A->A->bool) (x:A) (y:A) = (R:A->A->bool) (y:A) (x:A) [2]
  proof
    let y x be A;
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (R:A->A->bool) (y:A) (x:A) [3];
    (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A) [4]
    proof
      assume (R:A->A->bool) (x:A) (y:A) [5];
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,5,5;
    (R:A->A->bool) (y:A) (x:A) ==> (R:A->A->bool) (x:A) (y:A) [6]
    proof
      assume (R:A->A->bool) (y:A) (x:A) [7];
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,7,7;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,4,6;
  (!(x:A) (y:A).
       (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A))
  ==> (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) = (R:A->A->bool) (y:A) (x:A)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(y:A) (x:A).
      (R:A->A->bool) (x:A) (y:A)
      ==> (!(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A) = (R:A->A->bool) (y:A) (x:A))
      ==> (R:A->A->bool) (y:A) (x:A) [9]
  proof
    let y x be A;
    assume (R:A->A->bool) (x:A) (y:A) [10];
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A) = (R:A->A->bool) (y:A) (x:A) [11];
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [th])),11,10,10;
  (!(x:A) (y:A).
       (R:A->A->bool) (x:A) (y:A) = (R:A->A->bool) (y:A) (x:A))
  ==> (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),9;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),8,12;
|miz}));;

let TRANS_ALT = Miz3_inline.prove
 (`!(R:A->A->bool) (S:A->A->bool) U.
        (!x z. (?y. R x y /\ S y z) ==> U x z) <=>
        (!x y z. R x y /\ S y z ==> U x z)`,
  ("@binding:Library/rstc.ml:21:4:TRANS_ALT:0", {miz|!(R:A->A->bool) (S:A->A->bool) (U:A->A->bool).
    (!(x:A) (z:A).
         (?(y:A).
              (R:A->A->bool) (x:A) (y:A) /\ (S:A->A->bool) (y:A) (z:A))
         ==> (U:A->A->bool) (x:A) (z:A)) =
    (!(x:A) (y:A) (z:A).
         (R:A->A->bool) (x:A) (y:A) /\ (S:A->A->bool) (y:A) (z:A)
         ==> (U:A->A->bool) (x:A) (z:A)) [1]
proof
  let R S U be A->A->bool;
  (!(x:A) (z:A) (y:A).
       (R:A->A->bool) (x:A) (y:A) /\ (S:A->A->bool) (y:A) (z:A)
       ==> (U:A->A->bool) (x:A) (z:A))
  ==> (!(x:A) (y:A) (z:A).
           (R:A->A->bool) (x:A) (y:A) /\ (S:A->A->bool) (y:A) (z:A)
           ==> (U:A->A->bool) (x:A) (z:A)) [2]
  proof
    assume !(x:A) (z:A) (y:A).
               (R:A->A->bool) (x:A) (y:A) /\ (S:A->A->bool) (y:A) (z:A)
               ==> (U:A->A->bool) (x:A) (z:A) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  (!(x:A) (y:A) (z:A).
       (R:A->A->bool) (x:A) (y:A) /\ (S:A->A->bool) (y:A) (z:A)
       ==> (U:A->A->bool) (x:A) (z:A))
  ==> (!(x:A) (z:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) /\ (S:A->A->bool) (y:A) (z:A)
           ==> (U:A->A->bool) (x:A) (z:A)) [4]
  proof
    assume !(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (S:A->A->bool) (y:A) (z:A)
               ==> (U:A->A->bool) (x:A) (z:A) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
  (!(x:A) (z:A) (y:A).
       (R:A->A->bool) (x:A) (y:A) /\ (S:A->A->bool) (y:A) (z:A)
       ==> (U:A->A->bool) (x:A) (z:A)) =
  (!(x:A) (y:A) (z:A).
       (R:A->A->bool) (x:A) (y:A) /\ (S:A->A->bool) (y:A) (z:A)
       ==> (U:A->A->bool) (x:A) (z:A)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Reflexive closure                                                         *)
(* ------------------------------------------------------------------------- *)

let RC_RULES,RC_INDUCT,RC_CASES = new_inductive_definition
  `(!x y. R x y ==> RC R x y) /\
   (!x:A. RC R x x)`;;

let RC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> RC R x y`,
  ("@binding:Library/rstc.ml:36:4:RC_INC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (R:A->A->bool) (x:A) (y:A)
    ==> (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1] by REWRITE_TAC [RC_RULES];
|miz}));;

let RC_REFL = Miz3_inline.prove
 (`!(R:A->A->bool) x. RC R x x`,
  ("@binding:Library/rstc.ml:40:4:RC_REFL:0", {miz|!(R:A->A->bool) (x:A).
    (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x:A) [1] by REWRITE_TAC [RC_RULES];
|miz}));;

let RC_EXPLICIT = Miz3_inline.prove
 (`!(R:A->A->bool) x y. RC R x y <=> R x y \/ (x = y)`,
  ("@binding:Library/rstc.ml:44:4:RC_EXPLICIT:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
    ((R:A->A->bool) (x:A) (y:A) \/ (x:A) = (y:A)) [1] by REWRITE_TAC [RC_CASES; EQ_SYM_EQ];
|miz}));;

let RC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
            (!x y. RC R x y ==> RC S x y)`,
  ("@binding:Library/rstc.ml:48:4:RC_MONO:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
    ==> (!(x:A) (y:A).
             (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (RC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (y:A)) [1] by MESON_TAC [RC_CASES];
|miz}));;

let RC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (RC R = R) <=> !x. R x x`,
  ("@binding:Library/rstc.ml:54:4:RC_CLOSED:0", {miz|!(R:A->A->bool).
    ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool) = (R:A->A->bool)) =
    (!(x:A). (R:A->A->bool) (x:A) (x:A)) [1]
proof
  !(R:A->A->bool).
      (!(x:A) (x':A).
           ((R:A->A->bool) (x:A) (x':A) \/ (x:A) = (x':A)) =
           (R:A->A->bool) (x:A) (x':A)) =
      (!(x:A). (R:A->A->bool) (x:A) (x:A)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; RC_EXPLICIT]),2;
|miz}));;

let RC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. RC(RC R) = RC R`,
  ("@binding:Library/rstc.ml:58:4:RC_IDEMP:0", {miz|!(R:A->A->bool).
    (RC:(A->A->bool)->A->A->bool)
    ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) [1] by REWRITE_TAC [RC_CLOSED; RC_REFL];
|miz}));;

let RC_SYM = Miz3_inline.prove
 (`!R:A->A->bool.
        (!x y. R x y ==> R y x) ==> (!x y. RC R x y ==> RC R y x)`,
  ("@binding:Library/rstc.ml:62:4:RC_SYM:0", {miz|!(R:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A))
    ==> (!(x:A) (y:A).
             (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                 (x:A)) [1] by MESON_TAC [RC_CASES];
|miz}));;

let RC_TRANS = Miz3_inline.prove
 (`!R:A->A->bool.
        (!x y z. R x y /\ R y z ==> R x z) ==>
        (!x y z. RC R x y /\ RC R y z ==> RC R x z)`,
  ("@binding:Library/rstc.ml:67:4:RC_TRANS:0", {miz|!(R:A->A->bool).
    (!(x:A) (y:A) (z:A).
         (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
         ==> (R:A->A->bool) (x:A) (z:A))
    ==> (!(x:A) (y:A) (z:A).
             (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
             (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
             ==> (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (z:A)) [1]
proof
  !(R:A->A->bool).
      (!(x:A) (y:A) (z:A).
           (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
           ==> (R:A->A->bool) (x:A) (z:A))
      ==> (!(x:A) (y:A) (z:A).
               ((R:A->A->bool) (x:A) (y:A) \/ (y:A) = (x:A)) /\
               ((R:A->A->bool) (y:A) (z:A) \/ (z:A) = (y:A))
               ==> (R:A->A->bool) (x:A) (z:A) \/ (z:A) = (x:A)) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RC_CASES]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Symmetric closure                                                         *)
(* ------------------------------------------------------------------------- *)

let SC_RULES,SC_INDUCT,SC_CASES = new_inductive_definition
  `(!x y. R x y ==> SC R x y) /\
   (!x:A y. SC R x y ==> SC R y x)`;;

let SC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> SC R x y`,
  ("@binding:Library/rstc.ml:81:4:SC_INC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (R:A->A->bool) (x:A) (y:A)
    ==> (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1] by REWRITE_TAC [SC_RULES];
|miz}));;

let SC_SYM = Miz3_inline.prove
 (`!(R:A->A->bool) x y. SC R x y ==> SC R y x`,
  ("@binding:Library/rstc.ml:85:4:SC_SYM:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (x:A) [1] by REWRITE_TAC [SC_RULES];
|miz}));;

let SC_EXPLICIT = Miz3_inline.prove
 (`!R:A->A->bool. SC(R) x y <=> R x y \/ R y x`,
  ("@binding:Library/rstc.ml:89:4:SC_EXPLICIT:0", {miz|parameter y x be A;
!(R:A->A->bool).
    (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
    ((R:A->A->bool) (x:A) (y:A) \/ (R:A->A->bool) (y:A) (x:A)) [1]
proof
  let R be A->A->bool;
  (!(x:A) (y:A).
       (R:A->A->bool) (x:A) (y:A)
       ==> (R:A->A->bool) (x:A) (y:A) \/ (R:A->A->bool) (y:A) (x:A)) /\
  (!(x:A) (y:A).
       (R:A->A->bool) (x:A) (y:A) \/ (R:A->A->bool) (y:A) (x:A)
       ==> (R:A->A->bool) (y:A) (x:A) \/ (R:A->A->bool) (x:A) (y:A)) [2]
    by MESON_TAC [];
  (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
  ==> (R:A->A->bool) (x:A) (y:A) \/ (R:A->A->bool) (y:A) (x:A) [3]
    by MIZ3_HOL_BRANCHES [] 1 (RULE_INDUCT_TAC SC_INDUCT),2;
  (R:A->A->bool) (x:A) (y:A) \/ (R:A->A->bool) (y:A) (x:A)
  ==> (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [4]
    by MESON_TAC [SC_CASES];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
|miz}));;

let SC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
        (!x y. SC R x y ==> SC S x y)`,
  ("@binding:Library/rstc.ml:94:4:SC_MONO:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
    ==> (!(x:A) (y:A).
             (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (SC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (y:A)) [1] by MESON_TAC [SC_EXPLICIT];
|miz}));;

let SC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (SC R = R) <=> !x y. R x y ==> R y x`,
  ("@binding:Library/rstc.ml:100:4:SC_CLOSED:0", {miz|!(R:A->A->bool).
    ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool) = (R:A->A->bool)) =
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) [1]
proof
  !(R:A->A->bool).
      (!(x:A) (x':A).
           ((R:A->A->bool) (x:A) (x':A) \/ (R:A->A->bool) (x':A) (x:A)) =
           (R:A->A->bool) (x:A) (x':A)) =
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; SC_EXPLICIT]),2;
|miz}));;

let SC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. SC(SC R) = SC R`,
  ("@binding:Library/rstc.ml:104:4:SC_IDEMP:0", {miz|!(R:A->A->bool).
    (SC:(A->A->bool)->A->A->bool)
    ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) [1] by REWRITE_TAC [SC_CLOSED; SC_SYM];
|miz}));;

let SC_REFL = Miz3_inline.prove
 (`!R:A->A->bool. (!x. R x x) ==> (!x. SC R x x)`,
  ("@binding:Library/rstc.ml:108:4:SC_REFL:0", {miz|!(R:A->A->bool).
    (!(x:A). (R:A->A->bool) (x:A) (x:A))
    ==> (!(x:A).
             (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x:A)) [1] by MESON_TAC [SC_EXPLICIT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Transitive closure                                                        *)
(* ------------------------------------------------------------------------- *)

let TC_RULES,TC_INDUCT,TC_CASES = new_inductive_definition
   `(!x y. R x y ==> TC R x y) /\
    (!(x:A) y z. TC R x y /\ TC R y z ==> TC R x z)`;;

let TC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> TC R x y`,
  ("@binding:Library/rstc.ml:120:4:TC_INC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (R:A->A->bool) (x:A) (y:A)
    ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1] by REWRITE_TAC [TC_RULES];
|miz}));;

let TC_TRANS = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. TC R x y /\ TC R y z ==> TC R x z`,
  ("@binding:Library/rstc.ml:124:4:TC_TRANS:0", {miz|!(R:A->A->bool) (x:A) (y:A) (z:A).
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
    ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [1] by REWRITE_TAC [TC_RULES];
|miz}));;

let TC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
        (!x y. TC R x y ==> TC S x y)`,
  ("@binding:Library/rstc.ml:128:4:TC_MONO:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
    ==> (!(x:A) (y:A).
             (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (TC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (y:A)) [1]
proof
  let R S be A->A->bool;
  (!(x:A) (y:A).
       (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
  ==> (!(x:A) (y:A).
           (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
           ==> (TC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A)) [2]
  proof
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (S:A->A->bool) (x:A) (y:A) [3];
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (TC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A) (z:A).
         (TC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) /\
         (TC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A) (z:A)
         ==> (TC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (z:A)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [TC_RULES]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC TC_INDUCT),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let TC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (TC R = R) <=> !x y z. R x y /\ R y z ==> R x z`,
  ("@binding:Library/rstc.ml:135:4:TC_CLOSED:0", {miz|!(R:A->A->bool).
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool) = (R:A->A->bool)) =
    (!(x:A) (y:A) (z:A).
         (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
         ==> (R:A->A->bool) (x:A) (z:A)) [1]
proof
  let R be A->A->bool;
  (!(x:A) (x':A).
       (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) =
       (R:A->A->bool) (x:A) (x':A))
  ==> (!(x:A) (y:A) (z:A).
           (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
           ==> (R:A->A->bool) (x:A) (z:A)) [2] by MESON_TAC [TC_RULES];
  !(x:A) (x':A).
      (!(x:A) (y:A) (z:A).
           (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
           ==> (R:A->A->bool) (x:A) (z:A))
      ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) =
          (R:A->A->bool) (x:A) (x':A) [3]
  proof
    let x x' be A;
    assume !(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A) [4];
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A) (z:A).
         (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
         ==> (R:A->A->bool) (x:A) (z:A)) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A)
    ==> (R:A->A->bool) (x:A) (x':A) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_INDUCT_TAC TC_INDUCT),4,5;
    (R:A->A->bool) (x:A) (x':A)
    ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) [7]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [TC_RULES]),4;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),4,6,7;
  (!(x:A) (y:A) (z:A).
       (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
       ==> (R:A->A->bool) (x:A) (z:A))
  ==> (!(x:A) (x':A).
           (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) =
           (R:A->A->bool) (x:A) (x':A)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  (!(x:A) (x':A).
       (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) =
       (R:A->A->bool) (x:A) (x':A)) =
  (!(x:A) (y:A) (z:A).
       (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
       ==> (R:A->A->bool) (x:A) (z:A)) [9]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM]),9;
|miz}));;

let TC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. TC(TC R) = TC R`,
  ("@binding:Library/rstc.ml:143:4:TC_IDEMP:0", {miz|!(R:A->A->bool).
    (TC:(A->A->bool)->A->A->bool)
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) [1] by REWRITE_TAC [TC_CLOSED; TC_TRANS];
|miz}));;

let TC_REFL = Miz3_inline.prove
 (`!R:A->A->bool. (!x. R x x) ==> (!x. TC R x x)`,
  ("@binding:Library/rstc.ml:147:4:TC_REFL:0", {miz|!(R:A->A->bool).
    (!(x:A). (R:A->A->bool) (x:A) (x:A))
    ==> (!(x:A).
             (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x:A)) [1] by MESON_TAC [TC_INC];
|miz}));;

let TC_SYM = Miz3_inline.prove
 (`!R:A->A->bool. (!x y. R x y ==> R y x) ==> (!x y. TC R x y ==> TC R y x)`,
  ("@binding:Library/rstc.ml:151:4:TC_SYM:0", {miz|!(R:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A))
    ==> (!(x:A) (y:A).
             (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                 (x:A)) [1]
proof
  let R be A->A->bool;
  (!(x:A) (y:A).
       (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A))
  ==> (!(x:A) (y:A).
           (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
           ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (x:A)) [2]
  proof
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (R:A->A->bool) (y:A) (x:A) [3];
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (x:A) /\
         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (y:A)
         ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (x:A)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [TC_RULES]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC TC_INDUCT),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Commutativity properties of the three basic closure operations            *)
(* ------------------------------------------------------------------------- *)

let RC_SC = Miz3_inline.prove
 (`!R:A->A->bool. RC(SC R) = SC(RC R)`,
  ("@binding:Library/rstc.ml:160:4:RC_SC:0", {miz|!(R:A->A->bool).
    (RC:(A->A->bool)->A->A->bool)
    ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (SC:(A->A->bool)->A->A->bool)
    ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [1]
proof
  !(R:A->A->bool) (x:A) (x':A).
      (((R:A->A->bool) (x:A) (x':A) \/ (R:A->A->bool) (x':A) (x:A)) \/
       (x:A) = (x':A)) =
      (((R:A->A->bool) (x:A) (x':A) \/ (x:A) = (x':A)) \/
       (R:A->A->bool) (x':A) (x:A) \/
       (x':A) = (x:A)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; RC_EXPLICIT; SC_EXPLICIT]),2;
|miz}));;

let SC_RC = Miz3_inline.prove
 (`!R:A->A->bool. SC(RC R) = RC(SC R)`,
  ("@binding:Library/rstc.ml:164:4:SC_RC:0", {miz|!(R:A->A->bool).
    (SC:(A->A->bool)->A->A->bool)
    ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (RC:(A->A->bool)->A->A->bool)
    ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [1] by REWRITE_TAC [RC_SC];
|miz}));;

let RC_TC = Miz3_inline.prove
 (`!R:A->A->bool. RC(TC R) = TC(RC R)`,
  ("@binding:Library/rstc.ml:168:4:RC_TC:0", {miz|!(R:A->A->bool).
    (RC:(A->A->bool)->A->A->bool)
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (TC:(A->A->bool)->A->A->bool)
    ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [1]
proof
  !(R:A->A->bool) (x:A) (x':A).
      (RC:(A->A->bool)->A->A->bool)
      ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (x:A)
      (x':A) =
      (TC:(A->A->bool)->A->A->bool)
      ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (x:A)
      (x':A) [2]
  proof
    let R be A->A->bool;
    let x x' be A;
    (!(x:A) (y:A).
     (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
     ==> (TC:(A->A->bool)->A->A->bool)
         ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
         (x:A)
         (y:A)) /\
    (!(x:A).
     (TC:(A->A->bool)->A->A->bool)
     ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
     (x:A)
     (x:A)) [3] by MESON_TAC [TC_RULES; RC_RULES; TC_MONO];
    (RC:(A->A->bool)->A->A->bool)
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
    (x:A)
    (x':A)
    ==> (TC:(A->A->bool)->A->A->bool)
        ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
        (x:A)
        (x':A) [4]
      by MIZ3_HOL_BRANCHES [] 1 (RULE_INDUCT_TAC RC_INDUCT),3;
    (!(x:A) (y:A).
         (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
         ==> (RC:(A->A->bool)->A->A->bool)
             ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
             (x:A)
             (y:A)) /\
    (!(x:A) (y:A) (z:A).
         (RC:(A->A->bool)->A->A->bool)
         ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
         (x:A)
         (y:A) /\
         (RC:(A->A->bool)->A->A->bool)
         ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
         (y:A)
         (z:A)
         ==> (RC:(A->A->bool)->A->A->bool)
             ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
             (x:A)
             (z:A)) [5] by MESON_TAC [RC_TRANS; TC_RULES; RC_MONO];
    (TC:(A->A->bool)->A->A->bool)
    ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
    (x:A)
    (x':A)
    ==> (RC:(A->A->bool)->A->A->bool)
        ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
        (x:A)
        (x':A) [6]
      by MIZ3_HOL_BRANCHES [] 1 (RULE_INDUCT_TAC TC_INDUCT),5;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM]),2;
|miz}));;

let TC_RC = Miz3_inline.prove
 (`!R:A->A->bool. TC(RC R) = RC(TC R)`,
  ("@binding:Library/rstc.ml:174:4:TC_RC:0", {miz|!(R:A->A->bool).
    (TC:(A->A->bool)->A->A->bool)
    ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (RC:(A->A->bool)->A->A->bool)
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [1] by REWRITE_TAC [RC_TC];
|miz}));;

let TC_SC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. SC(TC R) x y ==> TC(SC R) x y`,
  ("@binding:Library/rstc.ml:178:4:TC_SC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (SC:(A->A->bool)->A->A->bool)
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
    (x:A)
    (y:A)
    ==> (TC:(A->A->bool)->A->A->bool)
        ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
        (x:A)
        (y:A) [1]
proof
  let R be A->A->bool;
  (!(x:A) (y:A).
       (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
       ==> (TC:(A->A->bool)->A->A->bool)
           ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
           (x:A)
           (y:A)) /\
  (!(x:A) (y:A).
       (TC:(A->A->bool)->A->A->bool)
       ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
       (x:A)
       (y:A)
       ==> (TC:(A->A->bool)->A->A->bool)
           ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
           (y:A)
           (x:A)) [2] by MESON_TAC [TC_MONO; TC_SYM; SC_RULES];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SC_INDUCT),2;
|miz}));;

let SC_TC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. SC(TC R) x y ==> TC(SC R) x y`,
  ("@binding:Library/rstc.ml:183:4:SC_TC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (SC:(A->A->bool)->A->A->bool)
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
    (x:A)
    (y:A)
    ==> (TC:(A->A->bool)->A->A->bool)
        ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
        (x:A)
        (y:A) [1] by REWRITE_TAC [TC_SC];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Left and right variants of TC.                                            *)
(* ------------------------------------------------------------------------- *)

let TC_TRANS_L = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. TC R x y /\ R y z ==> TC R x z`,
  ("@binding:Library/rstc.ml:191:4:TC_TRANS_L:0", {miz|!(R:A->A->bool) (x:A) (y:A) (z:A).
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
    (R:A->A->bool) (y:A) (z:A)
    ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [1] by MESON_TAC [TC_RULES];
|miz}));;

let TC_TRANS_R = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. R x y /\ TC R y z ==> TC R x z`,
  ("@binding:Library/rstc.ml:195:4:TC_TRANS_R:0", {miz|!(R:A->A->bool) (x:A) (y:A) (z:A).
    (R:A->A->bool) (x:A) (y:A) /\
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
    ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [1] by MESON_TAC [TC_RULES];
|miz}));;

let TC_CASES_L = Miz3_inline.prove
 (`!(R:A->A->bool) x z. TC R x z <=> R x z \/ (?y. TC R x y /\ R y z)`,
  ("@binding:Library/rstc.ml:199:4:TC_CASES_L:0", {miz|!(R:A->A->bool) (x:A) (z:A).
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
    ((R:A->A->bool) (x:A) (z:A) \/
     (?(y:A).
          (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
          (R:A->A->bool) (y:A) (z:A))) [1]
proof
  !(x:A) (z:A) (R:A->A->bool).
      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
      ((R:A->A->bool) (x:A) (z:A) \/
       (?(y:A).
            (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
            (R:A->A->bool) (y:A) (z:A))) [2]
  proof
    let x z be A;
    let R be A->A->bool;
    (!(x:A) (y:A).
     (R:A->A->bool) (x:A) (y:A)
     ==> (R:A->A->bool) (x:A) (y:A) \/
         (?(y':A).
              (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y':A) /\
              (R:A->A->bool) (y':A) (y:A))) /\
    (!(x:A) (y:A) (z:A).
     ((R:A->A->bool) (x:A) (y:A) \/
      (?(y':A).
           (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y':A) /\
           (R:A->A->bool) (y':A) (y:A))) /\
     ((R:A->A->bool) (y:A) (z:A) \/
      (?(y':A).
           (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (y':A) /\
           (R:A->A->bool) (y':A) (z:A)))
     ==> (R:A->A->bool) (x:A) (z:A) \/
         (?(y:A).
              (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
              (R:A->A->bool) (y:A) (z:A))) [3] by MESON_TAC [TC_RULES];
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A)
    ==> (R:A->A->bool) (x:A) (z:A) \/
        (?(y:A).
             (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
             (R:A->A->bool) (y:A) (z:A)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (RULE_INDUCT_TAC TC_INDUCT),3;
    (R:A->A->bool) (x:A) (z:A) \/
    (?(y:A).
         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
         (R:A->A->bool) (y:A) (z:A))
    ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [5]
      by MESON_TAC [TC_RULES];
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let TC_CASES_R = Miz3_inline.prove
 (`!(R:A->A->bool) x z. TC R x z <=> R x z \/ (?y. R x y /\ TC R y z)`,
  ("@binding:Library/rstc.ml:204:4:TC_CASES_R:0", {miz|!(R:A->A->bool) (x:A) (z:A).
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
    ((R:A->A->bool) (x:A) (z:A) \/
     (?(y:A).
          (R:A->A->bool) (x:A) (y:A) /\
          (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A))) [1]
proof
  !(x:A) (z:A) (R:A->A->bool).
      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
      ((R:A->A->bool) (x:A) (z:A) \/
       (?(y:A).
            (R:A->A->bool) (x:A) (y:A) /\
            (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A))) [2]
  proof
    let x z be A;
    let R be A->A->bool;
    (!(x:A) (y:A).
     (R:A->A->bool) (x:A) (y:A)
     ==> (R:A->A->bool) (x:A) (y:A) \/
         (?(y':A).
              (R:A->A->bool) (x:A) (y':A) /\
              (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y':A) (y:A))) /\
    (!(x:A) (y:A) (z:A).
     ((R:A->A->bool) (x:A) (y:A) \/
      (?(y':A).
           (R:A->A->bool) (x:A) (y':A) /\
           (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y':A) (y:A))) /\
     ((R:A->A->bool) (y:A) (z:A) \/
      (?(y':A).
           (R:A->A->bool) (y:A) (y':A) /\
           (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y':A) (z:A)))
     ==> (R:A->A->bool) (x:A) (z:A) \/
         (?(y:A).
              (R:A->A->bool) (x:A) (y:A) /\
              (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A))) [3]
      by MESON_TAC [TC_RULES];
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A)
    ==> (R:A->A->bool) (x:A) (z:A) \/
        (?(y:A).
             (R:A->A->bool) (x:A) (y:A) /\
             (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (RULE_INDUCT_TAC TC_INDUCT),3;
    (R:A->A->bool) (x:A) (z:A) \/
    (?(y:A).
         (R:A->A->bool) (x:A) (y:A) /\
         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A))
    ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [5]
      by MESON_TAC [TC_RULES];
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let TC_INDUCT_L = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x y. R x y ==> P x y) /\
        (!x y z. P x y /\ R y z ==> P x z) ==>
            (!x y. TC R x y ==> P x y)`,
  ("@binding:Library/rstc.ml:209:4:TC_INDUCT_L:0", {miz|!(R:A->A->bool) (P:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A) (z:A).
         (P:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
         ==> (P:A->A->bool) (x:A) (z:A))
    ==> (!(x:A) (y:A).
             (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (P:A->A->bool) (x:A) (y:A)) [1]
proof
  let R P be A->A->bool;
  (!(x:A) (y:A) (z:A).
       (P:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
       ==> (P:A->A->bool) (x:A) (z:A))
  ==> (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A))
  ==> (!(x:A) (y:A).
           (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
           ==> (P:A->A->bool) (x:A) (y:A)) [2]
  proof
    assume !(x:A) (y:A) (z:A).
               (P:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (P:A->A->bool) (x:A) (z:A) [3];
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (P:A->A->bool) (x:A) (y:A) [4];
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (!(x':A).
                  (P:A->A->bool) (x':A) (x:A)
                  ==> (P:A->A->bool) (x':A) (y:A))) /\
    (!(x:A) (y:A) (z:A).
         (!(x':A).
              (P:A->A->bool) (x':A) (x:A)
              ==> (P:A->A->bool) (x':A) (y:A)) /\
         (!(x:A).
              (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (z:A))
         ==> (!(x':A).
                  (P:A->A->bool) (x':A) (x:A)
                  ==> (P:A->A->bool) (x':A) (z:A))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    !(y:A) (z:A).
        (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
        ==> (!(x:A).
                 (P:A->A->bool) (x:A) (y:A)
                 ==> (P:A->A->bool) (x:A) (z:A)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC TC_INDUCT),4,3,5;
    (!(y:A) (z:A).
         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
         ==> (!(x:A).
                  (P:A->A->bool) (x:A) (y:A)
                  ==> (P:A->A->bool) (x:A) (z:A)))
    ==> (!(x:A) (y:A).
             (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (P:A->A->bool) (x:A) (y:A)) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [TC_CASES_R]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!y:A z. TC(R) y z ==> !x:A. P x y ==> P x z")
  MP_TAC),4,3,6,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let TC_INDUCT_R = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x y. R x y ==> P x y) /\
        (!x z. (?y. R x y /\ P y z) ==> P x z) ==>
            (!x y. TC R x y ==> P x y)`,
  ("@binding:Library/rstc.ml:218:4:TC_INDUCT_R:0", {miz|!(R:A->A->bool) (P:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (z:A).
         (?(y:A).
              (R:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A))
         ==> (P:A->A->bool) (x:A) (z:A))
    ==> (!(x:A) (y:A).
             (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (P:A->A->bool) (x:A) (y:A)) [1]
proof
  let R P be A->A->bool;
  (!(x:A) (z:A).
       (?(y:A).
            (R:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A))
       ==> (P:A->A->bool) (x:A) (z:A))
  ==> (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A))
  ==> (!(x:A) (y:A).
           (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
           ==> (P:A->A->bool) (x:A) (y:A)) [2]
  proof
    assume !(x:A) (z:A).
               (?(y:A).
                    (R:A->A->bool) (x:A) (y:A) /\
                    (P:A->A->bool) (y:A) (z:A))
               ==> (P:A->A->bool) (x:A) (z:A) [3];
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (P:A->A->bool) (x:A) (y:A) [4];
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (!(z:A).
                  (P:A->A->bool) (y:A) (z:A)
                  ==> (P:A->A->bool) (x:A) (z:A))) /\
    (!(x:A) (y:A) (z:A).
         (!(z:A).
              (P:A->A->bool) (y:A) (z:A) ==> (P:A->A->bool) (x:A) (z:A)) /\
         (!(z':A).
              (P:A->A->bool) (z:A) (z':A)
              ==> (P:A->A->bool) (y:A) (z':A))
         ==> (!(z':A).
                  (P:A->A->bool) (z:A) (z':A)
                  ==> (P:A->A->bool) (x:A) (z':A))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    !(x:A) (y:A).
        (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
        ==> (!(z:A).
                 (P:A->A->bool) (y:A) (z:A)
                 ==> (P:A->A->bool) (x:A) (z:A)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC TC_INDUCT),4,3,5;
    (!(x:A) (y:A).
         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
         ==> (!(z:A).
                  (P:A->A->bool) (y:A) (z:A)
                  ==> (P:A->A->bool) (x:A) (z:A)))
    ==> (!(x:A) (y:A).
             (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (P:A->A->bool) (x:A) (y:A)) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [TC_CASES_L]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!x:A y. TC(R) x y ==> !z:A. P y z ==> P x z")
  MP_TAC),4,3,6,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let WF_TC = Miz3_inline.prove
 (`!R:A->A->bool. WF(TC R) <=> WF(R)`,
  ("@binding:Library/rstc.ml:227:4:WF_TC:0", {miz|!(R:A->A->bool).
    (WF:(A->A->bool)->bool)
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (WF:(A->A->bool)->bool) (R:A->A->bool) [1]
proof
  let R be A->A->bool;
  (WF:(A->A->bool)->bool)
  ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
  ==> (WF:(A->A->bool)->bool) (R:A->A->bool) [2]
    by MESON_TAC [WF_SUBSET; TC_INC];
  (!(P:A->bool).
       (?(x:A). (P:A->bool) (x:A))
       ==> (?(x:A).
                (P:A->bool) (x:A) /\
                (!(y:A).
                     (R:A->A->bool) (y:A) (x:A) ==> ~(P:A->bool) (y:A))))
  ==> (!(P:A->bool).
           (?(x:A). (P:A->bool) (x:A))
           ==> (?(x:A).
                    (P:A->bool) (x:A) /\
                    (!(y:A).
                         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                         (y:A)
                         (x:A)
                         ==> ~(P:A->bool) (y:A)))) [3]
  proof
    assume !(P:A->bool).
               (?(x:A). (P:A->bool) (x:A))
               ==> (?(x:A).
                        (P:A->bool) (x:A) /\
                        (!(y:A).
                             (R:A->A->bool) (y:A) (x:A)
                             ==> ~(P:A->bool) (y:A))) [4];
    !(P:A->bool).
        (?(x:A). (P:A->bool) (x:A))
        ==> (?(x:A).
                 (P:A->bool) (x:A) /\
                 (!(y:A).
                      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (y:A)
                      (x:A)
                      ==> ~(P:A->bool) (y:A))) [5]
    proof
      let P be A->bool;
      ((?(x:A) (z:A).
            (P:A->bool) (z:A) /\
            (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (x:A))
       ==> (?(x:A).
                (?(z:A).
                     (P:A->bool) (z:A) /\
                     (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A)
                     (x:A)) /\
                (!(y:A).
                     (R:A->A->bool) (y:A) (x:A)
                     ==> ~(?(z:A).
                               (P:A->bool) (z:A) /\
                               (TC:(A->A->bool)->A->A->bool)
                               (R:A->A->bool)
                               (z:A)
                               (y:A)))))
      ==> (?(x:A). (P:A->bool) (x:A))
      ==> (?(x:A).
               (P:A->bool) (x:A) /\
               (!(y:A).
                    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                    (x:A)
                    ==> ~(P:A->bool) (y:A))) [6]
        by MESON_TAC [TC_CASES_L];
      ((?(x:A).
            (\(y:A).
                 ?(z:A).
                     (P:A->bool) (z:A) /\
                     (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A)
                     (y:A))
            (x:A))
       ==> (?(x:A).
                (\(y:A).
                     ?(z:A).
                         (P:A->bool) (z:A) /\
                         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                         (z:A)
                         (y:A))
                (x:A) /\
                (!(y:A).
                     (R:A->A->bool) (y:A) (x:A)
                     ==> ~(\(y:A).
                               ?(z:A).
                                   (P:A->bool) (z:A) /\
                                   (TC:(A->A->bool)->A->A->bool)
                                   (R:A->A->bool)
                                   (z:A)
                                   (y:A))
                          (y:A))))
      ==> (?(x:A). (P:A->bool) (x:A))
      ==> (?(x:A).
               (P:A->bool) (x:A) /\
               (!(y:A).
                    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                    (x:A)
                    ==> ~(P:A->bool) (y:A))) [7]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "\\y:A. ?z. P z /\\ TC(R) z y")))),4,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "P:A->bool")),4,5;
  (WF:(A->A->bool)->bool) (R:A->A->bool)
  ==> (WF:(A->A->bool)->bool)
      ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF]),3;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,8;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Reflexive symmetric closure                                               *)
(* ------------------------------------------------------------------------- *)

let RSC = new_definition
  `RSC(R:A->A->bool) = RC(SC R)`;;

let RSC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> RSC R x y`,
  ("@binding:Library/rstc.ml:242:4:RSC_INC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (R:A->A->bool) (x:A) (y:A)
    ==> (RSC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A).
      (R:A->A->bool) (x:A) (y:A)
      ==> (RC:(A->A->bool)->A->A->bool)
          ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
          (x:A)
          (y:A) [2] by MESON_TAC [RC_INC; SC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSC]),2;
|miz}));;

let RSC_REFL = Miz3_inline.prove
 (`!(R:A->A->bool) x. RSC R x x`,
  ("@binding:Library/rstc.ml:246:4:RSC_REFL:0", {miz|!(R:A->A->bool) (x:A).
    (RSC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x:A) [1] by REWRITE_TAC [RSC; RC_REFL];
|miz}));;

let RSC_SYM = Miz3_inline.prove
 (`!(R:A->A->bool) x y. RSC R x y ==> RSC R y x`,
  ("@binding:Library/rstc.ml:250:4:RSC_SYM:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (RSC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (RSC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (x:A) [1] by REWRITE_TAC [RSC; RC_SC; SC_SYM];
|miz}));;

let RSC_CASES = Miz3_inline.prove
 (`!(R:A->A->bool) x y. RSC R x y <=> (x = y) \/ R x y \/ R y x`,
  ("@binding:Library/rstc.ml:254:4:RSC_CASES:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (RSC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
    ((x:A) = (y:A) \/
     (R:A->A->bool) (x:A) (y:A) \/
     (R:A->A->bool) (y:A) (x:A)) [1] by REWRITE_TAC [RSC; RC_EXPLICIT; SC_EXPLICIT; DISJ_ACI];
|miz}));;

let RSC_INDUCT = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x y. R x y ==> P x y) /\
        (!x. P x x) /\
        (!x y. P x y ==> P y x)
        ==>  !x y. RSC R x y ==> P x y`,
  ("@binding:Library/rstc.ml:258:4:RSC_INDUCT:0", {miz|!(R:A->A->bool) (P:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A). (P:A->A->bool) (x:A) (x:A)) /\
    (!(x:A) (y:A).
         (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A))
    ==> (!(x:A) (y:A).
             (RSC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (P:A->A->bool) (x:A) (y:A)) [1]
proof
  !(R:A->A->bool) (P:A->A->bool).
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A)) /\
      (!(x:A). (P:A->A->bool) (x:A) (x:A)) /\
      (!(x:A) (y:A).
           (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A))
      ==> (!(x:A) (y:A).
               ((R:A->A->bool) (x:A) (y:A) \/
                (R:A->A->bool) (y:A) (x:A)) \/
               (x:A) = (y:A)
               ==> (P:A->A->bool) (x:A) (y:A)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSC; RC_EXPLICIT; SC_EXPLICIT]),2;
|miz}));;

let RSC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
        (!x y. RSC R x y ==> RSC S x y)`,
  ("@binding:Library/rstc.ml:266:4:RSC_MONO:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
    ==> (!(x:A) (y:A).
             (RSC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (RSC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (y:A)) [1]
proof
  !(R:A->A->bool) (S:A->A->bool).
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
      ==> (!(x:A) (y:A).
               (RC:(A->A->bool)->A->A->bool)
               ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
               (x:A)
               (y:A)
               ==> (RC:(A->A->bool)->A->A->bool)
                   ((SC:(A->A->bool)->A->A->bool) (S:A->A->bool))
                   (x:A)
                   (y:A)) [2] by MESON_TAC [SC_MONO; RC_MONO];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSC]),2;
|miz}));;

let RSC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (RSC R = R) <=> (!x. R x x) /\ (!x y. R x y ==> R y x)`,
  ("@binding:Library/rstc.ml:272:4:RSC_CLOSED:0", {miz|!(R:A->A->bool).
    ((RSC:(A->A->bool)->A->A->bool) (R:A->A->bool) = (R:A->A->bool)) =
    ((!(x:A). (R:A->A->bool) (x:A) (x:A)) /\
     (!(x:A) (y:A).
          (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A))) [1]
proof
  !(R:A->A->bool).
      (!(x:A) (x':A).
           (((R:A->A->bool) (x:A) (x':A) \/
             (R:A->A->bool) (x':A) (x:A)) \/
            (x:A) = (x':A)) =
           (R:A->A->bool) (x:A) (x':A)) =
      ((!(x:A). (R:A->A->bool) (x:A) (x:A)) /\
       (!(x:A) (y:A).
            (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A))) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; RSC; RC_EXPLICIT; SC_EXPLICIT]),2;
|miz}));;

let RSC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. RSC(RSC R) = RSC R`,
  ("@binding:Library/rstc.ml:276:4:RSC_IDEMP:0", {miz|!(R:A->A->bool).
    (RSC:(A->A->bool)->A->A->bool)
    ((RSC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (RSC:(A->A->bool)->A->A->bool) (R:A->A->bool) [1] by REWRITE_TAC [RSC_CLOSED; RSC_REFL; RSC_SYM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Reflexive transitive closure                                              *)
(* ------------------------------------------------------------------------- *)

let RTC = new_definition
  `RTC(R:A->A->bool) = RC(TC R)`;;

let RTC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> RTC R x y`,
  ("@binding:Library/rstc.ml:287:4:RTC_INC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (R:A->A->bool) (x:A) (y:A)
    ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A).
      (R:A->A->bool) (x:A) (y:A)
      ==> (RC:(A->A->bool)->A->A->bool)
          ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
          (x:A)
          (y:A) [2] by MESON_TAC [RC_INC; TC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC]),2;
|miz}));;

let RTC_REFL = Miz3_inline.prove
 (`!(R:A->A->bool) x. RTC R x x`,
  ("@binding:Library/rstc.ml:291:4:RTC_REFL:0", {miz|!(R:A->A->bool) (x:A).
    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x:A) [1] by REWRITE_TAC [RTC; RC_REFL];
|miz}));;

let RTC_TRANS = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. RTC R x y /\ RTC R y z ==> RTC R x z`,
  ("@binding:Library/rstc.ml:295:4:RTC_TRANS:0", {miz|!(R:A->A->bool) (x:A) (y:A) (z:A).
    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
    ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [1] by REWRITE_TAC [RTC; RC_TC; TC_TRANS];
|miz}));;

let RTC_RULES = Miz3_inline.prove
 (`!(R:A->A->bool).
        (!x y. R x y ==> RTC R x y) /\
        (!x. RTC R x x) /\
        (!x y z. RTC R x y /\ RTC R y z ==> RTC R x z)`,
  ("@binding:Library/rstc.ml:299:4:RTC_RULES:0", {miz|!(R:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
    (!(x:A). (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
         (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
         ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A)) [1] by REWRITE_TAC [RTC_INC; RTC_REFL; RTC_TRANS];
|miz}));;

let RTC_TRANS_L = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. RTC R x y /\ R y z ==> RTC R x z`,
  ("@binding:Library/rstc.ml:306:4:RTC_TRANS_L:0", {miz|!(R:A->A->bool) (x:A) (y:A) (z:A).
    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
    (R:A->A->bool) (y:A) (z:A)
    ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A) (z:A).
      (TC:(A->A->bool)->A->A->bool)
      ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (x:A)
      (y:A) /\
      (R:A->A->bool) (y:A) (z:A)
      ==> (TC:(A->A->bool)->A->A->bool)
          ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
          (x:A)
          (z:A) [2] by MESON_TAC [TC_TRANS_L; RC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC; RC_TC]),2;
|miz}));;

let RTC_TRANS_R = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. R x y /\ RTC R y z ==> RTC R x z`,
  ("@binding:Library/rstc.ml:310:4:RTC_TRANS_R:0", {miz|!(R:A->A->bool) (x:A) (y:A) (z:A).
    (R:A->A->bool) (x:A) (y:A) /\
    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
    ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A) (z:A).
      (R:A->A->bool) (x:A) (y:A) /\
      (TC:(A->A->bool)->A->A->bool)
      ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (y:A)
      (z:A)
      ==> (TC:(A->A->bool)->A->A->bool)
          ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
          (x:A)
          (z:A) [2] by MESON_TAC [TC_TRANS_R; RC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC; RC_TC]),2;
|miz}));;

let RTC_CASES = Miz3_inline.prove
 (`!(R:A->A->bool) x z. RTC R x z <=> (x = z) \/ ?y. RTC R x y /\ RTC R y z`,
  ("@binding:Library/rstc.ml:314:4:RTC_CASES:0", {miz|!(R:A->A->bool) (x:A) (z:A).
    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
    ((x:A) = (z:A) \/
     (?(y:A).
          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A))) [1]
proof
  !(R:A->A->bool) (x:A) (z:A).
      ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) \/
       (x:A) = (z:A)) =
      ((x:A) = (z:A) \/
       (?(y:A).
            ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) \/
             (x:A) = (y:A)) /\
            ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A) \/
             (y:A) = (z:A)))) [2] by MESON_TAC [TC_TRANS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC; RC_EXPLICIT]),2;
|miz}));;

let RTC_CASES_L = Miz3_inline.prove
 (`!(R:A->A->bool) x z. RTC R x z <=> (x = z) \/ ?y. RTC R x y /\ R y z`,
  ("@binding:Library/rstc.ml:318:4:RTC_CASES_L:0", {miz|!(R:A->A->bool) (x:A) (z:A).
    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
    ((x:A) = (z:A) \/
     (?(y:A).
          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
          (R:A->A->bool) (y:A) (z:A))) [1]
proof
  !(R:A->A->bool) (x:A) (z:A).
      ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) \/
       (x:A) = (z:A)) =
      ((x:A) = (z:A) \/
       (?(y:A).
            ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) \/
             (x:A) = (y:A)) /\
            (R:A->A->bool) (y:A) (z:A))) [2]
    by MESON_TAC [TC_CASES_L; TC_TRANS_L];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC; RC_EXPLICIT]),2;
|miz}));;

let RTC_CASES_R = Miz3_inline.prove
 (`!(R:A->A->bool) x z. RTC R x z <=> (x = z) \/ ?y. R x y /\ RTC R y z`,
  ("@binding:Library/rstc.ml:322:4:RTC_CASES_R:0", {miz|!(R:A->A->bool) (x:A) (z:A).
    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
    ((x:A) = (z:A) \/
     (?(y:A).
          (R:A->A->bool) (x:A) (y:A) /\
          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A))) [1]
proof
  !(R:A->A->bool) (x:A) (z:A).
      ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) \/
       (x:A) = (z:A)) =
      ((x:A) = (z:A) \/
       (?(y:A).
            (R:A->A->bool) (x:A) (y:A) /\
            ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A) \/
             (y:A) = (z:A)))) [2] by MESON_TAC [TC_CASES_R; TC_TRANS_R];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC; RC_EXPLICIT]),2;
|miz}));;

let RTC_INDUCT = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x y. R x y ==> P x y) /\
        (!x. P x x) /\
        (!x y z. P x y /\ P y z ==> P x z)
        ==> !x y. RTC R x y ==> P x y`,
  ("@binding:Library/rstc.ml:326:4:RTC_INDUCT:0", {miz|!(R:A->A->bool) (P:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A). (P:A->A->bool) (x:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
         ==> (P:A->A->bool) (x:A) (z:A))
    ==> (!(x:A) (y:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (P:A->A->bool) (x:A) (y:A)) [1]
proof
  let R P be A->A->bool;
  (!(x:A) (y:A) (z:A).
       (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
       ==> (P:A->A->bool) (x:A) (z:A))
  ==> (!(x:A). (P:A->A->bool) (x:A) (x:A))
  ==> (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A))
  ==> (!(x:A) (y:A).
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
           ==> (P:A->A->bool) (x:A) (y:A)) [2]
  proof
    assume !(x:A) (y:A) (z:A).
               (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
               ==> (P:A->A->bool) (x:A) (z:A) [3];
    assume !(x:A). (P:A->A->bool) (x:A) (x:A) [4];
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (P:A->A->bool) (x:A) (y:A) [5];
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (x:A) = (y:A)
         ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A) (z:A).
         (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
         ==> (P:A->A->bool) (x:A) (z:A)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),5,4,3;
    (!(x:A) (y:A).
         (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
         ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A) (z:A).
         (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
         ==> (P:A->A->bool) (x:A) (z:A)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RC_EXPLICIT]),5,4,3,6;
    !(x:A) (y:A).
        (TC:(A->A->bool)->A->A->bool)
        ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
        (x:A)
        (y:A)
        ==> (P:A->A->bool) (x:A) (y:A) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TC_INDUCT),5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RTC; RC_TC]),5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let RTC_INDUCT_L = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x. P x x) /\
        (!x y z. P x y /\ R y z ==> P x z)
        ==> !x y. RTC R x y ==> P x y`,
  ("@binding:Library/rstc.ml:335:4:RTC_INDUCT_L:0", {miz|!(R:A->A->bool) (P:A->A->bool).
    (!(x:A). (P:A->A->bool) (x:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (P:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
         ==> (P:A->A->bool) (x:A) (z:A))
    ==> (!(x:A) (y:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (P:A->A->bool) (x:A) (y:A)) [1]
proof
  let R P be A->A->bool;
  (!(x:A) (y:A) (z:A).
       (P:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
       ==> (P:A->A->bool) (x:A) (z:A))
  ==> (!(x:A). (P:A->A->bool) (x:A) (x:A))
  ==> (!(x:A) (y:A).
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
           ==> (P:A->A->bool) (x:A) (y:A)) [2]
  proof
    assume !(x:A) (y:A) (z:A).
               (P:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (P:A->A->bool) (x:A) (z:A) [3];
    assume !(x:A). (P:A->A->bool) (x:A) (x:A) [4];
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (x:A) = (y:A)
         ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A) (z:A).
         (P:A->A->bool) (x:A) (y:A) /\
         ((R:A->A->bool) (y:A) (z:A) \/ (y:A) = (z:A))
         ==> (P:A->A->bool) (x:A) (z:A)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    (!(x:A) (y:A).
         (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
         ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A) (z:A).
         (P:A->A->bool) (x:A) (y:A) /\
         (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
         ==> (P:A->A->bool) (x:A) (z:A)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RC_EXPLICIT]),4,3,5;
    !(x:A) (y:A).
        (TC:(A->A->bool)->A->A->bool)
        ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
        (x:A)
        (y:A)
        ==> (P:A->A->bool) (x:A) (y:A) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC TC_INDUCT_L),4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RTC; RC_TC]),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let RTC_INDUCT_R = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x. P x x) /\
        (!x y z. R x y /\ P y z ==> P x z)
        ==> !x y. RTC R x y ==> P x y`,
  ("@binding:Library/rstc.ml:344:4:RTC_INDUCT_R:0", {miz|!(R:A->A->bool) (P:A->A->bool).
    (!(x:A). (P:A->A->bool) (x:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (R:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
         ==> (P:A->A->bool) (x:A) (z:A))
    ==> (!(x:A) (y:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (P:A->A->bool) (x:A) (y:A)) [1]
proof
  let R P be A->A->bool;
  (!(x:A) (y:A) (z:A).
       (R:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
       ==> (P:A->A->bool) (x:A) (z:A))
  ==> (!(x:A). (P:A->A->bool) (x:A) (x:A))
  ==> (!(x:A) (y:A).
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
           ==> (P:A->A->bool) (x:A) (y:A)) [2]
  proof
    assume !(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
               ==> (P:A->A->bool) (x:A) (z:A) [3];
    assume !(x:A). (P:A->A->bool) (x:A) (x:A) [4];
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (x:A) = (y:A)
         ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (z:A).
         (?(y:A).
              ((R:A->A->bool) (x:A) (y:A) \/ (x:A) = (y:A)) /\
              (P:A->A->bool) (y:A) (z:A))
         ==> (P:A->A->bool) (x:A) (z:A)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    (!(x:A) (y:A).
         (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
         ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (z:A).
         (?(y:A).
              (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
              (P:A->A->bool) (y:A) (z:A))
         ==> (P:A->A->bool) (x:A) (z:A)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RC_EXPLICIT]),4,3,5;
    !(x:A) (y:A).
        (TC:(A->A->bool)->A->A->bool)
        ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
        (x:A)
        (y:A)
        ==> (P:A->A->bool) (x:A) (y:A) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC TC_INDUCT_R),4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RTC; RC_TC]),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let RTC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
        (!x y. RTC R x y ==> RTC S x y)`,
  ("@binding:Library/rstc.ml:353:4:RTC_MONO:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
    ==> (!(x:A) (y:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (y:A)) [1]
proof
  !(R:A->A->bool) (S:A->A->bool).
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
      ==> (!(x:A) (y:A).
               (RC:(A->A->bool)->A->A->bool)
               ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
               (x:A)
               (y:A)
               ==> (RC:(A->A->bool)->A->A->bool)
                   ((TC:(A->A->bool)->A->A->bool) (S:A->A->bool))
                   (x:A)
                   (y:A)) [2] by MESON_TAC [RC_MONO; TC_MONO];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC]),2;
|miz}));;

let RTC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (RTC R = R) <=> (!x. R x x) /\
                                  (!x y z. R x y /\ R y z ==> R x z)`,
  ("@binding:Library/rstc.ml:359:4:RTC_CLOSED:0", {miz|!(R:A->A->bool).
    ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) = (R:A->A->bool)) =
    ((!(x:A). (R:A->A->bool) (x:A) (x:A)) /\
     (!(x:A) (y:A) (z:A).
          (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
          ==> (R:A->A->bool) (x:A) (z:A))) [1]
proof
  !(R:A->A->bool).
      (!(x:A) (x':A).
           ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) \/
            (x:A) = (x':A)) =
           (R:A->A->bool) (x:A) (x':A)) =
      ((!(x:A). (R:A->A->bool) (x:A) (x:A)) /\
       (!(x:A) (y:A) (z:A).
            (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
            ==> (R:A->A->bool) (x:A) (z:A))) [2]
    by MESON_TAC [TC_CLOSED; TC_RULES];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; RTC; RC_EXPLICIT]),2;
|miz}));;

let RTC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. RTC(RTC R) = RTC R`,
  ("@binding:Library/rstc.ml:365:4:RTC_IDEMP:0", {miz|!(R:A->A->bool).
    (RTC:(A->A->bool)->A->A->bool)
    ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) [1] by REWRITE_TAC [RTC_CLOSED; RTC_REFL; RTC_TRANS];
|miz}));;

let RTC_SYM = Miz3_inline.prove
 (`!R:A->A->bool. (!x y. R x y ==> R y x) ==> (!x y. RTC R x y ==> RTC R y x)`,
  ("@binding:Library/rstc.ml:369:4:RTC_SYM:0", {miz|!(R:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A))
    ==> (!(x:A) (y:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                 (x:A)) [1]
proof
  !(R:A->A->bool).
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A))
      ==> (!(x:A) (y:A).
               (RC:(A->A->bool)->A->A->bool)
               ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
               (x:A)
               (y:A)
               ==> (RC:(A->A->bool)->A->A->bool)
                   ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
                   (y:A)
                   (x:A)) [2] by MESON_TAC [RC_SYM; TC_SYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC]),2;
|miz}));;

let RTC_STUTTER = Miz3_inline.prove
 (`RTC R = RTC (\x y. R x y /\ ~(x = y))`,
  ("@binding:Library/rstc.ml:373:4:RTC_STUTTER:0", {miz|parameter R be ?145090->?145090->bool;
(RTC:(?145090->?145090->bool)->?145090->?145090->bool)
(R:?145090->?145090->bool) =
(RTC:(?145090->?145090->bool)->?145090->?145090->bool)
(\(x:?145090) (y:?145090).
     (R:?145090->?145090->bool) (x:?145090) (y:?145090) /\
     ~((x:?145090) = (y:?145090))) [1]
proof
  !(x:?145090) (x':?145090).
      ((R:?145090->?145090->bool) (x:?145090) (x':?145090) \/
       (x':?145090) = (x:?145090)) =
      ((R:?145090->?145090->bool) (x:?145090) (x':?145090) /\
       ~((x:?145090) = (x':?145090)) \/
       (x':?145090) = (x:?145090)) [2] by MESON_TAC [];
  !(x:?145090) (x':?145090).
      (RC:(?145090->?145090->bool)->?145090->?145090->bool)
      (R:?145090->?145090->bool)
      (x:?145090)
      (x':?145090) =
      (RC:(?145090->?145090->bool)->?145090->?145090->bool)
      (\(x:?145090) (y:?145090).
           (R:?145090->?145090->bool) (x:?145090) (y:?145090) /\
           ~((x:?145090) = (y:?145090)))
      (x:?145090)
      (x':?145090) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RC_CASES]),2;
  (RC:(?145090->?145090->bool)->?145090->?145090->bool)
  (R:?145090->?145090->bool) =
  (RC:(?145090->?145090->bool)->?145090->?145090->bool)
  (\(x:?145090) (y:?145090).
       (R:?145090->?145090->bool) (x:?145090) (y:?145090) /\
       ~((x:?145090) = (y:?145090))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM]),3;
  (TC:(?145090->?145090->bool)->?145090->?145090->bool)
  ((RC:(?145090->?145090->bool)->?145090->?145090->bool)
  (R:?145090->?145090->bool)) =
  (TC:(?145090->?145090->bool)->?145090->?145090->bool)
  ((RC:(?145090->?145090->bool)->?145090->?145090->bool)
  (\(x:?145090) (y:?145090).
       (R:?145090->?145090->bool) (x:?145090) (y:?145090) /\
       ~((x:?145090) = (y:?145090)))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RC_TC; RTC]),5;
|miz}));;

let TC_RTC_CASES_L = Miz3_inline.prove
 (`TC R x z <=> ?y. RTC R x y /\ R y z`,
  ("@binding:Library/rstc.ml:379:4:TC_RTC_CASES_L:0", {miz|parameter x z be ?145110;
parameter R be ?145110->?145110->bool;
(TC:(?145110->?145110->bool)->?145110->?145110->bool)
(R:?145110->?145110->bool)
(x:?145110)
(z:?145110) =
(?(y:?145110).
     (RTC:(?145110->?145110->bool)->?145110->?145110->bool)
     (R:?145110->?145110->bool)
     (x:?145110)
     (y:?145110) /\
     (R:?145110->?145110->bool) (y:?145110) (z:?145110)) [1]
proof
  (TC:(?145110->?145110->bool)->?145110->?145110->bool)
  (R:?145110->?145110->bool)
  (x:?145110)
  (z:?145110) =
  (?(y:?145110).
       ((TC:(?145110->?145110->bool)->?145110->?145110->bool)
        (R:?145110->?145110->bool)
        (x:?145110)
        (y:?145110) \/
        (y:?145110) = (x:?145110)) /\
       (R:?145110->?145110->bool) (y:?145110) (z:?145110)) [2]
    by MESON_TAC [TC_CASES_L; TC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC; RC_CASES]),2;
|miz}));;

let TC_RTC_CASES_R = Miz3_inline.prove
 (`!R x z. TC R x z <=> ?y. R x y /\ RTC R y z`,
  ("@binding:Library/rstc.ml:383:4:TC_RTC_CASES_R:0", {miz|!(R:?145137->?145137->bool) (x:?145137) (z:?145137).
    (TC:(?145137->?145137->bool)->?145137->?145137->bool)
    (R:?145137->?145137->bool)
    (x:?145137)
    (z:?145137) =
    (?(y:?145137).
         (R:?145137->?145137->bool) (x:?145137) (y:?145137) /\
         (RTC:(?145137->?145137->bool)->?145137->?145137->bool)
         (R:?145137->?145137->bool)
         (y:?145137)
         (z:?145137)) [1]
proof
  !(R:?145137->?145137->bool) (x:?145137) (z:?145137).
      (TC:(?145137->?145137->bool)->?145137->?145137->bool)
      (R:?145137->?145137->bool)
      (x:?145137)
      (z:?145137) =
      (?(y:?145137).
           (R:?145137->?145137->bool) (x:?145137) (y:?145137) /\
           ((TC:(?145137->?145137->bool)->?145137->?145137->bool)
            (R:?145137->?145137->bool)
            (y:?145137)
            (z:?145137) \/
            (z:?145137) = (y:?145137))) [2]
    by MESON_TAC [TC_CASES_R; TC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC; RC_CASES]),2;
|miz}));;

let TC_TC_RTC_CASES = Miz3_inline.prove
 (`!R x z. TC R x z <=> ?y. TC R x y /\ RTC R y z`,
  ("@binding:Library/rstc.ml:387:4:TC_TC_RTC_CASES:0", {miz|!(R:?145158->?145158->bool) (x:?145158) (z:?145158).
    (TC:(?145158->?145158->bool)->?145158->?145158->bool)
    (R:?145158->?145158->bool)
    (x:?145158)
    (z:?145158) =
    (?(y:?145158).
         (TC:(?145158->?145158->bool)->?145158->?145158->bool)
         (R:?145158->?145158->bool)
         (x:?145158)
         (y:?145158) /\
         (RTC:(?145158->?145158->bool)->?145158->?145158->bool)
         (R:?145158->?145158->bool)
         (y:?145158)
         (z:?145158)) [1]
proof
  !(R:?145158->?145158->bool) (x:?145158) (z:?145158).
      (TC:(?145158->?145158->bool)->?145158->?145158->bool)
      (R:?145158->?145158->bool)
      (x:?145158)
      (z:?145158) =
      (?(y:?145158).
           (TC:(?145158->?145158->bool)->?145158->?145158->bool)
           (R:?145158->?145158->bool)
           (x:?145158)
           (y:?145158) /\
           ((TC:(?145158->?145158->bool)->?145158->?145158->bool)
            (R:?145158->?145158->bool)
            (y:?145158)
            (z:?145158) \/
            (z:?145158) = (y:?145158))) [2] by MESON_TAC [TC_TRANS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC; RC_CASES]),2;
|miz}));;

let TC_RTC_TC_CASES = Miz3_inline.prove
 (`!R x z. TC R x z <=> ?y. RTC R x y /\ TC R y z`,
  ("@binding:Library/rstc.ml:391:4:TC_RTC_TC_CASES:0", {miz|!(R:?145191->?145191->bool) (x:?145191) (z:?145191).
    (TC:(?145191->?145191->bool)->?145191->?145191->bool)
    (R:?145191->?145191->bool)
    (x:?145191)
    (z:?145191) =
    (?(y:?145191).
         (RTC:(?145191->?145191->bool)->?145191->?145191->bool)
         (R:?145191->?145191->bool)
         (x:?145191)
         (y:?145191) /\
         (TC:(?145191->?145191->bool)->?145191->?145191->bool)
         (R:?145191->?145191->bool)
         (y:?145191)
         (z:?145191)) [1]
proof
  !(R:?145191->?145191->bool) (x:?145191) (z:?145191).
      (TC:(?145191->?145191->bool)->?145191->?145191->bool)
      (R:?145191->?145191->bool)
      (x:?145191)
      (z:?145191) =
      (?(y:?145191).
           ((TC:(?145191->?145191->bool)->?145191->?145191->bool)
            (R:?145191->?145191->bool)
            (x:?145191)
            (y:?145191) \/
            (y:?145191) = (x:?145191)) /\
           (TC:(?145191->?145191->bool)->?145191->?145191->bool)
           (R:?145191->?145191->bool)
           (y:?145191)
           (z:?145191)) [2] by MESON_TAC [TC_TRANS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC; RC_CASES]),2;
|miz}));;

let RTC_NE_IMP_TC = Miz3_inline.prove
 (`!R x y. RTC R x y /\ ~(x = y) ==> TC R x y`,
  ("@binding:Library/rstc.ml:395:4:RTC_NE_IMP_TC:0", {miz|!(R:?145231->?145231->bool) (x:?145231) (y:?145231).
    (RTC:(?145231->?145231->bool)->?145231->?145231->bool)
    (R:?145231->?145231->bool)
    (x:?145231)
    (y:?145231) /\
    ~((x:?145231) = (y:?145231))
    ==> (TC:(?145231->?145231->bool)->?145231->?145231->bool)
        (R:?145231->?145231->bool)
        (x:?145231)
        (y:?145231) [1]
proof
  let R be ?145231->?145231->bool;
  (!(x:?145231) (y:?145231).
       (R:?145231->?145231->bool) (x:?145231) (y:?145231)
       ==> ~((x:?145231) = (y:?145231))
       ==> (TC:(?145231->?145231->bool)->?145231->?145231->bool)
           (R:?145231->?145231->bool)
           (x:?145231)
           (y:?145231)) /\
  (!(x:?145231) (y:?145231) (z:?145231).
       (~((x:?145231) = (y:?145231))
        ==> (TC:(?145231->?145231->bool)->?145231->?145231->bool)
            (R:?145231->?145231->bool)
            (x:?145231)
            (y:?145231)) /\
       (~((y:?145231) = (z:?145231))
        ==> (TC:(?145231->?145231->bool)->?145231->?145231->bool)
            (R:?145231->?145231->bool)
            (y:?145231)
            (z:?145231))
       ==> ~((x:?145231) = (z:?145231))
       ==> (TC:(?145231->?145231->bool)->?145231->?145231->bool)
           (R:?145231->?145231->bool)
           (x:?145231)
           (z:?145231)) [2] by MESON_TAC [TC_INC; TC_CASES];
  (!(x:?145231) (y:?145231).
       (R:?145231->?145231->bool) (x:?145231) (y:?145231)
       ==> ~((x:?145231) = (y:?145231))
       ==> (TC:(?145231->?145231->bool)->?145231->?145231->bool)
           (R:?145231->?145231->bool)
           (x:?145231)
           (y:?145231)) /\
  (!(x:?145231).
       ~((x:?145231) = (x:?145231))
       ==> (TC:(?145231->?145231->bool)->?145231->?145231->bool)
           (R:?145231->?145231->bool)
           (x:?145231)
           (x:?145231)) /\
  (!(x:?145231) (y:?145231) (z:?145231).
       (~((x:?145231) = (y:?145231))
        ==> (TC:(?145231->?145231->bool)->?145231->?145231->bool)
            (R:?145231->?145231->bool)
            (x:?145231)
            (y:?145231)) /\
       (~((y:?145231) = (z:?145231))
        ==> (TC:(?145231->?145231->bool)->?145231->?145231->bool)
            (R:?145231->?145231->bool)
            (y:?145231)
            (z:?145231))
       ==> ~((x:?145231) = (z:?145231))
       ==> (TC:(?145231->?145231->bool)->?145231->?145231->bool)
           (R:?145231->?145231->bool)
           (x:?145231)
           (z:?145231)) [3] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),2;
  !(x:?145231) (y:?145231).
      (RTC:(?145231->?145231->bool)->?145231->?145231->bool)
      (R:?145231->?145231->bool)
      (x:?145231)
      (y:?145231)
      ==> ~((x:?145231) = (y:?145231))
      ==> (TC:(?145231->?145231->bool)->?145231->?145231->bool)
          (R:?145231->?145231->bool)
          (x:?145231)
          (y:?145231) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC RTC_INDUCT),3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM IMP_IMP]),4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Symmetric transitive closure                                              *)
(* ------------------------------------------------------------------------- *)

let STC = new_definition
  `STC(R:A->A->bool) = TC(SC R)`;;

let STC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> STC R x y`,
  ("@binding:Library/rstc.ml:408:4:STC_INC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (R:A->A->bool) (x:A) (y:A)
    ==> (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A).
      (R:A->A->bool) (x:A) (y:A)
      ==> (TC:(A->A->bool)->A->A->bool)
          ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
          (x:A)
          (y:A) [2] by MESON_TAC [SC_INC; TC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STC]),2;
|miz}));;

let STC_SYM = Miz3_inline.prove
 (`!(R:A->A->bool) x y. STC R x y ==> STC R y x`,
  ("@binding:Library/rstc.ml:412:4:STC_SYM:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (x:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A).
      (TC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (x:A)
      (y:A)
      ==> (TC:(A->A->bool)->A->A->bool)
          ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
          (y:A)
          (x:A) [2] by MESON_TAC [TC_SYM; SC_SYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STC]),2;
|miz}));;

let STC_TRANS = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. STC R x y /\ STC R y z ==> STC R x z`,
  ("@binding:Library/rstc.ml:416:4:STC_TRANS:0", {miz|!(R:A->A->bool) (x:A) (y:A) (z:A).
    (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
    (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
    ==> (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [1] by REWRITE_TAC [STC; TC_TRANS];
|miz}));;

let STC_TRANS_L = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. STC R x y /\ R y z ==> STC R x z`,
  ("@binding:Library/rstc.ml:420:4:STC_TRANS_L:0", {miz|!(R:A->A->bool) (x:A) (y:A) (z:A).
    (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
    (R:A->A->bool) (y:A) (z:A)
    ==> (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A) (z:A).
      (TC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (x:A)
      (y:A) /\
      (R:A->A->bool) (y:A) (z:A)
      ==> (TC:(A->A->bool)->A->A->bool)
          ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
          (x:A)
          (z:A) [2] by MESON_TAC [TC_TRANS_L; SC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STC]),2;
|miz}));;

let STC_TRANS_R = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. R x y /\ STC R y z ==> STC R x z`,
  ("@binding:Library/rstc.ml:424:4:STC_TRANS_R:0", {miz|!(R:A->A->bool) (x:A) (y:A) (z:A).
    (R:A->A->bool) (x:A) (y:A) /\
    (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
    ==> (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A) (z:A).
      (R:A->A->bool) (x:A) (y:A) /\
      (TC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (y:A)
      (z:A)
      ==> (TC:(A->A->bool)->A->A->bool)
          ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
          (x:A)
          (z:A) [2] by MESON_TAC [TC_TRANS_R; SC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STC]),2;
|miz}));;

let STC_CASES = Miz3_inline.prove
 (`!(R:A->A->bool) x z. STC R x z <=> R x z \/ STC R z x \/
                                      ?y. STC R x y /\ STC R y z`,
  ("@binding:Library/rstc.ml:428:4:STC_CASES:0", {miz|!(R:A->A->bool) (x:A) (z:A).
    (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
    ((R:A->A->bool) (x:A) (z:A) \/
     (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (x:A) \/
     (?(y:A).
          (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
          (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A))) [1]
proof
  !(R:A->A->bool) (x:A) (z:A).
      (TC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (x:A)
      (z:A) =
      ((R:A->A->bool) (x:A) (z:A) \/
       (TC:(A->A->bool)->A->A->bool)
       ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
       (z:A)
       (x:A) \/
       (?(y:A).
            (TC:(A->A->bool)->A->A->bool)
            ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
            (x:A)
            (y:A) /\
            (TC:(A->A->bool)->A->A->bool)
            ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
            (y:A)
            (z:A))) [2]
    by MESON_TAC [SC_SYM; TC_SYM; TC_INC; TC_TRANS; SC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STC]),2;
|miz}));;

let STC_CASES_L = Miz3_inline.prove
 (`!(R:A->A->bool) x z. STC R x z <=> R x z \/ STC R z x \/
                                      ?y. STC R x y /\ R y z`,
  ("@binding:Library/rstc.ml:433:4:STC_CASES_L:0", {miz|!(R:A->A->bool) (x:A) (z:A).
    (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
    ((R:A->A->bool) (x:A) (z:A) \/
     (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (x:A) \/
     (?(y:A).
          (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
          (R:A->A->bool) (y:A) (z:A))) [1]
proof
  !(R:A->A->bool) (x:A) (z:A).
      (TC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (x:A)
      (z:A) =
      ((R:A->A->bool) (x:A) (z:A) \/
       (TC:(A->A->bool)->A->A->bool)
       ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
       (z:A)
       (x:A) \/
       (?(y:A).
            (TC:(A->A->bool)->A->A->bool)
            ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
            (x:A)
            (y:A) /\
            (R:A->A->bool) (y:A) (z:A))) [2]
    by MESON_TAC [SC_SYM; TC_SYM; TC_INC; TC_TRANS; SC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STC]),2;
|miz}));;

let STC_CASES_R = Miz3_inline.prove
 (`!(R:A->A->bool) x z. STC R x z <=> R x z \/ STC R z x \/
                                      ?y. R x y /\ STC R y z`,
  ("@binding:Library/rstc.ml:438:4:STC_CASES_R:0", {miz|!(R:A->A->bool) (x:A) (z:A).
    (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
    ((R:A->A->bool) (x:A) (z:A) \/
     (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (x:A) \/
     (?(y:A).
          (R:A->A->bool) (x:A) (y:A) /\
          (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A))) [1]
proof
  !(R:A->A->bool) (x:A) (z:A).
      (TC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (x:A)
      (z:A) =
      ((R:A->A->bool) (x:A) (z:A) \/
       (TC:(A->A->bool)->A->A->bool)
       ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
       (z:A)
       (x:A) \/
       (?(y:A).
            (R:A->A->bool) (x:A) (y:A) /\
            (TC:(A->A->bool)->A->A->bool)
            ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
            (y:A)
            (z:A))) [2]
    by MESON_TAC [SC_SYM; TC_SYM; TC_INC; TC_TRANS; SC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STC]),2;
|miz}));;

let STC_INDUCT = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x y. R x y ==> P x y) /\
        (!x y. P x y ==> P y x) /\
        (!x y z. P x y /\ P y z ==> P x z) ==>
                !x y. STC R x y ==> P x y`,
  ("@binding:Library/rstc.ml:443:4:STC_INDUCT:0", {miz|!(R:A->A->bool) (P:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A).
         (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
         ==> (P:A->A->bool) (x:A) (z:A))
    ==> (!(x:A) (y:A).
             (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (P:A->A->bool) (x:A) (y:A)) [1]
proof
  let R P be A->A->bool;
  (!(x:A) (y:A) (z:A).
       (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
       ==> (P:A->A->bool) (x:A) (z:A))
  ==> (!(x:A) (y:A).
           (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A))
  ==> (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A))
  ==> (!(x:A) (y:A).
           (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
           ==> (P:A->A->bool) (x:A) (y:A)) [2]
  proof
    assume !(x:A) (y:A) (z:A).
               (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
               ==> (P:A->A->bool) (x:A) (z:A) [3];
    assume !(x:A) (y:A).
               (P:A->A->bool) (x:A) (y:A)
               ==> (P:A->A->bool) (y:A) (x:A) [4];
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (P:A->A->bool) (x:A) (y:A) [5];
    (!(x:A) (y:A).
         (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
         ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A) (z:A).
         (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
         ==> (P:A->A->bool) (x:A) (z:A)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SC_EXPLICIT]),5,4,3;
    !(x:A) (y:A).
        (TC:(A->A->bool)->A->A->bool)
        ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
        (x:A)
        (y:A)
        ==> (P:A->A->bool) (x:A) (y:A) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TC_INDUCT),5,4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [STC]),5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let STC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
        (!x y. STC R x y ==> STC S x y)`,
  ("@binding:Library/rstc.ml:452:4:STC_MONO:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
    ==> (!(x:A) (y:A).
             (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (STC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (y:A)) [1]
proof
  !(R:A->A->bool) (S:A->A->bool).
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
      ==> (!(x:A) (y:A).
               (TC:(A->A->bool)->A->A->bool)
               ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
               (x:A)
               (y:A)
               ==> (TC:(A->A->bool)->A->A->bool)
                   ((SC:(A->A->bool)->A->A->bool) (S:A->A->bool))
                   (x:A)
                   (y:A)) [2] by MESON_TAC [SC_MONO; TC_MONO];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STC]),2;
|miz}));;

let STC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (STC R = R) <=> (!x y. R x y ==> R y x) /\
                                  (!x y z. R x y /\ R y z ==> R x z)`,
  ("@binding:Library/rstc.ml:458:4:STC_CLOSED:0", {miz|!(R:A->A->bool).
    ((STC:(A->A->bool)->A->A->bool) (R:A->A->bool) = (R:A->A->bool)) =
    ((!(x:A) (y:A).
          (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
     (!(x:A) (y:A) (z:A).
          (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
          ==> (R:A->A->bool) (x:A) (z:A))) [1]
proof
  let R be A->A->bool;
  (!(x:A) (y:A).
       (TC:(A->A->bool)->A->A->bool)
       ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
       (x:A)
       (y:A)
       ==> (TC:(A->A->bool)->A->A->bool)
           ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
           (y:A)
           (x:A)) /\
  (!(x:A) (y:A) (z:A).
       (TC:(A->A->bool)->A->A->bool)
       ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
       (x:A)
       (y:A) /\
       (TC:(A->A->bool)->A->A->bool)
       ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
       (y:A)
       (z:A)
       ==> (TC:(A->A->bool)->A->A->bool)
           ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
           (x:A)
           (z:A)) [2] by MESON_TAC [TC_TRANS; TC_SYM; SC_SYM];
  (TC:(A->A->bool)->A->A->bool)
  ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
  (R:A->A->bool)
  ==> (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
      (!(x:A) (y:A) (z:A).
           (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
           ==> (R:A->A->bool) (x:A) (z:A)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),2;
  (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) = (R:A->A->bool) /\
  (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) = (R:A->A->bool)
  ==> (TC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
      (R:A->A->bool) [4] by MESON_TAC [];
  (!(x:A) (y:A).
       (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
  (!(x:A) (y:A) (z:A).
       (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
       ==> (R:A->A->bool) (x:A) (z:A))
  ==> (TC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
      (R:A->A->bool) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SC_CLOSED; GSYM TC_CLOSED]),4;
  ((TC:(A->A->bool)->A->A->bool)
   ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
   (R:A->A->bool)) =
  ((!(x:A) (y:A).
        (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
   (!(x:A) (y:A) (z:A).
        (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
        ==> (R:A->A->bool) (x:A) (z:A))) [6]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STC; SC_EXPLICIT]),6;
|miz}));;

let STC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. STC(STC R) = STC R`,
  ("@binding:Library/rstc.ml:465:4:STC_IDEMP:0", {miz|!(R:A->A->bool).
    (STC:(A->A->bool)->A->A->bool)
    ((STC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) [1] by REWRITE_TAC [STC_CLOSED; STC_SYM; STC_TRANS];
|miz}));;

let STC_REFL = Miz3_inline.prove
 (`!R:A->A->bool. (!x. R x x) ==> !x. STC R x x`,
  ("@binding:Library/rstc.ml:469:4:STC_REFL:0", {miz|!(R:A->A->bool).
    (!(x:A). (R:A->A->bool) (x:A) (x:A))
    ==> (!(x:A).
             (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x:A)) [1] by MESON_TAC [STC_INC];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Reflexive symmetric transitive closure (smallest equivalence relation)    *)
(* ------------------------------------------------------------------------- *)

let RSTC = new_definition
  `RSTC(R:A->A->bool) = RC(TC(SC R))`;;

let RSTC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:480:4:RSTC_INC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (R:A->A->bool) (x:A) (y:A)
    ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A).
      (R:A->A->bool) (x:A) (y:A)
      ==> (RC:(A->A->bool)->A->A->bool)
          ((TC:(A->A->bool)->A->A->bool)
          ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
          (x:A)
          (y:A) [2] by MESON_TAC [RC_INC; TC_INC; SC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSTC]),2;
|miz}));;

let RSTC_REFL = Miz3_inline.prove
 (`!(R:A->A->bool) x. RSTC R x x`,
  ("@binding:Library/rstc.ml:484:4:RSTC_REFL:0", {miz|!(R:A->A->bool) (x:A).
    (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x:A) [1] by REWRITE_TAC [RSTC; RC_REFL];
|miz}));;

let RSTC_SYM = Miz3_inline.prove
 (`!(R:A->A->bool) x y. RSTC R x y ==> RSTC R y x`,
  ("@binding:Library/rstc.ml:488:4:RSTC_SYM:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (x:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A).
      (RC:(A->A->bool)->A->A->bool)
      ((TC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
      (x:A)
      (y:A)
      ==> (RC:(A->A->bool)->A->A->bool)
          ((TC:(A->A->bool)->A->A->bool)
          ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
          (y:A)
          (x:A) [2] by MESON_TAC [SC_SYM; TC_SYM; RC_SYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSTC]),2;
|miz}));;

let RSTC_TRANS = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. RSTC R x y /\ RSTC R y z ==> RSTC R x z`,
  ("@binding:Library/rstc.ml:492:4:RSTC_TRANS:0", {miz|!(R:A->A->bool) (x:A) (y:A) (z:A).
    (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
    (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
    ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [1] by REWRITE_TAC [RSTC; RC_TC; TC_TRANS];
|miz}));;

let RSTC_RULES = Miz3_inline.prove
 (`!(R:A->A->bool).
        (!x y. R x y ==> RSTC R x y) /\
        (!x. RSTC R x x) /\
        (!x y. RSTC R x y ==> RSTC R y x) /\
        (!x y z. RSTC R x y /\ RSTC R y z ==> RSTC R x z)`,
  ("@binding:Library/rstc.ml:496:4:RSTC_RULES:0", {miz|!(R:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
    (!(x:A).
         (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x:A)) /\
    (!(x:A) (y:A).
         (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
         ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
         (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
         ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A)) [1] by REWRITE_TAC [RSTC_INC; RSTC_REFL; RSTC_SYM; RSTC_TRANS];
|miz}));;

let RSTC_TRANS_L = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. RSTC R x y /\ R y z ==> RSTC R x z`,
  ("@binding:Library/rstc.ml:504:4:RSTC_TRANS_L:0", {miz|!(R:A->A->bool) (x:A) (y:A) (z:A).
    (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
    (R:A->A->bool) (y:A) (z:A)
    ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A) (z:A).
      (TC:(A->A->bool)->A->A->bool)
      ((RC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
      (x:A)
      (y:A) /\
      (R:A->A->bool) (y:A) (z:A)
      ==> (TC:(A->A->bool)->A->A->bool)
          ((RC:(A->A->bool)->A->A->bool)
          ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
          (x:A)
          (z:A) [2] by MESON_TAC [TC_TRANS_L; RC_INC; SC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSTC; RC_TC]),2;
|miz}));;

let RSTC_TRANS_R = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. R x y /\ RSTC R y z ==> RSTC R x z`,
  ("@binding:Library/rstc.ml:508:4:RSTC_TRANS_R:0", {miz|!(R:A->A->bool) (x:A) (y:A) (z:A).
    (R:A->A->bool) (x:A) (y:A) /\
    (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
    ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A) (z:A).
      (R:A->A->bool) (x:A) (y:A) /\
      (TC:(A->A->bool)->A->A->bool)
      ((RC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
      (y:A)
      (z:A)
      ==> (TC:(A->A->bool)->A->A->bool)
          ((RC:(A->A->bool)->A->A->bool)
          ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
          (x:A)
          (z:A) [2] by MESON_TAC [TC_TRANS_R; RC_INC; SC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSTC; RC_TC]),2;
|miz}));;

let RSTC_CASES = Miz3_inline.prove
 (`!(R:A->A->bool) x z. RSTC R x z <=> (x = z) \/ R x z \/ RSTC R z x \/
                                       ?y. RSTC R x y /\ RSTC R y z`,
  ("@binding:Library/rstc.ml:512:4:RSTC_CASES:0", {miz|!(R:A->A->bool) (x:A) (z:A).
    (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
    ((x:A) = (z:A) \/
     (R:A->A->bool) (x:A) (z:A) \/
     (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (x:A) \/
     (?(y:A).
          (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
          (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A))) [1]
proof
  !(R:A->A->bool) (x:A) (z:A).
      (STC:(A->A->bool)->A->A->bool)
      ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (x:A)
      (z:A) =
      ((x:A) = (z:A) \/
       (R:A->A->bool) (x:A) (z:A) \/
       (STC:(A->A->bool)->A->A->bool)
       ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
       (z:A)
       (x:A) \/
       (?(y:A).
            (STC:(A->A->bool)->A->A->bool)
            ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
            (x:A)
            (y:A) /\
            (STC:(A->A->bool)->A->A->bool)
            ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
            (y:A)
            (z:A))) [2] by MESON_TAC [STC_CASES; RC_CASES];
  !(R:A->A->bool) (x:A) (z:A).
      (TC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool)
      ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
      (x:A)
      (z:A) =
      ((x:A) = (z:A) \/
       (R:A->A->bool) (x:A) (z:A) \/
       (TC:(A->A->bool)->A->A->bool)
       ((SC:(A->A->bool)->A->A->bool)
       ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
       (z:A)
       (x:A) \/
       (?(y:A).
            (TC:(A->A->bool)->A->A->bool)
            ((SC:(A->A->bool)->A->A->bool)
            ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
            (x:A)
            (y:A) /\
            (TC:(A->A->bool)->A->A->bool)
            ((SC:(A->A->bool)->A->A->bool)
            ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
            (y:A)
            (z:A))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM STC]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSTC; RC_TC; RC_SC]),3;
|miz}));;

let RSTC_CASES_L = Miz3_inline.prove
 (`!(R:A->A->bool) x z. RSTC R x z <=> (x = z) \/ R x z \/ RSTC R z x \/
                                     ?y. RSTC R x y /\ R y z`,
  ("@binding:Library/rstc.ml:518:4:RSTC_CASES_L:0", {miz|!(R:A->A->bool) (x:A) (z:A).
    (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
    ((x:A) = (z:A) \/
     (R:A->A->bool) (x:A) (z:A) \/
     (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (x:A) \/
     (?(y:A).
          (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) /\
          (R:A->A->bool) (y:A) (z:A))) [1]
proof
  !(R:A->A->bool) (x:A) (z:A).
      (STC:(A->A->bool)->A->A->bool)
      ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (x:A)
      (z:A) =
      ((x:A) = (z:A) \/
       (R:A->A->bool) (x:A) (z:A) \/
       (STC:(A->A->bool)->A->A->bool)
       ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
       (z:A)
       (x:A) \/
       (?(y:A).
            (STC:(A->A->bool)->A->A->bool)
            ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
            (x:A)
            (y:A) /\
            (R:A->A->bool) (y:A) (z:A))) [2]
    by MESON_TAC [STC_CASES_L; RC_CASES];
  !(R:A->A->bool) (x:A) (z:A).
      (TC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool)
      ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
      (x:A)
      (z:A) =
      ((x:A) = (z:A) \/
       (R:A->A->bool) (x:A) (z:A) \/
       (TC:(A->A->bool)->A->A->bool)
       ((SC:(A->A->bool)->A->A->bool)
       ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
       (z:A)
       (x:A) \/
       (?(y:A).
            (TC:(A->A->bool)->A->A->bool)
            ((SC:(A->A->bool)->A->A->bool)
            ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
            (x:A)
            (y:A) /\
            (R:A->A->bool) (y:A) (z:A))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM STC]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSTC; RC_TC; RC_SC]),3;
|miz}));;

let RSTC_CASES_R = Miz3_inline.prove
 (`!(R:A->A->bool) x z. RSTC R x z <=> (x = z) \/ R x z \/ RSTC R z x \/
                                       ?y. R x y /\ RSTC R y z`,
  ("@binding:Library/rstc.ml:524:4:RSTC_CASES_R:0", {miz|!(R:A->A->bool) (x:A) (z:A).
    (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) =
    ((x:A) = (z:A) \/
     (R:A->A->bool) (x:A) (z:A) \/
     (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (x:A) \/
     (?(y:A).
          (R:A->A->bool) (x:A) (y:A) /\
          (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A))) [1]
proof
  !(R:A->A->bool) (x:A) (z:A).
      (STC:(A->A->bool)->A->A->bool)
      ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      (x:A)
      (z:A) =
      ((x:A) = (z:A) \/
       (R:A->A->bool) (x:A) (z:A) \/
       (STC:(A->A->bool)->A->A->bool)
       ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
       (z:A)
       (x:A) \/
       (?(y:A).
            (R:A->A->bool) (x:A) (y:A) /\
            (STC:(A->A->bool)->A->A->bool)
            ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
            (y:A)
            (z:A))) [2] by MESON_TAC [STC_CASES_R; RC_CASES];
  !(R:A->A->bool) (x:A) (z:A).
      (TC:(A->A->bool)->A->A->bool)
      ((SC:(A->A->bool)->A->A->bool)
      ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
      (x:A)
      (z:A) =
      ((x:A) = (z:A) \/
       (R:A->A->bool) (x:A) (z:A) \/
       (TC:(A->A->bool)->A->A->bool)
       ((SC:(A->A->bool)->A->A->bool)
       ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
       (z:A)
       (x:A) \/
       (?(y:A).
            (R:A->A->bool) (x:A) (y:A) /\
            (TC:(A->A->bool)->A->A->bool)
            ((SC:(A->A->bool)->A->A->bool)
            ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
            (y:A)
            (z:A))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM STC]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSTC; RC_TC; RC_SC]),3;
|miz}));;

let RSTC_INDUCT = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x y. R x y ==> P x y) /\
        (!x. P x x) /\
        (!x y. P x y ==> P y x) /\
        (!x y z. P x y /\ P y z ==> P x z)
        ==> !x y. RSTC R x y ==> P x y`,
  ("@binding:Library/rstc.ml:530:4:RSTC_INDUCT:0", {miz|!(R:A->A->bool) (P:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A). (P:A->A->bool) (x:A) (x:A)) /\
    (!(x:A) (y:A).
         (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
         ==> (P:A->A->bool) (x:A) (z:A))
    ==> (!(x:A) (y:A).
             (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (P:A->A->bool) (x:A) (y:A)) [1]
proof
  let R P be A->A->bool;
  (!(x:A) (y:A) (z:A).
       (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
       ==> (P:A->A->bool) (x:A) (z:A))
  ==> (!(x:A) (y:A).
           (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A))
  ==> (!(x:A). (P:A->A->bool) (x:A) (x:A))
  ==> (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A))
  ==> (!(x:A) (y:A).
           (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
           ==> (P:A->A->bool) (x:A) (y:A)) [2]
  proof
    assume !(x:A) (y:A) (z:A).
               (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
               ==> (P:A->A->bool) (x:A) (z:A) [3];
    assume !(x:A) (y:A).
               (P:A->A->bool) (x:A) (y:A)
               ==> (P:A->A->bool) (y:A) (x:A) [4];
    assume !(x:A). (P:A->A->bool) (x:A) (x:A) [5];
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (P:A->A->bool) (x:A) (y:A) [6];
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (x:A) = (y:A)
         ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A).
         (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
         ==> (P:A->A->bool) (x:A) (z:A)) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3;
    (!(x:A) (y:A).
         (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
         ==> (P:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A).
         (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (P:A->A->bool) (x:A) (y:A) /\ (P:A->A->bool) (y:A) (z:A)
         ==> (P:A->A->bool) (x:A) (z:A)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RC_EXPLICIT]),6,5,4,3,7;
    !(x:A) (y:A).
        (STC:(A->A->bool)->A->A->bool)
        ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool))
        (x:A)
        (y:A)
        ==> (P:A->A->bool) (x:A) (y:A) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC STC_INDUCT),6,5,4,3,8;
    !(x:A) (y:A).
        (TC:(A->A->bool)->A->A->bool)
        ((SC:(A->A->bool)->A->A->bool)
        ((RC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
        (x:A)
        (y:A)
        ==> (P:A->A->bool) (x:A) (y:A) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM STC]),6,5,4,3,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RSTC; RC_TC; RC_SC]),6,5,4,3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let RSTC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
        (!x y. RSTC R x y ==> RSTC S x y)`,
  ("@binding:Library/rstc.ml:541:4:RSTC_MONO:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
    ==> (!(x:A) (y:A).
             (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
             ==> (RSTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (y:A)) [1]
proof
  !(R:A->A->bool) (S:A->A->bool).
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
      ==> (!(x:A) (y:A).
               (RC:(A->A->bool)->A->A->bool)
               ((TC:(A->A->bool)->A->A->bool)
               ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool)))
               (x:A)
               (y:A)
               ==> (RC:(A->A->bool)->A->A->bool)
                   ((TC:(A->A->bool)->A->A->bool)
                   ((SC:(A->A->bool)->A->A->bool) (S:A->A->bool)))
                   (x:A)
                   (y:A)) [2] by MESON_TAC [RC_MONO; SC_MONO; TC_MONO];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSTC]),2;
|miz}));;

let RSTC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (RSTC R = R) <=> (!x. R x x) /\
                                   (!x y. R x y ==> R y x) /\
                                   (!x y z. R x y /\ R y z ==> R x z)`,
  ("@binding:Library/rstc.ml:547:4:RSTC_CLOSED:0", {miz|!(R:A->A->bool).
    ((RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) = (R:A->A->bool)) =
    ((!(x:A). (R:A->A->bool) (x:A) (x:A)) /\
     (!(x:A) (y:A).
          (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
     (!(x:A) (y:A) (z:A).
          (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
          ==> (R:A->A->bool) (x:A) (z:A))) [1]
proof
  !(R:A->A->bool).
      (!(x:A) (x':A).
           ((STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) \/
            (x:A) = (x':A)) =
           (R:A->A->bool) (x:A) (x':A)) =
      ((!(x:A). (R:A->A->bool) (x:A) (x:A)) /\
       (!(x:A) (x':A).
            (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (x':A) =
            (R:A->A->bool) (x:A) (x':A))) [2] by MESON_TAC [STC_INC];
  !(R:A->A->bool).
      ((RC:(A->A->bool)->A->A->bool)
       ((STC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
       (R:A->A->bool)) =
      ((!(x:A). (R:A->A->bool) (x:A) (x:A)) /\
       (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) = (R:A->A->bool)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RC_EXPLICIT; FUN_EQ_THM]),2;
  !(R:A->A->bool).
      ((RC:(A->A->bool)->A->A->bool)
       ((TC:(A->A->bool)->A->A->bool)
       ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))) =
       (R:A->A->bool)) =
      ((!(x:A). (R:A->A->bool) (x:A) (x:A)) /\
       (!(x:A) (y:A).
            (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
       (!(x:A) (y:A) (z:A).
            (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
            ==> (R:A->A->bool) (x:A) (z:A))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM STC; GSYM STC_CLOSED]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSTC]),4;
|miz}));;

let RSTC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. RSTC(RSTC R) = RSTC R`,
  ("@binding:Library/rstc.ml:554:4:RSTC_IDEMP:0", {miz|!(R:A->A->bool).
    (RSTC:(A->A->bool)->A->A->bool)
    ((RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) =
    (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) [1] by REWRITE_TAC [RSTC_CLOSED; RSTC_REFL; RSTC_SYM; RSTC_TRANS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finally, we prove the inclusion properties for composite closures         *)
(* ------------------------------------------------------------------------- *)

let RSC_INC_RC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. RC R x y ==> RSC R x y`,
  ("@binding:Library/rstc.ml:562:4:RSC_INC_RC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (RSC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1] by REWRITE_TAC [RSC; RC_SC; SC_INC];
|miz}));;

let RSC_INC_SC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. SC R x y ==> RSC R x y`,
  ("@binding:Library/rstc.ml:566:4:RSC_INC_SC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (RSC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1] by REWRITE_TAC [RSC; RC_INC];
|miz}));;

let RTC_INC_RC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. RC R x y ==> RTC R x y`,
  ("@binding:Library/rstc.ml:570:4:RTC_INC_RC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1] by REWRITE_TAC [RTC; RC_TC; TC_INC];
|miz}));;

let RTC_INC_TC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. TC R x y ==> RTC R x y`,
  ("@binding:Library/rstc.ml:574:4:RTC_INC_TC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1] by REWRITE_TAC [RTC; RC_INC];
|miz}));;

let STC_INC_SC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. SC R x y ==> STC R x y`,
  ("@binding:Library/rstc.ml:578:4:STC_INC_SC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1] by REWRITE_TAC [STC; TC_INC];
|miz}));;

let STC_INC_TC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. TC R x y ==> STC R x y`,
  ("@binding:Library/rstc.ml:582:4:STC_INC_TC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A).
      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
      ==> (TC:(A->A->bool)->A->A->bool)
          ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
          (x:A)
          (y:A) [2] by MESON_TAC [TC_MONO; SC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STC]),2;
|miz}));;

let RSTC_INC_RC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. RC R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:586:4:RSTC_INC_RC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (RC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1] by REWRITE_TAC [RSTC; RC_TC; RC_SC; GSYM STC; STC_INC];
|miz}));;

let RSTC_INC_SC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. SC R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:590:4:RSTC_INC_SC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (SC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1] by REWRITE_TAC [RSTC; GSYM RTC; RTC_INC];
|miz}));;

let RSTC_INC_TC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. TC R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:594:4:RSTC_INC_TC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A).
      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
      ==> (TC:(A->A->bool)->A->A->bool)
          ((RSC:(A->A->bool)->A->A->bool) (R:A->A->bool))
          (x:A)
          (y:A) [2] by MESON_TAC [TC_MONO; RSC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RSTC; RC_TC; GSYM RSC]),2;
|miz}));;

let RSTC_INC_RSC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. RSC R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:598:4:RSTC_INC_RSC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (RSC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1] by REWRITE_TAC [RSC; RSTC; RC_TC; TC_INC];
|miz}));;

let RSTC_INC_RTC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. RTC R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:602:4:RSTC_INC_RTC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1]
proof
  !(R:A->A->bool) (x:A) (y:A).
      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
      ==> (RTC:(A->A->bool)->A->A->bool)
          ((SC:(A->A->bool)->A->A->bool) (R:A->A->bool))
          (x:A)
          (y:A) [2] by MESON_TAC [RTC_MONO; SC_INC];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM RTC; RSTC]),2;
|miz}));;

let RSTC_INC_STC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. STC R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:606:4:RSTC_INC_STC:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (STC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
    ==> (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [1] by REWRITE_TAC [GSYM STC; RSTC; RC_INC];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Handy things about reverse relations.                                     *)
(* ------------------------------------------------------------------------- *)

let INV = new_definition
  `INV R (x:A) (y:B) <=> R y x`;;

let RC_INV = Miz3_inline.prove
 (`RC(INV R) = INV(RC R)`,
  ("@binding:Library/rstc.ml:617:4:RC_INV:0", {miz|parameter R be ?146605->?146605->bool;
(RC:(?146605->?146605->bool)->?146605->?146605->bool)
((INV:(?146605->?146605->bool)->?146605->?146605->bool)
(R:?146605->?146605->bool)) =
(INV:(?146605->?146605->bool)->?146605->?146605->bool)
((RC:(?146605->?146605->bool)->?146605->?146605->bool)
(R:?146605->?146605->bool)) [1] by REWRITE_TAC [FUN_EQ_THM; RC_EXPLICIT; INV; EQ_SYM_EQ];
|miz}));;

let SC_INV = Miz3_inline.prove
 (`SC(INV R) = INV(SC R)`,
  ("@binding:Library/rstc.ml:621:4:SC_INV:0", {miz|parameter R be ?146619->?146619->bool;
(SC:(?146619->?146619->bool)->?146619->?146619->bool)
((INV:(?146619->?146619->bool)->?146619->?146619->bool)
(R:?146619->?146619->bool)) =
(INV:(?146619->?146619->bool)->?146619->?146619->bool)
((SC:(?146619->?146619->bool)->?146619->?146619->bool)
(R:?146619->?146619->bool)) [1] by REWRITE_TAC [FUN_EQ_THM; SC_EXPLICIT; INV; DISJ_SYM];
|miz}));;

let SC_INV_STRONG = Miz3_inline.prove
 (`SC(INV R) = SC R`,
  ("@binding:Library/rstc.ml:625:4:SC_INV_STRONG:0", {miz|parameter R be ?146630->?146630->bool;
(SC:(?146630->?146630->bool)->?146630->?146630->bool)
((INV:(?146630->?146630->bool)->?146630->?146630->bool)
(R:?146630->?146630->bool)) =
(SC:(?146630->?146630->bool)->?146630->?146630->bool)
(R:?146630->?146630->bool) [1] by REWRITE_TAC [FUN_EQ_THM; SC_EXPLICIT; INV; DISJ_SYM];
|miz}));;

let TC_INV = Miz3_inline.prove
 (`TC(INV R) = INV(TC R)`,
  ("@binding:Library/rstc.ml:629:4:TC_INV:0", {miz|parameter R be ?146644->?146644->bool;
(TC:(?146644->?146644->bool)->?146644->?146644->bool)
((INV:(?146644->?146644->bool)->?146644->?146644->bool)
(R:?146644->?146644->bool)) =
(INV:(?146644->?146644->bool)->?146644->?146644->bool)
((TC:(?146644->?146644->bool)->?146644->?146644->bool)
(R:?146644->?146644->bool)) [1]
proof
  !(x':?146644) (x:?146644).
      (TC:(?146644->?146644->bool)->?146644->?146644->bool)
      ((INV:(?146644->?146644->bool)->?146644->?146644->bool)
      (R:?146644->?146644->bool))
      (x:?146644)
      (x':?146644) =
      (TC:(?146644->?146644->bool)->?146644->?146644->bool)
      (R:?146644->?146644->bool)
      (x':?146644)
      (x:?146644) [2]
  proof
    let x' x be ?146644;
    (!(x:?146644) (y:?146644).
     (INV:(?146644->?146644->bool)->?146644->?146644->bool)
     (R:?146644->?146644->bool)
     (x:?146644)
     (y:?146644)
     ==> (TC:(?146644->?146644->bool)->?146644->?146644->bool)
         (R:?146644->?146644->bool)
         (y:?146644)
         (x:?146644)) /\
    (!(x:?146644) (y:?146644) (z:?146644).
     (TC:(?146644->?146644->bool)->?146644->?146644->bool)
     (R:?146644->?146644->bool)
     (y:?146644)
     (x:?146644) /\
     (TC:(?146644->?146644->bool)->?146644->?146644->bool)
     (R:?146644->?146644->bool)
     (z:?146644)
     (y:?146644)
     ==> (TC:(?146644->?146644->bool)->?146644->?146644->bool)
         (R:?146644->?146644->bool)
         (z:?146644)
         (x:?146644)) [3] by MESON_TAC [INV; TC_RULES];
    (TC:(?146644->?146644->bool)->?146644->?146644->bool)
    ((INV:(?146644->?146644->bool)->?146644->?146644->bool)
    (R:?146644->?146644->bool))
    (x:?146644)
    (x':?146644)
    ==> (TC:(?146644->?146644->bool)->?146644->?146644->bool)
        (R:?146644->?146644->bool)
        (x':?146644)
        (x:?146644) [4]
      by MIZ3_HOL_BRANCHES [] 1 (RULE_INDUCT_TAC TC_INDUCT),3;
    (!(x:?146644) (y:?146644).
         (R:?146644->?146644->bool) (x:?146644) (y:?146644)
         ==> (TC:(?146644->?146644->bool)->?146644->?146644->bool)
             ((INV:(?146644->?146644->bool)->?146644->?146644->bool)
             (R:?146644->?146644->bool))
             (y:?146644)
             (x:?146644)) /\
    (!(x:?146644) (y:?146644) (z:?146644).
         (TC:(?146644->?146644->bool)->?146644->?146644->bool)
         ((INV:(?146644->?146644->bool)->?146644->?146644->bool)
         (R:?146644->?146644->bool))
         (y:?146644)
         (x:?146644) /\
         (TC:(?146644->?146644->bool)->?146644->?146644->bool)
         ((INV:(?146644->?146644->bool)->?146644->?146644->bool)
         (R:?146644->?146644->bool))
         (z:?146644)
         (y:?146644)
         ==> (TC:(?146644->?146644->bool)->?146644->?146644->bool)
             ((INV:(?146644->?146644->bool)->?146644->?146644->bool)
             (R:?146644->?146644->bool))
             (z:?146644)
             (x:?146644)) [5] by MESON_TAC [INV; TC_RULES];
    (TC:(?146644->?146644->bool)->?146644->?146644->bool)
    (R:?146644->?146644->bool)
    (x':?146644)
    (x:?146644)
    ==> (TC:(?146644->?146644->bool)->?146644->?146644->bool)
        ((INV:(?146644->?146644->bool)->?146644->?146644->bool)
        (R:?146644->?146644->bool))
        (x:?146644)
        (x':?146644) [6]
      by MIZ3_HOL_BRANCHES [] 1 (RULE_INDUCT_TAC TC_INDUCT),5;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),4,6;
  !(x:?146644) (x':?146644).
      (TC:(?146644->?146644->bool)->?146644->?146644->bool)
      ((INV:(?146644->?146644->bool)->?146644->?146644->bool)
      (R:?146644->?146644->bool))
      (x:?146644)
      (x':?146644) =
      (TC:(?146644->?146644->bool)->?146644->?146644->bool)
      (R:?146644->?146644->bool)
      (x':?146644)
      (x:?146644) [7] by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; INV]),7;
|miz}));;

let RSC_INV = Miz3_inline.prove
 (`RSC(INV R) = INV(RSC R)`,
  ("@binding:Library/rstc.ml:634:4:RSC_INV:0", {miz|parameter R be ?146658->?146658->bool;
(RSC:(?146658->?146658->bool)->?146658->?146658->bool)
((INV:(?146658->?146658->bool)->?146658->?146658->bool)
(R:?146658->?146658->bool)) =
(INV:(?146658->?146658->bool)->?146658->?146658->bool)
((RSC:(?146658->?146658->bool)->?146658->?146658->bool)
(R:?146658->?146658->bool)) [1] by REWRITE_TAC [RSC; RC_INV; SC_INV];
|miz}));;

let RTC_INV = Miz3_inline.prove
 (`RTC(INV R) = INV(RTC R)`,
  ("@binding:Library/rstc.ml:638:4:RTC_INV:0", {miz|parameter R be ?146672->?146672->bool;
(RTC:(?146672->?146672->bool)->?146672->?146672->bool)
((INV:(?146672->?146672->bool)->?146672->?146672->bool)
(R:?146672->?146672->bool)) =
(INV:(?146672->?146672->bool)->?146672->?146672->bool)
((RTC:(?146672->?146672->bool)->?146672->?146672->bool)
(R:?146672->?146672->bool)) [1] by REWRITE_TAC [RTC; RC_INV; TC_INV];
|miz}));;

let STC_INV = Miz3_inline.prove
 (`STC(INV R) = INV(STC R)`,
  ("@binding:Library/rstc.ml:642:4:STC_INV:0", {miz|parameter R be ?146686->?146686->bool;
(STC:(?146686->?146686->bool)->?146686->?146686->bool)
((INV:(?146686->?146686->bool)->?146686->?146686->bool)
(R:?146686->?146686->bool)) =
(INV:(?146686->?146686->bool)->?146686->?146686->bool)
((STC:(?146686->?146686->bool)->?146686->?146686->bool)
(R:?146686->?146686->bool)) [1] by REWRITE_TAC [STC; SC_INV; TC_INV];
|miz}));;

let RSTC_INV = Miz3_inline.prove
 (`RSTC(INV R) = INV(RSTC R)`,
  ("@binding:Library/rstc.ml:646:4:RSTC_INV:0", {miz|parameter R be ?146700->?146700->bool;
(RSTC:(?146700->?146700->bool)->?146700->?146700->bool)
((INV:(?146700->?146700->bool)->?146700->?146700->bool)
(R:?146700->?146700->bool)) =
(INV:(?146700->?146700->bool)->?146700->?146700->bool)
((RSTC:(?146700->?146700->bool)->?146700->?146700->bool)
(R:?146700->?146700->bool)) [1] by REWRITE_TAC [RSTC; RC_INV; SC_INV; TC_INV];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* An iterative version of (R)TC.                                            *)
(* ------------------------------------------------------------------------- *)

let RELPOW = new_recursive_definition num_RECURSION
  `(RELPOW 0 (R:A->A->bool) x y <=> (x = y)) /\
   (RELPOW (SUC n) R x y <=> ?z. RELPOW n R x z /\ R z y)`;;

let RELPOW_R = Miz3_inline.prove
 (`(RELPOW 0 (R:A->A->bool) x y <=> (x = y)) /\
   (RELPOW (SUC n) R x y <=> ?z. R x z /\ RELPOW n R z y)`,
  ("@binding:Library/rstc.ml:658:4:RELPOW_R:0", {miz|parameter x y be A;
parameter n be num;
parameter R be A->A->bool;
(RELPOW:num->(A->A->bool)->A->A->bool) 0 (R:A->A->bool) (x:A) (y:A) =
(x:A) =
(y:A) /\
(RELPOW:num->(A->A->bool)->A->A->bool) ((SUC:num->num) (n:num))
(R:A->A->bool)
(x:A)
(y:A) =
(?(z:A).
     (R:A->A->bool) (x:A) (z:A) /\
     (RELPOW:num->(A->A->bool)->A->A->bool) (n:num) (R:A->A->bool)
     (z:A)
     (y:A)) [1]
proof
  (RELPOW:num->(A->A->bool)->A->A->bool) 0 (R:A->A->bool) (x:A) (y:A) =
  (x:A) =
  (y:A) [2] by REWRITE_TAC [RELPOW];
  !(y:A) (x:A).
      (RELPOW:num->(A->A->bool)->A->A->bool) ((SUC:num->num) 0)
      (R:A->A->bool)
      (x:A)
      (y:A) =
      (?(z:A).
           (R:A->A->bool) (x:A) (z:A) /\
           (RELPOW:num->(A->A->bool)->A->A->bool) 0 (R:A->A->bool)
           (z:A)
           (y:A)) [3] by ASM_MESON_TAC [RELPOW];
  !(n:num).
      (!(y:A) (x:A).
           (RELPOW:num->(A->A->bool)->A->A->bool)
           ((SUC:num->num) (n:num))
           (R:A->A->bool)
           (x:A)
           (y:A) =
           (?(z:A).
                (R:A->A->bool) (x:A) (z:A) /\
                (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                (R:A->A->bool)
                (z:A)
                (y:A)))
      ==> (!(y:A) (x:A).
               (RELPOW:num->(A->A->bool)->A->A->bool)
               ((SUC:num->num) ((SUC:num->num) (n:num)))
               (R:A->A->bool)
               (x:A)
               (y:A) =
               (?(z:A).
                    (R:A->A->bool) (x:A) (z:A) /\
                    (RELPOW:num->(A->A->bool)->A->A->bool)
                    ((SUC:num->num) (n:num))
                    (R:A->A->bool)
                    (z:A)
                    (y:A))) [4]
  proof
    let n be num;
    assume !(y:A) (x:A).
               (RELPOW:num->(A->A->bool)->A->A->bool)
               ((SUC:num->num) (n:num))
               (R:A->A->bool)
               (x:A)
               (y:A) =
               (?(z:A).
                    (R:A->A->bool) (x:A) (z:A) /\
                    (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                    (R:A->A->bool)
                    (z:A)
                    (y:A)) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [RELPOW]),5;
  !(n:num) (y:A) (x:A).
      (RELPOW:num->(A->A->bool)->A->A->bool) ((SUC:num->num) (n:num))
      (R:A->A->bool)
      (x:A)
      (y:A) =
      (?(z:A).
           (R:A->A->bool) (x:A) (z:A) /\
           (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
           (R:A->A->bool)
           (z:A)
           (y:A)) [6] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
  (RELPOW:num->(A->A->bool)->A->A->bool) ((SUC:num->num) (n:num))
  (R:A->A->bool)
  (x:A)
  (y:A) =
  (?(z:A).
       (R:A->A->bool) (x:A) (z:A) /\
       (RELPOW:num->(A->A->bool)->A->A->bool) (n:num) (R:A->A->bool)
       (z:A)
       (y:A)) [7] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t))
  [parse_term "x:A"; parse_term "y:A"; parse_term "n:num"]),6;
qed by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,7;
|miz}));;

let RELPOW_M = Miz3_inline.prove
 (`!m n x:A y. RELPOW (m + n) R x y <=> ?z. RELPOW m R x z /\ RELPOW n R z y`,
  ("@binding:Library/rstc.ml:665:4:RELPOW_M:0", {miz|parameter R be A->A->bool;
!(m:num) (n:num) (x:A) (y:A).
    (RELPOW:num->(A->A->bool)->A->A->bool) ((m:num) + (n:num))
    (R:A->A->bool)
    (x:A)
    (y:A) =
    (?(z:A).
         (RELPOW:num->(A->A->bool)->A->A->bool) (m:num) (R:A->A->bool)
         (x:A)
         (z:A) /\
         (RELPOW:num->(A->A->bool)->A->A->bool) (n:num) (R:A->A->bool)
         (z:A)
         (y:A)) [1]
proof
  !(n:num) (x:A) (y:A).
      (RELPOW:num->(A->A->bool)->A->A->bool) (0 + (n:num))
      (R:A->A->bool)
      (x:A)
      (y:A) =
      (?(z:A).
           (RELPOW:num->(A->A->bool)->A->A->bool) 0 (R:A->A->bool)
           (x:A)
           (z:A) /\
           (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
           (R:A->A->bool)
           (z:A)
           (y:A)) [2]
    by ASM_REWRITE_TAC [ADD_CLAUSES; RELPOW_R; UNWIND_THM1];
  !(m:num).
      (!(n:num) (x:A) (y:A).
           (RELPOW:num->(A->A->bool)->A->A->bool) ((m:num) + (n:num))
           (R:A->A->bool)
           (x:A)
           (y:A) =
           (?(z:A).
                (RELPOW:num->(A->A->bool)->A->A->bool) (m:num)
                (R:A->A->bool)
                (x:A)
                (z:A) /\
                (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                (R:A->A->bool)
                (z:A)
                (y:A)))
      ==> (!(n:num) (x:A) (y:A).
               (RELPOW:num->(A->A->bool)->A->A->bool)
               ((SUC:num->num) (m:num) + (n:num))
               (R:A->A->bool)
               (x:A)
               (y:A) =
               (?(z:A).
                    (RELPOW:num->(A->A->bool)->A->A->bool)
                    ((SUC:num->num) (m:num))
                    (R:A->A->bool)
                    (x:A)
                    (z:A) /\
                    (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                    (R:A->A->bool)
                    (z:A)
                    (y:A))) [3]
  proof
    let m be num;
    assume !(n:num) (x:A) (y:A).
               (RELPOW:num->(A->A->bool)->A->A->bool)
               ((m:num) + (n:num))
               (R:A->A->bool)
               (x:A)
               (y:A) =
               (?(z:A).
                    (RELPOW:num->(A->A->bool)->A->A->bool) (m:num)
                    (R:A->A->bool)
                    (x:A)
                    (z:A) /\
                    (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                    (R:A->A->bool)
                    (z:A)
                    (y:A)) [4];
    !(n:num) (x:A) (y:A).
        (?(z:A).
             (R:A->A->bool) (x:A) (z:A) /\
             (?(z':A).
                  (RELPOW:num->(A->A->bool)->A->A->bool) (m:num)
                  (R:A->A->bool)
                  (z:A)
                  (z':A) /\
                  (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                  (R:A->A->bool)
                  (z':A)
                  (y:A))) =
        (?(z:A).
             (?(z':A).
                  (R:A->A->bool) (x:A) (z':A) /\
                  (RELPOW:num->(A->A->bool)->A->A->bool) (m:num)
                  (R:A->A->bool)
                  (z':A)
                  (z:A)) /\
             (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
             (R:A->A->bool)
             (z:A)
             (y:A)) [5] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES; RELPOW_R; UNWIND_THM1]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let RTC_RELPOW = Miz3_inline.prove
 (`!R (x:A) y. RTC R x y <=> ?n. RELPOW n R x y`,
  ("@binding:Library/rstc.ml:670:4:RTC_RELPOW:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
    (?(n:num).
         (RELPOW:num->(A->A->bool)->A->A->bool) (n:num) (R:A->A->bool)
         (x:A)
         (y:A)) [1]
proof
  let R be A->A->bool;
  let x y be A;
  (!(x:A).
       ?(n:num).
           (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
           (R:A->A->bool)
           (x:A)
           (x:A)) /\
  (!(x:A) (y:A) (z:A).
       (?(n:num).
            (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
            (R:A->A->bool)
            (x:A)
            (y:A)) /\
       (R:A->A->bool) (y:A) (z:A)
       ==> (?(n:num).
                (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
                (R:A->A->bool)
                (x:A)
                (z:A))) [2] by MESON_TAC [RELPOW];
  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
  ==> (?(n:num).
           (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
           (R:A->A->bool)
           (x:A)
           (y:A)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (RULE_INDUCT_TAC RTC_INDUCT_L),2;
  !(y:A).
      (x:A) = (y:A)
      ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [4]
    by ASM_MESON_TAC [RTC_REFL; RTC_TRANS_L];
  !(y:A).
      (RELPOW:num->(A->A->bool)->A->A->bool) 0 (R:A->A->bool) (x:A)
      (y:A)
      ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RELPOW]),4;
  !(n:num).
      (!(y:A).
           (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
           (R:A->A->bool)
           (x:A)
           (y:A)
           ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y:A))
      ==> (!(y:A).
               (RELPOW:num->(A->A->bool)->A->A->bool)
               ((SUC:num->num) (n:num))
               (R:A->A->bool)
               (x:A)
               (y:A)
               ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A)) [6]
  proof
    let n be num;
    assume !(y:A).
               (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
               (R:A->A->bool)
               (x:A)
               (y:A)
               ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A) [7];
    !(y:A).
        (?(z:A).
             (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
             (R:A->A->bool)
             (x:A)
             (z:A) /\
             (R:A->A->bool) (z:A) (y:A))
        ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [RTC_REFL; RTC_TRANS_L]),7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RELPOW]),7,8;
  !(n:num) (y:A).
      (RELPOW:num->(A->A->bool)->A->A->bool) (n:num) (R:A->A->bool)
      (x:A)
      (y:A)
      ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [9]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),5,6;
  !(y:A) (n:num).
      (RELPOW:num->(A->A->bool)->A->A->bool) (n:num) (R:A->A->bool)
      (x:A)
      (y:A)
      ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [10]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),9;
  !(n:num).
      (RELPOW:num->(A->A->bool)->A->A->bool) (n:num) (R:A->A->bool)
      (x:A)
      (y:A)
      ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [11]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "y:A"), (parse_term "y:A"))),10;
  (?(n:num).
       (RELPOW:num->(A->A->bool)->A->A->bool) (n:num) (R:A->A->bool)
       (x:A)
       (y:A))
  ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),11;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,12;
|miz}));;

let TC_RELPOW = Miz3_inline.prove
 (`!R (x:A) y. TC R x y <=> ?n. RELPOW (SUC n) R x y`,
  ("@binding:Library/rstc.ml:678:4:TC_RELPOW:0", {miz|!(R:A->A->bool) (x:A) (y:A).
    (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
    (?(n:num).
         (RELPOW:num->(A->A->bool)->A->A->bool)
         ((SUC:num->num) (n:num))
         (R:A->A->bool)
         (x:A)
         (y:A)) [1]
proof
  !(R:A->A->bool) (x:A) (y:A).
      ((R:A->A->bool) (x:A) (y:A) \/
       (?(y':A).
            (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y':A) /\
            (R:A->A->bool) (y':A) (y:A))) =
      (?(z:A).
           ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) \/
            (x:A) = (z:A)) /\
           (R:A->A->bool) (z:A) (y:A)) [2] by MESON_TAC [];
  !(R:A->A->bool) (x:A) (y:A).
      ((R:A->A->bool) (x:A) (y:A) \/
       (?(y':A).
            (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y':A) /\
            (R:A->A->bool) (y':A) (y:A))) =
      (?(z:A).
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) /\
           (R:A->A->bool) (z:A) (y:A)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTC; RC_EXPLICIT]),2;
  !(R:A->A->bool) (x:A) (y:A).
      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
      (?(z:A).
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) /\
           (R:A->A->bool) (z:A) (y:A)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [TC_CASES_L]),3;
  !(R:A->A->bool) (x:A) (y:A).
      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
      (?(z:A) (n:num).
           (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
           (R:A->A->bool)
           (x:A)
           (z:A) /\
           (R:A->A->bool) (z:A) (y:A)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_EXISTS_AND_THM; GSYM RTC_RELPOW]),4;
  !(R:A->A->bool) (x:A) (y:A).
      (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
      (?(n:num) (z:A).
           (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
           (R:A->A->bool)
           (x:A)
           (z:A) /\
           (R:A->A->bool) (z:A) (y:A)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RELPOW]),6;
|miz}));;

let RELPOW_SEQUENCE = Miz3_inline.prove
 (`!R n x y. RELPOW n R x y <=> ?f. (f(0) = x:A) /\ (f(n) = y) /\
                                    !i. i < n ==> R (f i) (f(SUC i))`,
  ("@binding:Library/rstc.ml:685:4:RELPOW_SEQUENCE:0", {miz|!(R:A->A->bool) (n:num) (x:A) (y:A).
    (RELPOW:num->(A->A->bool)->A->A->bool) (n:num) (R:A->A->bool) (x:A)
    (y:A) =
    (?(f:num->A).
         (f:num->A) 0 = (x:A) /\
         (f:num->A) (n:num) = (y:A) /\
         (!(i:num).
              (i:num) < (n:num)
              ==> (R:A->A->bool) ((f:num->A) (i:num))
                  ((f:num->A) ((SUC:num->num) (i:num))))) [1]
proof
  let R be A->A->bool;
  !(x:A) (y:A).
      ((x:A) = (y:A)) =
      (?(f:num->A). (f:num->A) 0 = (x:A) /\ (f:num->A) 0 = (y:A)) [2]
  proof
    let x y be A;
    (\(n:num). (y:A)) 0 = (y:A) /\ (\(n:num). (y:A)) 0 = (y:A) [3]
      by MIZ3_HOL_RAW (fun () -> (fun _ -> (REWRITE_TAC [])));
    ?(f:num->A). (f:num->A) 0 = (y:A) /\ (f:num->A) 0 = (y:A) [4]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\n:num. y:A")),3;
    (x:A) = (y:A)
    ==> (?(f:num->A). (f:num->A) 0 = (x:A) /\ (f:num->A) 0 = (y:A)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),4;
    (?(f:num->A). (f:num->A) 0 = (x:A) /\ (f:num->A) 0 = (y:A))
    ==> (x:A) = (y:A) [6] by MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),5,6;
  !(x:A) (y:A).
      (RELPOW:num->(A->A->bool)->A->A->bool) 0 (R:A->A->bool) (x:A)
      (y:A) =
      (?(f:num->A).
           (f:num->A) 0 = (x:A) /\
           (f:num->A) 0 = (y:A) /\
           (!(i:num).
                (i:num) < 0
                ==> (R:A->A->bool) ((f:num->A) (i:num))
                    ((f:num->A) ((SUC:num->num) (i:num))))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [LT; RELPOW]),2;
  !(n:num).
      (!(x:A) (y:A).
           (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
           (R:A->A->bool)
           (x:A)
           (y:A) =
           (?(f:num->A).
                (f:num->A) 0 = (x:A) /\
                (f:num->A) (n:num) = (y:A) /\
                (!(i:num).
                     (i:num) < (n:num)
                     ==> (R:A->A->bool) ((f:num->A) (i:num))
                         ((f:num->A) ((SUC:num->num) (i:num))))))
      ==> (!(x:A) (y:A).
               (RELPOW:num->(A->A->bool)->A->A->bool)
               ((SUC:num->num) (n:num))
               (R:A->A->bool)
               (x:A)
               (y:A) =
               (?(f:num->A).
                    (f:num->A) 0 = (x:A) /\
                    (f:num->A) ((SUC:num->num) (n:num)) = (y:A) /\
                    (!(i:num).
                         (i:num) < (SUC:num->num) (n:num)
                         ==> (R:A->A->bool) ((f:num->A) (i:num))
                             ((f:num->A) ((SUC:num->num) (i:num)))))) [8]
  proof
    let n be num;
    assume !(x:A) (y:A).
               (RELPOW:num->(A->A->bool)->A->A->bool) (n:num)
               (R:A->A->bool)
               (x:A)
               (y:A) =
               (?(f:num->A).
                    (f:num->A) 0 = (x:A) /\
                    (f:num->A) (n:num) = (y:A) /\
                    (!(i:num).
                         (i:num) < (n:num)
                         ==> (R:A->A->bool) ((f:num->A) (i:num))
                             ((f:num->A) ((SUC:num->num) (i:num))))) [9];
    !(x:A) (y:A).
        (?(z:A).
             (?(f:num->A).
                  (f:num->A) 0 = (x:A) /\
                  (f:num->A) (n:num) = (z:A) /\
                  (!(i:num).
                       (i:num) < (n:num)
                       ==> (R:A->A->bool) ((f:num->A) (i:num))
                           ((f:num->A) ((SUC:num->num) (i:num))))) /\
             (R:A->A->bool) (z:A) (y:A)) =
        (?(f:num->A).
             (f:num->A) 0 = (x:A) /\
             (f:num->A) ((SUC:num->num) (n:num)) = (y:A) /\
             (!(i:num).
                  (i:num) = (n:num) \/ (i:num) < (n:num)
                  ==> (R:A->A->bool) ((f:num->A) (i:num))
                      ((f:num->A) ((SUC:num->num) (i:num))))) [10]
    proof
      let x y be A;
      !(z:A) (f:num->A).
          (R:A->A->bool) (z:A) (y:A)
          ==> (!(i:num).
                   (i:num) < (n:num)
                   ==> (R:A->A->bool) ((f:num->A) (i:num))
                       ((f:num->A) ((SUC:num->num) (i:num))))
          ==> (f:num->A) (n:num) = (z:A)
          ==> (f:num->A) 0 = (x:A)
          ==> (?(f:num->A).
                   (f:num->A) 0 = (x:A) /\
                   (f:num->A) ((SUC:num->num) (n:num)) = (y:A) /\
                   (!(i:num).
                        (i:num) = (n:num) \/ (i:num) < (n:num)
                        ==> (R:A->A->bool) ((f:num->A) (i:num))
                            ((f:num->A) ((SUC:num->num) (i:num))))) [11]
      proof
        let z be A;
        let f be num->A;
        assume (R:A->A->bool) (z:A) (y:A) [12];
        assume !(i:num).
                   (i:num) < (n:num)
                   ==> (R:A->A->bool) ((f:num->A) (i:num))
                       ((f:num->A) ((SUC:num->num) (i:num))) [13];
        assume (f:num->A) (n:num) = (z:A) [14];
        assume (f:num->A) 0 = (x:A) [15];
        (n:num) = 0
        ==> (?(f:num->A).
                 (f:num->A) 0 = (x:A) /\
                 (f:num->A) ((SUC:num->num) (n:num)) = (y:A) /\
                 (!(i:num).
                      (i:num) = (n:num) \/ (i:num) < (n:num)
                      ==> (R:A->A->bool) ((f:num->A) (i:num))
                          ((f:num->A) ((SUC:num->num) (i:num))))) [16]
        proof
          assume (n:num) = 0 [17];
          !(i:num).
              (i:num) = 0
              ==> (R:A->A->bool) (if (i:num) = 0 then (x:A) else (y:A))
                  (if (SUC:num->num) (i:num) = 0 then (x:A) else (y:A)) [18]
          proof
            let i be num;
            assume (i:num) = 0 [19];
            (R:A->A->bool) (x:A) (y:A) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,15,14,13,12,17,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_SUC]),9,15,14,13,12,17,19,20;
          (\(i:num). if (i:num) = 0 then (x:A) else (y:A)) 0 = (x:A) /\
          (\(i:num). if (i:num) = 0 then (x:A) else (y:A))
          ((SUC:num->num) (n:num)) =
          (y:A) /\
          (!(i:num).
               (i:num) = (n:num) \/ (i:num) < (n:num)
               ==> (R:A->A->bool)
                   ((\(i:num). if (i:num) = 0 then (x:A) else (y:A))
                   (i:num))
                   ((\(i:num). if (i:num) = 0 then (x:A) else (y:A))
                   ((SUC:num->num) (i:num)))) [21]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH; LT])),9,15,14,13,12,17,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\i. if i = 0 then x else y:A")),9,15,14,13,12,17,21;
        0 < (n:num)
        ==> (?(f:num->A).
                 (f:num->A) 0 = (x:A) /\
                 (f:num->A) ((SUC:num->num) (n:num)) = (y:A) /\
                 (!(i:num).
                      (i:num) = (n:num) \/ (i:num) < (n:num)
                      ==> (R:A->A->bool) ((f:num->A) (i:num))
                          ((f:num->A) ((SUC:num->num) (i:num))))) [22]
        proof
          assume 0 < (n:num) [23];
          !(i:num).
              (i:num) = (n:num)
              ==> (R:A->A->bool)
                  (if (i:num) <= (n:num)
                   then (f:num->A) (i:num)
                   else (y:A))
                  (if (SUC:num->num) (i:num) <= (n:num)
                   then (f:num->A) ((SUC:num->num) (i:num))
                   else (y:A)) [24]
          proof
            let i be num;
            assume (i:num) = (n:num) [25];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_REFL; ARITH_RULE (parse_term "~(SUC n <= n)")]),9,15,14,13,12,23,25;
          !(i:num).
              (i:num) < (n:num)
              ==> (R:A->A->bool)
                  (if (i:num) <= (n:num)
                   then (f:num->A) (i:num)
                   else (y:A))
                  (if (SUC:num->num) (i:num) <= (n:num)
                   then (f:num->A) ((SUC:num->num) (i:num))
                   else (y:A)) [26]
          proof
            let i be num;
            assume (i:num) < (n:num) [27];
            (R:A->A->bool) ((f:num->A) (i:num))
            ((f:num->A) ((SUC:num->num) (i:num))) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),9,15,14,13,12,23,27,27;
            (R:A->A->bool)
            (if (i:num) <= (n:num) then (f:num->A) (i:num) else (y:A))
            ((f:num->A) ((SUC:num->num) (i:num))) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_LT]),9,15,14,13,12,23,27,28;
            (R:A->A->bool)
            (if (i:num) <= (n:num) then (f:num->A) (i:num) else (y:A))
            (if (SUC:num->num) (i:num) <= (n:num)
             then (f:num->A) ((SUC:num->num) (i:num))
             else (y:A)) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_SUC_LT]),9,15,14,13,12,23,27,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_REFL; ARITH_RULE (parse_term "~(SUC n <= n)")]),9,15,14,13,12,23,27,30;
          !(i:num).
              (i:num) = (n:num) \/ (i:num) < (n:num)
              ==> (R:A->A->bool)
                  (if (i:num) <= (n:num)
                   then (f:num->A) (i:num)
                   else (y:A))
                  (if (SUC:num->num) (i:num) <= (n:num)
                   then (f:num->A) ((SUC:num->num) (i:num))
                   else (y:A)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),9,15,14,13,12,23,24,26;
          (\(i:num).
               if (i:num) <= (n:num) then (f:num->A) (i:num) else (y:A))
          0 =
          (x:A) /\
          (\(i:num).
               if (i:num) <= (n:num) then (f:num->A) (i:num) else (y:A))
          ((SUC:num->num) (n:num)) =
          (y:A) /\
          (!(i:num).
               (i:num) = (n:num) \/ (i:num) < (n:num)
               ==> (R:A->A->bool)
                   ((\(i:num).
                         if (i:num) <= (n:num)
                         then (f:num->A) (i:num)
                         else (y:A))
                   (i:num))
                   ((\(i:num).
                         if (i:num) <= (n:num)
                         then (f:num->A) (i:num)
                         else (y:A))
                   ((SUC:num->num) (i:num)))) [32]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_0; ARITH_RULE (parse_term "~(SUC n <= n)")])),9,15,14,13,12,23,31;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\i. if i <= n then f(i) else (y:A)")),9,15,14,13,12,23,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISJ_CASES_TAC (ARITH_RULE (parse_term "(n = 0) \\/ 0 < n"))),9,15,14,13,12,16,22;
      (?(z:A).
           (?(f:num->A).
                (f:num->A) 0 = (x:A) /\
                (f:num->A) (n:num) = (z:A) /\
                (!(i:num).
                     (i:num) < (n:num)
                     ==> (R:A->A->bool) ((f:num->A) (i:num))
                         ((f:num->A) ((SUC:num->num) (i:num))))) /\
           (R:A->A->bool) (z:A) (y:A))
      ==> (?(f:num->A).
               (f:num->A) 0 = (x:A) /\
               (f:num->A) ((SUC:num->num) (n:num)) = (y:A) /\
               (!(i:num).
                    (i:num) = (n:num) \/ (i:num) < (n:num)
                    ==> (R:A->A->bool) ((f:num->A) (i:num))
                        ((f:num->A) ((SUC:num->num) (i:num))))) [33]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),9,11;
      !(f:num->A).
          (!(i:num).
               (i:num) = (n:num) \/ (i:num) < (n:num)
               ==> (R:A->A->bool) ((f:num->A) (i:num))
                   ((f:num->A) ((SUC:num->num) (i:num))))
          ==> (f:num->A) ((SUC:num->num) (n:num)) = (y:A)
          ==> (f:num->A) 0 = (x:A)
          ==> (?(z:A).
                   (?(f:num->A).
                        (f:num->A) 0 = (x:A) /\
                        (f:num->A) (n:num) = (z:A) /\
                        (!(i:num).
                             (i:num) < (n:num)
                             ==> (R:A->A->bool) ((f:num->A) (i:num))
                                 ((f:num->A) ((SUC:num->num) (i:num))))) /\
                   (R:A->A->bool) (z:A) (y:A)) [34]
      proof
        let f be num->A;
        assume !(i:num).
                   (i:num) = (n:num) \/ (i:num) < (n:num)
                   ==> (R:A->A->bool) ((f:num->A) (i:num))
                       ((f:num->A) ((SUC:num->num) (i:num))) [35];
        assume (f:num->A) ((SUC:num->num) (n:num)) = (y:A) [36];
        assume (f:num->A) 0 = (x:A) [37];
        !(i:num).
            (i:num) < (n:num)
            ==> (R:A->A->bool) ((f:num->A) (i:num))
                ((f:num->A) ((SUC:num->num) (i:num))) [38]
        proof
          let i be num;
          assume (i:num) < (n:num) [39];
          (i:num) = (n:num) \/ (i:num) < (n:num) [40]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),9,37,36,35,39;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),9,37,36,35,39,40;
        (f:num->A) 0 = (x:A) /\
        (f:num->A) (n:num) = (f:num->A) (n:num) /\
        (!(i:num).
             (i:num) < (n:num)
             ==> (R:A->A->bool) ((f:num->A) (i:num))
                 ((f:num->A) ((SUC:num->num) (i:num)))) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,37,36,35,38;
        ?(f':num->A).
            (f':num->A) 0 = (x:A) /\
            (f':num->A) (n:num) = (f:num->A) (n:num) /\
            (!(i:num).
                 (i:num) < (n:num)
                 ==> (R:A->A->bool) ((f':num->A) (i:num))
                     ((f':num->A) ((SUC:num->num) (i:num)))) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "f:num->A")),9,37,36,35,41;
        (R:A->A->bool) ((f:num->A) (n:num)) (y:A) [43]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),9,37,36,35;
        (?(f':num->A).
             (f':num->A) 0 = (x:A) /\
             (f':num->A) (n:num) = (f:num->A) (n:num) /\
             (!(i:num).
                  (i:num) < (n:num)
                  ==> (R:A->A->bool) ((f':num->A) (i:num))
                      ((f':num->A) ((SUC:num->num) (i:num))))) /\
        (R:A->A->bool) ((f:num->A) (n:num)) (y:A) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),9,37,36,35,42,43;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(f:num->A) n")),9,37,36,35,44;
      (?(f:num->A).
           (f:num->A) 0 = (x:A) /\
           (f:num->A) ((SUC:num->num) (n:num)) = (y:A) /\
           (!(i:num).
                (i:num) = (n:num) \/ (i:num) < (n:num)
                ==> (R:A->A->bool) ((f:num->A) (i:num))
                    ((f:num->A) ((SUC:num->num) (i:num)))))
      ==> (?(z:A).
               (?(f:num->A).
                    (f:num->A) 0 = (x:A) /\
                    (f:num->A) (n:num) = (z:A) /\
                    (!(i:num).
                         (i:num) < (n:num)
                         ==> (R:A->A->bool) ((f:num->A) (i:num))
                             ((f:num->A) ((SUC:num->num) (i:num))))) /\
               (R:A->A->bool) (z:A) (y:A)) [45]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),9,34;
    qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),9,33,45;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LT; RELPOW]),9,10;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),7,8;
|miz}));;

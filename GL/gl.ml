(* ========================================================================= *)
(* Axiomatic of the modal provability logic GL.                              *)
(*                                                                           *)
(* (c) Copyright, Marco Maggesi, Cosimo Perini Brogi 2020-2022.              *)
(*                                                                           *)
(* The initial part of this code has been adapted from the proof of the      *)
(* Godel incompleteness theorems formalized by John Harrison, distributed    *)
(* with HOL Light in the subdirectory Arithmetic.                            *)
(* ========================================================================= *)

let GLaxiom_RULES,GLaxiom_INDUCT,GLaxiom_CASES = new_inductive_definition
  `(!p q. GLaxiom (p --> (q --> p))) /\
   (!p q r. GLaxiom ((p --> q --> r) --> (p --> q) --> (p --> r))) /\
   (!p. GLaxiom (((p --> False) --> False) --> p)) /\
   (!p q. GLaxiom ((p <-> q) --> p --> q)) /\
   (!p q. GLaxiom ((p <-> q) --> q --> p)) /\
   (!p q. GLaxiom ((p --> q) --> (q --> p) --> (p <-> q))) /\
   GLaxiom (True <-> False --> False) /\
   (!p. GLaxiom (Not p <-> p --> False)) /\
   (!p q. GLaxiom (p && q <-> (p --> q --> False) --> False)) /\
   (!p q. GLaxiom (p || q <-> Not(Not p && Not q))) /\
   (!p q. GLaxiom (Box (p --> q) --> Box p --> Box q)) /\
   (!p. GLaxiom (Box (Box p --> p) --> Box p))`;;

(* ------------------------------------------------------------------------- *)
(* Rules.                                                                    *)
(* ------------------------------------------------------------------------- *)

let GLproves_RULES,GLproves_INDUCT,GLproves_CASES = new_inductive_definition
  `(!p. GLaxiom p ==> |-- p) /\
   (!p q. |-- (p --> q) /\ |-- p ==> |-- q) /\
   (!p. |-- p ==> |-- (Box p))`;;

(* ------------------------------------------------------------------------- *)
(* The primitive basis, separated into its named components.                 *)
(* ------------------------------------------------------------------------- *)

let GL_axiom_addimp = Miz3_inline.prove
 (`!p q. |-- (p --> (q --> p))`,
  ("@binding:GL/gl.ml:38:4:GL_axiom_addimp:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) --> (q:form) --> (p:form)) [1] by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_distribimp = Miz3_inline.prove
 (`!p q r. |-- ((p --> q --> r) --> (p --> q) --> (p --> r))`,
  ("@binding:GL/gl.ml:42:4:GL_axiom_distribimp:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool)
    (((p:form) --> (q:form) --> (r:form)) -->
     ((p:form) --> (q:form)) -->
     (p:form) -->
     (r:form)) [1] by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_doubleneg = Miz3_inline.prove
 (`!p. |-- (((p --> False) --> False) --> p)`,
  ("@binding:GL/gl.ml:46:4:GL_axiom_doubleneg:0", {miz|!(p:form).
    (|-- :form->bool)
    ((((p:form) --> (False:form)) --> (False:form)) --> (p:form)) [1] by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_iffimp1 = Miz3_inline.prove
 (`!p q. |-- ((p <-> q) --> p --> q)`,
  ("@binding:GL/gl.ml:50:4:GL_axiom_iffimp1:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (((p:form) <-> (q:form)) --> (p:form) --> (q:form)) [1] by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_iffimp2 = Miz3_inline.prove
 (`!p q. |-- ((p <-> q) --> q --> p)`,
  ("@binding:GL/gl.ml:54:4:GL_axiom_iffimp2:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (((p:form) <-> (q:form)) --> (q:form) --> (p:form)) [1] by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_impiff = Miz3_inline.prove
 (`!p q. |-- ((p --> q) --> (q --> p) --> (p <-> q))`,
  ("@binding:GL/gl.ml:58:4:GL_axiom_impiff:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (((p:form) --> (q:form)) -->
     ((q:form) --> (p:form)) -->
     ((p:form) <-> (q:form))) [1] by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_true = Miz3_inline.prove
 (`|-- (True <-> (False --> False))`,
  ("@binding:GL/gl.ml:62:4:GL_axiom_true:0", {miz|(|-- :form->bool) ((True:form) <-> (False:form) --> (False:form)) [1] by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_not = Miz3_inline.prove
 (`!p. |-- (Not p <-> (p --> False))`,
  ("@binding:GL/gl.ml:66:4:GL_axiom_not:0", {miz|!(p:form).
    (|-- :form->bool) (Not (p:form) <-> (p:form) --> (False:form)) [1] by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_and = Miz3_inline.prove
 (`!p q. |-- ((p && q) <-> (p --> q --> False) --> False)`,
  ("@binding:GL/gl.ml:70:4:GL_axiom_and:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    ((p:form) && (q:form) <->
     ((p:form) --> (q:form) --> (False:form)) --> (False:form)) [1] by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_or = Miz3_inline.prove
 (`!p q. |-- ((p || q) <-> Not(Not p && Not q))`,
  ("@binding:GL/gl.ml:74:4:GL_axiom_or:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    ((p:form) || (q:form) <-> Not (Not (p:form) && Not (q:form))) [1] by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_boximp = Miz3_inline.prove
 (`!p q. |-- (Box (p --> q) --> Box p --> Box q)`,
  ("@binding:GL/gl.ml:78:4:GL_axiom_boximp:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (Box ((p:form) --> (q:form)) --> Box (p:form) --> Box (q:form)) [1] by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_lob = Miz3_inline.prove
 (`!p. |-- (Box (Box p --> p) --> Box p)`,
  ("@binding:GL/gl.ml:82:4:GL_axiom_lob:0", {miz|!(p:form).
    (|-- :form->bool)
    (Box (Box (p:form) --> (p:form)) --> Box (p:form)) [1] by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_modusponens = Miz3_inline.prove
 (`!p. |-- (p --> q) /\ |-- p ==> |-- q`,
  ("@binding:GL/gl.ml:86:4:GL_modusponens:0", {miz|parameter q be form;
!(p:form).
    (|-- :form->bool) ((p:form) --> (q:form)) /\
    (|-- :form->bool) (p:form)
    ==> (|-- :form->bool) (q:form) [1] by MESON_TAC [GLproves_RULES];
|miz}));;

let GL_necessitation = Miz3_inline.prove
 (`!p. |-- p ==> |-- (Box p)`,
  ("@binding:GL/gl.ml:90:4:GL_necessitation:0", {miz|!(p:form).
    (|-- :form->bool) (p:form) ==> (|-- :form->bool) (Box (p:form)) [1] by MESON_TAC [GLproves_RULES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proof of soundness w.r.t. transitive noetherian frames.                   *)
(* ------------------------------------------------------------------------- *)

let LOB_IMP_TRANSNT = Miz3_inline.prove
 (`!W R. (!x y:W. R x y ==> x IN W /\ y IN W) /\
         (!p. holds_in (W,R) (Box(Box p --> p) --> Box p))
         ==> (!x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
             WF (\x y. R y x)`,
  ("@binding:GL/gl.ml:98:4:LOB_IMP_TRANSNT:0", {miz|!(W:W->bool) (R:W->W->bool).
    (!(x:W) (y:W).
         (R:W->W->bool) (x:W) (y:W)
         ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
    (!(p:form).
         (holds_in:(W->bool)#(W->W->bool)->form->bool)
         ((W:W->bool),(R:W->W->bool))
         (Box (Box (p:form) --> (p:form)) --> Box (p:form)))
    ==> (!(x:W) (y:W) (z:W).
             (x:W) IN (W:W->bool) /\
             (y:W) IN (W:W->bool) /\
             (z:W) IN (W:W->bool) /\
             (R:W->W->bool) (x:W) (y:W) /\
             (R:W->W->bool) (y:W) (z:W)
             ==> (R:W->W->bool) (x:W) (z:W)) /\
        (WF:(W->W->bool)->bool)
        (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) [1]
proof
  !(W:W->bool) (R:W->W->bool).
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(p:W->bool) (w:W).
           (w:W) IN (W:W->bool)
           ==> (!(w':W).
                    (w':W) IN (W:W->bool) /\
                    (R:W->W->bool) (w:W) (w':W)
                    ==> (!(w'':W).
                             (w'':W) IN (W:W->bool) /\
                             (R:W->W->bool) (w':W) (w'':W)
                             ==> (p:W->bool) (w'':W))
                    ==> (p:W->bool) (w':W))
           ==> (!(w':W).
                    (w':W) IN (W:W->bool) /\
                    (R:W->W->bool) (w:W) (w':W)
                    ==> (p:W->bool) (w':W)))
      ==> (!(x:W) (y:W) (z:W).
               (x:W) IN (W:W->bool) /\
               (y:W) IN (W:W->bool) /\
               (z:W) IN (W:W->bool) /\
               (R:W->W->bool) (x:W) (y:W) /\
               (R:W->W->bool) (y:W) (z:W)
               ==> (R:W->W->bool) (x:W) (z:W)) /\
          (WF:(W->W->bool)->bool)
          (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) [2]
  proof
    let W be W->bool;
    let R be W->W->bool;
    (!(p:W->bool) (w:W).
         (w:W) IN (W:W->bool)
         ==> (!(w':W).
                  (w':W) IN (W:W->bool) /\ (R:W->W->bool) (w:W) (w':W)
                  ==> (!(w'':W).
                           (w'':W) IN (W:W->bool) /\
                           (R:W->W->bool) (w':W) (w'':W)
                           ==> (p:W->bool) (w'':W))
                  ==> (p:W->bool) (w':W))
         ==> (!(w':W).
                  (w':W) IN (W:W->bool) /\ (R:W->W->bool) (w:W) (w':W)
                  ==> (p:W->bool) (w':W)))
    ==> (!(x:W) (y:W).
             (R:W->W->bool) (x:W) (y:W)
             ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool))
    ==> (!(x:W) (y:W) (z:W).
             (x:W) IN (W:W->bool) /\
             (y:W) IN (W:W->bool) /\
             (z:W) IN (W:W->bool) /\
             (R:W->W->bool) (x:W) (y:W) /\
             (R:W->W->bool) (y:W) (z:W)
             ==> (R:W->W->bool) (x:W) (z:W)) /\
        (WF:(W->W->bool)->bool)
        (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) [3]
    proof
      assume !(p:W->bool) (w:W).
                 (w:W) IN (W:W->bool)
                 ==> (!(w':W).
                          (w':W) IN (W:W->bool) /\
                          (R:W->W->bool) (w:W) (w':W)
                          ==> (!(w'':W).
                                   (w'':W) IN (W:W->bool) /\
                                   (R:W->W->bool) (w':W) (w'':W)
                                   ==> (p:W->bool) (w'':W))
                          ==> (p:W->bool) (w':W))
                 ==> (!(w':W).
                          (w':W) IN (W:W->bool) /\
                          (R:W->W->bool) (w:W) (w':W)
                          ==> (p:W->bool) (w':W)) [4];
      assume !(x:W) (y:W).
                 (R:W->W->bool) (x:W) (y:W)
                 ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool) [5];
      !(w:W) (y:W) (z:W).
          (w:W) IN (W:W->bool) /\
          (y:W) IN (W:W->bool) /\
          (z:W) IN (W:W->bool) /\
          (R:W->W->bool) (w:W) (y:W) /\
          (R:W->W->bool) (y:W) (z:W)
          ==> (R:W->W->bool) (w:W) (z:W) [6]
      proof
        let w be W;
        ((w:W) IN (W:W->bool)
         ==> (!(w'':W).
                  (w'':W) IN (W:W->bool) /\
                  (R:W->W->bool) (w:W) (w'':W)
                  ==> (!(w''':W).
                           (w''':W) IN (W:W->bool) /\
                           (R:W->W->bool) (w'':W) (w''':W)
                           ==> (\(v:W).
                                    (v:W) IN (W:W->bool) /\
                                    (R:W->W->bool) (w:W) (v:W) /\
                                    (!(w'':W).
                                         (w'':W) IN (W:W->bool) /\
                                         (R:W->W->bool) (v:W) (w'':W)
                                         ==> (R:W->W->bool) (w:W)
                                             (w'':W)))
                               (w''':W))
                  ==> (\(v:W).
                           (v:W) IN (W:W->bool) /\
                           (R:W->W->bool) (w:W) (v:W) /\
                           (!(w'':W).
                                (w'':W) IN (W:W->bool) /\
                                (R:W->W->bool) (v:W) (w'':W)
                                ==> (R:W->W->bool) (w:W) (w'':W)))
                      (w'':W))
         ==> (!(w'':W).
                  (w'':W) IN (W:W->bool) /\
                  (R:W->W->bool) (w:W) (w'':W)
                  ==> (\(v:W).
                           (v:W) IN (W:W->bool) /\
                           (R:W->W->bool) (w:W) (v:W) /\
                           (!(w'':W).
                                (w'':W) IN (W:W->bool) /\
                                (R:W->W->bool) (v:W) (w'':W)
                                ==> (R:W->W->bool) (w:W) (w'':W)))
                      (w'':W)))
        ==> (!(y:W) (z:W).
                 (w:W) IN (W:W->bool) /\
                 (y:W) IN (W:W->bool) /\
                 (z:W) IN (W:W->bool) /\
                 (R:W->W->bool) (w:W) (y:W) /\
                 (R:W->W->bool) (y:W) (z:W)
                 ==> (R:W->W->bool) (w:W) (z:W)) [7]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (MESON_TAC [])),5;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term
           "\\v:W. v IN W /\\ R w v /\\ !w''. w'' IN W /\\ R v w'' ==> R w w''";
        parse_term "w:W"]))),5,4,7;
      !(x:W) (y:W) (z:W).
          (x:W) IN (W:W->bool) /\
          (y:W) IN (W:W->bool) /\
          (z:W) IN (W:W->bool) /\
          (R:W->W->bool) (x:W) (y:W) /\
          (R:W->W->bool) (y:W) (z:W)
          ==> (R:W->W->bool) (x:W) (z:W) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "w:W")),5,4,6;
      !(P:W->bool).
          (!(x:W).
               (!(y:W).
                    (R:W->W->bool) (x:W) (y:W) ==> (P:W->bool) (y:W))
               ==> (P:W->bool) (x:W))
          ==> (!(x:W). (P:W->bool) (x:W)) [9]
      proof
        let P be W->bool;
        (!(x:W).
             (!(y:W). (R:W->W->bool) (x:W) (y:W) ==> (P:W->bool) (y:W))
             ==> (P:W->bool) (x:W))
        ==> (!(x:W). (P:W->bool) (x:W)) [10]
        proof
          assume !(x:W).
                     (!(y:W).
                          (R:W->W->bool) (x:W) (y:W)
                          ==> (P:W->bool) (y:W))
                     ==> (P:W->bool) (x:W) [11];
          !(w:W).
              ((w:W) IN (W:W->bool)
               ==> (!(w':W).
                        (w':W) IN (W:W->bool) /\
                        (R:W->W->bool) (w:W) (w':W)
                        ==> (!(w'':W).
                                 (w'':W) IN (W:W->bool) /\
                                 (R:W->W->bool) (w':W) (w'':W)
                                 ==> (\(x:W).
                                          !(w:W).
                                              (x:W) IN (W:W->bool) /\
                                              (R:W->W->bool) (w:W)
                                              (x:W)
                                              ==> (P:W->bool) (x:W))
                                     (w'':W))
                        ==> (\(x:W).
                                 !(w:W).
                                     (x:W) IN (W:W->bool) /\
                                     (R:W->W->bool) (w:W) (x:W)
                                     ==> (P:W->bool) (x:W))
                            (w':W))
               ==> (!(w':W).
                        (w':W) IN (W:W->bool) /\
                        (R:W->W->bool) (w:W) (w':W)
                        ==> (\(x:W).
                                 !(w:W).
                                     (x:W) IN (W:W->bool) /\
                                     (R:W->W->bool) (w:W) (x:W)
                                     ==> (P:W->bool) (x:W))
                            (w':W)))
              ==> (P:W->bool) (w:W) [12]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [])),5,11;
          (!(w:W).
               (w:W) IN (W:W->bool)
               ==> (!(w':W).
                        (w':W) IN (W:W->bool) /\
                        (R:W->W->bool) (w:W) (w':W)
                        ==> (!(w'':W).
                                 (w'':W) IN (W:W->bool) /\
                                 (R:W->W->bool) (w':W) (w'':W)
                                 ==> (\(x:W).
                                          !(w:W).
                                              (x:W) IN (W:W->bool) /\
                                              (R:W->W->bool) (w:W)
                                              (x:W)
                                              ==> (P:W->bool) (x:W))
                                     (w'':W))
                        ==> (\(x:W).
                                 !(w:W).
                                     (x:W) IN (W:W->bool) /\
                                     (R:W->W->bool) (w:W) (x:W)
                                     ==> (P:W->bool) (x:W))
                            (w':W))
               ==> (!(w':W).
                        (w':W) IN (W:W->bool) /\
                        (R:W->W->bool) (w:W) (w':W)
                        ==> (\(x:W).
                                 !(w:W).
                                     (x:W) IN (W:W->bool) /\
                                     (R:W->W->bool) (w:W) (x:W)
                                     ==> (P:W->bool) (x:W))
                            (w':W)))
          ==> (!(x:W). (P:W->bool) (x:W)) [13]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_FORALL)),5,11,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "\\x:W. !w:W. x IN W /\\ R w x ==> P x")))),5,4,11,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),5,4,10;
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [WF_IND]),5,4,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,4,8,14;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MODAL_SCHEMA_TAC),2;
|miz}));;

let TRANSNT_IMP_LOB = Miz3_inline.prove
 (`!W R. (!x y:W. R x y ==> x IN W /\ y IN W) /\
         (!x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
         WF (\x y. R y x)
         ==> (!p. holds_in (W,R) (Box(Box p --> p) --> Box p))`,
  ("@binding:GL/gl.ml:112:4:TRANSNT_IMP_LOB:0", {miz|!(W:W->bool) (R:W->W->bool).
    (!(x:W) (y:W).
         (R:W->W->bool) (x:W) (y:W)
         ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
    (!(x:W) (y:W) (z:W).
         (x:W) IN (W:W->bool) /\
         (y:W) IN (W:W->bool) /\
         (z:W) IN (W:W->bool) /\
         (R:W->W->bool) (x:W) (y:W) /\
         (R:W->W->bool) (y:W) (z:W)
         ==> (R:W->W->bool) (x:W) (z:W)) /\
    (WF:(W->W->bool)->bool) (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
    ==> (!(p:form).
             (holds_in:(W->bool)#(W->W->bool)->form->bool)
             ((W:W->bool),(R:W->W->bool))
             (Box (Box (p:form) --> (p:form)) --> Box (p:form))) [1]
proof
  !(W:W->bool) (R:W->W->bool).
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (!(p:W->bool) (w:W).
               (w:W) IN (W:W->bool)
               ==> (!(w':W).
                        (w':W) IN (W:W->bool) /\
                        (R:W->W->bool) (w:W) (w':W)
                        ==> (!(w'':W).
                                 (w'':W) IN (W:W->bool) /\
                                 (R:W->W->bool) (w':W) (w'':W)
                                 ==> (p:W->bool) (w'':W))
                        ==> (p:W->bool) (w':W))
               ==> (!(w':W).
                        (w':W) IN (W:W->bool) /\
                        (R:W->W->bool) (w:W) (w':W)
                        ==> (p:W->bool) (w':W))) [2]
  proof
    let W be W->bool;
    let R be W->W->bool;
    (!(P:W->bool).
         (!(x:W).
              (!(y:W).
                   (R:W->W->bool) (x:W) (y:W) ==> (P:W->bool) (y:W))
              ==> (P:W->bool) (x:W))
         ==> (!(x:W). (P:W->bool) (x:W)))
    ==> (!(x:W) (y:W) (z:W).
             (x:W) IN (W:W->bool) /\
             (y:W) IN (W:W->bool) /\
             (z:W) IN (W:W->bool) /\
             (R:W->W->bool) (x:W) (y:W) /\
             (R:W->W->bool) (y:W) (z:W)
             ==> (R:W->W->bool) (x:W) (z:W))
    ==> (!(x:W) (y:W).
             (R:W->W->bool) (x:W) (y:W)
             ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool))
    ==> (!(p:W->bool) (w:W).
             (w:W) IN (W:W->bool)
             ==> (!(w':W).
                      (w':W) IN (W:W->bool) /\
                      (R:W->W->bool) (w:W) (w':W)
                      ==> (!(w'':W).
                               (w'':W) IN (W:W->bool) /\
                               (R:W->W->bool) (w':W) (w'':W)
                               ==> (p:W->bool) (w'':W))
                      ==> (p:W->bool) (w':W))
             ==> (!(w':W).
                      (w':W) IN (W:W->bool) /\
                      (R:W->W->bool) (w:W) (w':W)
                      ==> (p:W->bool) (w':W))) [3]
    proof
      assume !(P:W->bool).
                 (!(x:W).
                      (!(y:W).
                           (R:W->W->bool) (x:W) (y:W)
                           ==> (P:W->bool) (y:W))
                      ==> (P:W->bool) (x:W))
                 ==> (!(x:W). (P:W->bool) (x:W)) [4];
      assume !(x:W) (y:W) (z:W).
                 (x:W) IN (W:W->bool) /\
                 (y:W) IN (W:W->bool) /\
                 (z:W) IN (W:W->bool) /\
                 (R:W->W->bool) (x:W) (y:W) /\
                 (R:W->W->bool) (y:W) (z:W)
                 ==> (R:W->W->bool) (x:W) (z:W) [5];
      assume !(x:W) (y:W).
                 (R:W->W->bool) (x:W) (y:W)
                 ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool) [6];
      !(w:W) (p:W->bool).
          (w:W) IN (W:W->bool)
          ==> (!(w':W).
                   (w':W) IN (W:W->bool) /\ (R:W->W->bool) (w:W) (w':W)
                   ==> (!(w'':W).
                            (w'':W) IN (W:W->bool) /\
                            (R:W->W->bool) (w':W) (w'':W)
                            ==> (p:W->bool) (w'':W))
                   ==> (p:W->bool) (w':W))
          ==> (!(w':W).
                   (w':W) IN (W:W->bool) /\ (R:W->W->bool) (w:W) (w':W)
                   ==> (p:W->bool) (w':W)) [7]
      proof
        let w be W;
        let p be W->bool;
        (!(w':W).
             (w':W) IN (W:W->bool) /\ (R:W->W->bool) (w:W) (w':W)
             ==> (!(w'':W).
                      (w'':W) IN (W:W->bool) /\
                      (R:W->W->bool) (w':W) (w'':W)
                      ==> (p:W->bool) (w'':W))
             ==> (p:W->bool) (w':W))
        ==> (w:W) IN (W:W->bool)
        ==> (!(w':W).
                 (w':W) IN (W:W->bool) /\ (R:W->W->bool) (w:W) (w':W)
                 ==> (p:W->bool) (w':W)) [8]
        proof
          assume !(w':W).
                     (w':W) IN (W:W->bool) /\
                     (R:W->W->bool) (w:W) (w':W)
                     ==> (!(w'':W).
                              (w'':W) IN (W:W->bool) /\
                              (R:W->W->bool) (w':W) (w'':W)
                              ==> (p:W->bool) (w'':W))
                     ==> (p:W->bool) (w':W) [9];
          assume (w:W) IN (W:W->bool) [10];
          !(w':W).
              (!(y:W).
                   (R:W->W->bool) (w':W) (y:W)
                   ==> (y:W) IN (W:W->bool) /\
                       (R:W->W->bool) (w:W) (y:W)
                   ==> (p:W->bool) (y:W))
              ==> (w':W) IN (W:W->bool) /\ (R:W->W->bool) (w:W) (w':W)
              ==> (p:W->bool) (w':W) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),6,5,10,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,5,4,10,9,11;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT DISCH_TAC),6,5,4,8;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT GEN_TAC),6,5,4,7;
    (!(x:W) (y:W).
         (R:W->W->bool) (x:W) (y:W)
         ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
    (!(x:W) (y:W) (z:W).
         (x:W) IN (W:W->bool) /\
         (y:W) IN (W:W->bool) /\
         (z:W) IN (W:W->bool) /\
         (R:W->W->bool) (x:W) (y:W) /\
         (R:W->W->bool) (y:W) (z:W)
         ==> (R:W->W->bool) (x:W) (z:W)) /\
    (!(P:W->bool).
         (!(x:W).
              (!(y:W).
                   (R:W->W->bool) (x:W) (y:W) ==> (P:W->bool) (y:W))
              ==> (P:W->bool) (x:W))
         ==> (!(x:W). (P:W->bool) (x:W)))
    ==> (!(p:W->bool) (w:W).
             (w:W) IN (W:W->bool)
             ==> (!(w':W).
                      (w':W) IN (W:W->bool) /\
                      (R:W->W->bool) (w:W) (w':W)
                      ==> (!(w'':W).
                               (w'':W) IN (W:W->bool) /\
                               (R:W->W->bool) (w':W) (w'':W)
                               ==> (p:W->bool) (w'':W))
                      ==> (p:W->bool) (w':W))
             ==> (!(w':W).
                      (w':W) IN (W:W->bool) /\
                      (R:W->W->bool) (w:W) (w':W)
                      ==> (p:W->bool) (w':W))) [12]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_IND]),12;
qed by MIZ3_HOL_BRANCHES [] 1 (MODAL_SCHEMA_TAC),2;
|miz}));;

let TRANSNT_EQ_LOB = Miz3_inline.prove
 (`!W R. (!x y:W. R x y ==> x IN W /\ y IN W)
         ==> ((!x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z
                       ==> R x z) /\
              WF (\x y. R y x) <=>
              (!p. holds_in (W,R) (Box(Box p --> p) --> Box p)))`,
  ("@binding:GL/gl.ml:121:4:TRANSNT_EQ_LOB:0", {miz|!(W:W->bool) (R:W->W->bool).
    (!(x:W) (y:W).
         (R:W->W->bool) (x:W) (y:W)
         ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool))
    ==> ((!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))) =
        (!(p:form).
             (holds_in:(W->bool)#(W->W->bool)->form->bool)
             ((W:W->bool),(R:W->W->bool))
             (Box (Box (p:form) --> (p:form)) --> Box (p:form))) [1]
proof
  let W be W->bool;
  let R be W->W->bool;
  assume !(x:W) (y:W).
             (R:W->W->bool) (x:W) (y:W)
             ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool) [2];
  (WF:(W->W->bool)->bool) (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
  ==> (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W))
  ==> (!(p:form).
           (holds_in:(W->bool)#(W->W->bool)->form->bool)
           ((W:W->bool),(R:W->W->bool))
           (Box (Box (p:form) --> (p:form)) --> Box (p:form))) [3]
  proof
    assume (WF:(W->W->bool)->bool)
           (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) [4];
    assume !(x:W) (y:W) (z:W).
               (x:W) IN (W:W->bool) /\
               (y:W) IN (W:W->bool) /\
               (z:W) IN (W:W->bool) /\
               (R:W->W->bool) (x:W) (y:W) /\
               (R:W->W->bool) (y:W) (z:W)
               ==> (R:W->W->bool) (x:W) (z:W) [5];
    (!(x:W) (y:W).
         (R:W->W->bool) (x:W) (y:W)
         ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
    (!(x:W) (y:W) (z:W).
         (x:W) IN (W:W->bool) /\
         (y:W) IN (W:W->bool) /\
         (z:W) IN (W:W->bool) /\
         (R:W->W->bool) (x:W) (y:W) /\
         (R:W->W->bool) (y:W) (z:W)
         ==> (R:W->W->bool) (x:W) (z:W)) /\
    (WF:(W->W->bool)->bool) (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),2,5,4;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TRANSNT_IMP_LOB),2,5,4,6;
  (!(x:W) (y:W) (z:W).
       (x:W) IN (W:W->bool) /\
       (y:W) IN (W:W->bool) /\
       (z:W) IN (W:W->bool) /\
       (R:W->W->bool) (x:W) (y:W) /\
       (R:W->W->bool) (y:W) (z:W)
       ==> (R:W->W->bool) (x:W) (z:W)) /\
  (WF:(W->W->bool)->bool) (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
  ==> (!(p:form).
           (holds_in:(W->bool)#(W->W->bool)->form->bool)
           ((W:W->bool),(R:W->W->bool))
           (Box (Box (p:form) --> (p:form)) --> Box (p:form))) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,3;
  (!(p:form).
       (holds_in:(W->bool)#(W->W->bool)->form->bool)
       ((W:W->bool),(R:W->W->bool))
       (Box (Box (p:form) --> (p:form)) --> Box (p:form)))
  ==> (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) [8]
  proof
    assume !(p:form).
               (holds_in:(W->bool)#(W->W->bool)->form->bool)
               ((W:W->bool),(R:W->W->bool))
               (Box (Box (p:form) --> (p:form)) --> Box (p:form)) [9];
    (!(x:W) (y:W).
         (R:W->W->bool) (x:W) (y:W)
         ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
    (!(p:form).
         (holds_in:(W->bool)#(W->W->bool)->form->bool)
         ((W:W->bool),(R:W->W->bool))
         (Box (Box (p:form) --> (p:form)) --> Box (p:form))) [10]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),2,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LOB_IMP_TRANSNT),2,9,10;
qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,7,8;
|miz}));;

let GLAXIOMS_TRANSNT_VALID = Miz3_inline.prove
 (`!p. GLaxiom p ==> TRANSNT:(W->bool)#(W->W->bool)->bool |= p`,
  ("@binding:GL/gl.ml:131:4:GLAXIOMS_TRANSNT_VALID:0", {miz|!(p:form).
    (GLaxiom:form->bool) (p:form)
    ==> (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (p:form) [1]
proof
  !(f:(W->bool)#(W->W->bool)).
      (!(p:form) (q:form).
           (TRANSNT:(W->bool)#(W->W->bool)->bool)
           (f:(W->bool)#(W->W->bool))
           ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
               (f:(W->bool)#(W->W->bool))
               ((p:form) --> (q:form) --> (p:form))) /\
      (!(p:form) (q:form) (r:form).
           (TRANSNT:(W->bool)#(W->W->bool)->bool)
           (f:(W->bool)#(W->W->bool))
           ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
               (f:(W->bool)#(W->W->bool))
               (((p:form) --> (q:form) --> (r:form)) -->
                ((p:form) --> (q:form)) -->
                (p:form) -->
                (r:form))) /\
      (!(p:form).
           (TRANSNT:(W->bool)#(W->W->bool)->bool)
           (f:(W->bool)#(W->W->bool))
           ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
               (f:(W->bool)#(W->W->bool))
               ((((p:form) --> (False:form)) --> (False:form)) -->
                (p:form))) /\
      (!(p:form) (q:form).
           (TRANSNT:(W->bool)#(W->W->bool)->bool)
           (f:(W->bool)#(W->W->bool))
           ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
               (f:(W->bool)#(W->W->bool))
               (((p:form) <-> (q:form)) --> (p:form) --> (q:form))) /\
      (!(p:form) (q:form).
           (TRANSNT:(W->bool)#(W->W->bool)->bool)
           (f:(W->bool)#(W->W->bool))
           ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
               (f:(W->bool)#(W->W->bool))
               (((p:form) <-> (q:form)) --> (q:form) --> (p:form))) /\
      (!(p:form) (q:form).
           (TRANSNT:(W->bool)#(W->W->bool)->bool)
           (f:(W->bool)#(W->W->bool))
           ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
               (f:(W->bool)#(W->W->bool))
               (((p:form) --> (q:form)) -->
                ((q:form) --> (p:form)) -->
                ((p:form) <-> (q:form)))) /\
      ((TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           ((True:form) <-> (False:form) --> (False:form))) /\
      (!(p:form).
           (TRANSNT:(W->bool)#(W->W->bool)->bool)
           (f:(W->bool)#(W->W->bool))
           ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
               (f:(W->bool)#(W->W->bool))
               (Not (p:form) <-> (p:form) --> (False:form))) /\
      (!(p:form) (q:form).
           (TRANSNT:(W->bool)#(W->W->bool)->bool)
           (f:(W->bool)#(W->W->bool))
           ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
               (f:(W->bool)#(W->W->bool))
               ((p:form) && (q:form) <->
                ((p:form) --> (q:form) --> (False:form)) -->
                (False:form))) /\
      (!(p:form) (q:form).
           (TRANSNT:(W->bool)#(W->W->bool)->bool)
           (f:(W->bool)#(W->W->bool))
           ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
               (f:(W->bool)#(W->W->bool))
               ((p:form) || (q:form) <->
                Not (Not (p:form) && Not (q:form)))) /\
      (!(p:form) (q:form).
           (TRANSNT:(W->bool)#(W->W->bool)->bool)
           (f:(W->bool)#(W->W->bool))
           ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
               (f:(W->bool)#(W->W->bool))
               (Box ((p:form) --> (q:form)) -->
                Box (p:form) -->
                Box (q:form))) /\
      (!(p:form).
           (TRANSNT:(W->bool)#(W->W->bool)->bool)
           (f:(W->bool)#(W->W->bool))
           ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
               (f:(W->bool)#(W->W->bool))
               (Box (Box (p:form) --> (p:form)) --> Box (p:form))) [2]
  proof
    let f be (W->bool)#(W->W->bool);
    !(W:W->bool) (R:W->W->bool).
        (~((W:W->bool) = {}) /\
         (!(x:W) (y:W).
              (R:W->W->bool) (x:W) (y:W)
              ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
         (!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  ((p:form) --> (q:form) --> (p:form)))) /\
        (~((W:W->bool) = {}) /\
         (!(x:W) (y:W).
              (R:W->W->bool) (x:W) (y:W)
              ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
         (!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
         ==> (!(p:form) (q:form) (r:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (((p:form) --> (q:form) --> (r:form)) -->
                   ((p:form) --> (q:form)) -->
                   (p:form) -->
                   (r:form)))) /\
        (~((W:W->bool) = {}) /\
         (!(x:W) (y:W).
              (R:W->W->bool) (x:W) (y:W)
              ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
         (!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
         ==> (!(p:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  ((((p:form) --> (False:form)) --> (False:form)) -->
                   (p:form)))) /\
        (~((W:W->bool) = {}) /\
         (!(x:W) (y:W).
              (R:W->W->bool) (x:W) (y:W)
              ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
         (!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (((p:form) <-> (q:form)) --> (p:form) --> (q:form)))) /\
        (~((W:W->bool) = {}) /\
         (!(x:W) (y:W).
              (R:W->W->bool) (x:W) (y:W)
              ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
         (!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (((p:form) <-> (q:form)) --> (q:form) --> (p:form)))) /\
        (~((W:W->bool) = {}) /\
         (!(x:W) (y:W).
              (R:W->W->bool) (x:W) (y:W)
              ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
         (!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (((p:form) --> (q:form)) -->
                   ((q:form) --> (p:form)) -->
                   ((p:form) <-> (q:form))))) /\
        (~((W:W->bool) = {}) /\
         (!(x:W) (y:W).
              (R:W->W->bool) (x:W) (y:W)
              ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
         (!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
         ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
             ((W:W->bool),(R:W->W->bool))
             ((True:form) <-> (False:form) --> (False:form))) /\
        (~((W:W->bool) = {}) /\
         (!(x:W) (y:W).
              (R:W->W->bool) (x:W) (y:W)
              ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
         (!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
         ==> (!(p:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (Not (p:form) <-> (p:form) --> (False:form)))) /\
        (~((W:W->bool) = {}) /\
         (!(x:W) (y:W).
              (R:W->W->bool) (x:W) (y:W)
              ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
         (!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  ((p:form) && (q:form) <->
                   ((p:form) --> (q:form) --> (False:form)) -->
                   (False:form)))) /\
        (~((W:W->bool) = {}) /\
         (!(x:W) (y:W).
              (R:W->W->bool) (x:W) (y:W)
              ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
         (!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  ((p:form) || (q:form) <->
                   Not (Not (p:form) && Not (q:form))))) /\
        (~((W:W->bool) = {}) /\
         (!(x:W) (y:W).
              (R:W->W->bool) (x:W) (y:W)
              ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
         (!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (Box ((p:form) --> (q:form)) -->
                   Box (p:form) -->
                   Box (q:form)))) /\
        (~((W:W->bool) = {}) /\
         (!(x:W) (y:W).
              (R:W->W->bool) (x:W) (y:W)
              ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
         (!(x:W) (y:W) (z:W).
              (x:W) IN (W:W->bool) /\
              (y:W) IN (W:W->bool) /\
              (z:W) IN (W:W->bool) /\
              (R:W->W->bool) (x:W) (y:W) /\
              (R:W->W->bool) (y:W) (z:W)
              ==> (R:W->W->bool) (x:W) (z:W)) /\
         (WF:(W->W->bool)->bool)
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
         ==> (!(p:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (Box (Box (p:form) --> (p:form)) --> Box (p:form)))) [3]
    proof
      let W be W->bool;
      let R be W->W->bool;
      ~((W:W->bool) = {}) /\
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (!(p:form) (q:form).
               (holds_in:(W->bool)#(W->W->bool)->form->bool)
               ((W:W->bool),(R:W->W->bool))
               ((p:form) --> (q:form) --> (p:form))) [4] by MODAL_TAC;
      ~((W:W->bool) = {}) /\
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (!(p:form) (q:form) (r:form).
               (holds_in:(W->bool)#(W->W->bool)->form->bool)
               ((W:W->bool),(R:W->W->bool))
               (((p:form) --> (q:form) --> (r:form)) -->
                ((p:form) --> (q:form)) -->
                (p:form) -->
                (r:form))) [5] from MODAL_TAC;
      ~((W:W->bool) = {}) /\
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (!(p:form).
               (holds_in:(W->bool)#(W->W->bool)->form->bool)
               ((W:W->bool),(R:W->W->bool))
               ((((p:form) --> (False:form)) --> (False:form)) -->
                (p:form))) [6] from MODAL_TAC;
      ~((W:W->bool) = {}) /\
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (!(p:form) (q:form).
               (holds_in:(W->bool)#(W->W->bool)->form->bool)
               ((W:W->bool),(R:W->W->bool))
               (((p:form) <-> (q:form)) --> (p:form) --> (q:form))) [7]
        from MODAL_TAC;
      ~((W:W->bool) = {}) /\
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (!(p:form) (q:form).
               (holds_in:(W->bool)#(W->W->bool)->form->bool)
               ((W:W->bool),(R:W->W->bool))
               (((p:form) <-> (q:form)) --> (q:form) --> (p:form))) [8]
        from MODAL_TAC;
      ~((W:W->bool) = {}) /\
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (!(p:form) (q:form).
               (holds_in:(W->bool)#(W->W->bool)->form->bool)
               ((W:W->bool),(R:W->W->bool))
               (((p:form) --> (q:form)) -->
                ((q:form) --> (p:form)) -->
                ((p:form) <-> (q:form)))) [9] from MODAL_TAC;
      ~((W:W->bool) = {}) /\
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
          ((W:W->bool),(R:W->W->bool))
          ((True:form) <-> (False:form) --> (False:form)) [10]
        from MODAL_TAC;
      ~((W:W->bool) = {}) /\
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (!(p:form).
               (holds_in:(W->bool)#(W->W->bool)->form->bool)
               ((W:W->bool),(R:W->W->bool))
               (Not (p:form) <-> (p:form) --> (False:form))) [11]
        from MODAL_TAC;
      ~((W:W->bool) = {}) /\
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (!(p:form) (q:form).
               (holds_in:(W->bool)#(W->W->bool)->form->bool)
               ((W:W->bool),(R:W->W->bool))
               ((p:form) && (q:form) <->
                ((p:form) --> (q:form) --> (False:form)) -->
                (False:form))) [12] from MODAL_TAC;
      ~((W:W->bool) = {}) /\
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (!(p:form) (q:form).
               (holds_in:(W->bool)#(W->W->bool)->form->bool)
               ((W:W->bool),(R:W->W->bool))
               ((p:form) || (q:form) <->
                Not (Not (p:form) && Not (q:form)))) [13] from MODAL_TAC;
      ~((W:W->bool) = {}) /\
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (!(p:form) (q:form).
               (holds_in:(W->bool)#(W->W->bool)->form->bool)
               ((W:W->bool),(R:W->W->bool))
               (Box ((p:form) --> (q:form)) -->
                Box (p:form) -->
                Box (q:form))) [14] from MODAL_TAC;
      ~((W:W->bool) = {}) /\
      (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
      (!(x:W) (y:W) (z:W).
           (x:W) IN (W:W->bool) /\
           (y:W) IN (W:W->bool) /\
           (z:W) IN (W:W->bool) /\
           (R:W->W->bool) (x:W) (y:W) /\
           (R:W->W->bool) (y:W) (z:W)
           ==> (R:W->W->bool) (x:W) (z:W)) /\
      (WF:(W->W->bool)->bool)
      (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W))
      ==> (!(p:form).
               (holds_in:(W->bool)#(W->W->bool)->form->bool)
               ((W:W->bool),(R:W->W->bool))
               (Box (Box (p:form) --> (p:form)) --> Box (p:form))) [15] from TRY
  (then_
     (then_ (then_ STRIP_TAC (MATCH_MP_TAC TRANSNT_IMP_LOB))
        (ASM_REWRITE_TAC [])) NO_TAC);
    qed
      by MIZ3_HOL_BRANCHES [] 12 (REPEAT CONJ_TAC),4,5,6,7,8,9,10,11,12,13,14,15;
    !(W:W->bool) (R:W->W->bool).
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((W:W->bool),(R:W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  ((p:form) --> (q:form) --> (p:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((W:W->bool),(R:W->W->bool))
         ==> (!(p:form) (q:form) (r:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (((p:form) --> (q:form) --> (r:form)) -->
                   ((p:form) --> (q:form)) -->
                   (p:form) -->
                   (r:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((W:W->bool),(R:W->W->bool))
         ==> (!(p:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  ((((p:form) --> (False:form)) --> (False:form)) -->
                   (p:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((W:W->bool),(R:W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (((p:form) <-> (q:form)) --> (p:form) --> (q:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((W:W->bool),(R:W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (((p:form) <-> (q:form)) --> (q:form) --> (p:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((W:W->bool),(R:W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (((p:form) --> (q:form)) -->
                   ((q:form) --> (p:form)) -->
                   ((p:form) <-> (q:form))))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((W:W->bool),(R:W->W->bool))
         ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
             ((W:W->bool),(R:W->W->bool))
             ((True:form) <-> (False:form) --> (False:form))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((W:W->bool),(R:W->W->bool))
         ==> (!(p:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (Not (p:form) <-> (p:form) --> (False:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((W:W->bool),(R:W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  ((p:form) && (q:form) <->
                   ((p:form) --> (q:form) --> (False:form)) -->
                   (False:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((W:W->bool),(R:W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  ((p:form) || (q:form) <->
                   Not (Not (p:form) && Not (q:form))))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((W:W->bool),(R:W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (Box ((p:form) --> (q:form)) -->
                   Box (p:form) -->
                   Box (q:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((W:W->bool),(R:W->W->bool))
         ==> (!(p:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  ((W:W->bool),(R:W->W->bool))
                  (Box (Box (p:form) --> (p:form)) --> Box (p:form)))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TRANSNT]),3;
    !(f:(W->bool)#(W->W->bool)).
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         (f:(W->bool)#(W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  (f:(W->bool)#(W->W->bool))
                  ((p:form) --> (q:form) --> (p:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         (f:(W->bool)#(W->W->bool))
         ==> (!(p:form) (q:form) (r:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  (f:(W->bool)#(W->W->bool))
                  (((p:form) --> (q:form) --> (r:form)) -->
                   ((p:form) --> (q:form)) -->
                   (p:form) -->
                   (r:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         (f:(W->bool)#(W->W->bool))
         ==> (!(p:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  (f:(W->bool)#(W->W->bool))
                  ((((p:form) --> (False:form)) --> (False:form)) -->
                   (p:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         (f:(W->bool)#(W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  (f:(W->bool)#(W->W->bool))
                  (((p:form) <-> (q:form)) --> (p:form) --> (q:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         (f:(W->bool)#(W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  (f:(W->bool)#(W->W->bool))
                  (((p:form) <-> (q:form)) --> (q:form) --> (p:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         (f:(W->bool)#(W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  (f:(W->bool)#(W->W->bool))
                  (((p:form) --> (q:form)) -->
                   ((q:form) --> (p:form)) -->
                   ((p:form) <-> (q:form))))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         (f:(W->bool)#(W->W->bool))
         ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
             (f:(W->bool)#(W->W->bool))
             ((True:form) <-> (False:form) --> (False:form))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         (f:(W->bool)#(W->W->bool))
         ==> (!(p:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  (f:(W->bool)#(W->W->bool))
                  (Not (p:form) <-> (p:form) --> (False:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         (f:(W->bool)#(W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  (f:(W->bool)#(W->W->bool))
                  ((p:form) && (q:form) <->
                   ((p:form) --> (q:form) --> (False:form)) -->
                   (False:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         (f:(W->bool)#(W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  (f:(W->bool)#(W->W->bool))
                  ((p:form) || (q:form) <->
                   Not (Not (p:form) && Not (q:form))))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         (f:(W->bool)#(W->W->bool))
         ==> (!(p:form) (q:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  (f:(W->bool)#(W->W->bool))
                  (Box ((p:form) --> (q:form)) -->
                   Box (p:form) -->
                   Box (q:form)))) /\
        ((TRANSNT:(W->bool)#(W->W->bool)->bool)
         (f:(W->bool)#(W->W->bool))
         ==> (!(p:form).
                  (holds_in:(W->bool)#(W->W->bool)->form->bool)
                  (f:(W->bool)#(W->W->bool))
                  (Box (Box (p:form) --> (p:form)) --> Box (p:form)))) [17]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (MESON [PAIR_SURJECTIVE]
     (parse_term "(!W:W->bool R:W->W->bool. P (W,R)) ==> (!f. P f)"))),16;
    ((TRANSNT:(W->bool)#(W->W->bool)->bool) (f:(W->bool)#(W->W->bool))
     ==> (!(p:form) (q:form).
              (holds_in:(W->bool)#(W->W->bool)->form->bool)
              (f:(W->bool)#(W->W->bool))
              ((p:form) --> (q:form) --> (p:form)))) /\
    ((TRANSNT:(W->bool)#(W->W->bool)->bool) (f:(W->bool)#(W->W->bool))
     ==> (!(p:form) (q:form) (r:form).
              (holds_in:(W->bool)#(W->W->bool)->form->bool)
              (f:(W->bool)#(W->W->bool))
              (((p:form) --> (q:form) --> (r:form)) -->
               ((p:form) --> (q:form)) -->
               (p:form) -->
               (r:form)))) /\
    ((TRANSNT:(W->bool)#(W->W->bool)->bool) (f:(W->bool)#(W->W->bool))
     ==> (!(p:form).
              (holds_in:(W->bool)#(W->W->bool)->form->bool)
              (f:(W->bool)#(W->W->bool))
              ((((p:form) --> (False:form)) --> (False:form)) -->
               (p:form)))) /\
    ((TRANSNT:(W->bool)#(W->W->bool)->bool) (f:(W->bool)#(W->W->bool))
     ==> (!(p:form) (q:form).
              (holds_in:(W->bool)#(W->W->bool)->form->bool)
              (f:(W->bool)#(W->W->bool))
              (((p:form) <-> (q:form)) --> (p:form) --> (q:form)))) /\
    ((TRANSNT:(W->bool)#(W->W->bool)->bool) (f:(W->bool)#(W->W->bool))
     ==> (!(p:form) (q:form).
              (holds_in:(W->bool)#(W->W->bool)->form->bool)
              (f:(W->bool)#(W->W->bool))
              (((p:form) <-> (q:form)) --> (q:form) --> (p:form)))) /\
    ((TRANSNT:(W->bool)#(W->W->bool)->bool) (f:(W->bool)#(W->W->bool))
     ==> (!(p:form) (q:form).
              (holds_in:(W->bool)#(W->W->bool)->form->bool)
              (f:(W->bool)#(W->W->bool))
              (((p:form) --> (q:form)) -->
               ((q:form) --> (p:form)) -->
               ((p:form) <-> (q:form))))) /\
    ((TRANSNT:(W->bool)#(W->W->bool)->bool) (f:(W->bool)#(W->W->bool))
     ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
         (f:(W->bool)#(W->W->bool))
         ((True:form) <-> (False:form) --> (False:form))) /\
    ((TRANSNT:(W->bool)#(W->W->bool)->bool) (f:(W->bool)#(W->W->bool))
     ==> (!(p:form).
              (holds_in:(W->bool)#(W->W->bool)->form->bool)
              (f:(W->bool)#(W->W->bool))
              (Not (p:form) <-> (p:form) --> (False:form)))) /\
    ((TRANSNT:(W->bool)#(W->W->bool)->bool) (f:(W->bool)#(W->W->bool))
     ==> (!(p:form) (q:form).
              (holds_in:(W->bool)#(W->W->bool)->form->bool)
              (f:(W->bool)#(W->W->bool))
              ((p:form) && (q:form) <->
               ((p:form) --> (q:form) --> (False:form)) -->
               (False:form)))) /\
    ((TRANSNT:(W->bool)#(W->W->bool)->bool) (f:(W->bool)#(W->W->bool))
     ==> (!(p:form) (q:form).
              (holds_in:(W->bool)#(W->W->bool)->form->bool)
              (f:(W->bool)#(W->W->bool))
              ((p:form) || (q:form) <->
               Not (Not (p:form) && Not (q:form))))) /\
    ((TRANSNT:(W->bool)#(W->W->bool)->bool) (f:(W->bool)#(W->W->bool))
     ==> (!(p:form) (q:form).
              (holds_in:(W->bool)#(W->W->bool)->form->bool)
              (f:(W->bool)#(W->W->bool))
              (Box ((p:form) --> (q:form)) -->
               Box (p:form) -->
               Box (q:form)))) /\
    ((TRANSNT:(W->bool)#(W->W->bool)->bool) (f:(W->bool)#(W->W->bool))
     ==> (!(p:form).
              (holds_in:(W->bool)#(W->W->bool)->form->bool)
              (f:(W->bool)#(W->W->bool))
              (Box (Box (p:form) --> (p:form)) --> Box (p:form)))) [18] by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC
  ((parse_term "f:(W->bool)#(W->W->bool)"),
    (parse_term "f:(W->bool)#(W->W->bool)"))),17;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),18;
  (!(p:form) (q:form) (f:(W->bool)#(W->W->bool)).
       (TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           ((p:form) --> (q:form) --> (p:form))) /\
  (!(p:form) (q:form) (r:form) (f:(W->bool)#(W->W->bool)).
       (TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           (((p:form) --> (q:form) --> (r:form)) -->
            ((p:form) --> (q:form)) -->
            (p:form) -->
            (r:form))) /\
  (!(p:form) (f:(W->bool)#(W->W->bool)).
       (TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           ((((p:form) --> (False:form)) --> (False:form)) -->
            (p:form))) /\
  (!(p:form) (q:form) (f:(W->bool)#(W->W->bool)).
       (TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           (((p:form) <-> (q:form)) --> (p:form) --> (q:form))) /\
  (!(p:form) (q:form) (f:(W->bool)#(W->W->bool)).
       (TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           (((p:form) <-> (q:form)) --> (q:form) --> (p:form))) /\
  (!(p:form) (q:form) (f:(W->bool)#(W->W->bool)).
       (TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           (((p:form) --> (q:form)) -->
            ((q:form) --> (p:form)) -->
            ((p:form) <-> (q:form)))) /\
  (!(f:(W->bool)#(W->W->bool)).
       (TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           ((True:form) <-> (False:form) --> (False:form))) /\
  (!(p:form) (f:(W->bool)#(W->W->bool)).
       (TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           (Not (p:form) <-> (p:form) --> (False:form))) /\
  (!(p:form) (q:form) (f:(W->bool)#(W->W->bool)).
       (TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           ((p:form) && (q:form) <->
            ((p:form) --> (q:form) --> (False:form)) --> (False:form))) /\
  (!(p:form) (q:form) (f:(W->bool)#(W->W->bool)).
       (TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           ((p:form) || (q:form) <->
            Not (Not (p:form) && Not (q:form)))) /\
  (!(p:form) (q:form) (f:(W->bool)#(W->W->bool)).
       (TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           (Box ((p:form) --> (q:form)) -->
            Box (p:form) -->
            Box (q:form))) /\
  (!(p:form) (f:(W->bool)#(W->W->bool)).
       (TRANSNT:(W->bool)#(W->W->bool)->bool)
       (f:(W->bool)#(W->W->bool))
       ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
           (f:(W->bool)#(W->W->bool))
           (Box (Box (p:form) --> (p:form)) --> Box (p:form))) [19]
    by MIZ3_HOL_BRANCHES [] 1 (FIX_TAC "f"),2;
  (!(p:form) (q:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |=
       (p:form) --> (q:form) --> (p:form)) /\
  (!(p:form) (q:form) (r:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |=
       ((p:form) --> (q:form) --> (r:form)) -->
       ((p:form) --> (q:form)) -->
       (p:form) -->
       (r:form)) /\
  (!(p:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |=
       (((p:form) --> (False:form)) --> (False:form)) --> (p:form)) /\
  (!(p:form) (q:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |=
       ((p:form) <-> (q:form)) --> (p:form) --> (q:form)) /\
  (!(p:form) (q:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |=
       ((p:form) <-> (q:form)) --> (q:form) --> (p:form)) /\
  (!(p:form) (q:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |=
       ((p:form) --> (q:form)) -->
       ((q:form) --> (p:form)) -->
       ((p:form) <-> (q:form))) /\
  (TRANSNT:(W->bool)#(W->W->bool)->bool) |=
  (True:form) <-> (False:form) --> (False:form) /\
  (!(p:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |=
       Not (p:form) <-> (p:form) --> (False:form)) /\
  (!(p:form) (q:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |=
       (p:form) && (q:form) <->
       ((p:form) --> (q:form) --> (False:form)) --> (False:form)) /\
  (!(p:form) (q:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |=
       (p:form) || (q:form) <-> Not (Not (p:form) && Not (q:form))) /\
  (!(p:form) (q:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |=
       Box ((p:form) --> (q:form)) --> Box (p:form) --> Box (q:form)) /\
  (!(p:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |=
       Box (Box (p:form) --> (p:form)) --> Box (p:form)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valid]),19;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GLaxiom_INDUCT),20;
|miz}));;

let GL_TRANSNT_VALID = Miz3_inline.prove
 (`!p. (|-- p) ==> TRANSNT:(W->bool)#(W->W->bool)->bool |= p`,
  ("@binding:GL/gl.ml:143:4:GL_TRANSNT_VALID:0", {miz|!(p:form).
    (|-- :form->bool) (p:form)
    ==> (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (p:form) [1]
proof
  (!(p:form) (q:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (p:form) --> (q:form) /\
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (p:form)
       ==> (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (q:form)) /\
  (!(p:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (p:form)
       ==> (TRANSNT:(W->bool)#(W->W->bool)->bool) |= Box (p:form)) [2]
    by MODAL_TAC;
  (!(p:form).
       (GLaxiom:form->bool) (p:form)
       ==> (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (p:form)) /\
  (!(p:form) (q:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (p:form) --> (q:form) /\
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (p:form)
       ==> (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (q:form)) /\
  (!(p:form).
       (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (p:form)
       ==> (TRANSNT:(W->bool)#(W->W->bool)->bool) |= Box (p:form)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GLAXIOMS_TRANSNT_VALID]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GLproves_INDUCT),3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proof of soundness w.r.t. ITF                                             *)
(* ------------------------------------------------------------------------- *)

let ITF = new_definition
  `ITF (W:W->bool,R:W->W->bool) <=>
   ~(W = {}) /\
   (!x y:W. R x y ==> x IN W /\ y IN W) /\
   FINITE W /\
   (!x. x IN W ==> ~R x x) /\
   (!x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z)`;;

let ITF_NT = Miz3_inline.prove
 (`!W R:W->W->bool. ITF(W,R) ==> TRANSNT(W,R)`,
  ("@binding:GL/gl.ml:160:4:ITF_NT:0", {miz|!(W:W->bool) (R:W->W->bool).
    (ITF:(W->bool)#(W->W->bool)->bool) ((W:W->bool),(R:W->W->bool))
    ==> (TRANSNT:(W->bool)#(W->W->bool)->bool)
        ((W:W->bool),(R:W->W->bool)) [1]
proof
  let W be W->bool;
  let R be W->W->bool;
  (!(x:W) (y:W) (z:W).
       (x:W) IN (W:W->bool) /\
       (y:W) IN (W:W->bool) /\
       (z:W) IN (W:W->bool) /\
       (R:W->W->bool) (x:W) (y:W) /\
       (R:W->W->bool) (y:W) (z:W)
       ==> (R:W->W->bool) (x:W) (z:W))
  ==> (!(x:W). (x:W) IN (W:W->bool) ==> ~(R:W->W->bool) (x:W) (x:W))
  ==> (FINITE:(W->bool)->bool) (W:W->bool)
  ==> (!(x:W) (y:W).
           (R:W->W->bool) (x:W) (y:W)
           ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool))
  ==> ~((W:W->bool) = {})
  ==> (TRANSNT:(W->bool)#(W->W->bool)->bool)
      ((W:W->bool),(R:W->W->bool)) [2]
  proof
    assume !(x:W) (y:W) (z:W).
               (x:W) IN (W:W->bool) /\
               (y:W) IN (W:W->bool) /\
               (z:W) IN (W:W->bool) /\
               (R:W->W->bool) (x:W) (y:W) /\
               (R:W->W->bool) (y:W) (z:W)
               ==> (R:W->W->bool) (x:W) (z:W) [3];
    assume !(x:W). (x:W) IN (W:W->bool) ==> ~(R:W->W->bool) (x:W) (x:W) [4];
    assume (FINITE:(W->bool)->bool) (W:W->bool) [5];
    assume !(x:W) (y:W).
               (R:W->W->bool) (x:W) (y:W)
               ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool) [6];
    assume ~((W:W->bool) = {}) [7];
    !(x:W). ~(\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (x:W) (x:W) [8]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [])),7,6,5,4,3;
    !(x:W) (y:W) (z:W).
        (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (x:W) (y:W) /\
        (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (y:W) (z:W)
        ==> (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (x:W) (z:W) [9]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [])),7,6,5,4,3;
    !(x:W).
        (FINITE:(W->bool)->bool)
        {(y:W) | (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (y:W) (x:W)} [10]
    proof
      let x be W;
      {(y:W) | (R:W->W->bool) (x:W) (y:W)} SUBSET (W:W->bool) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),7,6,5,4,3;
      (FINITE:(W->bool)->bool) (W:W->bool) /\
      {(y:W) | (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (y:W) (x:W)} SUBSET
      (W:W->bool) [12]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,6,5,4,3,11;
      ?(t:W->bool).
          (FINITE:(W->bool)->bool) (t:W->bool) /\
          {(y:W) | (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (y:W)
                   (x:W)} SUBSET
          (t:W->bool) [13]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "W:W->bool"))),7,6,5,4,3,12;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET)),7,6,5,4,3,13;
    (!(x:W) (y:W) (z:W).
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (x:W) (y:W) /\
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (y:W) (z:W)
         ==> (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (x:W) (z:W)) /\
    (!(x:W).
         (FINITE:(W->bool)->bool)
         {(y:W) | (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (y:W)
                  (x:W)}) [14]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC)),7,6,5,4,3,9,10;
    (!(x:W). ~(\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (x:W) (x:W)) /\
    (!(x:W) (y:W) (z:W).
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (x:W) (y:W) /\
         (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (y:W) (z:W)
         ==> (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (x:W) (z:W)) /\
    (!(x:W).
         (FINITE:(W->bool)->bool)
         {(y:W) | (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) (y:W)
                  (x:W)}) [15]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC)),7,6,5,4,3,8,14;
    (WF:(W->W->bool)->bool) (\(x:W) (y:W). (R:W->W->bool) (y:W) (x:W)) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WF_FINITE),7,6,5,4,3,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [TRANSNT]),7,6,5,4,3,16;
  ~((W:W->bool) = {}) /\
  (!(x:W) (y:W).
       (R:W->W->bool) (x:W) (y:W)
       ==> (x:W) IN (W:W->bool) /\ (y:W) IN (W:W->bool)) /\
  (FINITE:(W->bool)->bool) (W:W->bool) /\
  (!(x:W). (x:W) IN (W:W->bool) ==> ~(R:W->W->bool) (x:W) (x:W)) /\
  (!(x:W) (y:W) (z:W).
       (x:W) IN (W:W->bool) /\
       (y:W) IN (W:W->bool) /\
       (z:W) IN (W:W->bool) /\
       (R:W->W->bool) (x:W) (y:W) /\
       (R:W->W->bool) (y:W) (z:W)
       ==> (R:W->W->bool) (x:W) (z:W))
  ==> (TRANSNT:(W->bool)#(W->W->bool)->bool)
      ((W:W->bool),(R:W->W->bool)) [17]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ITF]),17;
|miz}));;

let GL_ITF_VALID = Miz3_inline.prove
 (`!p. |-- p ==> ITF:(W->bool)#(W->W->bool)->bool |= p`,
  ("@binding:GL/gl.ml:169:4:GL_ITF_VALID:0", {miz|!(p:form).
    (|-- :form->bool) (p:form)
    ==> (ITF:(W->bool)#(W->W->bool)->bool) |= (p:form) [1]
proof
  let p be form;
  (|-- :form->bool) (p:form)
  ==> (ITF:(W->bool)#(W->W->bool)->bool) |= (p:form) [2]
  proof
    assume (|-- :form->bool) (p:form) [3];
    (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (p:form) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [GL_TRANSNT_VALID]),3;
    (!(p1:W->bool) (p2:W->W->bool).
         (TRANSNT:(W->bool)#(W->W->bool)->bool)
         ((p1:W->bool),(p2:W->W->bool))
         ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
             ((p1:W->bool),(p2:W->W->bool))
             (p:form))
    ==> (!(p1:W->bool) (p2:W->W->bool).
             (ITF:(W->bool)#(W->W->bool)->bool)
             ((p1:W->bool),(p2:W->W->bool))
             ==> (holds_in:(W->bool)#(W->W->bool)->form->bool)
                 ((p1:W->bool),(p2:W->W->bool))
                 (p:form)) [5]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [ITF_NT]),3;
    (TRANSNT:(W->bool)#(W->W->bool)->bool) |= (p:form)
    ==> (ITF:(W->bool)#(W->W->bool)->bool) |= (p:form) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [valid; FORALL_PAIR_THM]),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "TRANSNT:(W->bool)#(W->W->bool)->bool |= p") MP_TAC),3,4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let GL_consistent = Miz3_inline.prove
 (`~ |-- False`,
  ("@binding:GL/gl.ml:176:4:GL_consistent:0", {miz|~(|-- :form->bool) (False:form) [1]
proof
  ~(!(w:num). ~((w:num) = 0)) [2] by MESON_TAC [];
  ~(~({0} = {}) /\
    (!(x:num) (y:num).
         (\(x:num) (y:num). (F:bool)) (x:num) (y:num)
         ==> (x:num) IN {0} /\ (y:num) IN {0}) /\
    (FINITE:(num->bool)->bool) {0} /\
    (!(x:num).
         (x:num) IN {0}
         ==> ~(\(x:num) (y:num). (F:bool)) (x:num) (x:num)) /\
    (!(x:num) (y:num) (z:num).
         (x:num) IN {0} /\
         (y:num) IN {0} /\
         (z:num) IN {0} /\
         (\(x:num) (y:num). (F:bool)) (x:num) (y:num) /\
         (\(x:num) (y:num). (F:bool)) (y:num) (z:num)
         ==> (\(x:num) (y:num). (F:bool)) (x:num) (z:num))
    ==> (!(w:num). ~((w:num) IN {0}))) [3]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_INSERT_EMPTY; FINITE_SING; IN_SING])),2;
  ?(p1:num->bool) (p2:num->num->bool).
      ~(~((p1:num->bool) = {}) /\
        (!(x:num) (y:num).
             (p2:num->num->bool) (x:num) (y:num)
             ==> (x:num) IN (p1:num->bool) /\ (y:num) IN (p1:num->bool)) /\
        (FINITE:(num->bool)->bool) (p1:num->bool) /\
        (!(x:num).
             (x:num) IN (p1:num->bool)
             ==> ~(p2:num->num->bool) (x:num) (x:num)) /\
        (!(x:num) (y:num) (z:num).
             (x:num) IN (p1:num->bool) /\
             (y:num) IN (p1:num->bool) /\
             (z:num) IN (p1:num->bool) /\
             (p2:num->num->bool) (x:num) (y:num) /\
             (p2:num->num->bool) (y:num) (z:num)
             ==> (p2:num->num->bool) (x:num) (z:num))
        ==> (!(w:num). ~((w:num) IN (p1:num->bool)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY EXISTS_TAC [parse_term "{0}"; parse_term "\\x:num y:num. F"]),3;
  (ITF:(num->bool)#(num->num->bool)->bool) |= (False:form) ==> (F:bool) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valid; holds; holds_in; FORALL_PAIR_THM; ITF; NOT_FORALL_THM]),4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REFUTE_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INST_TYPE [((parse_type "num"), (parse_type "W"))] GL_ITF_VALID)))),5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some purely propositional schemas and derived rules.                      *)
(* ------------------------------------------------------------------------- *)

let GL_iff_imp1 = Miz3_inline.prove
 (`!p q. |-- (p <-> q) ==> |-- (p --> q)`,
  ("@binding:GL/gl.ml:188:4:GL_iff_imp1:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) <-> (q:form))
    ==> (|-- :form->bool) ((p:form) --> (q:form)) [1] by MESON_TAC [GL_modusponens; GL_axiom_iffimp1];
|miz}));;

let GL_iff_imp2 = Miz3_inline.prove
 (`!p q. |-- (p <-> q) ==> |-- (q --> p)`,
  ("@binding:GL/gl.ml:192:4:GL_iff_imp2:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) <-> (q:form))
    ==> (|-- :form->bool) ((q:form) --> (p:form)) [1] by MESON_TAC [GL_modusponens; GL_axiom_iffimp2];
|miz}));;

let GL_imp_antisym = Miz3_inline.prove
 (`!p q. |-- (p --> q) /\ |-- (q --> p) ==> |-- (p <-> q)`,
  ("@binding:GL/gl.ml:196:4:GL_imp_antisym:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) --> (q:form)) /\
    (|-- :form->bool) ((q:form) --> (p:form))
    ==> (|-- :form->bool) ((p:form) <-> (q:form)) [1] by MESON_TAC [GL_modusponens; GL_axiom_impiff];
|miz}));;

let GL_add_assum = Miz3_inline.prove
 (`!p q. |-- q ==> |-- (p --> q)`,
  ("@binding:GL/gl.ml:200:4:GL_add_assum:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) (q:form)
    ==> (|-- :form->bool) ((p:form) --> (q:form)) [1] by MESON_TAC [GL_modusponens; GL_axiom_addimp];
|miz}));;

let GL_imp_refl_th = Miz3_inline.prove
 (`!p. |-- (p --> p)`,
  ("@binding:GL/gl.ml:204:4:GL_imp_refl_th:0", {miz|!(p:form). (|-- :form->bool) ((p:form) --> (p:form)) [1] by MESON_TAC [GL_modusponens; GL_axiom_distribimp; GL_axiom_addimp];
|miz}));;

let GL_imp_add_assum = Miz3_inline.prove
 (`!p q r. |-- (q --> r) ==> |-- ((p --> q) --> (p --> r))`,
  ("@binding:GL/gl.ml:208:4:GL_imp_add_assum:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((q:form) --> (r:form))
    ==> (|-- :form->bool)
        (((p:form) --> (q:form)) --> (p:form) --> (r:form)) [1] by MESON_TAC [GL_modusponens; GL_axiom_distribimp; GL_add_assum];
|miz}));;

let GL_imp_unduplicate = Miz3_inline.prove
 (`!p q. |-- (p --> p --> q) ==> |-- (p --> q)`,
  ("@binding:GL/gl.ml:212:4:GL_imp_unduplicate:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) --> (p:form) --> (q:form))
    ==> (|-- :form->bool) ((p:form) --> (q:form)) [1] by MESON_TAC [GL_modusponens; GL_axiom_distribimp; GL_imp_refl_th];
|miz}));;

let GL_imp_trans = Miz3_inline.prove
 (`!p q. |-- (p --> q) /\ |-- (q --> r) ==> |-- (p --> r)`,
  ("@binding:GL/gl.ml:216:4:GL_imp_trans:0", {miz|parameter r be form;
!(p:form) (q:form).
    (|-- :form->bool) ((p:form) --> (q:form)) /\
    (|-- :form->bool) ((q:form) --> (r:form))
    ==> (|-- :form->bool) ((p:form) --> (r:form)) [1] by MESON_TAC [GL_modusponens; GL_imp_add_assum];
|miz}));;

let GL_imp_swap = Miz3_inline.prove
 (`!p q r. |-- (p --> q --> r) ==> |-- (q --> p --> r)`,
  ("@binding:GL/gl.ml:220:4:GL_imp_swap:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) --> (q:form) --> (r:form))
    ==> (|-- :form->bool) ((q:form) --> (p:form) --> (r:form)) [1] by MESON_TAC
  [GL_imp_trans; GL_axiom_addimp; GL_modusponens; GL_axiom_distribimp];
|miz}));;

let GL_imp_trans_chain_2 = Miz3_inline.prove
 (`!p q1 q2 r. |-- (p --> q1) /\ |-- (p --> q2) /\ |-- (q1 --> q2 --> r)
               ==> |-- (p --> r)`,
  ("@binding:GL/gl.ml:225:4:GL_imp_trans_chain_2:0", {miz|!(p:form) (q1:form) (q2:form) (r:form).
    (|-- :form->bool) ((p:form) --> (q1:form)) /\
    (|-- :form->bool) ((p:form) --> (q2:form)) /\
    (|-- :form->bool) ((q1:form) --> (q2:form) --> (r:form))
    ==> (|-- :form->bool) ((p:form) --> (r:form)) [1] by ASM_MESON_TAC [GL_imp_trans; GL_imp_swap; GL_imp_unduplicate];
|miz}));;

let GL_imp_trans_th = Miz3_inline.prove
 (`!p q r. |-- ((q --> r) --> (p --> q) --> (p --> r))`,
  ("@binding:GL/gl.ml:230:4:GL_imp_trans_th:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool)
    (((q:form) --> (r:form)) -->
     ((p:form) --> (q:form)) -->
     (p:form) -->
     (r:form)) [1] by MESON_TAC [GL_imp_trans; GL_axiom_addimp; GL_axiom_distribimp];
|miz}));;

let GLimp_add_concl = Miz3_inline.prove
 (`!p q r. |-- (p --> q) ==> |-- ((q --> r) --> (p --> r))`,
  ("@binding:GL/gl.ml:234:4:GLimp_add_concl:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) --> (q:form))
    ==> (|-- :form->bool)
        (((q:form) --> (r:form)) --> (p:form) --> (r:form)) [1] by MESON_TAC [GL_modusponens; GL_imp_swap; GL_imp_trans_th];
|miz}));;

let GL_imp_trans2 = Miz3_inline.prove
 (`!p q r s. |-- (p --> q --> r) /\ |-- (r --> s) ==> |-- (p --> q --> s)`,
  ("@binding:GL/gl.ml:238:4:GL_imp_trans2:0", {miz|!(p:form) (q:form) (r:form) (s:form).
    (|-- :form->bool) ((p:form) --> (q:form) --> (r:form)) /\
    (|-- :form->bool) ((r:form) --> (s:form))
    ==> (|-- :form->bool) ((p:form) --> (q:form) --> (s:form)) [1] by MESON_TAC [GL_imp_add_assum; GL_modusponens; GL_imp_trans_th];
|miz}));;

let GL_imp_swap_th = Miz3_inline.prove
 (`!p q r. |-- ((p --> q --> r) --> (q --> p --> r))`,
  ("@binding:GL/gl.ml:242:4:GL_imp_swap_th:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool)
    (((p:form) --> (q:form) --> (r:form)) -->
     (q:form) -->
     (p:form) -->
     (r:form)) [1] by MESON_TAC
  [GL_imp_trans; GL_axiom_distribimp; GLimp_add_concl; GL_axiom_addimp];
|miz}));;

let GL_contrapos = Miz3_inline.prove
 (`!p q. |-- (p --> q) ==> |-- (Not q --> Not p)`,
  ("@binding:GL/gl.ml:247:4:GL_contrapos:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) --> (q:form))
    ==> (|-- :form->bool) (Not (q:form) --> Not (p:form)) [1] by MESON_TAC
  [GL_imp_trans; GL_iff_imp1; GL_axiom_not; GLimp_add_concl; GL_iff_imp2];
|miz}));;

let GL_imp_truefalse_th = Miz3_inline.prove
 (`!p q. |-- ((q --> False) --> p --> (p --> q) --> False)`,
  ("@binding:GL/gl.ml:252:4:GL_imp_truefalse_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (((q:form) --> (False:form)) -->
     (p:form) -->
     ((p:form) --> (q:form)) -->
     (False:form)) [1] by MESON_TAC [GL_imp_trans; GL_imp_trans_th; GL_imp_swap_th];
|miz}));;

let GL_imp_insert = Miz3_inline.prove
 (`!p q r. |-- (p --> r) ==> |-- (p --> q --> r)`,
  ("@binding:GL/gl.ml:256:4:GL_imp_insert:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) --> (r:form))
    ==> (|-- :form->bool) ((p:form) --> (q:form) --> (r:form)) [1] by MESON_TAC [GL_imp_trans; GL_axiom_addimp];
|miz}));;

let GL_imp_mono_th = Miz3_inline.prove
 (`|-- ((p' --> p) --> (q --> q') --> (p --> q) --> (p' --> q'))`,
  ("@binding:GL/gl.ml:260:4:GL_imp_mono_th:0", {miz|parameter p q p' q' be form;
(|-- :form->bool)
(((p':form) --> (p:form)) -->
 ((q:form) --> (q':form)) -->
 ((p:form) --> (q:form)) -->
 (p':form) -->
 (q':form)) [1] by MESON_TAC [GL_imp_trans; GL_imp_swap; GL_imp_trans_th];
|miz}));;

let GL_ex_falso_th = Miz3_inline.prove
 (`!p. |-- (False --> p)`,
  ("@binding:GL/gl.ml:264:4:GL_ex_falso_th:0", {miz|!(p:form). (|-- :form->bool) ((False:form) --> (p:form)) [1] by MESON_TAC [GL_imp_trans; GL_axiom_addimp; GL_axiom_doubleneg];
|miz}));;

let GL_ex_falso = Miz3_inline.prove
 (`!p. |-- False ==> |-- p`,
  ("@binding:GL/gl.ml:268:4:GL_ex_falso:0", {miz|!(p:form).
    (|-- :form->bool) (False:form) ==> (|-- :form->bool) (p:form) [1] by MESON_TAC [GL_ex_falso_th; GL_modusponens];
|miz}));;

let GL_imp_contr_th = Miz3_inline.prove
 (`!p q. |-- ((p --> False) --> (p --> q))`,
  ("@binding:GL/gl.ml:272:4:GL_imp_contr_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (((p:form) --> (False:form)) --> (p:form) --> (q:form)) [1] by MESON_TAC [GL_imp_add_assum; GL_ex_falso_th];
|miz}));;

let GL_contrad = Miz3_inline.prove
 (`!p. |-- ((p --> False) --> p) ==> |-- p`,
  ("@binding:GL/gl.ml:276:4:GL_contrad:0", {miz|!(p:form).
    (|-- :form->bool) (((p:form) --> (False:form)) --> (p:form))
    ==> (|-- :form->bool) (p:form) [1] by MESON_TAC
  [GL_modusponens; GL_axiom_distribimp; GL_imp_refl_th; GL_axiom_doubleneg];
|miz}));;

let GL_bool_cases = Miz3_inline.prove
 (`!p q. |-- (p --> q) /\ |-- ((p --> False) --> q) ==> |-- q`,
  ("@binding:GL/gl.ml:281:4:GL_bool_cases:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) --> (q:form)) /\
    (|-- :form->bool) (((p:form) --> (False:form)) --> (q:form))
    ==> (|-- :form->bool) (q:form) [1] by MESON_TAC [GL_contrad; GL_imp_trans; GLimp_add_concl];
|miz}));;

let GL_imp_false_rule = Miz3_inline.prove
 (`!p q r. |-- ((q --> False) --> p --> r)
           ==> |-- (((p --> q) --> False) --> r)`,
  ("@binding:GL/gl.ml:285:4:GL_imp_false_rule:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool)
    (((q:form) --> (False:form)) --> (p:form) --> (r:form))
    ==> (|-- :form->bool)
        ((((p:form) --> (q:form)) --> (False:form)) --> (r:form)) [1] by MESON_TAC
  [GLimp_add_concl;
  GL_imp_add_assum;
  GL_ex_falso_th;
  GL_axiom_addimp;
  GL_imp_swap;
  GL_imp_trans;
  GL_axiom_doubleneg;
  GL_imp_unduplicate];
|miz}));;

let GL_imp_true_rule = Miz3_inline.prove
 (`!p q r. |-- ((p --> False) --> r) /\ |-- (q --> r)
           ==> |-- ((p --> q) --> r)`,
  ("@binding:GL/gl.ml:292:4:GL_imp_true_rule:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) (((p:form) --> (False:form)) --> (r:form)) /\
    (|-- :form->bool) ((q:form) --> (r:form))
    ==> (|-- :form->bool) (((p:form) --> (q:form)) --> (r:form)) [1] by MESON_TAC
  [GL_imp_insert;
  GL_imp_swap;
  GL_modusponens;
  GL_imp_trans_th;
  GL_bool_cases];
|miz}));;

let GL_truth_th = Miz3_inline.prove
 (`|-- True`,
  ("@binding:GL/gl.ml:298:4:GL_truth_th:0", {miz|(|-- :form->bool) (True:form) [1] by MESON_TAC [GL_modusponens; GL_axiom_true; GL_imp_refl_th; GL_iff_imp2];
|miz}));;

let GL_and_left_th = Miz3_inline.prove
 (`!p q. |-- (p && q --> p)`,
  ("@binding:GL/gl.ml:302:4:GL_and_left_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) && (q:form) --> (p:form)) [1] by MESON_TAC
  [GL_imp_add_assum;
  GL_axiom_addimp;
  GL_imp_trans;
  GLimp_add_concl;
  GL_axiom_doubleneg;
  GL_imp_trans;
  GL_iff_imp1;
  GL_axiom_and];
|miz}));;

let GL_and_right_th = Miz3_inline.prove
 (`!p q. |-- (p && q --> q)`,
  ("@binding:GL/gl.ml:307:4:GL_and_right_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) && (q:form) --> (q:form)) [1] by MESON_TAC
  [GL_axiom_addimp;
  GL_imp_trans;
  GLimp_add_concl;
  GL_axiom_doubleneg;
  GL_iff_imp1;
  GL_axiom_and];
|miz}));;

let GL_and_pair_th = Miz3_inline.prove
 (`!p q. |-- (p --> q --> p && q)`,
  ("@binding:GL/gl.ml:312:4:GL_and_pair_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) --> (q:form) --> (p:form) && (q:form)) [1] by MESON_TAC
  [GL_iff_imp2;
  GL_axiom_and;
  GL_imp_swap_th;
  GL_imp_add_assum;
  GL_imp_trans2;
  GL_modusponens;
  GL_imp_swap;
  GL_imp_refl_th];
|miz}));;

let GL_and = Miz3_inline.prove
 (`!p q. |-- (p && q) <=> |-- p /\ |-- q`,
  ("@binding:GL/gl.ml:317:4:GL_and:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) && (q:form)) =
    ((|-- :form->bool) (p:form) /\ (|-- :form->bool) (q:form)) [1] by MESON_TAC [GL_and_left_th; GL_and_right_th; GL_and_pair_th; GL_modusponens];
|miz}));;

let GL_and_elim = Miz3_inline.prove
 (`!p q r. |-- (r --> p && q) ==> |-- (r --> q)  /\ |-- (r --> p)`,
  ("@binding:GL/gl.ml:321:4:GL_and_elim:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((r:form) --> (p:form) && (q:form))
    ==> (|-- :form->bool) ((r:form) --> (q:form)) /\
        (|-- :form->bool) ((r:form) --> (p:form)) [1] by MESON_TAC [GL_and_left_th; GL_and_right_th; GL_imp_trans];
|miz}));;

let GL_shunt = Miz3_inline.prove
 (`!p q r. |-- (p && q --> r) ==> |-- (p --> q --> r)`,
  ("@binding:GL/gl.ml:325:4:GL_shunt:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) && (q:form) --> (r:form))
    ==> (|-- :form->bool) ((p:form) --> (q:form) --> (r:form)) [1] by MESON_TAC [GL_modusponens; GL_imp_add_assum; GL_and_pair_th];
|miz}));;

let GL_ante_conj = Miz3_inline.prove
 (`!p q r. |-- (p --> q --> r) ==> |-- (p && q --> r)`,
  ("@binding:GL/gl.ml:329:4:GL_ante_conj:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) --> (q:form) --> (r:form))
    ==> (|-- :form->bool) ((p:form) && (q:form) --> (r:form)) [1] by MESON_TAC [GL_imp_trans_chain_2; GL_and_left_th; GL_and_right_th];
|miz}));;

let GL_modusponens_th = Miz3_inline.prove
 (`!p q. |-- ((p --> q) && p --> q)`,
  ("@binding:GL/gl.ml:333:4:GL_modusponens_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (((p:form) --> (q:form)) && (p:form) --> (q:form)) [1] by MESON_TAC [GL_imp_refl_th; GL_ante_conj];
|miz}));;

let GL_not_not_false_th = Miz3_inline.prove
 (`!p. |-- ((p --> False) --> False <-> p)`,
  ("@binding:GL/gl.ml:337:4:GL_not_not_false_th:0", {miz|!(p:form).
    (|-- :form->bool)
    (((p:form) --> (False:form)) --> (False:form) <-> (p:form)) [1] by MESON_TAC [GL_imp_antisym; GL_axiom_doubleneg; GL_imp_swap; GL_imp_refl_th];
|miz}));;

let GL_iff_sym = Miz3_inline.prove
 (`!p q. |-- (p <-> q) <=> |-- (q <-> p)`,
  ("@binding:GL/gl.ml:341:4:GL_iff_sym:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) <-> (q:form)) =
    (|-- :form->bool) ((q:form) <-> (p:form)) [1] by MESON_TAC [GL_iff_imp1; GL_iff_imp2; GL_imp_antisym];
|miz}));;

let GL_iff_trans = Miz3_inline.prove
 (`!p q r. |-- (p <-> q) /\ |-- (q <-> r) ==> |-- (p <-> r)`,
  ("@binding:GL/gl.ml:345:4:GL_iff_trans:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) <-> (q:form)) /\
    (|-- :form->bool) ((q:form) <-> (r:form))
    ==> (|-- :form->bool) ((p:form) <-> (r:form)) [1] by MESON_TAC [GL_iff_imp1; GL_iff_imp2; GL_imp_trans; GL_imp_antisym];
|miz}));;

let GL_not_not_th = Miz3_inline.prove
 (`!p. |-- (Not (Not p) <-> p)`,
  ("@binding:GL/gl.ml:349:4:GL_not_not_th:0", {miz|!(p:form). (|-- :form->bool) (Not Not (p:form) <-> (p:form)) [1] by MESON_TAC
  [GL_iff_trans;
  GL_not_not_false_th;
  GL_axiom_not;
  GL_imp_antisym;
  GLimp_add_concl;
  GL_iff_imp1;
  GL_iff_imp2];
|miz}));;

let GL_contrapos_eq = Miz3_inline.prove
 (`!p q. |-- (Not p --> Not q) <=> |-- (q --> p)`,
  ("@binding:GL/gl.ml:354:4:GL_contrapos_eq:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) (Not (p:form) --> Not (q:form)) =
    (|-- :form->bool) ((q:form) --> (p:form)) [1] by MESON_TAC
  [GL_contrapos; GL_not_not_th; GL_iff_imp1; GL_iff_imp2; GL_imp_trans];
|miz}));;

let GL_or_left_th = Miz3_inline.prove
 (`!p q. |-- (q --> p || q)`,
  ("@binding:GL/gl.ml:359:4:GL_or_left_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((q:form) --> (p:form) || (q:form)) [1] by MESON_TAC
  [GL_imp_trans;
  GL_not_not_th;
  GL_iff_imp2;
  GL_and_right_th;
  GL_contrapos;
  GL_axiom_or];
|miz}));;

let GL_or_right_th = Miz3_inline.prove
 (`!p q. |-- (p --> p || q)`,
  ("@binding:GL/gl.ml:364:4:GL_or_right_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) --> (p:form) || (q:form)) [1] by MESON_TAC
  [GL_imp_trans;
  GL_not_not_th;
  GL_iff_imp2;
  GL_and_left_th;
  GL_contrapos;
  GL_axiom_or];
|miz}));;

let GL_ante_disj = Miz3_inline.prove
 (`!p q r. |-- (p --> r) /\ |-- (q --> r)
             ==> |-- (p || q --> r)`,
  ("@binding:GL/gl.ml:369:4:GL_ante_disj:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) --> (r:form)) /\
    (|-- :form->bool) ((q:form) --> (r:form))
    ==> (|-- :form->bool) ((p:form) || (q:form) --> (r:form)) [1]
proof
  let p q r be form;
  (|-- :form->bool) (Not (r:form) --> Not (p:form)) /\
  (|-- :form->bool) (Not (r:form) --> Not (q:form))
  ==> (|-- :form->bool) (Not (r:form) --> Not ((p:form) || (q:form))) [2] by MESON_TAC
  [GL_imp_trans;
  GL_imp_trans_chain_2;
  GL_and_pair_th;
  GL_contrapos_eq;
  GL_not_not_th;
  GL_axiom_or;
  GL_iff_imp1;
  GL_iff_imp2;
  GL_imp_trans];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM GL_contrapos_eq]),2;
|miz}));;

let GL_iff_def_th = Miz3_inline.prove
 (`!p q. |-- ((p <-> q) <-> (p --> q) && (q --> p))`,
  ("@binding:GL/gl.ml:377:4:GL_iff_def_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (((p:form) <-> (q:form)) <->
     ((p:form) --> (q:form)) && ((q:form) --> (p:form))) [1] by MESON_TAC
  [GL_imp_antisym;
  GL_imp_trans_chain_2;
  GL_axiom_iffimp1;
  GL_axiom_iffimp2;
  GL_and_pair_th;
  GL_axiom_impiff;
  GL_imp_trans_chain_2;
  GL_and_left_th;
  GL_and_right_th];
|miz}));;

let GL_iff_refl_th = Miz3_inline.prove
 (`!p. |-- (p <-> p)`,
  ("@binding:GL/gl.ml:383:4:GL_iff_refl_th:0", {miz|!(p:form). (|-- :form->bool) ((p:form) <-> (p:form)) [1] by MESON_TAC [GL_imp_antisym; GL_imp_refl_th];
|miz}));;

let GL_imp_box = Miz3_inline.prove
 (`!p q. |-- (p --> q) ==> |-- (Box p --> Box q)`,
  ("@binding:GL/gl.ml:387:4:GL_imp_box:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) --> (q:form))
    ==> (|-- :form->bool) (Box (p:form) --> Box (q:form)) [1] by MESON_TAC [GL_modusponens; GL_necessitation; GL_axiom_boximp];
|miz}));;

let GL_box_moduspones = Miz3_inline.prove
 (`!p q. |-- (p --> q) /\ |-- (Box p) ==> |-- (Box q)`,
  ("@binding:GL/gl.ml:391:4:GL_box_moduspones:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) --> (q:form)) /\
    (|-- :form->bool) (Box (p:form))
    ==> (|-- :form->bool) (Box (q:form)) [1] by MESON_TAC [GL_imp_box; GL_modusponens];
|miz}));;

let GL_box_and = Miz3_inline.prove
 (`!p q. |-- (Box(p && q)) ==> |-- (Box p && Box q)`,
 ("@binding:GL/gl.ml:395:4:GL_box_and:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) (Box ((p:form) && (q:form)))
    ==> (|-- :form->bool) (Box (p:form) && Box (q:form)) [1] by MESON_TAC
  [GL_and_left_th; GL_and_right_th; GL_imp_box; GL_box_moduspones; GL_and];
|miz}));;

 let GL_box_and_inv = Miz3_inline.prove
  (`!p q. |-- (Box p && Box q) ==> |-- (Box (p && q))`,
  ("@binding:GL/gl.ml:400:5:GL_box_and_inv:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) (Box (p:form) && Box (q:form))
    ==> (|-- :form->bool) (Box ((p:form) && (q:form))) [1] by MESON_TAC
  [GL_and_pair_th;
  GL_imp_box;
  GL_axiom_boximp;
  GL_imp_trans;
  GL_ante_conj;
  GL_modusponens];
|miz}));;

let GL_and_comm = Miz3_inline.prove
 (`!p q . |-- (p && q) <=> |-- (q && p)`,
 ("@binding:GL/gl.ml:405:4:GL_and_comm:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) && (q:form)) =
    (|-- :form->bool) ((q:form) && (p:form)) [1] by MESON_TAC [GL_and];
|miz}));;

let GL_and_assoc = Miz3_inline.prove
 (`!p q r. |-- ((p && q) && r) <=> |-- (p && (q && r))`,
 ("@binding:GL/gl.ml:409:4:GL_and_assoc:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) (((p:form) && (q:form)) && (r:form)) =
    (|-- :form->bool) ((p:form) && (q:form) && (r:form)) [1] by MESON_TAC [GL_and];
|miz}));;

let GL_disj_imp = Miz3_inline.prove
 (`!p q r. |-- (p || q --> r) <=> |-- (p --> r) /\ |-- (q --> r)`,
  ("@binding:GL/gl.ml:413:4:GL_disj_imp:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) || (q:form) --> (r:form)) =
    ((|-- :form->bool) ((p:form) --> (r:form)) /\
     (|-- :form->bool) ((q:form) --> (r:form))) [1] by MESON_TAC [GL_ante_disj; GL_or_right_th; GL_or_left_th; GL_imp_trans];
|miz}));;

let GL_or_elim = Miz3_inline.prove
 (`!p q r. |-- (p || q) /\ |-- (p --> r) /\ |-- (q --> r) ==> |-- r`,
  ("@binding:GL/gl.ml:417:4:GL_or_elim:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) || (q:form)) /\
    (|-- :form->bool) ((p:form) --> (r:form)) /\
    (|-- :form->bool) ((q:form) --> (r:form))
    ==> (|-- :form->bool) (r:form) [1] by MESON_TAC [GL_disj_imp; GL_modusponens];
|miz}));;

let GL_or_comm = Miz3_inline.prove
 (`!p q . |-- (p || q) <=> |-- (q || p)`,
  ("@binding:GL/gl.ml:421:4:GL_or_comm:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) || (q:form)) =
    (|-- :form->bool) ((q:form) || (p:form)) [1] by MESON_TAC [GL_or_right_th; GL_or_left_th; GL_modusponens; GL_disj_imp];
|miz}));;

let GL_or_assoc = Miz3_inline.prove
 (`!p q r. |-- ((p || q) || r) <=> |-- (p || (q || r))`,
  ("@binding:GL/gl.ml:425:4:GL_or_assoc:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) (((p:form) || (q:form)) || (r:form)) =
    (|-- :form->bool) ((p:form) || (q:form) || (r:form)) [1] by MESON_TAC [GL_or_right_th; GL_or_left_th; GL_modusponens; GL_disj_imp];
|miz}));;

let GL_or_intror = Miz3_inline.prove
 (`!p q. |-- q ==> |-- (p || q)`,
  ("@binding:GL/gl.ml:429:4:GL_or_intror:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) (q:form)
    ==> (|-- :form->bool) ((p:form) || (q:form)) [1] by MESON_TAC [GL_or_left_th; GL_modusponens];
|miz}));;

let GL_or_introl = Miz3_inline.prove
 (`!p q. |-- p ==> |-- (p || q)`,
  ("@binding:GL/gl.ml:433:4:GL_or_introl:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) (p:form)
    ==> (|-- :form->bool) ((p:form) || (q:form)) [1] by MESON_TAC [GL_or_right_th; GL_modusponens];
|miz}));;

let GL_or_transl = Miz3_inline.prove
 (`!p q r. |-- (p --> q) ==> |-- (p --> q || r)`,
  ("@binding:GL/gl.ml:437:4:GL_or_transl:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) --> (q:form))
    ==> (|-- :form->bool) ((p:form) --> (q:form) || (r:form)) [1] by MESON_TAC [GL_or_right_th; GL_imp_trans];
|miz}));;

let GL_or_transr = Miz3_inline.prove
 (`!p q r. |-- (p --> r) ==> |-- (p --> q || r)`,
  ("@binding:GL/gl.ml:441:4:GL_or_transr:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) --> (r:form))
    ==> (|-- :form->bool) ((p:form) --> (q:form) || (r:form)) [1] by MESON_TAC [GL_or_left_th; GL_imp_trans];
|miz}));;

let GL_frege = Miz3_inline.prove
 (`!p q r. |-- (p --> q --> r) /\ |-- (p --> q) ==> |-- (p --> r)`,
  ("@binding:GL/gl.ml:445:4:GL_frege:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) --> (q:form) --> (r:form)) /\
    (|-- :form->bool) ((p:form) --> (q:form))
    ==> (|-- :form->bool) ((p:form) --> (r:form)) [1] by MESON_TAC [GL_axiom_distribimp; GL_modusponens; GL_shunt; GL_ante_conj];
|miz}));;

let GL_and_intro = Miz3_inline.prove
(`!p q r. |-- (p --> q) /\ |-- (p --> r) ==> |-- (p --> q && r)`,
 ("@binding:GL/gl.ml:449:4:GL_and_intro:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) --> (q:form)) /\
    (|-- :form->bool) ((p:form) --> (r:form))
    ==> (|-- :form->bool) ((p:form) --> (q:form) && (r:form)) [1] by MESON_TAC [GL_and_pair_th; GL_imp_trans_chain_2];
|miz}));;

let GL_not_def = Miz3_inline.prove
 (`!p. |-- (Not p) <=> |-- (p --> False)`,
   ("@binding:GL/gl.ml:453:4:GL_not_def:0", {miz|!(p:form).
    (|-- :form->bool) (Not (p:form)) =
    (|-- :form->bool) ((p:form) --> (False:form)) [1] by MESON_TAC [GL_axiom_not; GL_modusponens; GL_iff_imp1; GL_iff_imp2];
|miz}));;

let GL_NC = Miz3_inline.prove
 (`!p. |-- (p  && Not p) <=> |-- False`,
  ("@binding:GL/gl.ml:457:4:GL_NC:0", {miz|!(p:form).
    (|-- :form->bool) ((p:form) && Not (p:form)) =
    (|-- :form->bool) (False:form) [1] by MESON_TAC [GL_not_def; GL_modusponens; GL_and; GL_ex_falso];
|miz}));;

  let GL_nc_th = Miz3_inline.prove
   (`!p. |-- (p && Not p --> False)`,
    ("@binding:GL/gl.ml:461:6:GL_nc_th:0", {miz|!(p:form).
    (|-- :form->bool) ((p:form) && Not (p:form) --> (False:form)) [1] by MESON_TAC
  [GL_ante_conj; GL_imp_swap; GL_axiom_not; GL_axiom_iffimp1; GL_modusponens];
|miz}));;

let GL_imp_clauses = Miz3_inline.prove
 (`(!p. |-- (p --> True)) /\
   (!p. |-- (p --> False) <=> |-- (Not p)) /\
   (!p. |-- (True --> p) <=> |-- p) /\
   (!p. |-- (False --> p))`,
  ("@binding:GL/gl.ml:466:4:GL_imp_clauses:0", {miz|(!(p:form). (|-- :form->bool) ((p:form) --> (True:form))) /\
(!(p:form).
     (|-- :form->bool) ((p:form) --> (False:form)) =
     (|-- :form->bool) (Not (p:form))) /\
(!(p:form).
     (|-- :form->bool) ((True:form) --> (p:form)) =
     (|-- :form->bool) (p:form)) /\
(!(p:form). (|-- :form->bool) ((False:form) --> (p:form))) [1]
proof
  !(p:form).
      (|-- :form->bool) ((True:form) --> (p:form)) =
      (|-- :form->bool) (p:form) [2]
  proof
    let p be form;
    (|-- :form->bool) ((True:form) --> (p:form))
    ==> (|-- :form->bool) (p:form) [3]
      by MESON_TAC [GL_modusponens; GL_truth_th];
    (|-- :form->bool) (p:form)
    ==> (|-- :form->bool) ((True:form) --> (p:form)) [4]
      from MESON_TAC [GL_add_assum];
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GL_truth_th; GL_add_assum; GL_not_def; GL_ex_falso_th]),2;
|miz}));;

let GL_and_left_true_th = Miz3_inline.prove
 (`!p. |-- (True && p <-> p)`,
  ("@binding:GL/gl.ml:476:4:GL_and_left_true_th:0", {miz|!(p:form). (|-- :form->bool) ((True:form) && (p:form) <-> (p:form)) [1]
proof
  let p be form;
  (|-- :form->bool) ((True:form) && (p:form) --> (p:form)) [2]
    by MATCH_ACCEPT_TAC GL_and_right_th;
  (|-- :form->bool) ((p:form) --> (True:form)) /\
  (|-- :form->bool) ((p:form) --> (p:form)) [3]
    from REWRITE_TAC [GL_imp_refl_th; GL_imp_clauses];
  (|-- :form->bool) ((p:form) --> (True:form) && (p:form)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),3;
  (|-- :form->bool) ((True:form) && (p:form) --> (p:form)) /\
  (|-- :form->bool) ((p:form) --> (True:form) && (p:form)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_antisym),5;
|miz}));;

let GL_or_and_distr = Miz3_inline.prove
 (`!p q r. |-- ((p || q) && r) ==> |-- ((p && r) || (q && r))`,
  ("@binding:GL/gl.ml:482:4:GL_or_and_distr:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) (((p:form) || (q:form)) && (r:form))
    ==> (|-- :form->bool)
        ((p:form) && (r:form) || (q:form) && (r:form)) [1]
proof
  let p q r be form;
  (|-- :form->bool) (r:form)
  ==> (|-- :form->bool) ((p:form) || (q:form))
  ==> (|-- :form->bool) ((p:form) && (r:form) || (q:form) && (r:form)) [2]
  proof
    assume (|-- :form->bool) (r:form) [3];
    assume (|-- :form->bool) ((p:form) || (q:form)) [4];
    (|-- :form->bool) ((p:form) --> (r:form)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GL_add_assum]),4,3;
    (|-- :form->bool) ((p:form) --> (p:form)) /\
    (|-- :form->bool) ((p:form) --> (r:form)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GL_imp_refl_th]),4,3,5;
    (|-- :form->bool) ((p:form) --> (p:form) && (r:form)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_and_intro),4,3,6;
    (|-- :form->bool)
    ((p:form) --> (p:form) && (r:form) || (q:form) && (r:form)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_or_transl),4,3,7;
    (|-- :form->bool) ((q:form) --> (r:form)) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GL_add_assum]),4,3;
    (|-- :form->bool) ((q:form) --> (q:form)) /\
    (|-- :form->bool) ((q:form) --> (r:form)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GL_imp_refl_th]),4,3,9;
    (|-- :form->bool) ((q:form) --> (q:form) && (r:form)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_and_intro),4,3,10;
    (|-- :form->bool)
    ((q:form) --> (p:form) && (r:form) || (q:form) && (r:form)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_or_transr),4,3,11;
    (|-- :form->bool)
    ((p:form) --> (p:form) && (r:form) || (q:form) && (r:form)) /\
    (|-- :form->bool)
    ((q:form) --> (p:form) && (r:form) || (q:form) && (r:form)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,8,12;
    (|-- :form->bool) ((p:form) || (q:form)) /\
    (|-- :form->bool)
    ((p:form) --> (p:form) && (r:form) || (q:form) && (r:form)) /\
    (|-- :form->bool)
    ((q:form) --> (p:form) && (r:form) || (q:form) && (r:form)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,13;
    ?(q':form).
        (|-- :form->bool) ((p:form) || (q':form)) /\
        (|-- :form->bool)
        ((p:form) --> (p:form) && (r:form) || (q:form) && (r:form)) /\
        (|-- :form->bool)
        ((q':form) --> (p:form) && (r:form) || (q:form) && (r:form)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "q :form")),4,3,14;
    ?(p':form) (q':form).
        (|-- :form->bool) ((p':form) || (q':form)) /\
        (|-- :form->bool)
        ((p':form) --> (p:form) && (r:form) || (q:form) && (r:form)) /\
        (|-- :form->bool)
        ((q':form) --> (p:form) && (r:form) || (q:form) && (r:form)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "p:form")),4,3,15;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_or_elim),4,3,16;
  (|-- :form->bool) ((p:form) || (q:form)) /\
  (|-- :form->bool) (r:form)
  ==> (|-- :form->bool) ((p:form) && (r:form) || (q:form) && (r:form)) [17]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GL_and]),17;
|miz}));;

let GL_and_or_distr = Miz3_inline.prove
 (`!p q r. |-- ((p && q) || r) ==> |-- ((p || r) && (q || r))`,
  ("@binding:GL/gl.ml:492:4:GL_and_or_distr:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) && (q:form) || (r:form))
    ==> (|-- :form->bool)
        (((p:form) || (r:form)) && ((q:form) || (r:form))) [1]
proof
  let p q r be form;
  (|-- :form->bool) ((p:form) && (q:form) || (r:form))
  ==> (|-- :form->bool) ((p:form) || (r:form)) /\
      (|-- :form->bool) ((q:form) || (r:form)) [2]
  proof
    assume (|-- :form->bool) ((p:form) && (q:form) || (r:form)) [3];
    (|-- :form->bool) ((p:form) && (q:form) --> (p:form)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GL_and_left_th; GL_and_right_th]),3;
    (|-- :form->bool) ((p:form) && (q:form) --> (p:form) || (r:form)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_or_transl),3,4;
    (|-- :form->bool) ((p:form) && (q:form) || (r:form)) /\
    (|-- :form->bool) ((p:form) && (q:form) --> (p:form) || (r:form)) /\
    (|-- :form->bool) ((r:form) --> (p:form) || (r:form)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GL_or_left_th]),3,5;
    ?(p':form) (q:form).
        (|-- :form->bool) ((p':form) || (q:form)) /\
        (|-- :form->bool) ((p':form) --> (p:form) || (r:form)) /\
        (|-- :form->bool) ((q:form) --> (p:form) || (r:form)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "p && q"; parse_term "r:form"]),3,6;
    (|-- :form->bool) ((p:form) || (r:form)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_or_elim),3,7;
    (|-- :form->bool) ((p:form) && (q:form) --> (q:form)) [9]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GL_and_left_th; GL_and_right_th]),3;
    (|-- :form->bool) ((p:form) && (q:form) --> (q:form) || (r:form)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_or_transl),3,9;
    (|-- :form->bool) ((p:form) && (q:form) || (r:form)) /\
    (|-- :form->bool) ((p:form) && (q:form) --> (q:form) || (r:form)) /\
    (|-- :form->bool) ((r:form) --> (q:form) || (r:form)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GL_or_left_th]),3,10;
    ?(p:form) (q':form).
        (|-- :form->bool) ((p:form) || (q':form)) /\
        (|-- :form->bool) ((p:form) --> (q:form) || (r:form)) /\
        (|-- :form->bool) ((q':form) --> (q:form) || (r:form)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "p && q"; parse_term "r:form"]),3,11;
    (|-- :form->bool) ((q:form) || (r:form)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_or_elim),3,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,8,13;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GL_and]),2;
|miz}));;

let GL_or_and_distr_inv = Miz3_inline.prove
 (`!p q r. |-- ((p && r) || (q && r)) ==> |-- ((p || q) && r)`,
  ("@binding:GL/gl.ml:500:4:GL_or_and_distr_inv:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) && (r:form) || (q:form) && (r:form))
    ==> (|-- :form->bool) (((p:form) || (q:form)) && (r:form)) [1]
proof
  let p q r be form;
  (|-- :form->bool) ((p:form) && (r:form) || (q:form) && (r:form))
  ==> (|-- :form->bool) (((p:form) || (q:form)) && (r:form)) [2]
  proof
    assume (|-- :form->bool)
           ((p:form) && (r:form) || (q:form) && (r:form)) [3];
    (|-- :form->bool) ((p:form) && (r:form) --> (p:form)) [4]
      from MATCH_ACCEPT_TAC GL_and_left_th;
    (|-- :form->bool) ((p:form) && (r:form) --> (p:form) || (q:form)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_or_transl),4;
    (|-- :form->bool) ((p:form) && (r:form) --> (r:form)) [6]
      from REWRITE_TAC [GL_and_left_th; GL_and_right_th];
    (|-- :form->bool) ((p:form) && (r:form) --> (p:form) || (q:form)) /\
    (|-- :form->bool) ((p:form) && (r:form) --> (r:form)) [7]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,6;
    (|-- :form->bool)
    ((p:form) && (r:form) --> ((p:form) || (q:form)) && (r:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),7;
    (|-- :form->bool) ((q:form) && (r:form) --> (q:form)) [9]
      from MATCH_ACCEPT_TAC GL_and_left_th;
    (|-- :form->bool) ((q:form) && (r:form) --> (p:form) || (q:form)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_or_transr),9;
    (|-- :form->bool) ((q:form) && (r:form) --> (r:form)) [11]
      from REWRITE_TAC [GL_and_left_th; GL_and_right_th];
    (|-- :form->bool) ((q:form) && (r:form) --> (p:form) || (q:form)) /\
    (|-- :form->bool) ((q:form) && (r:form) --> (r:form)) [12]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),10,11;
    (|-- :form->bool)
    ((q:form) && (r:form) --> ((p:form) || (q:form)) && (r:form)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),12;
    (|-- :form->bool)
    ((p:form) && (r:form) --> ((p:form) || (q:form)) && (r:form)) /\
    (|-- :form->bool)
    ((q:form) && (r:form) --> ((p:form) || (q:form)) && (r:form)) [14]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,13;
    (|-- :form->bool) ((p:form) && (r:form) || (q:form) && (r:form)) /\
    (|-- :form->bool)
    ((p:form) && (r:form) --> ((p:form) || (q:form)) && (r:form)) /\
    (|-- :form->bool)
    ((q:form) && (r:form) --> ((p:form) || (q:form)) && (r:form)) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,14;
    ?(p':form) (q':form).
        (|-- :form->bool) ((p':form) || (q':form)) /\
        (|-- :form->bool)
        ((p':form) --> ((p:form) || (q:form)) && (r:form)) /\
        (|-- :form->bool)
        ((q':form) --> ((p:form) || (q:form)) && (r:form)) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "p && r"; parse_term "q && r"]),3,15;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_or_elim),3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let GL_or_and_distr_equiv = Miz3_inline.prove
(`!p q r. |-- ((p || q) && r) <=> |-- ((p && r) || (q && r))`,
 ("@binding:GL/gl.ml:509:4:GL_or_and_distr_equiv:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) (((p:form) || (q:form)) && (r:form)) =
    (|-- :form->bool) ((p:form) && (r:form) || (q:form) && (r:form)) [1] by MESON_TAC [GL_or_and_distr; GL_or_and_distr_inv];
|miz}));;

let GL_and_or_distr_inv_prelim = Miz3_inline.prove
 (`!p q r. |-- ((p || r) && (q || r)) ==> |-- (q --> (p && q) || r)`,
  ("@binding:GL/gl.ml:513:4:GL_and_or_distr_inv_prelim:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool)
    (((p:form) || (r:form)) && ((q:form) || (r:form)))
    ==> (|-- :form->bool)
        ((q:form) --> (p:form) && (q:form) || (r:form)) [1]
proof
  let p q r be form;
  (|-- :form->bool) ((q:form) || (r:form))
  ==> (|-- :form->bool) ((p:form) || (r:form))
  ==> (|-- :form->bool) ((q:form) --> (p:form) && (q:form) || (r:form)) [2]
  proof
    assume (|-- :form->bool) ((q:form) || (r:form)) [3];
    assume (|-- :form->bool) ((p:form) || (r:form)) [4];
    (|-- :form->bool)
    ((p:form) && (q:form) --> (p:form) && (q:form) || (r:form)) [5]
      by MIZ3_HOL_CONTEXT ["qr"] (MATCH_ACCEPT_TAC GL_or_right_th),3;
    (|-- :form->bool)
    ((p:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) [6]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (MATCH_MP_TAC GL_shunt),3,5;
    (|-- :form->bool) ((r:form) --> (p:form) && (q:form) || (r:form)) [7]
      by MIZ3_HOL_CONTEXT ["qr"] (MATCH_ACCEPT_TAC GL_or_left_th),3;
    (|-- :form->bool)
    ((r:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) [8]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (MATCH_MP_TAC GL_imp_insert),3,7;
    (|-- :form->bool)
    ((p:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) /\
    (|-- :form->bool)
    ((r:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) [9]
      by MIZ3_HOL_BRANCHES ["qr"] 2 (CONJ_TAC),3,6,8;
    (|-- :form->bool) ((p:form) || (r:form)) /\
    (|-- :form->bool)
    ((p:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) /\
    (|-- :form->bool)
    ((r:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) [10]
      by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (ASM_REWRITE_TAC []),4,3,9;
  qed
    by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (MATCH_MP_TAC (SPECL [parse_term "p:form"; parse_term "r:form"] GL_or_elim)),4,3,10;
  (|-- :form->bool) ((p:form) || (r:form)) /\
  (|-- :form->bool) ((q:form) || (r:form))
  ==> (|-- :form->bool) ((q:form) --> (p:form) && (q:form) || (r:form)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "pr qr"),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and]),11;
|miz}));;

let GL_and_or_distr_inv = Miz3_inline.prove
 (`!p q r. |-- ((p || r) && (q || r)) ==> |-- ((p && q) || r)`,
  ("@binding:GL/gl.ml:521:4:GL_and_or_distr_inv:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool)
    (((p:form) || (r:form)) && ((q:form) || (r:form)))
    ==> (|-- :form->bool) ((p:form) && (q:form) || (r:form)) [1]
proof
  let p q r be form;
  (|-- :form->bool) ((q:form) || (r:form))
  ==> (|-- :form->bool) ((p:form) || (r:form))
  ==> (|-- :form->bool) ((p:form) && (q:form) || (r:form)) [2]
  proof
    assume (|-- :form->bool) ((q:form) || (r:form)) [3];
    assume (|-- :form->bool) ((p:form) || (r:form)) [4];
    (|-- :form->bool)
    ((p:form) && (q:form) --> (p:form) && (q:form) || (r:form)) [5]
      from MATCH_ACCEPT_TAC GL_or_right_th;
    (|-- :form->bool)
    ((p:form) --> (q:form) --> (p:form) && (q:form) || (r:form)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_shunt),5;
    (|-- :form->bool)
    ((q:form) --> (p:form) --> (p:form) && (q:form) || (r:form)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_swap),6;
    (|-- :form->bool) ((r:form) --> (p:form) && (q:form) || (r:form)) [8]
      from MATCH_ACCEPT_TAC GL_or_left_th;
    (|-- :form->bool)
    ((r:form) --> (p:form) --> (p:form) && (q:form) || (r:form)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_insert),8;
    (|-- :form->bool)
    ((q:form) --> (p:form) --> (p:form) && (q:form) || (r:form)) /\
    (|-- :form->bool)
    ((r:form) --> (p:form) --> (p:form) && (q:form) || (r:form)) [10]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,9;
    (|-- :form->bool) ((q:form) || (r:form)) /\
    (|-- :form->bool)
    ((q:form) --> (p:form) --> (p:form) && (q:form) || (r:form)) /\
    (|-- :form->bool)
    ((r:form) --> (p:form) --> (p:form) && (q:form) || (r:form)) [11]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (ASM_REWRITE_TAC []),3,10;
    (|-- :form->bool) ((p:form) --> (p:form) && (q:form) || (r:form)) [12]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (MATCH_MP_TAC (SPECL [parse_term "q:form"; parse_term "r:form"] GL_or_elim)),3,11;
    (|-- :form->bool) ((p:form) --> (p:form) && (q:form) || (r:form)) /\
    (|-- :form->bool) ((r:form) --> (p:form) && (q:form) || (r:form)) [13]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (REWRITE_TAC [GL_or_left_th]),3,12;
    (|-- :form->bool) ((p:form) || (r:form)) /\
    (|-- :form->bool) ((p:form) --> (p:form) && (q:form) || (r:form)) /\
    (|-- :form->bool) ((r:form) --> (p:form) && (q:form) || (r:form)) [14]
      by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (ASM_REWRITE_TAC []),4,3,13;
  qed
    by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (MATCH_MP_TAC (SPECL [parse_term "p:form"; parse_term "r:form"] GL_or_elim)),4,3,14;
  (|-- :form->bool) ((p:form) || (r:form)) /\
  (|-- :form->bool) ((q:form) || (r:form))
  ==> (|-- :form->bool) ((p:form) && (q:form) || (r:form)) [15]
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "pr qr"),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and]),15;
|miz}));;

let GL_and_or_distr_equiv = Miz3_inline.prove
 (`!p q r. |-- ((p && q) || r) <=> |-- ((p || r) && (q || r))`,
  ("@binding:GL/gl.ml:533:4:GL_and_or_distr_equiv:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool) ((p:form) && (q:form) || (r:form)) =
    (|-- :form->bool)
    (((p:form) || (r:form)) && ((q:form) || (r:form))) [1] by MESON_TAC [GL_and_or_distr; GL_and_or_distr_inv];
|miz}));;

let GL_DOUBLENEG_CL = Miz3_inline.prove
 (`!p. |-- (Not(Not p)) ==> |-- p`,
 ("@binding:GL/gl.ml:537:4:GL_DOUBLENEG_CL:0", {miz|!(p:form).
    (|-- :form->bool) (Not Not (p:form)) ==> (|-- :form->bool) (p:form) [1] by MESON_TAC [GL_not_not_th; GL_modusponens; GL_iff_imp1; GL_iff_imp2];
|miz}));;

let GL_DOUBLENEG = Miz3_inline.prove
 (`!p. |-- p ==> |-- (Not(Not p))`,
  ("@binding:GL/gl.ml:541:4:GL_DOUBLENEG:0", {miz|!(p:form).
    (|-- :form->bool) (p:form) ==> (|-- :form->bool) (Not Not (p:form)) [1] by MESON_TAC [GL_not_not_th; GL_modusponens; GL_iff_imp1; GL_iff_imp2];
|miz}));;

let GL_and_eq_or = Miz3_inline.prove
 (`!p q. |-- (p || q) <=> |-- (Not(Not p && Not q))`,
  ("@binding:GL/gl.ml:545:4:GL_and_eq_or:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) || (q:form)) =
    (|-- :form->bool) (Not (Not (p:form) && Not (q:form))) [1] by MESON_TAC [GL_modusponens; GL_axiom_or; GL_iff_imp1; GL_iff_imp2];
|miz}));;

let GL_tnd_th = Miz3_inline.prove
 (`!p. |-- (p || Not p)`,
  ("@binding:GL/gl.ml:549:4:GL_tnd_th:0", {miz|!(p:form). (|-- :form->bool) ((p:form) || Not (p:form)) [1]
proof
  let p be form;
  (|-- :form->bool) (Not (p:form) && Not Not (p:form) --> (False:form)) [2]
    by MESON_TAC [GL_nc_th];
  (|-- :form->bool) (Not (Not (p:form) && Not Not (p:form))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_not_def]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and_eq_or]),3;
|miz}));;

let GL_iff_mp = Miz3_inline.prove
 (`!p q. |-- (p <-> q) /\ |-- p ==> |-- q`,
  ("@binding:GL/gl.ml:554:4:GL_iff_mp:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) <-> (q:form)) /\
    (|-- :form->bool) (p:form)
    ==> (|-- :form->bool) (q:form) [1] by MESON_TAC [GL_iff_imp1; GL_modusponens];
|miz}));;

let GL_and_subst = Miz3_inline.prove
 (`!p p' q q'. |-- (p <-> p') /\ |-- (q <-> q')
               ==> (|-- (p && q) <=> |-- (p' && q'))`,
  ("@binding:GL/gl.ml:558:4:GL_and_subst:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|-- :form->bool) ((p:form) <-> (p':form)) /\
    (|-- :form->bool) ((q:form) <-> (q':form))
    ==> (|-- :form->bool) ((p:form) && (q:form)) =
        (|-- :form->bool) ((p':form) && (q':form)) [1]
proof
  !(p:form) (q:form) (p':form) (q':form).
      (|-- :form->bool) ((q:form) <-> (q':form))
      ==> (|-- :form->bool) ((p:form) <-> (p':form))
      ==> (|-- :form->bool) ((p:form) && (q:form)) =
          (|-- :form->bool) ((p':form) && (q':form)) [2]
  proof
    let p q p' q' be form;
    assume (|-- :form->bool) ((q:form) <-> (q':form)) [3];
    assume (|-- :form->bool) ((p:form) <-> (p':form)) [4];
    ((|-- :form->bool) (p:form) /\ (|-- :form->bool) (q:form)) =
    ((|-- :form->bool) (p':form) /\ (|-- :form->bool) (q':form)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [GL_iff_mp; GL_iff_sym]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GL_and]),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let GL_imp_mono_th = Miz3_inline.prove
 (`!p p' q q'. |-- ((p' --> p) && (q --> q') --> (p --> q) --> (p' --> q'))`,
  ("@binding:GL/gl.ml:564:4:GL_imp_mono_th:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|-- :form->bool)
    (((p':form) --> (p:form)) && ((q:form) --> (q':form)) -->
     ((p:form) --> (q:form)) -->
     (p':form) -->
     (q':form)) [1]
proof
  !(p:form) (q:form) (p':form) (q':form).
      (|-- :form->bool)
      (((p':form) --> (p:form)) && ((q:form) --> (q':form)) -->
       ((p:form) --> (q:form)) -->
       (p':form) -->
       (q':form)) [2]
  proof
    let p q p' q' be form;
    (|-- :form->bool)
    (((p':form) --> (p:form)) -->
    ((q:form) --> (q':form)) -->
    ((p:form) --> (q:form)) -->
    (p':form) -->
    (q':form)) [3] by MATCH_ACCEPT_TAC
  (Miz3_import_facts.get "@binding:GL/gl.ml:260:4:GL_imp_mono_th:0");
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_ante_conj),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let GL_imp_mono = Miz3_inline.prove
 (`!p p' q q'. |-- (p' --> p) /\ |-- (q --> q')
               ==> |-- ((p --> q) --> (p' --> q'))`,
  ("@binding:GL/gl.ml:569:4:GL_imp_mono:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|-- :form->bool) ((p':form) --> (p:form)) /\
    (|-- :form->bool) ((q:form) --> (q':form))
    ==> (|-- :form->bool)
        (((p:form) --> (q:form)) --> (p':form) --> (q':form)) [1]
proof
  !(p:form) (p':form) (q:form) (q':form).
      (|-- :form->bool)
      (((p':form) --> (p:form)) && ((q:form) --> (q':form)))
      ==> (|-- :form->bool)
          (((p:form) --> (q:form)) --> (p':form) --> (q':form)) [2]
    by MESON_TAC [GL_modusponens; GL_imp_mono_th];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM GL_and]),2;
|miz}));;

let GL_iff = Miz3_inline.prove
 (`!p q. |-- (p <-> q) ==> (|-- p <=> |-- q)`,
  ("@binding:GL/gl.ml:574:4:GL_iff:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) <-> (q:form))
    ==> (|-- :form->bool) (p:form) = (|-- :form->bool) (q:form) [1] by MESON_TAC [GL_iff_imp1; GL_iff_imp2; GL_modusponens];
|miz}));;

let GL_iff_def = Miz3_inline.prove
 (`!p q. |-- (p <-> q) <=> |-- (p --> q) /\ |-- (q --> p)`,
  ("@binding:GL/gl.ml:578:4:GL_iff_def:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) <-> (q:form)) =
    ((|-- :form->bool) ((p:form) --> (q:form)) /\
     (|-- :form->bool) ((q:form) --> (p:form))) [1]
proof
  !(q:form) (p:form).
      (|-- :form->bool) ((p:form) <-> (q:form)) =
      ((|-- :form->bool) ((p:form) --> (q:form)) /\
       (|-- :form->bool) ((q:form) --> (p:form))) [2]
  proof
    let q p be form;
    (|-- :form->bool) ((p:form) <-> (q:form))
    ==> (|-- :form->bool) ((p:form) --> (q:form)) /\
        (|-- :form->bool) ((q:form) --> (p:form)) [3]
      by MESON_TAC [GL_iff_imp1; GL_iff_imp2];
    (|-- :form->bool) ((p:form) --> (q:form)) /\
    (|-- :form->bool) ((q:form) --> (p:form))
    ==> (|-- :form->bool) ((p:form) <-> (q:form)) [4]
      from MATCH_ACCEPT_TAC GL_imp_antisym;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let GL_not_subst = Miz3_inline.prove
 (`!p q. |-- (p <-> q) ==> |-- (Not p <-> Not q)`,
  ("@binding:GL/gl.ml:584:4:GL_not_subst:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) <-> (q:form))
    ==> (|-- :form->bool) (Not (p:form) <-> Not (q:form)) [1] by MESON_TAC [GL_iff_def; GL_iff_imp2; GL_contrapos];
|miz}));;

let GL_and_rigth_true_th = Miz3_inline.prove
 (`!p. |-- (p && True <-> p)`,
  ("@binding:GL/gl.ml:588:4:GL_and_rigth_true_th:0", {miz|!(p:form). (|-- :form->bool) ((p:form) && (True:form) <-> (p:form)) [1]
proof
  let p be form;
  (|-- :form->bool) ((p:form) && (True:form) --> (p:form)) [2]
    by MATCH_ACCEPT_TAC GL_and_left_th;
  (|-- :form->bool) (True:form) [3] from MATCH_ACCEPT_TAC GL_truth_th;
  (|-- :form->bool) ((p:form) --> (True:form)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_add_assum),3;
  (|-- :form->bool) ((p:form) --> (p:form)) /\
  (|-- :form->bool) ((p:form) --> (True:form)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_imp_refl_th]),4;
  (|-- :form->bool) ((p:form) --> (p:form) && (True:form)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),5;
  (|-- :form->bool) ((p:form) && (True:form) --> (p:form)) /\
  (|-- :form->bool) ((p:form) --> (p:form) && (True:form)) [7]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_iff_def]),7;
|miz}));;

let GL_and_comm_th = Miz3_inline.prove
 (`!p q. |-- (p && q <-> q && p)`,
  ("@binding:GL/gl.ml:596:4:GL_and_comm_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) && (q:form) <-> (q:form) && (p:form)) [1]
proof
  !(p:form) (q:form).
      (|-- :form->bool) ((p:form) && (q:form) --> (q:form) && (p:form)) [2]
    by MESON_TAC [GL_and_intro; GL_and_left_th; GL_and_right_th];
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "!p q. |-- (p && q --> q && p)")
  (fun th -> MESON_TAC [th; GL_iff_def])),2;
|miz}));;

let GL_and_assoc_th = Miz3_inline.prove
 (`!p q r. |-- ((p && q) && r <-> p && (q && r))`,
  ("@binding:GL/gl.ml:602:4:GL_and_assoc_th:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool)
    (((p:form) && (q:form)) && (r:form) <->
     (p:form) && (q:form) && (r:form)) [1]
proof
  let p q r be form;
  (|-- :form->bool) (((p:form) && (q:form)) && (r:form) --> (p:form)) /\
  (|-- :form->bool)
  (((p:form) && (q:form)) && (r:form) --> (q:form) && (r:form)) [2]
    by MESON_TAC [GL_and_left_th; GL_and_right_th; GL_imp_trans; GL_and_intro];
  (|-- :form->bool)
  (((p:form) && (q:form)) && (r:form) -->
   (p:form) && (q:form) && (r:form)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),2;
  (|-- :form->bool)
  ((p:form) && (q:form) && (r:form) --> (p:form) && (q:form)) /\
  (|-- :form->bool) ((p:form) && (q:form) && (r:form) --> (r:form)) [4]
    from MESON_TAC [GL_and_left_th; GL_and_right_th; GL_imp_trans; GL_and_intro];
  (|-- :form->bool)
  ((p:form) && (q:form) && (r:form) -->
   ((p:form) && (q:form)) && (r:form)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),4;
  (|-- :form->bool)
  (((p:form) && (q:form)) && (r:form) -->
   (p:form) && (q:form) && (r:form)) /\
  (|-- :form->bool)
  ((p:form) && (q:form) && (r:form) -->
   ((p:form) && (q:form)) && (r:form)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_antisym),6;
|miz}));;

let GL_and_subst_th = Miz3_inline.prove
 (`!p p' q q'. |-- (p <-> p') /\ |-- (q <-> q')
               ==> |-- (p && q <-> p' && q')`,
  ("@binding:GL/gl.ml:608:4:GL_and_subst_th:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|-- :form->bool) ((p:form) <-> (p':form)) /\
    (|-- :form->bool) ((q:form) <-> (q':form))
    ==> (|-- :form->bool)
        ((p:form) && (q:form) <-> (p':form) && (q':form)) [1]
proof
  !(p:form) (q:form) (p':form) (q':form).
      (|-- :form->bool) ((q:form) <-> (q':form))
      ==> (|-- :form->bool) ((p:form) <-> (p':form))
      ==> (|-- :form->bool)
          ((p:form) && (q:form) --> (p':form) && (q':form)) [2]
  proof
    let p q p' q' be form;
    assume (|-- :form->bool) ((q:form) <-> (q':form)) [3];
    assume (|-- :form->bool) ((p:form) <-> (p':form)) [4];
    (|-- :form->bool) ((p:form) --> (p':form)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GL_iff_imp1]),4,3;
    (|-- :form->bool) ((p:form) && (q:form) --> (p:form)) /\
    (|-- :form->bool) ((p:form) --> (p':form)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GL_and_left_th]),4,3,5;
    ?(q':form).
        (|-- :form->bool) ((p:form) && (q:form) --> (q':form)) /\
        (|-- :form->bool) ((q':form) --> (p':form)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "p:form")),4,3,6;
    (|-- :form->bool) ((p:form) && (q:form) --> (p':form)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_trans),4,3,7;
    (|-- :form->bool) ((q:form) --> (q':form)) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GL_iff_imp1]),4,3;
    (|-- :form->bool) ((p:form) && (q:form) --> (q:form)) /\
    (|-- :form->bool) ((q:form) --> (q':form)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GL_and_right_th]),4,3,9;
    ?(q'':form).
        (|-- :form->bool) ((p:form) && (q:form) --> (q'':form)) /\
        (|-- :form->bool) ((q'':form) --> (q':form)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "q:form")),4,3,10;
    (|-- :form->bool) ((p:form) && (q:form) --> (q':form)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_trans),4,3,11;
    (|-- :form->bool) ((p:form) && (q:form) --> (p':form)) /\
    (|-- :form->bool) ((p:form) && (q:form) --> (q':form)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,8,12;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_and_intro),4,3,13;
  !(p:form) (p':form) (q:form) (q':form).
      (|-- :form->bool) ((p:form) <-> (p':form)) /\
      (|-- :form->bool) ((q:form) <-> (q':form))
      ==> (|-- :form->bool)
          ((p:form) && (q:form) --> (p':form) && (q':form)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!p p' q q'. |-- (p <-> p') /\\ |-- (q <-> q')\r\n                 ==> |-- (p && q --> p' && q')")
  (fun th -> MESON_TAC [th; GL_iff_def])),14;
|miz}));;

let GL_imp_subst = Miz3_inline.prove
 (`!p p' q q'. |-- (p <-> p') /\ |-- (q <-> q')
               ==> |-- ((p --> q) <-> (p' --> q'))`,
  ("@binding:GL/gl.ml:621:4:GL_imp_subst:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|-- :form->bool) ((p:form) <-> (p':form)) /\
    (|-- :form->bool) ((q:form) <-> (q':form))
    ==> (|-- :form->bool)
        ((p:form) --> (q:form) <-> (p':form) --> (q':form)) [1]
proof
  !(p:form) (q:form) (p':form) (q':form).
      (|-- :form->bool) ((p:form) <-> (p':form)) /\
      (|-- :form->bool) ((q:form) <-> (q':form))
      ==> (|-- :form->bool)
          ((p:form) --> (q:form) <-> (p':form) --> (q':form)) [2]
  proof
    let p q p' q' be form;
    (|-- :form->bool) ((q:form) <-> (q':form))
    ==> (|-- :form->bool) ((p:form) <-> (p':form))
    ==> (|-- :form->bool)
        ((p:form) --> (q:form) <-> (p':form) --> (q':form)) [3]
    proof
      assume (|-- :form->bool) ((q:form) <-> (q':form)) [4];
      assume (|-- :form->bool) ((p:form) <-> (p':form)) [5];
      !(p:form) (q:form) (p':form) (q':form).
          (|-- :form->bool) ((p:form) <-> (p':form)) /\
          (|-- :form->bool) ((q:form) <-> (q':form))
          ==> (|-- :form->bool)
              (((p:form) --> (q:form)) --> (p':form) --> (q':form)) [6]
      proof
        let p q p' q' be form;
        (|-- :form->bool) ((q:form) <-> (q':form))
        ==> (|-- :form->bool) ((p:form) <-> (p':form))
        ==> (|-- :form->bool)
            (((p:form) --> (q:form)) --> (p':form) --> (q':form)) [7]
        proof
          assume (|-- :form->bool) ((q:form) <-> (q':form)) [8];
          assume (|-- :form->bool) ((p:form) <-> (p':form)) [9];
          (|-- :form->bool) ((p':form) --> (p:form)) /\
          (|-- :form->bool) ((q:form) --> (q':form)) [10]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [GL_iff_imp1; GL_iff_sym]),9,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_mono),9,8,10;
      qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),7;
      (|-- :form->bool) ((q:form) <-> (q':form)) /\
      (|-- :form->bool) ((p:form) <-> (p':form))
      ==> (|-- :form->bool)
          (((p:form) --> (q:form)) --> (p':form) --> (q':form)) /\
          (|-- :form->bool)
          (((p':form) --> (q':form)) --> (p:form) --> (q:form)) [11] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!p q p' q'.\r\n                  |-- (p <-> p') /\\ |-- (q <-> q')\r\n                  ==> |-- ((p --> q) --> (p' --> q'))")
  (fun th -> MESON_TAC [th; GL_iff_sym])),6;
      (|-- :form->bool)
      (((p:form) --> (q:form)) --> (p':form) --> (q':form)) /\
      (|-- :form->bool)
      (((p':form) --> (q':form)) --> (p:form) --> (q:form)) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),5,4,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GL_iff_def]),5,4,12;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let GL_de_morgan_and_th = Miz3_inline.prove
 (`!p q. |-- (Not (p && q) <-> Not p || Not q)`,
  ("@binding:GL/gl.ml:633:4:GL_de_morgan_and_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (Not ((p:form) && (q:form)) <-> Not (p:form) || Not (q:form)) [1]
proof
  let p q be form;
  (|-- :form->bool) (Not Not (p:form) <-> (p:form)) [2]
    by MATCH_ACCEPT_TAC GL_not_not_th;
  (|-- :form->bool) (Not Not (q:form) <-> (q:form)) [3]
    from MATCH_ACCEPT_TAC GL_not_not_th;
  (|-- :form->bool) (Not Not (p:form) <-> (p:form)) /\
  (|-- :form->bool) (Not Not (q:form) <-> (q:form)) [4]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
  (|-- :form->bool)
  (Not Not (p:form) && Not Not (q:form) <-> (p:form) && (q:form)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_subst_th),4;
  (|-- :form->bool)
  ((p:form) && (q:form) <-> Not Not (p:form) && Not Not (q:form)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GL_iff_sym]),5;
  (|-- :form->bool)
  (Not ((p:form) && (q:form)) <->
   Not (Not Not (p:form) && Not Not (q:form))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_not_subst),6;
  (|-- :form->bool)
  (Not (p:form) || Not (q:form) <->
   Not (Not Not (p:form) && Not Not (q:form))) [8]
    from MATCH_ACCEPT_TAC GL_axiom_or;
  (|-- :form->bool)
  (Not (Not Not (p:form) && Not Not (q:form)) <->
   Not (p:form) || Not (q:form)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GL_iff_sym]),8;
  (|-- :form->bool)
  (Not ((p:form) && (q:form)) <->
   Not (Not Not (p:form) && Not Not (q:form))) /\
  (|-- :form->bool)
  (Not (Not Not (p:form) && Not Not (q:form)) <->
   Not (p:form) || Not (q:form)) [10]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,9;
  ?(q':form).
      (|-- :form->bool) (Not ((p:form) && (q:form)) <-> (q':form)) /\
      (|-- :form->bool) ((q':form) <-> Not (p:form) || Not (q:form)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Not (Not (Not p) && Not (Not q))")),10;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_trans),11;
|miz}));;

let GL_iff_sym_th = Miz3_inline.prove
 (`!p q. |-- ((p <-> q) <-> (q <-> p))`,
  ("@binding:GL/gl.ml:642:4:GL_iff_sym_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (((p:form) <-> (q:form)) <-> (q:form) <-> (p:form)) [1]
proof
  !(q:form) (p:form).
      (|-- :form->bool)
      (((p:form) <-> (q:form)) <-> (q:form) <-> (p:form)) [2]
  proof
    let q p be form;
    (|-- :form->bool)
    (((q:form) <-> (p:form)) <->
    ((q:form) --> (p:form)) && ((p:form) --> (q:form))) /\
    (|-- :form->bool)
    (((q:form) --> (p:form)) && ((p:form) --> (q:form)) <->
    ((p:form) --> (q:form)) && ((q:form) --> (p:form))) [3]
      by REWRITE_TAC [GL_iff_def_th; GL_and_comm_th];
    ?(q':form).
        (|-- :form->bool) (((q:form) <-> (p:form)) <-> (q':form)) /\
        (|-- :form->bool)
        ((q':form) <->
         ((p:form) --> (q:form)) && ((q:form) --> (p:form))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q --> p) && (p --> q)")),3;
    (|-- :form->bool)
    (((q:form) <-> (p:form)) <->
     ((p:form) --> (q:form)) && ((q:form) --> (p:form))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_trans),4;
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) <->
     (q:form) <->
     (p:form)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GL_iff_sym]),5;
    (|-- :form->bool)
    (((p:form) <-> (q:form)) <->
     ((p:form) --> (q:form)) && ((q:form) --> (p:form))) /\
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) <->
     (q:form) <->
     (p:form)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [GL_iff_def_th]),6;
    ?(q':form).
        (|-- :form->bool) (((p:form) <-> (q:form)) <-> (q':form)) /\
        (|-- :form->bool) ((q':form) <-> (q:form) <-> (p:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p --> q) && (q --> p)")),7;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_trans),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let GL_iff_true_th = Miz3_inline.prove
 (`(!p. |-- ((p <-> True) <-> p)) /\
   (!p. |-- ((True <-> p) <-> p))`,
  ("@binding:GL/gl.ml:650:4:GL_iff_true_th:0", {miz|(!(p:form).
     (|-- :form->bool) (((p:form) <-> (True:form)) <-> (p:form))) /\
(!(p:form).
     (|-- :form->bool) (((True:form) <-> (p:form)) <-> (p:form))) [1]
proof
  !(p:form).
      (|-- :form->bool) (((p:form) <-> (True:form)) <-> (p:form)) [2]
  proof
    let p be form;
    (|-- :form->bool)
    (((p:form) <-> (True:form)) --> (True:form) --> (p:form)) [3]
      by MATCH_ACCEPT_TAC GL_axiom_iffimp2;
    (|-- :form->bool) (True:form) [4] from MATCH_ACCEPT_TAC GL_truth_th;
    (|-- :form->bool) (((True:form) --> (p:form)) --> (True:form)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_add_assum),4;
    (|-- :form->bool)
    (((True:form) --> (p:form)) --> (True:form) --> (p:form)) /\
    (|-- :form->bool) (((True:form) --> (p:form)) --> (True:form)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_imp_refl_th]),5;
    (|-- :form->bool)
    (((True:form) --> (p:form)) -->
     ((True:form) --> (p:form)) && (True:form)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),6;
    (|-- :form->bool)
    (((True:form) --> (p:form)) -->
     ((True:form) --> (p:form)) && (True:form)) /\
    (|-- :form->bool)
    (((True:form) --> (p:form)) && (True:form) --> (p:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_modusponens_th]),7;
    ?(q:form).
        (|-- :form->bool) (((True:form) --> (p:form)) --> (q:form)) /\
        (|-- :form->bool) ((q:form) --> (p:form)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(True --> p) && True")),8;
    (|-- :form->bool) (((True:form) --> (p:form)) --> (p:form)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),9;
    (|-- :form->bool)
    (((p:form) <-> (True:form)) --> (True:form) --> (p:form)) /\
    (|-- :form->bool) (((True:form) --> (p:form)) --> (p:form)) [11]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,10;
    ?(q:form).
        (|-- :form->bool) (((p:form) <-> (True:form)) --> (q:form)) /\
        (|-- :form->bool) ((q:form) --> (p:form)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "True --> p")),11;
    (|-- :form->bool) (((p:form) <-> (True:form)) --> (p:form)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),12;
    (|-- :form->bool) ((p:form) --> (p:form) --> (True:form)) [14]
      from SIMP_TAC [GL_add_assum; GL_truth_th];
    (|-- :form->bool) ((p:form) --> (p:form) --> (True:form)) /\
    (|-- :form->bool) ((p:form) --> (True:form) --> (p:form)) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_axiom_addimp]),14;
    (|-- :form->bool)
    ((p:form) -->
     ((p:form) --> (True:form)) && ((True:form) --> (p:form))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),15;
    (|-- :form->bool)
    (((p:form) --> (True:form)) && ((True:form) --> (p:form)) -->
     ((p:form) <-> (True:form))) [17]
      from MESON_TAC [GL_iff_def_th; GL_iff_imp2];
    (|-- :form->bool)
    ((p:form) -->
     ((p:form) --> (True:form)) && ((True:form) --> (p:form))) /\
    (|-- :form->bool)
    (((p:form) --> (True:form)) && ((True:form) --> (p:form)) -->
     ((p:form) <-> (True:form))) [18]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),16,17;
    ?(q:form).
        (|-- :form->bool) ((p:form) --> (q:form)) /\
        (|-- :form->bool) ((q:form) --> ((p:form) <-> (True:form))) [19]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p --> True) && (True --> p)")),18;
    (|-- :form->bool) ((p:form) --> ((p:form) <-> (True:form))) [20]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),19;
    (|-- :form->bool) (((p:form) <-> (True:form)) --> (p:form)) /\
    (|-- :form->bool) ((p:form) --> ((p:form) <-> (True:form))) [21]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),13,20;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_antisym),21;
  (!(p:form).
       (|-- :form->bool) (((p:form) <-> (True:form)) <-> (p:form)))
  ==> (!(p:form).
           (|-- :form->bool) (((p:form) <-> (True:form)) <-> (p:form))) /\
      (!(p:form).
           (|-- :form->bool) (((True:form) <-> (p:form)) <-> (p:form))) [22]
  proof
    assume !(p:form).
               (|-- :form->bool)
               (((p:form) <-> (True:form)) <-> (p:form)) [23];
    !(p:form).
        (|-- :form->bool) (((True:form) <-> (p:form)) <-> (p:form)) [24]
    proof
      let p be form;
      (|-- :form->bool)
      (((True:form) <-> (p:form)) <-> (p:form) <-> (True:form)) /\
      (|-- :form->bool) (((p:form) <-> (True:form)) <-> (p:form)) [25] by MIZ3_HOL_CONTEXT ["1"] (ASM_REWRITE_TAC
  [Miz3_import_facts.get "@binding:GL/gl.ml:642:4:GL_iff_sym_th:0"]),23;
      ?(q:form).
          (|-- :form->bool) (((True:form) <-> (p:form)) <-> (q:form)) /\
          (|-- :form->bool) ((q:form) <-> (p:form)) [26]
        by MIZ3_HOL_BRANCHES ["1"] 1 (EXISTS_TAC (parse_term "p <-> True")),23,25;
    qed by MIZ3_HOL_BRANCHES ["1"] 1 (MATCH_MP_TAC GL_iff_trans),23,26;
    (!(p:form).
         (|-- :form->bool) (((p:form) <-> (True:form)) <-> (p:form))) /\
    (!(p:form).
         (|-- :form->bool) (((True:form) <-> (p:form)) <-> (p:form))) [27]
      by MIZ3_HOL_BRANCHES ["1"] 1 (ASM_REWRITE_TAC []),23,24;
  qed by MIZ3_HOL_BRANCHES ["1"] 1 (ALL_TAC),23,27;
qed
  by MIZ3_HOL_BRANCHES [] 2 (CLAIM_TAC "1" (parse_term "!p. |-- ((p <-> True) <-> p)")),2,22;
|miz}));;

let GL_or_subst_th = Miz3_inline.prove
 (`!p p' q q'. |-- (p <-> p') /\ |-- (q <-> q')
               ==> |-- (p || q <-> p' || q')`,
  ("@binding:GL/gl.ml:671:4:GL_or_subst_th:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|-- :form->bool) ((p:form) <-> (p':form)) /\
    (|-- :form->bool) ((q:form) <-> (q':form))
    ==> (|-- :form->bool)
        ((p:form) || (q:form) <-> (p':form) || (q':form)) [1]
proof
  !(p:form) (q:form) (p':form) (q':form).
      (|-- :form->bool) ((q:form) <-> (q':form))
      ==> (|-- :form->bool) ((p:form) <-> (p':form))
      ==> (|-- :form->bool)
          ((p:form) || (q:form) --> (p':form) || (q':form)) [2]
  proof
    let p q p' q' be form;
    assume (|-- :form->bool) ((q:form) <-> (q':form)) [3];
    assume (|-- :form->bool) ((p:form) <-> (p':form)) [4];
    (|-- :form->bool) ((p':form) --> (p':form) || (q':form)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (MATCH_ACCEPT_TAC GL_or_right_th),4,3;
    (|-- :form->bool)
    ((p:form) --> (p':form) --> (p':form) || (q':form)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_add_assum),4,3,5;
    (|-- :form->bool) ((p:form) --> (p':form)) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GL_iff_imp1]),4,3;
    (|-- :form->bool)
    ((p:form) --> (p':form) --> (p':form) || (q':form)) /\
    (|-- :form->bool) ((p:form) --> (p':form)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,6,7;
    ?(q:form).
        (|-- :form->bool)
        ((p:form) --> (q:form) --> (p':form) || (q':form)) /\
        (|-- :form->bool) ((p:form) --> (q:form)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "p':form")),4,3,8;
    (|-- :form->bool) ((p:form) --> (p':form) || (q':form)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_frege),4,3,9;
    (|-- :form->bool) ((q':form) --> (p':form) || (q':form)) [11]
      by MIZ3_HOL_CONTEXT [""; ""] (MATCH_ACCEPT_TAC GL_or_left_th),4,3;
    (|-- :form->bool)
    ((q:form) --> (q':form) --> (p':form) || (q':form)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_add_assum),4,3,11;
    (|-- :form->bool) ((q:form) --> (q':form)) [13]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GL_iff_imp1]),4,3;
    (|-- :form->bool)
    ((q:form) --> (q':form) --> (p':form) || (q':form)) /\
    (|-- :form->bool) ((q:form) --> (q':form)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,12,13;
    ?(q'':form).
        (|-- :form->bool)
        ((q:form) --> (q'':form) --> (p':form) || (q':form)) /\
        (|-- :form->bool) ((q:form) --> (q'':form)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "q':form")),4,3,14;
    (|-- :form->bool) ((q:form) --> (p':form) || (q':form)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_frege),4,3,15;
    (|-- :form->bool) ((p:form) --> (p':form) || (q':form)) /\
    (|-- :form->bool) ((q:form) --> (p':form) || (q':form)) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,10,16;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GL_disj_imp]),4,3,17;
  !(p:form) (p':form) (q:form) (q':form).
      (|-- :form->bool) ((p:form) <-> (p':form)) /\
      (|-- :form->bool) ((q:form) <-> (q':form))
      ==> (|-- :form->bool)
          ((p:form) || (q:form) --> (p':form) || (q':form)) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!p p' q q'. |-- (p <-> p') /\\ |-- (q <-> q')\r\n                 ==> |-- (p || q --> p' || q')")
  (fun th -> MESON_TAC [th; GL_iff_sym; GL_iff_def])),18;
|miz}));;

let GL_or_subst_right = Miz3_inline.prove
 (`!p q1 q2. |-- (q1 <-> q2) ==> |-- (p || q1 <-> p || q2)`,
  ("@binding:GL/gl.ml:687:4:GL_or_subst_right:0", {miz|!(p:form) (q1:form) (q2:form).
    (|-- :form->bool) ((q1:form) <-> (q2:form))
    ==> (|-- :form->bool)
        ((p:form) || (q1:form) <-> (p:form) || (q2:form)) [1]
proof
  !(q1:form) (p:form) (q2:form).
      (|-- :form->bool) ((q1:form) <-> (q2:form))
      ==> (|-- :form->bool)
          ((p:form) || (q1:form) <-> (p:form) || (q2:form)) [2]
  proof
    let q1 p q2 be form;
    assume (|-- :form->bool) ((q1:form) <-> (q2:form)) [3];
    (|-- :form->bool) ((p:form) <-> (p:form)) /\
    (|-- :form->bool) ((q1:form) <-> (q2:form)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GL_iff_refl_th]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_or_subst_th),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let GL_or_rid_th = Miz3_inline.prove
 (`!p. |-- (p || False <-> p)`,
  ("@binding:GL/gl.ml:692:4:GL_or_rid_th:0", {miz|!(p:form). (|-- :form->bool) ((p:form) || (False:form) <-> (p:form)) [1]
proof
  let p be form;
  (|-- :form->bool) ((p:form) || (False:form) --> (p:form)) [2]
    by REWRITE_TAC [GL_disj_imp; GL_imp_refl_th; GL_ex_falso_th];
  (|-- :form->bool) ((p:form) --> (p:form) || (False:form)) [3]
    from MATCH_ACCEPT_TAC GL_or_right_th;
  (|-- :form->bool) ((p:form) || (False:form) --> (p:form)) /\
  (|-- :form->bool) ((p:form) --> (p:form) || (False:form)) [4]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_iff_def]),4;
|miz}));;

let GL_or_lid_th = Miz3_inline.prove
 (`!p. |-- (False || p <-> p)`,
  ("@binding:GL/gl.ml:698:4:GL_or_lid_th:0", {miz|!(p:form). (|-- :form->bool) ((False:form) || (p:form) <-> (p:form)) [1]
proof
  let p be form;
  (|-- :form->bool) ((False:form) || (p:form) --> (p:form)) [2]
    by REWRITE_TAC [GL_disj_imp; GL_imp_refl_th; GL_ex_falso_th];
  (|-- :form->bool) ((p:form) --> (False:form) || (p:form)) [3]
    from MATCH_ACCEPT_TAC GL_or_left_th;
  (|-- :form->bool) ((False:form) || (p:form) --> (p:form)) /\
  (|-- :form->bool) ((p:form) --> (False:form) || (p:form)) [4]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_iff_def]),4;
|miz}));;

let GL_or_assoc_left_th = Miz3_inline.prove
 (`!p q r. |-- (p || (q || r) --> (p || q) || r)`,
  ("@binding:GL/gl.ml:704:4:GL_or_assoc_left_th:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool)
    ((p:form) || (q:form) || (r:form) -->
     ((p:form) || (q:form)) || (r:form)) [1]
proof
  let p q r be form;
  (|-- :form->bool) ((p:form) --> ((p:form) || (q:form)) || (r:form)) /\
  (|-- :form->bool) ((q:form) --> ((p:form) || (q:form)) || (r:form)) /\
  (|-- :form->bool) ((r:form) --> ((p:form) || (q:form)) || (r:form)) [2]
    by MESON_TAC [GL_or_left_th; GL_or_right_th; GL_imp_trans];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_disj_imp]),2;
|miz}));;

let GL_or_assoc_right_th = Miz3_inline.prove
 (`!p q r. |-- ((p || q) || r --> p || (q || r))`,
  ("@binding:GL/gl.ml:709:4:GL_or_assoc_right_th:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool)
    (((p:form) || (q:form)) || (r:form) -->
     (p:form) || (q:form) || (r:form)) [1]
proof
  let p q r be form;
  ((|-- :form->bool) ((p:form) --> (p:form) || (q:form) || (r:form)) /\
   (|-- :form->bool) ((q:form) --> (p:form) || (q:form) || (r:form))) /\
  (|-- :form->bool) ((r:form) --> (p:form) || (q:form) || (r:form)) [2]
    by MESON_TAC [GL_or_left_th; GL_or_right_th; GL_imp_trans];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_disj_imp]),2;
|miz}));;

let GL_or_assoc_th = Miz3_inline.prove
 (`!p q r. |-- (p || (q || r) <-> (p || q) || r)`,
  ("@binding:GL/gl.ml:714:4:GL_or_assoc_th:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool)
    ((p:form) || (q:form) || (r:form) <->
     ((p:form) || (q:form)) || (r:form)) [1] by REWRITE_TAC [GL_iff_def; GL_or_assoc_left_th; GL_or_assoc_right_th];
|miz}));;

let GL_and_or_ldistrib_th = Miz3_inline.prove
 (`!p q r. |-- (p && (q || r) <-> p && q || p && r)`,
  ("@binding:GL/gl.ml:718:4:GL_and_or_ldistrib_th:0", {miz|!(p:form) (q:form) (r:form).
    (|-- :form->bool)
    ((p:form) && ((q:form) || (r:form)) <->
     (p:form) && (q:form) || (p:form) && (r:form)) [1]
proof
  !(q:form) (p:form) (r:form).
      (|-- :form->bool)
      ((p:form) && ((q:form) || (r:form)) <->
       (p:form) && (q:form) || (p:form) && (r:form)) [2]
  proof
    let q p r be form;
    (|-- :form->bool)
    ((p:form) && (q:form) --> (p:form) && (q:form) || (p:form) && (r:form)) [3]
      by MATCH_ACCEPT_TAC GL_or_right_th;
    (|-- :form->bool)
    ((p:form) -->
     (q:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_shunt),3;
    (|-- :form->bool)
    ((q:form) -->
     (p:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_swap),4;
    (|-- :form->bool)
    ((p:form) && (r:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [6]
      from MATCH_ACCEPT_TAC GL_or_left_th;
    (|-- :form->bool)
    ((p:form) -->
     (r:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_shunt),6;
    (|-- :form->bool)
    ((r:form) -->
     (p:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_swap),7;
    (|-- :form->bool)
    ((q:form) -->
     (p:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) /\
    (|-- :form->bool)
    ((r:form) -->
     (p:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [9]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,8;
    (|-- :form->bool)
    ((q:form) || (r:form) -->
     (p:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_disj_imp]),9;
    (|-- :form->bool)
    ((p:form) -->
     (q:form) || (r:form) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [11]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_swap),10;
    (|-- :form->bool)
    ((p:form) && ((q:form) || (r:form)) -->
     (p:form) && (q:form) || (p:form) && (r:form)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_ante_conj),11;
    (|-- :form->bool) ((p:form) --> (q:form) --> (p:form)) [13]
      from MATCH_ACCEPT_TAC GL_axiom_addimp;
    (|-- :form->bool) ((p:form) && (q:form) --> (p:form)) [14]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_ante_conj),13;
    (|-- :form->bool) ((q:form) --> (q:form) || (r:form)) [15]
      from MATCH_ACCEPT_TAC GL_or_right_th;
    (|-- :form->bool) ((p:form) --> (q:form) --> (q:form) || (r:form)) [16]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_add_assum),15;
    (|-- :form->bool) ((p:form) && (q:form) --> (q:form) || (r:form)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_ante_conj),16;
    (|-- :form->bool) ((p:form) && (q:form) --> (p:form)) /\
    (|-- :form->bool) ((p:form) && (q:form) --> (q:form) || (r:form)) [18]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT CONJ_TAC),14,17;
    (|-- :form->bool)
    ((p:form) && (q:form) --> (p:form) && ((q:form) || (r:form))) [19]
      by MIZ3_HOL_BRANCHES [] 1 (TRY (MATCH_MP_TAC GL_and_intro)),18;
    (|-- :form->bool) ((p:form) --> (r:form) --> (p:form)) [20]
      from MATCH_ACCEPT_TAC GL_axiom_addimp;
    (|-- :form->bool) ((p:form) && (r:form) --> (p:form)) [21]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_ante_conj),20;
    (|-- :form->bool) ((r:form) --> (q:form) || (r:form)) [22]
      from MATCH_ACCEPT_TAC GL_or_left_th;
    (|-- :form->bool) ((p:form) --> (r:form) --> (q:form) || (r:form)) [23]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_add_assum),22;
    (|-- :form->bool) ((p:form) && (r:form) --> (q:form) || (r:form)) [24]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_ante_conj),23;
    (|-- :form->bool) ((p:form) && (r:form) --> (p:form)) /\
    (|-- :form->bool) ((p:form) && (r:form) --> (q:form) || (r:form)) [25]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT CONJ_TAC),21,24;
    (|-- :form->bool)
    ((p:form) && (r:form) --> (p:form) && ((q:form) || (r:form))) [26]
      by MIZ3_HOL_BRANCHES [] 1 (TRY (MATCH_MP_TAC GL_and_intro)),25;
    (|-- :form->bool)
    ((p:form) && ((q:form) || (r:form)) -->
     (p:form) && (q:form) || (p:form) && (r:form)) /\
    (|-- :form->bool)
    ((p:form) && (q:form) --> (p:form) && ((q:form) || (r:form))) /\
    (|-- :form->bool)
    ((p:form) && (r:form) --> (p:form) && ((q:form) || (r:form))) [27]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),12,19,26;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_iff_def; GL_disj_imp]),27;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let GL_not_true_th = Miz3_inline.prove
 (`|-- (Not True <-> False)`,
  ("@binding:GL/gl.ml:731:4:GL_not_true_th:0", {miz|(|-- :form->bool) (Not (True:form) <-> (False:form)) [1]
proof
  (|-- :form->bool) (Not Not (True:form) <-> (True:form)) [2]
    by MATCH_ACCEPT_TAC GL_not_not_th;
  (|-- :form->bool) ((True:form) <-> Not Not (True:form)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GL_iff_sym]),2;
  (|-- :form->bool) ((True:form) <-> Not Not (True:form)) /\
  (|-- :form->bool) (True:form) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_truth_th]),3;
  ?(p:form).
      (|-- :form->bool) ((p:form) <-> Not Not (True:form)) /\
      (|-- :form->bool) (p:form) [5]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "True")),4;
  (|-- :form->bool) (Not Not (True:form)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_mp),5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_iff_def; GL_ex_falso_th; GSYM GL_not_def]),6;
|miz}));;

let GL_and_subst_right_th = Miz3_inline.prove
 (`!p q1 q2. |-- ((q1 <-> q2) --> (p && q1 <-> p && q2))`,
  ("@binding:GL/gl.ml:738:4:GL_and_subst_right_th:0", {miz|!(p:form) (q1:form) (q2:form).
    (|-- :form->bool)
    (((q1:form) <-> (q2:form)) -->
     ((p:form) && (q1:form) <-> (p:form) && (q2:form))) [1]
proof
  !(q1:form) (p:form) (q2:form).
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) -->
       ((p:form) && (q1:form) <-> (p:form) && (q2:form))) [2]
  proof
    let q1 p q2 be form;
    !(q1:form) (p:form) (q2:form).
        (|-- :form->bool)
        (((q1:form) <-> (q2:form)) -->
         (p:form) && (q1:form) -->
         (p:form) && (q2:form)) [3]
    proof
      let q1 p q2 be form;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) --> (p:form)) [4]
        by MESON_TAC [GL_and_left_th; GL_and_right_th; GL_imp_trans];
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       (q1:form)) [5] from MESON_TAC [GL_and_right_th; GL_imp_trans];
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       ((q1:form) <-> (q2:form))) /\
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       (q1:form)) [6]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and_left_th]),5;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       ((q1:form) <-> (q2:form)) && (q1:form)) [7]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),6;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) <->
       ((q1:form) --> (q2:form)) && ((q2:form) --> (q1:form))) [8]
        from MATCH_ACCEPT_TAC GL_iff_def_th;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) -->
       ((q1:form) --> (q2:form)) && ((q2:form) --> (q1:form))) [9]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_imp1),8;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) -->
       ((q1:form) --> (q2:form)) && ((q2:form) --> (q1:form))) /\
      (|-- :form->bool)
      (((q1:form) --> (q2:form)) && ((q2:form) --> (q1:form)) -->
       (q1:form) -->
       (q2:form)) [10]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and_left_th]),9;
      ?(q:form).
          (|-- :form->bool) (((q1:form) <-> (q2:form)) --> (q:form)) /\
          (|-- :form->bool) ((q:form) --> (q1:form) --> (q2:form)) [11]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q1 --> q2) && (q2 --> q1)")),10;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) --> (q1:form) --> (q2:form)) [12]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),11;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) -->
       ((q1:form) <-> (q2:form))) /\
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) --> (q1:form) --> (q2:form)) [13]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and_left_th]),12;
      ?(q:form).
          (|-- :form->bool)
          (((q1:form) <-> (q2:form)) && (q1:form) --> (q:form)) /\
          (|-- :form->bool) ((q:form) --> (q1:form) --> (q2:form)) [14]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q1 <-> q2)")),13;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) -->
       (q1:form) -->
       (q2:form)) [15]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),14;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) -->
       (q1:form) -->
       (q2:form)) /\
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) --> (q1:form)) [16]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and_right_th]),15;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) -->
       ((q1:form) --> (q2:form)) && (q1:form)) [17]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),16;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) -->
       ((q1:form) --> (q2:form)) && (q1:form)) /\
      (|-- :form->bool)
      (((q1:form) --> (q2:form)) && (q1:form) --> (q2:form)) [18]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_modusponens_th]),17;
      ?(q:form).
          (|-- :form->bool)
          (((q1:form) <-> (q2:form)) && (q1:form) --> (q:form)) /\
          (|-- :form->bool) ((q:form) --> (q2:form)) [19]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q1 --> q2) && q1")),18;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) --> (q2:form)) [20]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),19;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       ((q1:form) <-> (q2:form)) && (q1:form)) /\
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (q1:form) --> (q2:form)) [21]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,20;
      ?(q:form).
          (|-- :form->bool)
          (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
           (q:form)) /\
          (|-- :form->bool) ((q:form) --> (q2:form)) [22]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q1 <-> q2) && q1")),21;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       (q2:form)) [23]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),22;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) --> (p:form)) /\
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       (q2:form)) [24] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,23;
      (|-- :form->bool)
      (((q1:form) <-> (q2:form)) && (p:form) && (q1:form) -->
       (p:form) && (q2:form)) [25]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),24;
    qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_shunt),25;
    !(p:form) (q1:form) (q2:form).
        (|-- :form->bool)
        (((q1:form) <-> (q2:form)) -->
         (p:form) && (q1:form) -->
         (p:form) && (q2:form)) [26]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),3;
    (|-- :form->bool)
    (((q1:form) <-> (q2:form)) -->
     ((p:form) && (q1:form) --> (p:form) && (q2:form)) &&
     ((p:form) && (q2:form) --> (p:form) && (q1:form))) [27] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term "!p q1 q2. |-- ((q1 <-> q2) --> (p && q1 --> p && q2))")
  (fun th ->
     then_ (MATCH_MP_TAC GL_and_intro)
       (MESON_TAC
          [th;
          GL_and_comm_th;
          GL_imp_trans;
          GL_iff_def_th;
          GL_iff_imp1;
          GL_iff_imp2]))),26;
    (|-- :form->bool)
    (((p:form) && (q1:form) <-> (p:form) && (q2:form)) <->
     ((p:form) && (q1:form) --> (p:form) && (q2:form)) &&
     ((p:form) && (q2:form) --> (p:form) && (q1:form))) [28]
      from MATCH_ACCEPT_TAC GL_iff_def_th;
    (|-- :form->bool)
    (((p:form) && (q1:form) --> (p:form) && (q2:form)) &&
     ((p:form) && (q2:form) --> (p:form) && (q1:form)) -->
     ((p:form) && (q1:form) <-> (p:form) && (q2:form))) [29]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_imp2),28;
    (|-- :form->bool)
    (((q1:form) <-> (q2:form)) -->
     ((p:form) && (q1:form) --> (p:form) && (q2:form)) &&
     ((p:form) && (q2:form) --> (p:form) && (q1:form))) /\
    (|-- :form->bool)
    (((p:form) && (q1:form) --> (p:form) && (q2:form)) &&
     ((p:form) && (q2:form) --> (p:form) && (q1:form)) -->
     ((p:form) && (q1:form) <-> (p:form) && (q2:form))) [30]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),27,29;
    ?(q:form).
        (|-- :form->bool) (((q1:form) <-> (q2:form)) --> (q:form)) /\
        (|-- :form->bool)
        ((q:form) -->
         ((p:form) && (q1:form) <-> (p:form) && (q2:form))) [31]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p && q1 --> p && q2) && (p && q2 --> p && q1)")),30;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),31;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let GL_and_subst_left_th = Miz3_inline.prove
 (`!p1 p2 q. |-- ((p1 <-> p2) --> (p1 && q <-> p2 && q))`,
  ("@binding:GL/gl.ml:763:4:GL_and_subst_left_th:0", {miz|!(p1:form) (p2:form) (q:form).
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) -->
     ((p1:form) && (q:form) <-> (p2:form) && (q:form))) [1]
proof
  let p1 p2 q be form;
  !(p1:form) (p2:form) (q:form).
      (|-- :form->bool)
      (((p1:form) <-> (p2:form)) -->
       (p1:form) && (q:form) -->
       (p2:form) && (q:form)) [2]
  proof
    let p1 p2 q be form;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) --> (p1:form)) [3]
      by MESON_TAC [GL_and_right_th; GL_and_left_th; GL_imp_trans];
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) -->
     ((p1:form) <-> (p2:form))) /\
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) --> (p1:form)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and_left_th]),3;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) -->
     ((p1:form) <-> (p2:form)) && (p1:form)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),4;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) <->
     ((p1:form) --> (p2:form)) && ((p2:form) --> (p1:form))) [6]
      from MATCH_ACCEPT_TAC GL_iff_def_th;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) -->
     ((p1:form) --> (p2:form)) && ((p2:form) --> (p1:form))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_imp1),6;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) -->
     ((p1:form) --> (p2:form)) && ((p2:form) --> (p1:form))) /\
    (|-- :form->bool)
    (((p1:form) --> (p2:form)) && ((p2:form) --> (p1:form)) -->
     (p1:form) -->
     (p2:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and_left_th]),7;
    ?(q:form).
        (|-- :form->bool) (((p1:form) <-> (p2:form)) --> (q:form)) /\
        (|-- :form->bool) ((q:form) --> (p1:form) --> (p2:form)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p1 --> p2) && (p2 --> p1)")),8;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) --> (p1:form) --> (p2:form)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),9;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) -->
     ((p1:form) <-> (p2:form))) /\
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) --> (p1:form) --> (p2:form)) [11]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and_left_th]),10;
    ?(q:form).
        (|-- :form->bool)
        (((p1:form) <-> (p2:form)) && (p1:form) --> (q:form)) /\
        (|-- :form->bool) ((q:form) --> (p1:form) --> (p2:form)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p1 <-> p2)")),11;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) -->
     (p1:form) -->
     (p2:form)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),12;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) -->
     (p1:form) -->
     (p2:form)) /\
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) --> (p1:form)) [14]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and_right_th]),13;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) -->
     ((p1:form) --> (p2:form)) && (p1:form)) [15]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),14;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) -->
     ((p1:form) --> (p2:form)) && (p1:form)) /\
    (|-- :form->bool)
    (((p1:form) --> (p2:form)) && (p1:form) --> (p2:form)) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_modusponens_th]),15;
    ?(q:form).
        (|-- :form->bool)
        (((p1:form) <-> (p2:form)) && (p1:form) --> (q:form)) /\
        (|-- :form->bool) ((q:form) --> (p2:form)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p1 --> p2) && p1")),16;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) --> (p2:form)) [18]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),17;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) -->
     ((p1:form) <-> (p2:form)) && (p1:form)) /\
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) --> (p2:form)) [19]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,18;
    ?(q':form).
        (|-- :form->bool)
        (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) -->
         (q':form)) /\
        (|-- :form->bool) ((q':form) --> (p2:form)) [20]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p1 <-> p2) && p1")),19;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) --> (p2:form)) [21]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),20;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) --> (q:form)) [22]
      from MESON_TAC [GL_and_left_th; GL_and_right_th; GL_imp_trans];
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) --> (p2:form)) /\
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) --> (q:form)) [23]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),21,22;
    (|-- :form->bool)
    (((p1:form) <-> (p2:form)) && (p1:form) && (q:form) -->
     (p2:form) && (q:form)) [24]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),23;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_shunt),24;
  (|-- :form->bool)
  (((p1:form) <-> (p2:form)) -->
   ((p1:form) && (q:form) --> (p2:form) && (q:form)) &&
   ((p2:form) && (q:form) --> (p1:form) && (q:form))) [25] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term "!p1 p2 q. |-- ((p1 <-> p2) --> (p1 && q --> p2 && q))")
  (fun th ->
     then_ (MATCH_MP_TAC GL_and_intro)
       (MESON_TAC
          [th;
          GL_and_comm_th;
          GL_imp_trans;
          GL_iff_def_th;
          GL_iff_imp1;
          GL_iff_imp2]))),2;
  (|-- :form->bool)
  (((p1:form) && (q:form) <-> (p2:form) && (q:form)) <->
   ((p1:form) && (q:form) --> (p2:form) && (q:form)) &&
   ((p2:form) && (q:form) --> (p1:form) && (q:form))) [26]
    from MATCH_ACCEPT_TAC GL_iff_def_th;
  (|-- :form->bool)
  (((p1:form) && (q:form) --> (p2:form) && (q:form)) &&
   ((p2:form) && (q:form) --> (p1:form) && (q:form)) -->
   ((p1:form) && (q:form) <-> (p2:form) && (q:form))) [27]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_imp2),26;
  (|-- :form->bool)
  (((p1:form) <-> (p2:form)) -->
   ((p1:form) && (q:form) --> (p2:form) && (q:form)) &&
   ((p2:form) && (q:form) --> (p1:form) && (q:form))) /\
  (|-- :form->bool)
  (((p1:form) && (q:form) --> (p2:form) && (q:form)) &&
   ((p2:form) && (q:form) --> (p1:form) && (q:form)) -->
   ((p1:form) && (q:form) <-> (p2:form) && (q:form))) [28]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),25,27;
  ?(q':form).
      (|-- :form->bool) (((p1:form) <-> (p2:form)) --> (q':form)) /\
      (|-- :form->bool)
      ((q':form) --> ((p1:form) && (q:form) <-> (p2:form) && (q:form))) [29]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p1 && q --> p2 && q) && (p2 && q --> p1 && q)")),28;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),29;
|miz}));;

let GL_contrapos_th = Miz3_inline.prove
 (`!p q. |-- ((p --> q) --> (Not q --> Not p))`,
  ("@binding:GL/gl.ml:788:4:GL_contrapos_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (((p:form) --> (q:form)) --> Not (q:form) --> Not (p:form)) [1]
proof
  !(q:form) (p:form).
      (|-- :form->bool)
      (((p:form) --> (q:form)) --> Not (q:form) --> Not (p:form)) [2]
  proof
    let q p be form;
    (|-- :form->bool) (Not (q:form) <-> (q:form) --> (False:form)) [3]
      by MATCH_ACCEPT_TAC GL_axiom_not;
    (|-- :form->bool) (Not (q:form) --> (q:form) --> (False:form)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_imp1),3;
    (|-- :form->bool)
    (((q:form) --> (False:form)) && ((p:form) --> (q:form)) -->
     (p:form) -->
     (False:form)) [5] from MESON_TAC [GL_ante_conj; GL_imp_trans_th];
    (|-- :form->bool) (((p:form) --> (False:form)) --> Not (p:form)) [6]
      from MESON_TAC [GL_axiom_not; GL_iff_imp2];
    (|-- :form->bool)
    (((q:form) --> (False:form)) && ((p:form) --> (q:form)) -->
     (p:form) -->
     (False:form)) /\
    (|-- :form->bool) (((p:form) --> (False:form)) --> Not (p:form)) [7]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,6;
    ?(q':form).
        (|-- :form->bool)
        (((q:form) --> (False:form)) && ((p:form) --> (q:form)) -->
         (q':form)) /\
        (|-- :form->bool) ((q':form) --> Not (p:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "p --> False")),7;
    (|-- :form->bool)
    (((q:form) --> (False:form)) && ((p:form) --> (q:form)) -->
     Not (p:form)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),8;
    (|-- :form->bool)
    (((q:form) --> (False:form)) -->
     ((p:form) --> (q:form)) -->
     Not (p:form)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_shunt),9;
    (|-- :form->bool) (Not (q:form) --> (q:form) --> (False:form)) /\
    (|-- :form->bool)
    (((q:form) --> (False:form)) -->
     ((p:form) --> (q:form)) -->
     Not (p:form)) [11] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,10;
    ?(q':form).
        (|-- :form->bool) (Not (q:form) --> (q':form)) /\
        (|-- :form->bool)
        ((q':form) --> ((p:form) --> (q:form)) --> Not (p:form)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q --> False)")),11;
    (|-- :form->bool)
    (Not (q:form) --> ((p:form) --> (q:form)) --> Not (p:form)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),12;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_swap),13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let GL_contrapos_eq_th = Miz3_inline.prove
 (`!p q. |-- ((p --> q) <-> (Not q --> Not p))`,
  ("@binding:GL/gl.ml:798:4:GL_contrapos_eq_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    ((p:form) --> (q:form) <-> Not (q:form) --> Not (p:form)) [1]
proof
  !(p:form) (q:form).
      (|-- :form->bool)
      ((Not (q:form) --> Not (p:form)) --> (p:form) --> (q:form)) [2]
  proof
    let p be form;
    !(q:form).
        (|-- :form->bool)
        ((Not (q:form) --> Not (p:form)) --> (p:form) --> (q:form)) [3]
    proof
      let q be form;
      (|-- :form->bool)
      ((Not (q:form) --> Not (p:form)) -->
       Not Not (p:form) -->
       Not Not (q:form)) [4] by MATCH_ACCEPT_TAC GL_contrapos_th;
      (|-- :form->bool) (Not Not (p:form) <-> (p:form)) /\
      (|-- :form->bool) (Not Not (q:form) <-> (q:form)) [5]
        from MESON_TAC [GL_not_not_th];
      (|-- :form->bool)
      (Not Not (p:form) --> Not Not (q:form) <-> (p:form) --> (q:form)) [6]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_subst),5;
      (|-- :form->bool)
      ((Not Not (p:form) --> Not Not (q:form)) -->
       (p:form) -->
       (q:form)) [7]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_imp1),6;
      (|-- :form->bool)
      ((Not (q:form) --> Not (p:form)) -->
       Not Not (p:form) -->
       Not Not (q:form)) /\
      (|-- :form->bool)
      ((Not Not (p:form) --> Not Not (q:form)) -->
       (p:form) -->
       (q:form)) [8] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,7;
      ?(q':form).
          (|-- :form->bool)
          ((Not (q:form) --> Not (p:form)) --> (q':form)) /\
          (|-- :form->bool) ((q':form) --> (p:form) --> (q:form)) [9]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Not (Not p) --> Not (Not q)")),8;
    qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),9;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "!p q. |-- ((Not q --> Not p) --> (p --> q))")
  (fun th -> MESON_TAC [th; GL_iff_def; GL_contrapos_th])),2;
|miz}));;

let GL_iff_sym_th = Miz3_inline.prove
 (`!p q. |-- ((p <-> q) --> (q <-> p))`,
  ("@binding:GL/gl.ml:808:4:GL_iff_sym_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (((p:form) <-> (q:form)) --> ((q:form) <-> (p:form))) [1]
proof
  !(q:form) (p:form).
      (|-- :form->bool)
      (((p:form) <-> (q:form)) --> ((q:form) <-> (p:form))) [2]
  proof
    let q p be form;
    (|-- :form->bool)
    (((p:form) <-> (q:form)) -->
     ((p:form) --> (q:form)) && ((q:form) --> (p:form))) [3]
      by MESON_TAC [GL_iff_def_th; GL_iff_imp1];
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     ((q:form) --> (p:form)) && ((p:form) --> (q:form))) [4]
      from MESON_TAC [GL_and_comm_th; GL_iff_imp1];
    (|-- :form->bool)
    (((q:form) --> (p:form)) && ((p:form) --> (q:form)) -->
    ((q:form) <-> (p:form))) [5]
      from MESON_TAC [GL_iff_def_th; GL_iff_imp2];
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     ((q:form) --> (p:form)) && ((p:form) --> (q:form))) /\
    (|-- :form->bool)
    (((q:form) --> (p:form)) && ((p:form) --> (q:form)) -->
     ((q:form) <-> (p:form))) [6]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,5;
    ?(q':form).
        (|-- :form->bool)
        (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
         (q':form)) /\
        (|-- :form->bool) ((q':form) --> ((q:form) <-> (p:form))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(q --> p) && (p --> q)")),6;
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     ((q:form) <-> (p:form))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),7;
    (|-- :form->bool)
    (((p:form) <-> (q:form)) -->
     ((p:form) --> (q:form)) && ((q:form) --> (p:form))) /\
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     ((q:form) <-> (p:form))) [9]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,8;
    ?(q':form).
        (|-- :form->bool) (((p:form) <-> (q:form)) --> (q':form)) /\
        (|-- :form->bool) ((q':form) --> ((q:form) <-> (p:form))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p --> q) && (q --> p)")),9;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let GL_de_morgan_or_th = Miz3_inline.prove
 (`!p q. |-- (Not (p || q) <-> Not p && Not q)`,
  ("@binding:GL/gl.ml:818:4:GL_de_morgan_or_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (Not ((p:form) || (q:form)) <-> Not (p:form) && Not (q:form)) [1]
proof
  let p q be form;
  (|-- :form->bool)
  ((p:form) || (q:form) <-> Not (Not (p:form) && Not (q:form))) [2]
    by MATCH_ACCEPT_TAC GL_axiom_or;
  (|-- :form->bool)
  (Not ((p:form) || (q:form)) <->
   Not Not (Not (p:form) && Not (q:form))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_not_subst),2;
  (|-- :form->bool)
  (Not Not (Not (p:form) && Not (q:form)) <->
   Not (p:form) && Not (q:form)) [4] from MATCH_ACCEPT_TAC GL_not_not_th;
  (|-- :form->bool)
  (Not ((p:form) || (q:form)) <->
   Not Not (Not (p:form) && Not (q:form))) /\
  (|-- :form->bool)
  (Not Not (Not (p:form) && Not (q:form)) <->
   Not (p:form) && Not (q:form)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,4;
  ?(q':form).
      (|-- :form->bool) (Not ((p:form) || (q:form)) <-> (q':form)) /\
      (|-- :form->bool) ((q':form) <-> Not (p:form) && Not (q:form)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Not (Not (Not p && Not q))")),5;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_trans),6;
|miz}));;

let GL_crysippus_th = Miz3_inline.prove
 (`!p q. |-- (Not (p --> q) <-> p && Not q)`,
  ("@binding:GL/gl.ml:825:4:GL_crysippus_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (Not ((p:form) --> (q:form)) <-> (p:form) && Not (q:form)) [1]
proof
  let p q be form;
  (|-- :form->bool) ((p:form) <-> (p:form)) [2]
    by MATCH_ACCEPT_TAC GL_iff_refl_th;
  (|-- :form->bool) ((q:form) <-> Not Not (q:form)) [3]
    from MESON_TAC [GL_not_not_th; GL_iff_sym];
  (|-- :form->bool)
  (Not Not (q:form) <-> Not (q:form) --> (False:form)) [4]
    from MATCH_ACCEPT_TAC GL_axiom_not;
  (|-- :form->bool) ((q:form) <-> Not Not (q:form)) /\
  (|-- :form->bool)
  (Not Not (q:form) <-> Not (q:form) --> (False:form)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,4;
  ?(q':form).
      (|-- :form->bool) ((q:form) <-> (q':form)) /\
      (|-- :form->bool) ((q':form) <-> Not (q:form) --> (False:form)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Not (Not q)")),5;
  (|-- :form->bool) ((q:form) <-> Not (q:form) --> (False:form)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_trans),6;
  (|-- :form->bool) ((p:form) <-> (p:form)) /\
  (|-- :form->bool) ((q:form) <-> Not (q:form) --> (False:form)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,7;
  (|-- :form->bool)
  ((p:form) --> (q:form) <->
   (p:form) --> Not (q:form) --> (False:form)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_subst),8;
  (|-- :form->bool)
  (Not ((p:form) --> (q:form)) <->
   Not ((p:form) --> Not (q:form) --> (False:form))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_not_subst),9;
  (|-- :form->bool)
  (Not ((p:form) --> Not (q:form) --> (False:form)) <->
   ((p:form) --> Not (q:form) --> (False:form)) --> (False:form)) [11]
    from MATCH_ACCEPT_TAC GL_axiom_not;
  (|-- :form->bool)
  (Not ((p:form) --> (q:form)) <->
   Not ((p:form) --> Not (q:form) --> (False:form))) /\
  (|-- :form->bool)
  (Not ((p:form) --> Not (q:form) --> (False:form)) <->
   ((p:form) --> Not (q:form) --> (False:form)) --> (False:form)) [12]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),10,11;
  ?(q':form).
      (|-- :form->bool) (Not ((p:form) --> (q:form)) <-> (q':form)) /\
      (|-- :form->bool)
      ((q':form) <->
       ((p:form) --> Not (q:form) --> (False:form)) --> (False:form)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Not (p --> Not q --> False)")),12;
  (|-- :form->bool)
  (Not ((p:form) --> (q:form)) <->
   ((p:form) --> Not (q:form) --> (False:form)) --> (False:form)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_trans),13;
  (|-- :form->bool)
  (((p:form) --> Not (q:form) --> (False:form)) --> (False:form) <->
   (p:form) && Not (q:form)) [15]
    from MESON_TAC [GL_axiom_and; GL_iff_sym];
  (|-- :form->bool)
  (Not ((p:form) --> (q:form)) <->
   ((p:form) --> Not (q:form) --> (False:form)) --> (False:form)) /\
  (|-- :form->bool)
  (((p:form) --> Not (q:form) --> (False:form)) --> (False:form) <->
   (p:form) && Not (q:form)) [16]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),14,15;
  ?(q':form).
      (|-- :form->bool) (Not ((p:form) --> (q:form)) <-> (q':form)) /\
      (|-- :form->bool) ((q':form) <-> (p:form) && Not (q:form)) [17]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(p --> Not q --> False) --> False")),16;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_trans),17;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Substitution.                                                             *)
(* ------------------------------------------------------------------------- *)

let SUBST = new_recursive_definition form_RECURSION
  `(!f. SUBST f True = True) /\
   (!f. SUBST f False = False) /\
   (!f a. SUBST f (Atom a) = f a) /\
   (!f p. SUBST f (Not p) = Not (SUBST f p)) /\
   (!f p q. SUBST f (p && q) = SUBST f p && SUBST f q) /\
   (!f p q. SUBST f (p || q) = SUBST f p || SUBST f q) /\
   (!f p q. SUBST f (p --> q) = SUBST f p --> SUBST f q) /\
   (!f p q. SUBST f (p <-> q) = SUBST f p <-> SUBST f q) /\
   (!f p. SUBST f (Box p) = Box (SUBST f p))`;;

let SUBST_IMP = Miz3_inline.prove
 (`!f p. |-- p ==> |-- (SUBST f p)`,
  ("@binding:GL/gl.ml:853:4:SUBST_IMP:0", {miz|!(f:(char)list->form) (p:form).
    (|-- :form->bool) (p:form)
    ==> (|-- :form->bool)
        ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
        (p:form)) [1]
proof
  let f be (char)list->form;
  !(q:form) (p:form).
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
      ((p:form) --> (q:form) --> (p:form))) [2]
  proof
    let q p be form;
    (GLaxiom:form->bool)
    ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
    ((p:form) --> (q:form) --> (p:form))) [3]
      by REWRITE_TAC [GLaxiom_RULES; SUBST];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT1 GLproves_RULES)),3;
  !(q:form) (p:form) (r:form).
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
      (((p:form) --> (q:form) --> (r:form)) -->
       ((p:form) --> (q:form)) -->
       (p:form) -->
       (r:form))) [4]
  proof
    let q p r be form;
    (GLaxiom:form->bool)
    ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
    (((p:form) --> (q:form) --> (r:form)) -->
     ((p:form) --> (q:form)) -->
     (p:form) -->
     (r:form))) [5] from REWRITE_TAC [GLaxiom_RULES; SUBST];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT1 GLproves_RULES)),5;
  !(p:form).
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
      ((((p:form) --> (False:form)) --> (False:form)) --> (p:form))) [6]
  proof
    let p be form;
    (GLaxiom:form->bool)
    ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
    ((((p:form) --> (False:form)) --> (False:form)) --> (p:form))) [7]
      from REWRITE_TAC [GLaxiom_RULES; SUBST];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT1 GLproves_RULES)),7;
  !(p:form) (q:form).
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
      (((p:form) <-> (q:form)) --> (p:form) --> (q:form))) [8]
  proof
    let p q be form;
    (GLaxiom:form->bool)
    ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
    (((p:form) <-> (q:form)) --> (p:form) --> (q:form))) [9]
      from REWRITE_TAC [GLaxiom_RULES; SUBST];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT1 GLproves_RULES)),9;
  !(q:form) (p:form).
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
      (((p:form) <-> (q:form)) --> (q:form) --> (p:form))) [10]
  proof
    let q p be form;
    (GLaxiom:form->bool)
    ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
    (((p:form) <-> (q:form)) --> (q:form) --> (p:form))) [11]
      from REWRITE_TAC [GLaxiom_RULES; SUBST];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT1 GLproves_RULES)),11;
  !(p:form) (q:form).
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
      (((p:form) --> (q:form)) -->
       ((q:form) --> (p:form)) -->
       ((p:form) <-> (q:form)))) [12]
  proof
    let p q be form;
    (GLaxiom:form->bool)
    ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
    (((p:form) --> (q:form)) -->
     ((q:form) --> (p:form)) -->
     ((p:form) <-> (q:form)))) [13]
      from REWRITE_TAC [GLaxiom_RULES; SUBST];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT1 GLproves_RULES)),13;
  (GLaxiom:form->bool)
  ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
  ((True:form) <-> (False:form) --> (False:form))) [14]
    from REWRITE_TAC [GLaxiom_RULES; SUBST];
  (|-- :form->bool)
  ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
  ((True:form) <-> (False:form) --> (False:form))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT1 GLproves_RULES)),14;
  !(p:form).
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
      (Not (p:form) <-> (p:form) --> (False:form))) [16]
  proof
    let p be form;
    (GLaxiom:form->bool)
    ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
    (Not (p:form) <-> (p:form) --> (False:form))) [17]
      from REWRITE_TAC [GLaxiom_RULES; SUBST];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT1 GLproves_RULES)),17;
  !(p:form) (q:form).
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
      ((p:form) && (q:form) <->
       ((p:form) --> (q:form) --> (False:form)) --> (False:form))) [18]
  proof
    let p q be form;
    (GLaxiom:form->bool)
    ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
    ((p:form) && (q:form) <->
     ((p:form) --> (q:form) --> (False:form)) --> (False:form))) [19]
      from REWRITE_TAC [GLaxiom_RULES; SUBST];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT1 GLproves_RULES)),19;
  !(p:form) (q:form).
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
      ((p:form) || (q:form) <-> Not (Not (p:form) && Not (q:form)))) [20]
  proof
    let p q be form;
    (GLaxiom:form->bool)
    ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
    ((p:form) || (q:form) <-> Not (Not (p:form) && Not (q:form)))) [21]
      from REWRITE_TAC [GLaxiom_RULES; SUBST];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT1 GLproves_RULES)),21;
  !(p:form) (q:form).
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
      (Box ((p:form) --> (q:form)) --> Box (p:form) --> Box (q:form))) [22]
  proof
    let p q be form;
    (GLaxiom:form->bool)
    ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
    (Box ((p:form) --> (q:form)) --> Box (p:form) --> Box (q:form))) [23]
      from REWRITE_TAC [GLaxiom_RULES; SUBST];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT1 GLproves_RULES)),23;
  !(p:form).
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
      (Box (Box (p:form) --> (p:form)) --> Box (p:form))) [24]
  proof
    let p be form;
    (GLaxiom:form->bool)
    ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
    (Box (Box (p:form) --> (p:form)) --> Box (p:form))) [25]
      from REWRITE_TAC [GLaxiom_RULES; SUBST];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT1 GLproves_RULES)),25;
  (!(p:form) (q:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       ((p:form) --> (q:form) --> (p:form)))) /\
  (!(p:form) (q:form) (r:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (((p:form) --> (q:form) --> (r:form)) -->
        ((p:form) --> (q:form)) -->
        (p:form) -->
        (r:form)))) /\
  (!(p:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       ((((p:form) --> (False:form)) --> (False:form)) --> (p:form)))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (((p:form) <-> (q:form)) --> (p:form) --> (q:form)))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (((p:form) <-> (q:form)) --> (q:form) --> (p:form)))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (((p:form) --> (q:form)) -->
        ((q:form) --> (p:form)) -->
        ((p:form) <-> (q:form))))) /\
  (|-- :form->bool)
  ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
  ((True:form) <-> (False:form) --> (False:form))) /\
  (!(p:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (Not (p:form) <-> (p:form) --> (False:form)))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       ((p:form) && (q:form) <->
        ((p:form) --> (q:form) --> (False:form)) --> (False:form)))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       ((p:form) || (q:form) <-> Not (Not (p:form) && Not (q:form))))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (Box ((p:form) --> (q:form)) --> Box (p:form) --> Box (q:form)))) /\
  (!(p:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (Box (Box (p:form) --> (p:form)) --> Box (p:form)))) [26]
    by MIZ3_HOL_BRANCHES [] 12 (REPEAT STRIP_TAC),2,4,6,8,10,12,15,16,18,20,22,24;
  !(p:form).
      (GLaxiom:form->bool) (p:form)
      ==> (|-- :form->bool)
          ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
          (p:form)) [27]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GLaxiom_INDUCT),26;
  (!(p:form) (q:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
        (p:form) -->
        (SUBST:((char)list->form)->form->form) (f:(char)list->form)
        (q:form)) /\
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (p:form))
       ==> (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (q:form))) /\
  (!(p:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (p:form))
       ==> (|-- :form->bool)
           (Box (SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (p:form))) [28] from REWRITE_TAC [SUBST; GLproves_RULES];
  (!(p:form).
       (GLaxiom:form->bool) (p:form)
       ==> (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (p:form))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
        (p:form) -->
        (SUBST:((char)list->form)->form->form) (f:(char)list->form)
        (q:form)) /\
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (p:form))
       ==> (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (q:form))) /\
  (!(p:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (p:form))
       ==> (|-- :form->bool)
           (Box (SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (p:form))) [29]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),27,28;
  (!(p:form).
       (GLaxiom:form->bool) (p:form)
       ==> (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (p:form))) /\
  (!(p:form) (q:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       ((p:form) --> (q:form))) /\
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (p:form))
       ==> (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (q:form))) /\
  (!(p:form).
       (|-- :form->bool)
       ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (p:form))
       ==> (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (Box (p:form)))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBST]),29;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GLproves_INDUCT),30;
|miz}));;

let SUBSTITUTION_LEMMA = Miz3_inline.prove
 (`!f p q. |-- (p <-> q) ==> |-- (SUBST f p <-> SUBST f q)`,
  ("@binding:GL/gl.ml:863:4:SUBSTITUTION_LEMMA:0", {miz|!(f:(char)list->form) (p:form) (q:form).
    (|-- :form->bool) ((p:form) <-> (q:form))
    ==> (|-- :form->bool)
        ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
         (p:form) <->
         (SUBST:((char)list->form)->form->form) (f:(char)list->form)
         (q:form)) [1] by REWRITE_TAC [GSYM SUBST; SUBST_IMP];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* SUBST_IFF.                                                                *)
(* ------------------------------------------------------------------------- *)

let GL_iff_subst = Miz3_inline.prove
 (`!p p' q q'. |-- (p <-> p') /\ |-- (q <-> q')
               ==> |-- ((p <-> q) <-> (p' <-> q'))`,
  ("@binding:GL/gl.ml:871:4:GL_iff_subst:0", {miz|!(p:form) (p':form) (q:form) (q':form).
    (|-- :form->bool) ((p:form) <-> (p':form)) /\
    (|-- :form->bool) ((q:form) <-> (q':form))
    ==> (|-- :form->bool)
        (((p:form) <-> (q:form)) <-> (p':form) <-> (q':form)) [1]
proof
  !(p:form) (q:form) (p':form) (q':form).
      (|-- :form->bool) ((q:form) <-> (q':form))
      ==> (|-- :form->bool) ((p:form) <-> (p':form))
      ==> (|-- :form->bool)
          (((p:form) <-> (q:form)) --> ((p':form) <-> (q':form))) [2]
  proof
    let p q p' q' be form;
    assume (|-- :form->bool) ((q:form) <-> (q':form)) [3];
    assume (|-- :form->bool) ((p:form) <-> (p':form)) [4];
    (|-- :form->bool)
    (((p:form) <-> (q:form)) -->
     ((p:form) --> (q:form)) && ((q:form) --> (p:form))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [GL_iff_def_th; GL_iff_imp1]),4,3;
    (|-- :form->bool) ((p':form) --> (p:form)) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [GL_iff_imp2]),4,3;
    (|-- :form->bool)
    (((p:form) --> (q:form)) --> (p:form) --> (q:form)) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (MATCH_ACCEPT_TAC GL_imp_refl_th),4,3;
    (|-- :form->bool)
    ((p:form) --> ((p:form) --> (q:form)) --> (q:form)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_swap),4,3,7;
    (|-- :form->bool)
    ((p:form) && ((p:form) --> (q:form)) --> (q:form)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_ante_conj),4,3,8;
    (|-- :form->bool) ((q:form) --> (q':form)) [10]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [GL_iff_imp1]),4,3;
    (|-- :form->bool)
    ((p:form) && ((p:form) --> (q:form)) --> (q:form)) /\
    (|-- :form->bool) ((q:form) --> (q':form)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,9,10;
    ?(q'':form).
        (|-- :form->bool)
        ((p:form) && ((p:form) --> (q:form)) --> (q'':form)) /\
        (|-- :form->bool) ((q'':form) --> (q':form)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "q:form")),4,3,11;
    (|-- :form->bool)
    ((p:form) && ((p:form) --> (q:form)) --> (q':form)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_trans),4,3,12;
    (|-- :form->bool)
    ((p:form) --> ((p:form) --> (q:form)) --> (q':form)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_shunt),4,3,13;
    (|-- :form->bool) ((p':form) --> (p:form)) /\
    (|-- :form->bool)
    ((p:form) --> ((p:form) --> (q:form)) --> (q':form)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,6,14;
    ?(q'':form).
        (|-- :form->bool) ((p':form) --> (q'':form)) /\
        (|-- :form->bool)
        ((q'':form) --> ((p:form) --> (q:form)) --> (q':form)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "p:form")),4,3,15;
    (|-- :form->bool)
    ((p':form) --> ((p:form) --> (q:form)) --> (q':form)) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_trans),4,3,16;
    (|-- :form->bool)
    (((p:form) --> (q:form)) --> (p':form) --> (q':form)) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_swap),4,3,17;
    (|-- :form->bool)
    (((p:form) --> (q:form)) -->
     ((q:form) --> (p:form)) -->
     (p':form) -->
     (q':form)) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_insert),4,3,18;
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     (p':form) -->
     (q':form)) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_ante_conj),4,3,19;
    (|-- :form->bool) ((q':form) --> (q:form)) [21]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [GL_iff_imp2]),4,3;
    (|-- :form->bool) ((p:form) --> (p':form)) [22]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [GL_iff_imp1]),4,3;
    (|-- :form->bool)
    (((q:form) --> (p:form)) --> (q:form) --> (p':form)) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_add_assum),4,3,22;
    (|-- :form->bool)
    ((q:form) --> ((q:form) --> (p:form)) --> (p':form)) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_swap),4,3,23;
    (|-- :form->bool) ((q':form) --> (q:form)) /\
    (|-- :form->bool)
    ((q:form) --> ((q:form) --> (p:form)) --> (p':form)) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,21,24;
    ?(q'':form).
        (|-- :form->bool) ((q':form) --> (q'':form)) /\
        (|-- :form->bool)
        ((q'':form) --> ((q:form) --> (p:form)) --> (p':form)) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "q:form")),4,3,25;
    (|-- :form->bool)
    ((q':form) --> ((q:form) --> (p:form)) --> (p':form)) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_trans),4,3,26;
    (|-- :form->bool)
    (((q:form) --> (p:form)) --> (q':form) --> (p':form)) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_swap),4,3,27;
    (|-- :form->bool)
    (((p:form) --> (q:form)) -->
     ((q:form) --> (p:form)) -->
     (q':form) -->
     (p':form)) [29]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_add_assum),4,3,28;
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     (q':form) -->
     (p':form)) [30]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_ante_conj),4,3,29;
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     (p':form) -->
     (q':form)) /\
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     (q':form) -->
     (p':form)) [31]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,20,30;
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     ((p':form) --> (q':form)) && ((q':form) --> (p':form))) [32]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_and_intro),4,3,31;
    (|-- :form->bool)
    (((p':form) --> (q':form)) && ((q':form) --> (p':form)) -->
     ((p':form) <-> (q':form))) [33]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [GL_iff_def_th; GL_iff_imp2]),4,3;
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     ((p':form) --> (q':form)) && ((q':form) --> (p':form))) /\
    (|-- :form->bool)
    (((p':form) --> (q':form)) && ((q':form) --> (p':form)) -->
     ((p':form) <-> (q':form))) [34]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,32,33;
    ?(q'':form).
        (|-- :form->bool)
        (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
         (q'':form)) /\
        (|-- :form->bool) ((q'':form) --> ((p':form) <-> (q':form))) [35]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(p' --> q') && (q' --> p')")),4,3,34;
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     ((p':form) <-> (q':form))) [36]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_trans),4,3,35;
    (|-- :form->bool)
    (((p:form) <-> (q:form)) -->
     ((p:form) --> (q:form)) && ((q:form) --> (p:form))) /\
    (|-- :form->bool)
    (((p:form) --> (q:form)) && ((q:form) --> (p:form)) -->
     ((p':form) <-> (q':form))) [37]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,5,36;
    ?(q'':form).
        (|-- :form->bool) (((p:form) <-> (q:form)) --> (q'':form)) /\
        (|-- :form->bool) ((q'':form) --> ((p':form) <-> (q':form))) [38]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(p --> q) && (q --> p)")),4,3,37;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_trans),4,3,38;
  !(p:form) (q:form) (p':form) (q':form).
      (|-- :form->bool) ((p:form) <-> (p':form)) /\
      (|-- :form->bool) ((q:form) <-> (q':form))
      ==> (|-- :form->bool)
          (((p:form) <-> (q:form)) --> ((p':form) <-> (q':form))) [39]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!p q p' q'.\r\n                |-- (p <-> p') /\\ |-- (q <-> q')\r\n                ==> |-- ((p <-> q) --> (p' <-> q'))")
  (fun th ->
     then_ (then_ (REPEAT STRIP_TAC) (REWRITE_TAC [GL_iff_def]))
       (ASM_MESON_TAC [th; GL_iff_sym]))),39;
|miz}));;

let GL_box_iff_th = Miz3_inline.prove
 (`!p q. |-- (Box (p <-> q) --> (Box p <-> Box q))`,
  ("@binding:GL/gl.ml:900:4:GL_box_iff_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (Box ((p:form) <-> (q:form)) --> (Box (p:form) <-> Box (q:form))) [1]
proof
  let p q be form;
  (|-- :form->bool) (((p:form) <-> (q:form)) --> (p:form) --> (q:form)) [2]
    by MATCH_ACCEPT_TAC GL_axiom_iffimp1;
  (|-- :form->bool)
  (Box ((p:form) <-> (q:form)) --> Box ((p:form) --> (q:form))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_box),2;
  (|-- :form->bool)
  (Box ((p:form) <-> (q:form)) --> Box ((p:form) --> (q:form))) /\
  (|-- :form->bool)
  (Box ((p:form) --> (q:form)) --> Box (p:form) --> Box (q:form)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_axiom_boximp]),3;
  ?(q':form).
      (|-- :form->bool) (Box ((p:form) <-> (q:form)) --> (q':form)) /\
      (|-- :form->bool) ((q':form) --> Box (p:form) --> Box (q:form)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Box (p --> q)")),4;
  (|-- :form->bool)
  (Box ((p:form) <-> (q:form)) --> Box (p:form) --> Box (q:form)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),5;
  (|-- :form->bool) (((p:form) <-> (q:form)) --> (q:form) --> (p:form)) [7]
    from MATCH_ACCEPT_TAC GL_axiom_iffimp2;
  (|-- :form->bool)
  (Box ((p:form) <-> (q:form)) --> Box ((q:form) --> (p:form))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_box),7;
  (|-- :form->bool)
  (Box ((p:form) <-> (q:form)) --> Box ((q:form) --> (p:form))) /\
  (|-- :form->bool)
  (Box ((q:form) --> (p:form)) --> Box (q:form) --> Box (p:form)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_axiom_boximp]),8;
  ?(q':form).
      (|-- :form->bool) (Box ((p:form) <-> (q:form)) --> (q':form)) /\
      (|-- :form->bool) ((q':form) --> Box (q:form) --> Box (p:form)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Box (q --> p)")),9;
  (|-- :form->bool)
  (Box ((p:form) <-> (q:form)) --> Box (q:form) --> Box (p:form)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),10;
  (|-- :form->bool)
  (Box ((p:form) <-> (q:form)) --> Box (p:form) --> Box (q:form)) /\
  (|-- :form->bool)
  (Box ((p:form) <-> (q:form)) --> Box (q:form) --> Box (p:form)) [12]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),6,11;
  (|-- :form->bool)
  (Box ((p:form) <-> (q:form)) -->
   (Box (p:form) --> Box (q:form)) && (Box (q:form) --> Box (p:form))) [13]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_and_intro),12;
  (|-- :form->bool)
  ((Box (p:form) <-> Box (q:form)) <->
   (Box (p:form) --> Box (q:form)) && (Box (q:form) --> Box (p:form))) [14]
    from MATCH_ACCEPT_TAC GL_iff_def_th;
  (|-- :form->bool)
  ((Box (p:form) --> Box (q:form)) && (Box (q:form) --> Box (p:form)) -->
   (Box (p:form) <-> Box (q:form))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_iff_imp2),14;
  (|-- :form->bool)
  (Box ((p:form) <-> (q:form)) -->
   (Box (p:form) --> Box (q:form)) && (Box (q:form) --> Box (p:form))) /\
  (|-- :form->bool)
  ((Box (p:form) --> Box (q:form)) && (Box (q:form) --> Box (p:form)) -->
   (Box (p:form) <-> Box (q:form))) [16]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),13,15;
  ?(q':form).
      (|-- :form->bool) (Box ((p:form) <-> (q:form)) --> (q':form)) /\
      (|-- :form->bool) ((q':form) --> (Box (p:form) <-> Box (q:form))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(Box p --> Box q) && (Box q --> Box p)")),16;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_trans),17;
|miz}));;

let GL_box_iff = Miz3_inline.prove
 (`!p q. |-- (Box (p <-> q)) ==> |-- (Box p <-> Box q)`,
  ("@binding:GL/gl.ml:913:4:GL_box_iff:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) (Box ((p:form) <-> (q:form)))
    ==> (|-- :form->bool) (Box (p:form) <-> Box (q:form)) [1]
proof
  let p q be form;
  assume (|-- :form->bool) (Box ((p:form) <-> (q:form))) [2];
  (|-- :form->bool) (((p:form) <-> (q:form)) --> (p:form) --> (q:form)) /\
  (|-- :form->bool) (Box ((p:form) <-> (q:form))) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GL_axiom_iffimp1]),2;
  ?(p':form).
      (|-- :form->bool) ((p':form) --> (p:form) --> (q:form)) /\
      (|-- :form->bool) (Box (p':form)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "(p <-> q)")),2,3;
  (|-- :form->bool) (Box ((p:form) --> (q:form))) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_box_moduspones),2,4;
  (|-- :form->bool)
  (Box ((p:form) --> (q:form)) --> Box (p:form) --> Box (q:form)) /\
  (|-- :form->bool) (Box ((p:form) --> (q:form))) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GL_axiom_boximp]),2,5;
  ?(p':form).
      (|-- :form->bool) ((p':form) --> Box (p:form) --> Box (q:form)) /\
      (|-- :form->bool) (p':form) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "Box (p --> q)")),2,6;
  (|-- :form->bool) (Box (p:form) --> Box (q:form)) [8]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_modusponens),2,7;
  (|-- :form->bool) (((p:form) <-> (q:form)) --> (q:form) --> (p:form)) /\
  (|-- :form->bool) (Box ((p:form) <-> (q:form))) [9]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GL_axiom_iffimp2]),2;
  ?(p':form).
      (|-- :form->bool) ((p':form) --> (q:form) --> (p:form)) /\
      (|-- :form->bool) (Box (p':form)) [10]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "(p <-> q)")),2,9;
  (|-- :form->bool) (Box ((q:form) --> (p:form))) [11]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_box_moduspones),2,10;
  (|-- :form->bool)
  (Box ((q:form) --> (p:form)) --> Box (q:form) --> Box (p:form)) /\
  (|-- :form->bool) (Box ((q:form) --> (p:form))) [12]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GL_axiom_boximp]),2,11;
  ?(p':form).
      (|-- :form->bool) ((p':form) --> Box (q:form) --> Box (p:form)) /\
      (|-- :form->bool) (p':form) [13]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "Box (q --> p)")),2,12;
  (|-- :form->bool) (Box (q:form) --> Box (p:form)) [14]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_modusponens),2,13;
  (|-- :form->bool) (Box (p:form) --> Box (q:form)) /\
  (|-- :form->bool) (Box (q:form) --> Box (p:form)) [15]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,8,14;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC GL_imp_antisym),2,15;
|miz}));;

let GL_box_subst = Miz3_inline.prove
 (`!p q. |-- (p <-> q) ==> |-- (Box p <-> Box q)`,
  ("@binding:GL/gl.ml:925:4:GL_box_subst:0", {miz|!(p:form) (q:form).
    (|-- :form->bool) ((p:form) <-> (q:form))
    ==> (|-- :form->bool) (Box (p:form) <-> Box (q:form)) [1] by SIMP_TAC [GL_box_iff; GL_necessitation];
|miz}));;

let SUBST_IFF = Miz3_inline.prove
 (`!f g p. (!a. |-- (f a <-> g a)) ==> |-- (SUBST f p <-> SUBST g p)`,
  ("@binding:GL/gl.ml:929:4:SUBST_IFF:0", {miz|!(f:(char)list->form) (g:(char)list->form) (p:form).
    (!(a:(char)list).
         (|-- :form->bool)
         ((f:(char)list->form) (a:(char)list) <->
          (g:(char)list->form) (a:(char)list)))
    ==> (|-- :form->bool)
        ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
         (p:form) <->
         (SUBST:((char)list->form)->form->form) (g:(char)list->form)
         (p:form)) [1]
proof
  let f be (char)list->form;
  !(g:(char)list->form) (p:form).
      (!(a:(char)list).
           (|-- :form->bool)
           ((f:(char)list->form) (a:(char)list) <->
            (g:(char)list->form) (a:(char)list)))
      ==> (|-- :form->bool)
          ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (p:form) <->
           (SUBST:((char)list->form)->form->form) (g:(char)list->form)
           (p:form)) [2]
  proof
    let g be (char)list->form;
    (!(a:(char)list).
         (|-- :form->bool)
         ((f:(char)list->form) (a:(char)list) <->
          (g:(char)list->form) (a:(char)list)))
    ==> (!(p:form).
             (|-- :form->bool)
             ((SUBST:((char)list->form)->form->form)
              (f:(char)list->form)
              (p:form) <->
              (SUBST:((char)list->form)->form->form)
              (g:(char)list->form)
              (p:form))) [3]
    proof
      assume !(a:(char)list).
                 (|-- :form->bool)
                 ((f:(char)list->form) (a:(char)list) <->
                  (g:(char)list->form) (a:(char)list)) [4];
      !(a:form).
          (|-- :form->bool)
          ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (a:form) <->
           (SUBST:((char)list->form)->form->form) (g:(char)list->form)
           (a:form))
          ==> (|-- :form->bool)
              (Not (SUBST:((char)list->form)->form->form)
                   (f:(char)list->form)
                   (a:form) <->
               Not (SUBST:((char)list->form)->form->form)
                   (g:(char)list->form)
                   (a:form)) [5]
      proof
        let a be form;
        assume (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a:form)) [6];
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_not_subst),4,6,6;
      !(a0:form) (a1:form).
          (|-- :form->bool)
          ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (a1:form) <->
           (SUBST:((char)list->form)->form->form) (g:(char)list->form)
           (a1:form))
          ==> (|-- :form->bool)
              ((SUBST:((char)list->form)->form->form)
               (f:(char)list->form)
               (a0:form) <->
               (SUBST:((char)list->form)->form->form)
               (g:(char)list->form)
               (a0:form))
          ==> (|-- :form->bool)
              ((SUBST:((char)list->form)->form->form)
               (f:(char)list->form)
               (a0:form) &&
               (SUBST:((char)list->form)->form->form)
               (f:(char)list->form)
               (a1:form) <->
               (SUBST:((char)list->form)->form->form)
               (g:(char)list->form)
               (a0:form) &&
               (SUBST:((char)list->form)->form->form)
               (g:(char)list->form)
               (a1:form)) [7]
      proof
        let a0 a1 be form;
        assume (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a1:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a1:form)) [8];
        assume (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a0:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a0:form)) [9];
        (|-- :form->bool)
        ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
         (a0:form) <->
         (SUBST:((char)list->form)->form->form) (g:(char)list->form)
         (a0:form)) /\
        (|-- :form->bool)
        ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
         (a1:form) <->
         (SUBST:((char)list->form)->form->form) (g:(char)list->form)
         (a1:form)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,9,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC GL_and_subst_th),4,9,8,10;
      !(a0:form) (a1:form).
          (|-- :form->bool)
          ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (a1:form) <->
           (SUBST:((char)list->form)->form->form) (g:(char)list->form)
           (a1:form))
          ==> (|-- :form->bool)
              ((SUBST:((char)list->form)->form->form)
               (f:(char)list->form)
               (a0:form) <->
               (SUBST:((char)list->form)->form->form)
               (g:(char)list->form)
               (a0:form))
          ==> (|-- :form->bool)
              ((SUBST:((char)list->form)->form->form)
               (f:(char)list->form)
               (a0:form) ||
               (SUBST:((char)list->form)->form->form)
               (f:(char)list->form)
               (a1:form) <->
               (SUBST:((char)list->form)->form->form)
               (g:(char)list->form)
               (a0:form) ||
               (SUBST:((char)list->form)->form->form)
               (g:(char)list->form)
               (a1:form)) [11]
      proof
        let a0 a1 be form;
        assume (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a1:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a1:form)) [12];
        assume (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a0:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a0:form)) [13];
        (|-- :form->bool)
        ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
         (a0:form) <->
         (SUBST:((char)list->form)->form->form) (g:(char)list->form)
         (a0:form)) /\
        (|-- :form->bool)
        ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
         (a1:form) <->
         (SUBST:((char)list->form)->form->form) (g:(char)list->form)
         (a1:form)) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,13,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC GL_or_subst_th),4,13,12,14;
      !(a0:form) (a1:form).
          (|-- :form->bool)
          ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (a1:form) <->
           (SUBST:((char)list->form)->form->form) (g:(char)list->form)
           (a1:form))
          ==> (|-- :form->bool)
              ((SUBST:((char)list->form)->form->form)
               (f:(char)list->form)
               (a0:form) <->
               (SUBST:((char)list->form)->form->form)
               (g:(char)list->form)
               (a0:form))
          ==> (|-- :form->bool)
              ((SUBST:((char)list->form)->form->form)
               (f:(char)list->form)
               (a0:form) -->
               (SUBST:((char)list->form)->form->form)
               (f:(char)list->form)
               (a1:form) <->
               (SUBST:((char)list->form)->form->form)
               (g:(char)list->form)
               (a0:form) -->
               (SUBST:((char)list->form)->form->form)
               (g:(char)list->form)
               (a1:form)) [15]
      proof
        let a0 a1 be form;
        assume (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a1:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a1:form)) [16];
        assume (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a0:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a0:form)) [17];
        (|-- :form->bool)
        ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
         (a0:form) <->
         (SUBST:((char)list->form)->form->form) (g:(char)list->form)
         (a0:form)) /\
        (|-- :form->bool)
        ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
         (a1:form) <->
         (SUBST:((char)list->form)->form->form) (g:(char)list->form)
         (a1:form)) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,17,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC GL_imp_subst),4,17,16,18;
      !(a0:form) (a1:form).
          (|-- :form->bool)
          ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (a1:form) <->
           (SUBST:((char)list->form)->form->form) (g:(char)list->form)
           (a1:form))
          ==> (|-- :form->bool)
              ((SUBST:((char)list->form)->form->form)
               (f:(char)list->form)
               (a0:form) <->
               (SUBST:((char)list->form)->form->form)
               (g:(char)list->form)
               (a0:form))
          ==> (|-- :form->bool)
              (((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a0:form) <->
                (SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a1:form)) <->
               (SUBST:((char)list->form)->form->form)
               (g:(char)list->form)
               (a0:form) <->
               (SUBST:((char)list->form)->form->form)
               (g:(char)list->form)
               (a1:form)) [19]
      proof
        let a0 a1 be form;
        assume (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a1:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a1:form)) [20];
        assume (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a0:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a0:form)) [21];
        (|-- :form->bool)
        ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
         (a0:form) <->
         (SUBST:((char)list->form)->form->form) (g:(char)list->form)
         (a0:form)) /\
        (|-- :form->bool)
        ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
         (a1:form) <->
         (SUBST:((char)list->form)->form->form) (g:(char)list->form)
         (a1:form)) [22]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,21,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC GL_iff_subst),4,21,20,22;
      !(a:form).
          (|-- :form->bool)
          ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
           (a:form) <->
           (SUBST:((char)list->form)->form->form) (g:(char)list->form)
           (a:form))
          ==> (|-- :form->bool)
              (Box (SUBST:((char)list->form)->form->form)
                   (f:(char)list->form)
                   (a:form) <->
               Box (SUBST:((char)list->form)->form->form)
                   (g:(char)list->form)
                   (a:form)) [23]
      proof
        let a be form;
        assume (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a:form)) [24];
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_box_subst),4,24,24;
      (!(a:form).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a:form))
           ==> (|-- :form->bool)
               (Not (SUBST:((char)list->form)->form->form)
                    (f:(char)list->form)
                    (a:form) <->
                Not (SUBST:((char)list->form)->form->form)
                    (g:(char)list->form)
                    (a:form))) /\
      (!(a0:form) (a1:form).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a0:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a0:form)) /\
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a1:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a1:form))
           ==> (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a0:form) &&
                (SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a1:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a0:form) &&
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a1:form))) /\
      (!(a0:form) (a1:form).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a0:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a0:form)) /\
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a1:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a1:form))
           ==> (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a0:form) ||
                (SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a1:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a0:form) ||
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a1:form))) /\
      (!(a0:form) (a1:form).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a0:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a0:form)) /\
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a1:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a1:form))
           ==> (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a0:form) -->
                (SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (a1:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a0:form) -->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a1:form))) /\
      (!(a0:form) (a1:form).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a0:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a0:form)) /\
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a1:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a1:form))
           ==> (|-- :form->bool)
               (((SUBST:((char)list->form)->form->form)
                 (f:(char)list->form)
                 (a0:form) <->
                 (SUBST:((char)list->form)->form->form)
                 (f:(char)list->form)
                 (a1:form)) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a0:form) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (a1:form))) /\
      (!(a:form).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a:form))
           ==> (|-- :form->bool)
               (Box (SUBST:((char)list->form)->form->form)
                    (f:(char)list->form)
                    (a:form) <->
                Box (SUBST:((char)list->form)->form->form)
                    (g:(char)list->form)
                    (a:form))) [25]
        by MIZ3_HOL_BRANCHES [""] 6 (REPEAT STRIP_TAC),4,5,7,11,15,19,23;
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (False:form) <->
       (SUBST:((char)list->form)->form->form) (g:(char)list->form)
       (False:form)) /\
      (|-- :form->bool)
      ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
       (True:form) <->
       (SUBST:((char)list->form)->form->form) (g:(char)list->form)
       (True:form)) /\
      (!(a:(char)list).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            ((Atom:(char)list->form) (a:(char)list)) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            ((Atom:(char)list->form) (a:(char)list)))) /\
      (!(a:form).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a:form))
           ==> (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (Not (a:form)) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (Not (a:form)))) /\
      (!(a0:form) (a1:form).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a0:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a0:form)) /\
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a1:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a1:form))
           ==> (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                ((a0:form) && (a1:form)) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                ((a0:form) && (a1:form)))) /\
      (!(a0:form) (a1:form).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a0:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a0:form)) /\
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a1:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a1:form))
           ==> (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                ((a0:form) || (a1:form)) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                ((a0:form) || (a1:form)))) /\
      (!(a0:form) (a1:form).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a0:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a0:form)) /\
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a1:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a1:form))
           ==> (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                ((a0:form) --> (a1:form)) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                ((a0:form) --> (a1:form)))) /\
      (!(a0:form) (a1:form).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a0:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a0:form)) /\
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a1:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a1:form))
           ==> (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                ((a0:form) <-> (a1:form)) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                ((a0:form) <-> (a1:form)))) /\
      (!(a:form).
           (|-- :form->bool)
           ((SUBST:((char)list->form)->form->form) (f:(char)list->form)
            (a:form) <->
            (SUBST:((char)list->form)->form->form) (g:(char)list->form)
            (a:form))
           ==> (|-- :form->bool)
               ((SUBST:((char)list->form)->form->form)
                (f:(char)list->form)
                (Box (a:form)) <->
                (SUBST:((char)list->form)->form->form)
                (g:(char)list->form)
                (Box (a:form)))) [26]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SUBST; GL_iff_refl_th]),4,25;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC form_INDUCT),4,26;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* ----------------------------------------------------------------------- *)
(* Some modal propositional schemas and derived rules.                     *)
(* ----------------------------------------------------------------------- *)

let GL_box_and_th = Miz3_inline.prove
 (`!p q. |-- (Box(p && q) --> (Box p && Box q))`,
  ("@binding:GL/gl.ml:945:4:GL_box_and_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (Box ((p:form) && (q:form)) --> Box (p:form) && Box (q:form)) [1] by MESON_TAC [GL_and_intro; GL_imp_box; GL_and_left_th; GL_and_right_th];
|miz}));;

let GL_box_and_inv_th = Miz3_inline.prove
 (`!p q. |-- ((Box p && Box q) --> Box (p && q))`,
  ("@binding:GL/gl.ml:949:4:GL_box_and_inv_th:0", {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (Box (p:form) && Box (q:form) --> Box ((p:form) && (q:form))) [1] by MESON_TAC
  [GL_ante_conj;
  GL_imp_trans;
  GL_imp_box;
  GL_and_pair_th;
  GL_axiom_boximp;
  GL_shunt];
|miz}));;

let GL_schema_4 = Miz3_inline.prove
 (`!p. |-- (Box p --> Box (Box p))`,
  ("@binding:GL/gl.ml:954:4:GL_schema_4:0", {miz|!(p:form). (|-- :form->bool) (Box (p:form) --> Box Box (p:form)) [1] by MESON_TAC
  [GL_axiom_lob;
  GL_imp_box;
  GL_and_pair_th;
  GL_and_intro;
  GL_shunt;
  GL_imp_trans;
  GL_and_right_th;
  GL_and_left_th;
  GL_box_and_th];
|miz}));;

let GL_dot_box = Miz3_inline.prove
 (`!p. |-- (Box p --> Box p && Box (Box p))`,
  ("@binding:GL/gl.ml:959:4:GL_dot_box:0", {miz|!(p:form).
    (|-- :form->bool)
    (Box (p:form) --> Box (p:form) && Box Box (p:form)) [1] by MESON_TAC [GL_imp_refl_th; GL_schema_4; GL_and_intro];
|miz}));;

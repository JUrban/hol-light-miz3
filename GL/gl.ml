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
  ("@binding:GL/gl.ml:38:4:GL_axiom_addimp:0", {miz|forall p q. |-- (p --> q --> p) by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_distribimp = Miz3_inline.prove
 (`!p q r. |-- ((p --> q --> r) --> (p --> q) --> (p --> r))`,
  ("@binding:GL/gl.ml:42:4:GL_axiom_distribimp:0", {miz|forall p q r. |-- ((p --> q --> r) --> (p --> q) --> p --> r) by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_doubleneg = Miz3_inline.prove
 (`!p. |-- (((p --> False) --> False) --> p)`,
  ("@binding:GL/gl.ml:46:4:GL_axiom_doubleneg:0", {miz|forall p. |-- (((p --> False) --> False) --> p) by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_iffimp1 = Miz3_inline.prove
 (`!p q. |-- ((p <-> q) --> p --> q)`,
  ("@binding:GL/gl.ml:50:4:GL_axiom_iffimp1:0", {miz|forall p q. |-- ((p <-> q) --> p --> q) by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_iffimp2 = Miz3_inline.prove
 (`!p q. |-- ((p <-> q) --> q --> p)`,
  ("@binding:GL/gl.ml:54:4:GL_axiom_iffimp2:0", {miz|forall p q. |-- ((p <-> q) --> q --> p) by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_impiff = Miz3_inline.prove
 (`!p q. |-- ((p --> q) --> (q --> p) --> (p <-> q))`,
  ("@binding:GL/gl.ml:58:4:GL_axiom_impiff:0", {miz|forall p q. |-- ((p --> q) --> (q --> p) --> (p <-> q)) by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_true = Miz3_inline.prove
 (`|-- (True <-> (False --> False))`,
  ("@binding:GL/gl.ml:62:4:GL_axiom_true:0", {miz||-- (True <-> False --> False) by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_not = Miz3_inline.prove
 (`!p. |-- (Not p <-> (p --> False))`,
  ("@binding:GL/gl.ml:66:4:GL_axiom_not:0", {miz|forall p. |-- (Not p <-> p --> False) by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_and = Miz3_inline.prove
 (`!p q. |-- ((p && q) <-> (p --> q --> False) --> False)`,
  ("@binding:GL/gl.ml:70:4:GL_axiom_and:0", {miz|forall p q. |-- (p && q <-> (p --> q --> False) --> False) by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_or = Miz3_inline.prove
 (`!p q. |-- ((p || q) <-> Not(Not p && Not q))`,
  ("@binding:GL/gl.ml:74:4:GL_axiom_or:0", {miz|forall p q. |-- (p || q <-> Not (Not p && Not q)) by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_boximp = Miz3_inline.prove
 (`!p q. |-- (Box (p --> q) --> Box p --> Box q)`,
  ("@binding:GL/gl.ml:78:4:GL_axiom_boximp:0", {miz|forall p q. |-- (Box (p --> q) --> Box p --> Box q) by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_axiom_lob = Miz3_inline.prove
 (`!p. |-- (Box (Box p --> p) --> Box p)`,
  ("@binding:GL/gl.ml:82:4:GL_axiom_lob:0", {miz|forall p. |-- (Box (Box p --> p) --> Box p) by MESON_TAC [GLproves_RULES; GLaxiom_RULES];
|miz}));;

let GL_modusponens = Miz3_inline.prove
 (`!p. |-- (p --> q) /\ |-- p ==> |-- q`,
  ("@binding:GL/gl.ml:86:4:GL_modusponens:0", {miz|parameter q be form;
forall p. |-- (p --> q) /\ |-- p ==> |-- q by MESON_TAC [GLproves_RULES];
|miz}));;

let GL_necessitation = Miz3_inline.prove
 (`!p. |-- p ==> |-- (Box p)`,
  ("@binding:GL/gl.ml:90:4:GL_necessitation:0", {miz|forall p. |-- p ==> |-- (Box p) by MESON_TAC [GLproves_RULES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proof of soundness w.r.t. transitive noetherian frames.                   *)
(* ------------------------------------------------------------------------- *)

let LOB_IMP_TRANSNT = Miz3_inline.prove
 (`!W R. (!x y:W. R x y ==> x IN W /\ y IN W) /\
         (!p. holds_in (W,R) (Box(Box p --> p) --> Box p))
         ==> (!x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
             WF (\x y. R y x)`,
  ("@binding:GL/gl.ml:98:4:LOB_IMP_TRANSNT:0", {miz|!W (R :W->W->bool).
    (!x y. (R :W->W->bool) x y ==> x IN W /\ y IN W) /\
    (!p. holds_in (W,(R :W->W->bool)) (Box (Box p --> p) --> Box p))
    ==> (!x y z.
             x IN W /\
             y IN W /\
             z IN W /\
             (R :W->W->bool) x y /\
             (R :W->W->bool) y z
             ==> (R :W->W->bool) x z) /\
        WF (\x y. (R :W->W->bool) y x) [1]
proof
  !W (R :W->W->bool).
      (!x y. (R :W->W->bool) x y ==> x IN W /\ y IN W) /\
      (!p w.
           w IN W
           ==> (!w'.
                    w' IN W /\ (R :W->W->bool) w w'
                    ==> (!w''.
                             w'' IN W /\ (R :W->W->bool) w' w''
                             ==> p w'')
                    ==> p w')
           ==> (!w'. w' IN W /\ (R :W->W->bool) w w' ==> p w'))
      ==> (!x y z.
               x IN W /\
               y IN W /\
               z IN W /\
               (R :W->W->bool) x y /\
               (R :W->W->bool) y z
               ==> (R :W->W->bool) x z) /\
          WF (\x y. (R :W->W->bool) y x) [2]
  proof
    let W be W->bool;
    let R be W->W->bool;
    (!p w.
    w IN W
    ==> (!w'.
        w' IN W /\ R w w'
        ==> (!w''. w'' IN W /\ R w' w'' ==> p w'')
        ==> p w')
    ==> (!w'. w' IN W /\ R w w' ==> p w'))
    ==> (!x y. R x y ==> x IN W /\ y IN W)
    ==> (!x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
    WF (\x y. R y x) [3]
    proof
      assume !p w.
                 w IN W
                 ==> (!w'.
                          w' IN W /\ R w w'
                          ==> (!w''. w'' IN W /\ R w' w'' ==> p w'')
                          ==> p w')
                 ==> (!w'. w' IN W /\ R w w' ==> p w') [4];
      assume !x y. R x y ==> x IN W /\ y IN W [5];
      !w y z. w IN W /\ y IN W /\ z IN W /\ R w y /\ R y z ==> R w z [6]
      proof
        let w be W;
        (w IN W
         ==> (!w''.
                  w'' IN W /\ R w w''
                  ==> (!w'''.
                           w''' IN W /\ R w'' w'''
                           ==> (\v.
                                    v IN W /\
                                    R w v /\
                                    (!w''.
                                         w'' IN W /\ R v w''
                                         ==> R w w''))
                               w''')
                  ==> (\v.
                           v IN W /\
                           R w v /\
                           (!w''. w'' IN W /\ R v w'' ==> R w w''))
                      w'')
         ==> (!w''.
                  w'' IN W /\ R w w''
                  ==> (\v.
                           v IN W /\
                           R w v /\
                           (!w''. w'' IN W /\ R v w'' ==> R w w''))
                      w''))
        ==> (!y z.
                 w IN W /\ y IN W /\ z IN W /\ R w y /\ R y z ==> R w z) [7]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (MESON_TAC [])),5;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term
           "\\v:W. v IN W /\\ R w v /\\ !w''. w'' IN W /\\ R v w'' ==> R w w''";
        parse_term "w:W"]))),5,4,7;
      !x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "w:W")),5,4,6;
      !P. (!x. (!y. R x y ==> P y) ==> P x) ==> (!x. P x) [9]
      proof
        let P be W->bool;
        (!x. (!y. R x y ==> P y) ==> P x) ==> (!x. P x) [10]
        proof
          assume !x. (!y. R x y ==> P y) ==> P x [11];
          !w.
              (w IN W
               ==> (!w'.
                        w' IN W /\ R w w'
                        ==> (!w''.
                                 w'' IN W /\ R w' w''
                                 ==> (\x. !w. x IN W /\ R w x ==> P x)
                                     w'')
                        ==> (\x. !w. x IN W /\ R w x ==> P x) w')
               ==> (!w'.
                        w' IN W /\ R w w'
                        ==> (\x. !w. x IN W /\ R w x ==> P x) w'))
              ==> P w [12]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [])),5,11;
          (!w.
               w IN W
               ==> (!w'.
                        w' IN W /\ R w w'
                        ==> (!w''.
                                 w'' IN W /\ R w' w''
                                 ==> (\x. !w. x IN W /\ R w x ==> P x)
                                     w'')
                        ==> (\x. !w. x IN W /\ R w x ==> P x) w')
               ==> (!w'.
                        w' IN W /\ R w w'
                        ==> (\x. !w. x IN W /\ R w x ==> P x) w'))
          ==> (!x. P x) [13]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_FORALL)),5,11,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "\\x:W. !w:W. x IN W /\\ R w x ==> P x")))),5,4,11,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),5,4,10;
      WF (\x y. R y x) [14]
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
  ("@binding:GL/gl.ml:112:4:TRANSNT_IMP_LOB:0", {miz|!(W:W->bool) R. ((forall x y. R x y ==> x IN W /\ y IN W) /\
(forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
WF (\x y. R y x)
==> (forall p. holds_in (W,R) (Box (Box p --> p) --> Box p)))
proof
  now [sufficient]
    let W be W->bool;
    let R be W->W->bool;
    thus (forall x y. R x y ==> x IN W /\ y IN W) /\
    (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
    WF (\x y. R y x)
    ==> (forall p w.
             w IN W
             ==> (forall w'.
                      w' IN W /\ R w w'
                      ==> (forall w''. w'' IN W /\ R w' w'' ==> p w'')
                      ==> p w')
             ==> (forall w'. w' IN W /\ R w w' ==> p w'))
    proof
      (forall x y. R x y ==> x IN W /\ y IN W) /\
      (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
      (forall P.
           (forall x. (forall y. R x y ==> P y) ==> P x) ==> (forall x. P x))
      ==> (forall p w.
               w IN W
               ==> (forall w'.
                        w' IN W /\ R w w'
                        ==> (forall w''. w'' IN W /\ R w' w'' ==> p w'')
                        ==> p w')
               ==> (forall w'. w' IN W /\ R w w' ==> p w')) [sufficient2]
      proof
        assume (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        (forall P.
             (forall x. (forall y. R x y ==> P y) ==> P x) ==> (forall x. P x)) [hyp];
        forall x y. R x y ==> x IN W /\ y IN W [part] by MESON_TAC, hyp;
        forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z [part2] by MESON_TAC, hyp;
        forall P.
            (forall x. (forall y. R x y ==> P y) ==> P x) ==> (forall x. P x) [part3] by MESON_TAC, hyp;
        let p be W->bool;
        let w be W;
        assume w IN W [hyp2];
        assume forall w'.
            w' IN W /\ R w w'
            ==> (forall w''. w'' IN W /\ R w' w'' ==> p w'')
            ==> p w' [hyp3];
        forall w'.
            (forall y. R w' y ==> y IN W /\ R w y ==> p y)
            ==> w' IN W /\ R w w'
            ==> p w' [sufficient3] by ASM_MESON_TAC [], part, part2, hyp2, hyp3;
      qed by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, hyp2, hyp3, sufficient3;
    qed by REWRITE_TAC [WF_IND], sufficient2;
  end;
qed by MODAL_SCHEMA_TAC, sufficient;
|miz}));;

let TRANSNT_EQ_LOB = Miz3_inline.prove
 (`!W R. (!x y:W. R x y ==> x IN W /\ y IN W)
         ==> ((!x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z
                       ==> R x z) /\
              WF (\x y. R y x) <=>
              (!p. holds_in (W,R) (Box(Box p --> p) --> Box p)))`,
  ("@binding:GL/gl.ml:121:4:TRANSNT_EQ_LOB:0", {miz|!(W:W->bool) R. ((forall x y. R x y ==> x IN W /\ y IN W)
==> ((forall x y z.
          x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
     WF (\x y. R y x) <=>
     (forall p. holds_in (W,R) (Box (Box p --> p) --> Box p))))
proof
  let W be W->bool;
  let R be W->W->bool;
  assume forall x y. R x y ==> x IN W /\ y IN W [hyp];
  now [forward]
    assume (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
    WF (\x y. R y x) [hyp2];
    thus forall p. holds_in (W,R) (Box (Box p --> p) --> Box p)
    proof
      (forall x y. R x y ==> x IN W /\ y IN W) /\
      (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
      WF (\x y. R y x) [sufficient] by ASM_REWRITE_TAC [], hyp, hyp2;
    qed by MATCH_MP_TAC TRANSNT_IMP_LOB, sufficient;
  end;
  now [backward]
    assume forall p. holds_in (W,R) (Box (Box p --> p) --> Box p) [hyp3];
    thus (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
    WF (\x y. R y x)
    proof
      (forall x y. R x y ==> x IN W /\ y IN W) /\
      (forall p. holds_in (W,R) (Box (Box p --> p) --> Box p)) [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp3;
    qed by MATCH_MP_TAC LOB_IMP_TRANSNT, sufficient2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let GLAXIOMS_TRANSNT_VALID = Miz3_inline.prove
 (`!p. GLaxiom p ==> TRANSNT:(W->bool)#(W->W->bool)->bool |= p`,
  ("@binding:GL/gl.ml:131:4:GLAXIOMS_TRANSNT_VALID:0", {miz|!p. (GLaxiom p ==> (TRANSNT :(W->bool)#(W->W->bool)->bool) |= p)
proof
  now [sufficient3]
    let f be (W->bool)#(W->W->bool);
    thus (forall p q. TRANSNT f ==> holds_in f (p --> q --> p)) /\
    (forall p q r.
         TRANSNT f
         ==> holds_in f ((p --> q --> r) --> (p --> q) --> p --> r)) /\
    (forall p. TRANSNT f ==> holds_in f (((p --> False) --> False) --> p)) /\
    (forall p q. TRANSNT f ==> holds_in f ((p <-> q) --> p --> q)) /\
    (forall p q. TRANSNT f ==> holds_in f ((p <-> q) --> q --> p)) /\
    (forall p q.
         TRANSNT f ==> holds_in f ((p --> q) --> (q --> p) --> (p <-> q))) /\
    (TRANSNT f ==> holds_in f (True <-> False --> False)) /\
    (forall p. TRANSNT f ==> holds_in f (Not p <-> p --> False)) /\
    (forall p q.
         TRANSNT f
         ==> holds_in f (p && q <-> (p --> q --> False) --> False)) /\
    (forall p q.
         TRANSNT f ==> holds_in f (p || q <-> Not (Not p && Not q))) /\
    (forall p q.
         TRANSNT f ==> holds_in f (Box (p --> q) --> Box p --> Box q)) /\
    (forall p. TRANSNT f ==> holds_in f (Box (Box p --> p) --> Box p))
    proof
      forall (W :W->bool) R.
          (~((W :W->bool) = {}) /\
           (forall x y. R x y ==> x IN (W :W->bool) /\ y IN (W :W->bool)) /\
           (forall x y z.
                x IN (W :W->bool) /\
                y IN (W :W->bool) /\
                z IN (W :W->bool) /\
                R x y /\
                R y z
                ==> R x z) /\
           WF (\x y. R y x)
           ==> (forall p q. holds_in ((W :W->bool),R) (p --> q --> p))) /\
          (~((W :W->bool) = {}) /\
           (forall x y. R x y ==> x IN (W :W->bool) /\ y IN (W :W->bool)) /\
           (forall x y z.
                x IN (W :W->bool) /\
                y IN (W :W->bool) /\
                z IN (W :W->bool) /\
                R x y /\
                R y z
                ==> R x z) /\
           WF (\x y. R y x)
           ==> (forall p q r.
                    holds_in ((W :W->bool),R)
                    ((p --> q --> r) --> (p --> q) --> p --> r))) /\
          (~((W :W->bool) = {}) /\
           (forall x y. R x y ==> x IN (W :W->bool) /\ y IN (W :W->bool)) /\
           (forall x y z.
                x IN (W :W->bool) /\
                y IN (W :W->bool) /\
                z IN (W :W->bool) /\
                R x y /\
                R y z
                ==> R x z) /\
           WF (\x y. R y x)
           ==> (forall p.
                    holds_in ((W :W->bool),R)
                    (((p --> False) --> False) --> p))) /\
          (~((W :W->bool) = {}) /\
           (forall x y. R x y ==> x IN (W :W->bool) /\ y IN (W :W->bool)) /\
           (forall x y z.
                x IN (W :W->bool) /\
                y IN (W :W->bool) /\
                z IN (W :W->bool) /\
                R x y /\
                R y z
                ==> R x z) /\
           WF (\x y. R y x)
           ==> (forall p q.
                    holds_in ((W :W->bool),R) ((p <-> q) --> p --> q))) /\
          (~((W :W->bool) = {}) /\
           (forall x y. R x y ==> x IN (W :W->bool) /\ y IN (W :W->bool)) /\
           (forall x y z.
                x IN (W :W->bool) /\
                y IN (W :W->bool) /\
                z IN (W :W->bool) /\
                R x y /\
                R y z
                ==> R x z) /\
           WF (\x y. R y x)
           ==> (forall p q.
                    holds_in ((W :W->bool),R) ((p <-> q) --> q --> p))) /\
          (~((W :W->bool) = {}) /\
           (forall x y. R x y ==> x IN (W :W->bool) /\ y IN (W :W->bool)) /\
           (forall x y z.
                x IN (W :W->bool) /\
                y IN (W :W->bool) /\
                z IN (W :W->bool) /\
                R x y /\
                R y z
                ==> R x z) /\
           WF (\x y. R y x)
           ==> (forall p q.
                    holds_in ((W :W->bool),R)
                    ((p --> q) --> (q --> p) --> (p <-> q)))) /\
          (~((W :W->bool) = {}) /\
           (forall x y. R x y ==> x IN (W :W->bool) /\ y IN (W :W->bool)) /\
           (forall x y z.
                x IN (W :W->bool) /\
                y IN (W :W->bool) /\
                z IN (W :W->bool) /\
                R x y /\
                R y z
                ==> R x z) /\
           WF (\x y. R y x)
           ==> holds_in ((W :W->bool),R) (True <-> False --> False)) /\
          (~((W :W->bool) = {}) /\
           (forall x y. R x y ==> x IN (W :W->bool) /\ y IN (W :W->bool)) /\
           (forall x y z.
                x IN (W :W->bool) /\
                y IN (W :W->bool) /\
                z IN (W :W->bool) /\
                R x y /\
                R y z
                ==> R x z) /\
           WF (\x y. R y x)
           ==> (forall p. holds_in ((W :W->bool),R) (Not p <-> p --> False))) /\
          (~((W :W->bool) = {}) /\
           (forall x y. R x y ==> x IN (W :W->bool) /\ y IN (W :W->bool)) /\
           (forall x y z.
                x IN (W :W->bool) /\
                y IN (W :W->bool) /\
                z IN (W :W->bool) /\
                R x y /\
                R y z
                ==> R x z) /\
           WF (\x y. R y x)
           ==> (forall p q.
                    holds_in ((W :W->bool),R)
                    (p && q <-> (p --> q --> False) --> False))) /\
          (~((W :W->bool) = {}) /\
           (forall x y. R x y ==> x IN (W :W->bool) /\ y IN (W :W->bool)) /\
           (forall x y z.
                x IN (W :W->bool) /\
                y IN (W :W->bool) /\
                z IN (W :W->bool) /\
                R x y /\
                R y z
                ==> R x z) /\
           WF (\x y. R y x)
           ==> (forall p q.
                    holds_in ((W :W->bool),R)
                    (p || q <-> Not (Not p && Not q)))) /\
          (~((W :W->bool) = {}) /\
           (forall x y. R x y ==> x IN (W :W->bool) /\ y IN (W :W->bool)) /\
           (forall x y z.
                x IN (W :W->bool) /\
                y IN (W :W->bool) /\
                z IN (W :W->bool) /\
                R x y /\
                R y z
                ==> R x z) /\
           WF (\x y. R y x)
           ==> (forall p q.
                    holds_in ((W :W->bool),R)
                    (Box (p --> q) --> Box p --> Box q))) /\
          (~((W :W->bool) = {}) /\
           (forall x y. R x y ==> x IN (W :W->bool) /\ y IN (W :W->bool)) /\
           (forall x y z.
                x IN (W :W->bool) /\
                y IN (W :W->bool) /\
                z IN (W :W->bool) /\
                R x y /\
                R y z
                ==> R x z) /\
           WF (\x y. R y x)
           ==> (forall p.
                    holds_in ((W :W->bool),R) (Box (Box p --> p) --> Box p))) [sufficient7]
      proof
        let W be W->bool;
        let R be W->W->bool;
        ~(W = {}) /\
        (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        WF (\x y. R y x)
        ==> (forall p q. holds_in (W,R) (p --> q --> p)) [branch] by MODAL_TAC;
        ~(W = {}) /\
        (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        WF (\x y. R y x)
        ==> (forall p q r.
                 holds_in (W,R) ((p --> q --> r) --> (p --> q) --> p --> r)) [branch2] by MODAL_TAC;
        ~(W = {}) /\
        (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        WF (\x y. R y x)
        ==> (forall p. holds_in (W,R) (((p --> False) --> False) --> p)) [branch3] by MODAL_TAC;
        ~(W = {}) /\
        (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        WF (\x y. R y x)
        ==> (forall p q. holds_in (W,R) ((p <-> q) --> p --> q)) [branch4] by MODAL_TAC;
        ~(W = {}) /\
        (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        WF (\x y. R y x)
        ==> (forall p q. holds_in (W,R) ((p <-> q) --> q --> p)) [branch5] by MODAL_TAC;
        ~(W = {}) /\
        (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        WF (\x y. R y x)
        ==> (forall p q.
                 holds_in (W,R) ((p --> q) --> (q --> p) --> (p <-> q))) [branch6] by MODAL_TAC;
        ~(W = {}) /\
        (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        WF (\x y. R y x)
        ==> holds_in (W,R) (True <-> False --> False) [branch7] by MODAL_TAC;
        ~(W = {}) /\
        (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        WF (\x y. R y x)
        ==> (forall p. holds_in (W,R) (Not p <-> p --> False)) [branch8] by MODAL_TAC;
        ~(W = {}) /\
        (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        WF (\x y. R y x)
        ==> (forall p q.
                 holds_in (W,R) (p && q <-> (p --> q --> False) --> False)) [branch9] by MODAL_TAC;
        ~(W = {}) /\
        (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        WF (\x y. R y x)
        ==> (forall p q. holds_in (W,R) (p || q <-> Not (Not p && Not q))) [branch10] by MODAL_TAC;
        ~(W = {}) /\
        (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        WF (\x y. R y x)
        ==> (forall p q. holds_in (W,R) (Box (p --> q) --> Box p --> Box q)) [branch11] by MODAL_TAC;
        ~(W = {}) /\
        (forall x y. R x y ==> x IN W /\ y IN W) /\
        (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
        WF (\x y. R y x)
        ==> (forall p. holds_in (W,R) (Box (Box p --> p) --> Box p)) [branch12] by TRY
          (then_
             (then_ (then_ STRIP_TAC (MATCH_MP_TAC TRANSNT_IMP_LOB))
                (ASM_REWRITE_TAC [])) NO_TAC);
      qed by REPEAT CONJ_TAC, branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12;
      forall (W :W->bool) R.
          (TRANSNT ((W :W->bool),R)
           ==> (forall p q. holds_in ((W :W->bool),R) (p --> q --> p))) /\
          (TRANSNT ((W :W->bool),R)
           ==> (forall p q r.
                    holds_in ((W :W->bool),R)
                    ((p --> q --> r) --> (p --> q) --> p --> r))) /\
          (TRANSNT ((W :W->bool),R)
           ==> (forall p.
                    holds_in ((W :W->bool),R)
                    (((p --> False) --> False) --> p))) /\
          (TRANSNT ((W :W->bool),R)
           ==> (forall p q.
                    holds_in ((W :W->bool),R) ((p <-> q) --> p --> q))) /\
          (TRANSNT ((W :W->bool),R)
           ==> (forall p q.
                    holds_in ((W :W->bool),R) ((p <-> q) --> q --> p))) /\
          (TRANSNT ((W :W->bool),R)
           ==> (forall p q.
                    holds_in ((W :W->bool),R)
                    ((p --> q) --> (q --> p) --> (p <-> q)))) /\
          (TRANSNT ((W :W->bool),R)
           ==> holds_in ((W :W->bool),R) (True <-> False --> False)) /\
          (TRANSNT ((W :W->bool),R)
           ==> (forall p. holds_in ((W :W->bool),R) (Not p <-> p --> False))) /\
          (TRANSNT ((W :W->bool),R)
           ==> (forall p q.
                    holds_in ((W :W->bool),R)
                    (p && q <-> (p --> q --> False) --> False))) /\
          (TRANSNT ((W :W->bool),R)
           ==> (forall p q.
                    holds_in ((W :W->bool),R)
                    (p || q <-> Not (Not p && Not q)))) /\
          (TRANSNT ((W :W->bool),R)
           ==> (forall p q.
                    holds_in ((W :W->bool),R)
                    (Box (p --> q) --> Box p --> Box q))) /\
          (TRANSNT ((W :W->bool),R)
           ==> (forall p.
                    holds_in ((W :W->bool),R) (Box (Box p --> p) --> Box p))) [sufficient6] by REWRITE_TAC [TRANSNT], sufficient7;
      forall (f :(W->bool)#(W->W->bool)).
          (TRANSNT (f :(W->bool)#(W->W->bool))
           ==> (forall p q.
                    holds_in (f :(W->bool)#(W->W->bool)) (p --> q --> p))) /\
          (TRANSNT (f :(W->bool)#(W->W->bool))
           ==> (forall p q r.
                    holds_in (f :(W->bool)#(W->W->bool))
                    ((p --> q --> r) --> (p --> q) --> p --> r))) /\
          (TRANSNT (f :(W->bool)#(W->W->bool))
           ==> (forall p.
                    holds_in (f :(W->bool)#(W->W->bool))
                    (((p --> False) --> False) --> p))) /\
          (TRANSNT (f :(W->bool)#(W->W->bool))
           ==> (forall p q.
                    holds_in (f :(W->bool)#(W->W->bool))
                    ((p <-> q) --> p --> q))) /\
          (TRANSNT (f :(W->bool)#(W->W->bool))
           ==> (forall p q.
                    holds_in (f :(W->bool)#(W->W->bool))
                    ((p <-> q) --> q --> p))) /\
          (TRANSNT (f :(W->bool)#(W->W->bool))
           ==> (forall p q.
                    holds_in (f :(W->bool)#(W->W->bool))
                    ((p --> q) --> (q --> p) --> (p <-> q)))) /\
          (TRANSNT (f :(W->bool)#(W->W->bool))
           ==> holds_in (f :(W->bool)#(W->W->bool))
               (True <-> False --> False)) /\
          (TRANSNT (f :(W->bool)#(W->W->bool))
           ==> (forall p.
                    holds_in (f :(W->bool)#(W->W->bool))
                    (Not p <-> p --> False))) /\
          (TRANSNT (f :(W->bool)#(W->W->bool))
           ==> (forall p q.
                    holds_in (f :(W->bool)#(W->W->bool))
                    (p && q <-> (p --> q --> False) --> False))) /\
          (TRANSNT (f :(W->bool)#(W->W->bool))
           ==> (forall p q.
                    holds_in (f :(W->bool)#(W->W->bool))
                    (p || q <-> Not (Not p && Not q)))) /\
          (TRANSNT (f :(W->bool)#(W->W->bool))
           ==> (forall p q.
                    holds_in (f :(W->bool)#(W->W->bool))
                    (Box (p --> q) --> Box p --> Box q))) /\
          (TRANSNT (f :(W->bool)#(W->W->bool))
           ==> (forall p.
                    holds_in (f :(W->bool)#(W->W->bool))
                    (Box (Box p --> p) --> Box p))) [sufficient5] by MATCH_MP_TAC
        (MESON [PAIR_SURJECTIVE]
           `(!W:W->bool R:W->W->bool. P (W,R)) ==> (!f. P f)`), sufficient6;
      (TRANSNT f ==> (forall p q. holds_in f (p --> q --> p))) /\
      (TRANSNT f
       ==> (forall p q r.
                holds_in f ((p --> q --> r) --> (p --> q) --> p --> r))) /\
      (TRANSNT f
       ==> (forall p. holds_in f (((p --> False) --> False) --> p))) /\
      (TRANSNT f ==> (forall p q. holds_in f ((p <-> q) --> p --> q))) /\
      (TRANSNT f ==> (forall p q. holds_in f ((p <-> q) --> q --> p))) /\
      (TRANSNT f
       ==> (forall p q. holds_in f ((p --> q) --> (q --> p) --> (p <-> q)))) /\
      (TRANSNT f ==> holds_in f (True <-> False --> False)) /\
      (TRANSNT f ==> (forall p. holds_in f (Not p <-> p --> False))) /\
      (TRANSNT f
       ==> (forall p q.
                holds_in f (p && q <-> (p --> q --> False) --> False))) /\
      (TRANSNT f
       ==> (forall p q. holds_in f (p || q <-> Not (Not p && Not q)))) /\
      (TRANSNT f
       ==> (forall p q. holds_in f (Box (p --> q) --> Box p --> Box q))) /\
      (TRANSNT f ==> (forall p. holds_in f (Box (Box p --> p) --> Box p))) [sufficient4] by SPEC_TAC
        (`f:(W->bool)#(W->W->bool)`,
          `f:(W->bool)#(W->W->bool)`), sufficient5;
    qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient4;
  end;
  (forall p q (f :(W->bool)#(W->W->bool)).
       TRANSNT (f :(W->bool)#(W->W->bool))
       ==> holds_in (f :(W->bool)#(W->W->bool)) (p --> q --> p)) /\
  (forall p q r (f :(W->bool)#(W->W->bool)).
       TRANSNT (f :(W->bool)#(W->W->bool))
       ==> holds_in (f :(W->bool)#(W->W->bool))
           ((p --> q --> r) --> (p --> q) --> p --> r)) /\
  (forall p (f :(W->bool)#(W->W->bool)).
       TRANSNT (f :(W->bool)#(W->W->bool))
       ==> holds_in (f :(W->bool)#(W->W->bool))
           (((p --> False) --> False) --> p)) /\
  (forall p q (f :(W->bool)#(W->W->bool)).
       TRANSNT (f :(W->bool)#(W->W->bool))
       ==> holds_in (f :(W->bool)#(W->W->bool)) ((p <-> q) --> p --> q)) /\
  (forall p q (f :(W->bool)#(W->W->bool)).
       TRANSNT (f :(W->bool)#(W->W->bool))
       ==> holds_in (f :(W->bool)#(W->W->bool)) ((p <-> q) --> q --> p)) /\
  (forall p q (f :(W->bool)#(W->W->bool)).
       TRANSNT (f :(W->bool)#(W->W->bool))
       ==> holds_in (f :(W->bool)#(W->W->bool))
           ((p --> q) --> (q --> p) --> (p <-> q))) /\
  (forall (f :(W->bool)#(W->W->bool)).
       TRANSNT (f :(W->bool)#(W->W->bool))
       ==> holds_in (f :(W->bool)#(W->W->bool))
           (True <-> False --> False)) /\
  (forall p (f :(W->bool)#(W->W->bool)).
       TRANSNT (f :(W->bool)#(W->W->bool))
       ==> holds_in (f :(W->bool)#(W->W->bool)) (Not p <-> p --> False)) /\
  (forall p q (f :(W->bool)#(W->W->bool)).
       TRANSNT (f :(W->bool)#(W->W->bool))
       ==> holds_in (f :(W->bool)#(W->W->bool))
           (p && q <-> (p --> q --> False) --> False)) /\
  (forall p q (f :(W->bool)#(W->W->bool)).
       TRANSNT (f :(W->bool)#(W->W->bool))
       ==> holds_in (f :(W->bool)#(W->W->bool))
           (p || q <-> Not (Not p && Not q))) /\
  (forall p q (f :(W->bool)#(W->W->bool)).
       TRANSNT (f :(W->bool)#(W->W->bool))
       ==> holds_in (f :(W->bool)#(W->W->bool))
           (Box (p --> q) --> Box p --> Box q)) /\
  (forall p (f :(W->bool)#(W->W->bool)).
       TRANSNT (f :(W->bool)#(W->W->bool))
       ==> holds_in (f :(W->bool)#(W->W->bool))
           (Box (Box p --> p) --> Box p)) [sufficient2] by FIX_TAC "f", sufficient3;
  (forall p q. (TRANSNT :(W->bool)#(W->W->bool)->bool) |= p --> q --> p) /\
  (forall p q r.
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |=
       (p --> q --> r) --> (p --> q) --> p --> r) /\
  (forall p.
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |=
       ((p --> False) --> False) --> p) /\
  (forall p q.
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |= (p <-> q) --> p --> q) /\
  (forall p q.
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |= (p <-> q) --> q --> p) /\
  (forall p q.
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |=
       (p --> q) --> (q --> p) --> (p <-> q)) /\
  (TRANSNT :(W->bool)#(W->W->bool)->bool) |= True <-> False --> False /\
  (forall p.
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |= Not p <-> p --> False) /\
  (forall p q.
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |=
       p && q <-> (p --> q --> False) --> False) /\
  (forall p q.
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |=
       p || q <-> Not (Not p && Not q)) /\
  (forall p q.
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |=
       Box (p --> q) --> Box p --> Box q) /\
  (forall p.
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |=
       Box (Box p --> p) --> Box p) [sufficient] by REWRITE_TAC [valid], sufficient2;
qed by MATCH_MP_TAC GLaxiom_INDUCT, sufficient;
|miz}));;

let GL_TRANSNT_VALID = Miz3_inline.prove
 (`!p. (|-- p) ==> TRANSNT:(W->bool)#(W->W->bool)->bool |= p`,
  ("@binding:GL/gl.ml:143:4:GL_TRANSNT_VALID:0", {miz|!p. (|-- p ==> (TRANSNT :(W->bool)#(W->W->bool)->bool) |= p)
proof
  (forall p. GLaxiom p ==> (TRANSNT :(W->bool)#(W->W->bool)->bool) |= p) /\
  (forall p q.
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |= p --> q /\
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |= p
       ==> (TRANSNT :(W->bool)#(W->W->bool)->bool) |= q) /\
  (forall p.
       (TRANSNT :(W->bool)#(W->W->bool)->bool) |= p
       ==> (TRANSNT :(W->bool)#(W->W->bool)->bool) |= Box p) [sufficient] by (REWRITE_TAC [GLAXIOMS_TRANSNT_VALID] THEN MODAL_TAC);
qed by MATCH_MP_TAC GLproves_INDUCT, sufficient;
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
  ("@binding:GL/gl.ml:160:4:ITF_NT:0", {miz|!(W:W->bool) R. (ITF (W,R) ==> TRANSNT (W,R))
proof
  let W be W->bool;
  let R be W->W->bool;
  ~(W = {}) /\
  (forall x y. R x y ==> x IN W /\ y IN W) /\
  FINITE W /\
  (forall x. x IN W ==> ~R x x) /\
  (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z)
  ==> TRANSNT (W,R) [sufficient]
  proof
    assume ~(W = {}) /\
    (forall x y. R x y ==> x IN W /\ y IN W) /\
    FINITE W /\
    (forall x. x IN W ==> ~R x x) /\
    (forall x y z. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) [hyp];
    (forall x. ~(\x y. R y x) x x) /\
    (forall x y z.
         (\x y. R y x) x y /\ (\x y. R y x) y z ==> (\x y. R y x) x z) /\
    (forall x. FINITE {y | (\x y. R y x) y x}) [sufficient3]
    proof
      thus forall x. ~(\x y. R y x) x x by ASM_MESON_TAC [], hyp;
      thus (forall x y z.
           (\x y. R y x) x y /\ (\x y. R y x) y z ==> (\x y. R y x) x z) /\
      (forall x. FINITE {y | (\x y. R y x) y x})
      proof
        thus forall x y z.
            (\x y. R y x) x y /\ (\x y. R y x) y z ==> (\x y. R y x) x z by ASM_MESON_TAC [], hyp;
        thus forall x. FINITE {y | (\x y. R y x) y x}
        proof
          let x be W;
          exists t. FINITE t /\ {y | (\x y. R y x) y x} SUBSET t [sufficient4]
          proof
            take W;
          qed by (ASM_REWRITE_TAC [] THEN ASM SET_TAC []), hyp;
        qed by MATCH_MP_TAC FINITE_SUBSET, sufficient4;
      end;
    end;
    WF (\x y. R y x) [sufficient2] by MATCH_MP_TAC WF_FINITE, sufficient3;
  qed by ASM_REWRITE_TAC [TRANSNT], hyp, sufficient2;
qed by REWRITE_TAC [ITF], sufficient;
|miz}));;

let GL_ITF_VALID = Miz3_inline.prove
 (`!p. |-- p ==> ITF:(W->bool)#(W->W->bool)->bool |= p`,
  ("@binding:GL/gl.ml:169:4:GL_ITF_VALID:0", {miz|!p. (|-- p ==> (ITF :(W->bool)#(W->W->bool)->bool) |= p)
proof
  let p be form;
  assume |-- p [hyp];
  (TRANSNT :(W->bool)#(W->W->bool)->bool) |= p [first] by ASM_SIMP_TAC [GL_TRANSNT_VALID], hyp;
  (TRANSNT :(W->bool)#(W->W->bool)->bool) |= p
  ==> (ITF :(W->bool)#(W->W->bool)->bool) |= p [second] by (REWRITE_TAC [valid; FORALL_PAIR_THM] THEN MESON_TAC [ITF_NT]), hyp;
qed by SUBGOAL_THEN `TRANSNT:(W->bool)#(W->W->bool)->bool |= p` MP_TAC, hyp, first, second;
|miz}));;

let GL_consistent = Miz3_inline.prove
 (`~ |-- False`,
  ("@binding:GL/gl.ml:176:4:GL_consistent:0", {miz|~(|-- False :bool)
proof
  ~(~({0} = {}) /\
    (forall x y. (\x y. false) x y ==> x IN {0} /\ y IN {0}) /\
    FINITE {0} /\
    (forall x. x IN {0} ==> ~(\x y. false) x x) /\
    (forall x y z.
         x IN {0} /\
         y IN {0} /\
         z IN {0} /\
         (\x y. false) x y /\
         (\x y. false) y z
         ==> (\x y. false) x z)
    ==> (forall w. ~(w IN {0}))) [sufficient3] by (REWRITE_TAC [NOT_INSERT_EMPTY; FINITE_SING; IN_SING] THEN MESON_TAC []);
  exists p1 p2.
      ~(~(p1 = ({} :num->bool)) /\
        (forall x y. p2 x y ==> x IN p1 /\ y IN p1) /\
        FINITE p1 /\
        (forall x. x IN p1 ==> ~p2 x x) /\
        (forall x y z.
             x IN p1 /\ y IN p1 /\ z IN p1 /\ p2 x y /\ p2 y z ==> p2 x z)
        ==> (forall w. ~(w IN p1))) [sufficient2] by MAP_EVERY EXISTS_TAC [`{0}`; `\x:num y:num. F`], sufficient3;
  (ITF :(num->bool)#(num->num->bool)->bool) |= False ==> false [sufficient] by REWRITE_TAC [valid; holds; holds_in; FORALL_PAIR_THM; ITF; NOT_FORALL_THM], sufficient2;
qed by REFUTE_THEN
  ((o) MP_TAC
     (MATCH_MP
        (INST_TYPE [((parse_type "num"), (parse_type "W"))] GL_ITF_VALID))), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some purely propositional schemas and derived rules.                      *)
(* ------------------------------------------------------------------------- *)

let GL_iff_imp1 = Miz3_inline.prove
 (`!p q. |-- (p <-> q) ==> |-- (p --> q)`,
  ("@binding:GL/gl.ml:188:4:GL_iff_imp1:0", {miz|forall p q. |-- (p <-> q) ==> |-- (p --> q) by MESON_TAC [GL_modusponens; GL_axiom_iffimp1];
|miz}));;

let GL_iff_imp2 = Miz3_inline.prove
 (`!p q. |-- (p <-> q) ==> |-- (q --> p)`,
  ("@binding:GL/gl.ml:192:4:GL_iff_imp2:0", {miz|forall p q. |-- (p <-> q) ==> |-- (q --> p) by MESON_TAC [GL_modusponens; GL_axiom_iffimp2];
|miz}));;

let GL_imp_antisym = Miz3_inline.prove
 (`!p q. |-- (p --> q) /\ |-- (q --> p) ==> |-- (p <-> q)`,
  ("@binding:GL/gl.ml:196:4:GL_imp_antisym:0", {miz|forall p q. |-- (p --> q) /\ |-- (q --> p) ==> |-- (p <-> q) by MESON_TAC [GL_modusponens; GL_axiom_impiff];
|miz}));;

let GL_add_assum = Miz3_inline.prove
 (`!p q. |-- q ==> |-- (p --> q)`,
  ("@binding:GL/gl.ml:200:4:GL_add_assum:0", {miz|forall p q. |-- q ==> |-- (p --> q) by MESON_TAC [GL_modusponens; GL_axiom_addimp];
|miz}));;

let GL_imp_refl_th = Miz3_inline.prove
 (`!p. |-- (p --> p)`,
  ("@binding:GL/gl.ml:204:4:GL_imp_refl_th:0", {miz|forall p. |-- (p --> p) by MESON_TAC [GL_modusponens; GL_axiom_distribimp; GL_axiom_addimp];
|miz}));;

let GL_imp_add_assum = Miz3_inline.prove
 (`!p q r. |-- (q --> r) ==> |-- ((p --> q) --> (p --> r))`,
  ("@binding:GL/gl.ml:208:4:GL_imp_add_assum:0", {miz|forall p q r. |-- (q --> r) ==> |-- ((p --> q) --> p --> r) by MESON_TAC [GL_modusponens; GL_axiom_distribimp; GL_add_assum];
|miz}));;

let GL_imp_unduplicate = Miz3_inline.prove
 (`!p q. |-- (p --> p --> q) ==> |-- (p --> q)`,
  ("@binding:GL/gl.ml:212:4:GL_imp_unduplicate:0", {miz|forall p q. |-- (p --> p --> q) ==> |-- (p --> q) by MESON_TAC [GL_modusponens; GL_axiom_distribimp; GL_imp_refl_th];
|miz}));;

let GL_imp_trans = Miz3_inline.prove
 (`!p q. |-- (p --> q) /\ |-- (q --> r) ==> |-- (p --> r)`,
  ("@binding:GL/gl.ml:216:4:GL_imp_trans:0", {miz|parameter r be form;
forall p q. |-- (p --> q) /\ |-- (q --> r) ==> |-- (p --> r) by MESON_TAC [GL_modusponens; GL_imp_add_assum];
|miz}));;

let GL_imp_swap = Miz3_inline.prove
 (`!p q r. |-- (p --> q --> r) ==> |-- (q --> p --> r)`,
  ("@binding:GL/gl.ml:220:4:GL_imp_swap:0", {miz|forall p q r. |-- (p --> q --> r) ==> |-- (q --> p --> r) by MESON_TAC
  [GL_imp_trans; GL_axiom_addimp; GL_modusponens; GL_axiom_distribimp];
|miz}));;

let GL_imp_trans_chain_2 = Miz3_inline.prove
 (`!p q1 q2 r. |-- (p --> q1) /\ |-- (p --> q2) /\ |-- (q1 --> q2 --> r)
               ==> |-- (p --> r)`,
  ("@binding:GL/gl.ml:225:4:GL_imp_trans_chain_2:0", {miz|forall p q1 q2 r.
    |-- (p --> q1) /\ |-- (p --> q2) /\ |-- (q1 --> q2 --> r)
    ==> |-- (p --> r) by ASM_MESON_TAC [GL_imp_trans; GL_imp_swap; GL_imp_unduplicate];
|miz}));;

let GL_imp_trans_th = Miz3_inline.prove
 (`!p q r. |-- ((q --> r) --> (p --> q) --> (p --> r))`,
  ("@binding:GL/gl.ml:230:4:GL_imp_trans_th:0", {miz|forall p q r. |-- ((q --> r) --> (p --> q) --> p --> r) by MESON_TAC [GL_imp_trans; GL_axiom_addimp; GL_axiom_distribimp];
|miz}));;

let GLimp_add_concl = Miz3_inline.prove
 (`!p q r. |-- (p --> q) ==> |-- ((q --> r) --> (p --> r))`,
  ("@binding:GL/gl.ml:234:4:GLimp_add_concl:0", {miz|forall p q r. |-- (p --> q) ==> |-- ((q --> r) --> p --> r) by MESON_TAC [GL_modusponens; GL_imp_swap; GL_imp_trans_th];
|miz}));;

let GL_imp_trans2 = Miz3_inline.prove
 (`!p q r s. |-- (p --> q --> r) /\ |-- (r --> s) ==> |-- (p --> q --> s)`,
  ("@binding:GL/gl.ml:238:4:GL_imp_trans2:0", {miz|forall p q r s.
    |-- (p --> q --> r) /\ |-- (r --> s) ==> |-- (p --> q --> s) by MESON_TAC [GL_imp_add_assum; GL_modusponens; GL_imp_trans_th];
|miz}));;

let GL_imp_swap_th = Miz3_inline.prove
 (`!p q r. |-- ((p --> q --> r) --> (q --> p --> r))`,
  ("@binding:GL/gl.ml:242:4:GL_imp_swap_th:0", {miz|forall p q r. |-- ((p --> q --> r) --> q --> p --> r) by MESON_TAC
  [GL_imp_trans; GL_axiom_distribimp; GLimp_add_concl; GL_axiom_addimp];
|miz}));;

let GL_contrapos = Miz3_inline.prove
 (`!p q. |-- (p --> q) ==> |-- (Not q --> Not p)`,
  ("@binding:GL/gl.ml:247:4:GL_contrapos:0", {miz|forall p q. |-- (p --> q) ==> |-- (Not q --> Not p) by MESON_TAC
  [GL_imp_trans; GL_iff_imp1; GL_axiom_not; GLimp_add_concl; GL_iff_imp2];
|miz}));;

let GL_imp_truefalse_th = Miz3_inline.prove
 (`!p q. |-- ((q --> False) --> p --> (p --> q) --> False)`,
  ("@binding:GL/gl.ml:252:4:GL_imp_truefalse_th:0", {miz|forall p q. |-- ((q --> False) --> p --> (p --> q) --> False) by MESON_TAC [GL_imp_trans; GL_imp_trans_th; GL_imp_swap_th];
|miz}));;

let GL_imp_insert = Miz3_inline.prove
 (`!p q r. |-- (p --> r) ==> |-- (p --> q --> r)`,
  ("@binding:GL/gl.ml:256:4:GL_imp_insert:0", {miz|forall p q r. |-- (p --> r) ==> |-- (p --> q --> r) by MESON_TAC [GL_imp_trans; GL_axiom_addimp];
|miz}));;

let GL_imp_mono_th = Miz3_inline.prove
 (`|-- ((p' --> p) --> (q --> q') --> (p --> q) --> (p' --> q'))`,
  ("@binding:GL/gl.ml:260:4:GL_imp_mono_th:0", {miz|parameter p q p' q' be form;
|-- ((p' --> p) --> (q --> q') --> (p --> q) --> p' --> q') by MESON_TAC [GL_imp_trans; GL_imp_swap; GL_imp_trans_th];
|miz}));;

let GL_ex_falso_th = Miz3_inline.prove
 (`!p. |-- (False --> p)`,
  ("@binding:GL/gl.ml:264:4:GL_ex_falso_th:0", {miz|forall p. |-- (False --> p) by MESON_TAC [GL_imp_trans; GL_axiom_addimp; GL_axiom_doubleneg];
|miz}));;

let GL_ex_falso = Miz3_inline.prove
 (`!p. |-- False ==> |-- p`,
  ("@binding:GL/gl.ml:268:4:GL_ex_falso:0", {miz|forall p. |-- False ==> |-- p by MESON_TAC [GL_ex_falso_th; GL_modusponens];
|miz}));;

let GL_imp_contr_th = Miz3_inline.prove
 (`!p q. |-- ((p --> False) --> (p --> q))`,
  ("@binding:GL/gl.ml:272:4:GL_imp_contr_th:0", {miz|forall p q. |-- ((p --> False) --> p --> q) by MESON_TAC [GL_imp_add_assum; GL_ex_falso_th];
|miz}));;

let GL_contrad = Miz3_inline.prove
 (`!p. |-- ((p --> False) --> p) ==> |-- p`,
  ("@binding:GL/gl.ml:276:4:GL_contrad:0", {miz|forall p. |-- ((p --> False) --> p) ==> |-- p by MESON_TAC
  [GL_modusponens; GL_axiom_distribimp; GL_imp_refl_th; GL_axiom_doubleneg];
|miz}));;

let GL_bool_cases = Miz3_inline.prove
 (`!p q. |-- (p --> q) /\ |-- ((p --> False) --> q) ==> |-- q`,
  ("@binding:GL/gl.ml:281:4:GL_bool_cases:0", {miz|forall p q. |-- (p --> q) /\ |-- ((p --> False) --> q) ==> |-- q by MESON_TAC [GL_contrad; GL_imp_trans; GLimp_add_concl];
|miz}));;

let GL_imp_false_rule = Miz3_inline.prove
 (`!p q r. |-- ((q --> False) --> p --> r)
           ==> |-- (((p --> q) --> False) --> r)`,
  ("@binding:GL/gl.ml:285:4:GL_imp_false_rule:0", {miz|!p q r.
    |-- ((q --> False) --> p --> r)
    ==> |-- (((p --> q) --> False) --> r) [1] by MESON_TAC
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
  ("@binding:GL/gl.ml:292:4:GL_imp_true_rule:0", {miz|forall p q r.
    |-- ((p --> False) --> r) /\ |-- (q --> r)
    ==> |-- ((p --> q) --> r) by MESON_TAC
  [GL_imp_insert;
  GL_imp_swap;
  GL_modusponens;
  GL_imp_trans_th;
  GL_bool_cases];
|miz}));;

let GL_truth_th = Miz3_inline.prove
 (`|-- True`,
  ("@binding:GL/gl.ml:298:4:GL_truth_th:0", {miz||-- True by MESON_TAC [GL_modusponens; GL_axiom_true; GL_imp_refl_th; GL_iff_imp2];
|miz}));;

let GL_and_left_th = Miz3_inline.prove
 (`!p q. |-- (p && q --> p)`,
  ("@binding:GL/gl.ml:302:4:GL_and_left_th:0", {miz|forall p q. |-- (p && q --> p) by MESON_TAC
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
  ("@binding:GL/gl.ml:307:4:GL_and_right_th:0", {miz|forall p q. |-- (p && q --> q) by MESON_TAC
  [GL_axiom_addimp;
  GL_imp_trans;
  GLimp_add_concl;
  GL_axiom_doubleneg;
  GL_iff_imp1;
  GL_axiom_and];
|miz}));;

let GL_and_pair_th = Miz3_inline.prove
 (`!p q. |-- (p --> q --> p && q)`,
  ("@binding:GL/gl.ml:312:4:GL_and_pair_th:0", {miz|forall p q. |-- (p --> q --> p && q) by MESON_TAC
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
  ("@binding:GL/gl.ml:317:4:GL_and:0", {miz|forall p q. |-- (p && q) <=> |-- p /\ |-- q by MESON_TAC [GL_and_left_th; GL_and_right_th; GL_and_pair_th; GL_modusponens];
|miz}));;

let GL_and_elim = Miz3_inline.prove
 (`!p q r. |-- (r --> p && q) ==> |-- (r --> q)  /\ |-- (r --> p)`,
  ("@binding:GL/gl.ml:321:4:GL_and_elim:0", {miz|forall p q r. |-- (r --> p && q) ==> |-- (r --> q) /\ |-- (r --> p) by MESON_TAC [GL_and_left_th; GL_and_right_th; GL_imp_trans];
|miz}));;

let GL_shunt = Miz3_inline.prove
 (`!p q r. |-- (p && q --> r) ==> |-- (p --> q --> r)`,
  ("@binding:GL/gl.ml:325:4:GL_shunt:0", {miz|forall p q r. |-- (p && q --> r) ==> |-- (p --> q --> r) by MESON_TAC [GL_modusponens; GL_imp_add_assum; GL_and_pair_th];
|miz}));;

let GL_ante_conj = Miz3_inline.prove
 (`!p q r. |-- (p --> q --> r) ==> |-- (p && q --> r)`,
  ("@binding:GL/gl.ml:329:4:GL_ante_conj:0", {miz|forall p q r. |-- (p --> q --> r) ==> |-- (p && q --> r) by MESON_TAC [GL_imp_trans_chain_2; GL_and_left_th; GL_and_right_th];
|miz}));;

let GL_modusponens_th = Miz3_inline.prove
 (`!p q. |-- ((p --> q) && p --> q)`,
  ("@binding:GL/gl.ml:333:4:GL_modusponens_th:0", {miz|forall p q. |-- ((p --> q) && p --> q) by MESON_TAC [GL_imp_refl_th; GL_ante_conj];
|miz}));;

let GL_not_not_false_th = Miz3_inline.prove
 (`!p. |-- ((p --> False) --> False <-> p)`,
  ("@binding:GL/gl.ml:337:4:GL_not_not_false_th:0", {miz|forall p. |-- ((p --> False) --> False <-> p) by MESON_TAC [GL_imp_antisym; GL_axiom_doubleneg; GL_imp_swap; GL_imp_refl_th];
|miz}));;

let GL_iff_sym = Miz3_inline.prove
 (`!p q. |-- (p <-> q) <=> |-- (q <-> p)`,
  ("@binding:GL/gl.ml:341:4:GL_iff_sym:0", {miz|forall p q. |-- (p <-> q) <=> |-- (q <-> p) by MESON_TAC [GL_iff_imp1; GL_iff_imp2; GL_imp_antisym];
|miz}));;

let GL_iff_trans = Miz3_inline.prove
 (`!p q r. |-- (p <-> q) /\ |-- (q <-> r) ==> |-- (p <-> r)`,
  ("@binding:GL/gl.ml:345:4:GL_iff_trans:0", {miz|forall p q r. |-- (p <-> q) /\ |-- (q <-> r) ==> |-- (p <-> r) by MESON_TAC [GL_iff_imp1; GL_iff_imp2; GL_imp_trans; GL_imp_antisym];
|miz}));;

let GL_not_not_th = Miz3_inline.prove
 (`!p. |-- (Not (Not p) <-> p)`,
  ("@binding:GL/gl.ml:349:4:GL_not_not_th:0", {miz|forall p. |-- (Not Not p <-> p) by MESON_TAC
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
  ("@binding:GL/gl.ml:354:4:GL_contrapos_eq:0", {miz|forall p q. |-- (Not p --> Not q) <=> |-- (q --> p) by MESON_TAC
  [GL_contrapos; GL_not_not_th; GL_iff_imp1; GL_iff_imp2; GL_imp_trans];
|miz}));;

let GL_or_left_th = Miz3_inline.prove
 (`!p q. |-- (q --> p || q)`,
  ("@binding:GL/gl.ml:359:4:GL_or_left_th:0", {miz|forall p q. |-- (q --> p || q) by MESON_TAC
  [GL_imp_trans;
  GL_not_not_th;
  GL_iff_imp2;
  GL_and_right_th;
  GL_contrapos;
  GL_axiom_or];
|miz}));;

let GL_or_right_th = Miz3_inline.prove
 (`!p q. |-- (p --> p || q)`,
  ("@binding:GL/gl.ml:364:4:GL_or_right_th:0", {miz|forall p q. |-- (p --> p || q) by MESON_TAC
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
  ("@binding:GL/gl.ml:369:4:GL_ante_disj:0", {miz|forall p q r. |-- (p --> r) /\ |-- (q --> r) ==> |-- (p || q --> r)
proof
  let p q r be form;
  |-- (Not r --> Not p) /\ |-- (Not r --> Not q)
  ==> |-- (Not r --> Not (p || q)) [sufficient] by MESON_TAC
    [GL_imp_trans;
    GL_imp_trans_chain_2;
    GL_and_pair_th;
    GL_contrapos_eq;
    GL_not_not_th;
    GL_axiom_or;
    GL_iff_imp1;
    GL_iff_imp2;
    GL_imp_trans];
qed by ONCE_REWRITE_TAC [GSYM GL_contrapos_eq], sufficient;
|miz}));;

let GL_iff_def_th = Miz3_inline.prove
 (`!p q. |-- ((p <-> q) <-> (p --> q) && (q --> p))`,
  ("@binding:GL/gl.ml:377:4:GL_iff_def_th:0", {miz|forall p q. |-- ((p <-> q) <-> (p --> q) && (q --> p)) by MESON_TAC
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
  ("@binding:GL/gl.ml:383:4:GL_iff_refl_th:0", {miz|forall p. |-- (p <-> p) by MESON_TAC [GL_imp_antisym; GL_imp_refl_th];
|miz}));;

let GL_imp_box = Miz3_inline.prove
 (`!p q. |-- (p --> q) ==> |-- (Box p --> Box q)`,
  ("@binding:GL/gl.ml:387:4:GL_imp_box:0", {miz|forall p q. |-- (p --> q) ==> |-- (Box p --> Box q) by MESON_TAC [GL_modusponens; GL_necessitation; GL_axiom_boximp];
|miz}));;

let GL_box_moduspones = Miz3_inline.prove
 (`!p q. |-- (p --> q) /\ |-- (Box p) ==> |-- (Box q)`,
  ("@binding:GL/gl.ml:391:4:GL_box_moduspones:0", {miz|forall p q. |-- (p --> q) /\ |-- (Box p) ==> |-- (Box q) by MESON_TAC [GL_imp_box; GL_modusponens];
|miz}));;

let GL_box_and = Miz3_inline.prove
 (`!p q. |-- (Box(p && q)) ==> |-- (Box p && Box q)`,
 ("@binding:GL/gl.ml:395:4:GL_box_and:0", {miz|forall p q. |-- (Box (p && q)) ==> |-- (Box p && Box q) by MESON_TAC
  [GL_and_left_th; GL_and_right_th; GL_imp_box; GL_box_moduspones; GL_and];
|miz}));;

 let GL_box_and_inv = Miz3_inline.prove
  (`!p q. |-- (Box p && Box q) ==> |-- (Box (p && q))`,
  ("@binding:GL/gl.ml:400:5:GL_box_and_inv:0", {miz|forall p q. |-- (Box p && Box q) ==> |-- (Box (p && q)) by MESON_TAC
  [GL_and_pair_th;
  GL_imp_box;
  GL_axiom_boximp;
  GL_imp_trans;
  GL_ante_conj;
  GL_modusponens];
|miz}));;

let GL_and_comm = Miz3_inline.prove
 (`!p q . |-- (p && q) <=> |-- (q && p)`,
 ("@binding:GL/gl.ml:405:4:GL_and_comm:0", {miz|forall p q. |-- (p && q) <=> |-- (q && p) by MESON_TAC [GL_and];
|miz}));;

let GL_and_assoc = Miz3_inline.prove
 (`!p q r. |-- ((p && q) && r) <=> |-- (p && (q && r))`,
 ("@binding:GL/gl.ml:409:4:GL_and_assoc:0", {miz|forall p q r. |-- ((p && q) && r) <=> |-- (p && q && r) by MESON_TAC [GL_and];
|miz}));;

let GL_disj_imp = Miz3_inline.prove
 (`!p q r. |-- (p || q --> r) <=> |-- (p --> r) /\ |-- (q --> r)`,
  ("@binding:GL/gl.ml:413:4:GL_disj_imp:0", {miz|forall p q r. |-- (p || q --> r) <=> |-- (p --> r) /\ |-- (q --> r) by MESON_TAC [GL_ante_disj; GL_or_right_th; GL_or_left_th; GL_imp_trans];
|miz}));;

let GL_or_elim = Miz3_inline.prove
 (`!p q r. |-- (p || q) /\ |-- (p --> r) /\ |-- (q --> r) ==> |-- r`,
  ("@binding:GL/gl.ml:417:4:GL_or_elim:0", {miz|forall p q r. |-- (p || q) /\ |-- (p --> r) /\ |-- (q --> r) ==> |-- r by MESON_TAC [GL_disj_imp; GL_modusponens];
|miz}));;

let GL_or_comm = Miz3_inline.prove
 (`!p q . |-- (p || q) <=> |-- (q || p)`,
  ("@binding:GL/gl.ml:421:4:GL_or_comm:0", {miz|forall p q. |-- (p || q) <=> |-- (q || p) by MESON_TAC [GL_or_right_th; GL_or_left_th; GL_modusponens; GL_disj_imp];
|miz}));;

let GL_or_assoc = Miz3_inline.prove
 (`!p q r. |-- ((p || q) || r) <=> |-- (p || (q || r))`,
  ("@binding:GL/gl.ml:425:4:GL_or_assoc:0", {miz|forall p q r. |-- ((p || q) || r) <=> |-- (p || q || r) by MESON_TAC [GL_or_right_th; GL_or_left_th; GL_modusponens; GL_disj_imp];
|miz}));;

let GL_or_intror = Miz3_inline.prove
 (`!p q. |-- q ==> |-- (p || q)`,
  ("@binding:GL/gl.ml:429:4:GL_or_intror:0", {miz|forall p q. |-- q ==> |-- (p || q) by MESON_TAC [GL_or_left_th; GL_modusponens];
|miz}));;

let GL_or_introl = Miz3_inline.prove
 (`!p q. |-- p ==> |-- (p || q)`,
  ("@binding:GL/gl.ml:433:4:GL_or_introl:0", {miz|forall p q. |-- p ==> |-- (p || q) by MESON_TAC [GL_or_right_th; GL_modusponens];
|miz}));;

let GL_or_transl = Miz3_inline.prove
 (`!p q r. |-- (p --> q) ==> |-- (p --> q || r)`,
  ("@binding:GL/gl.ml:437:4:GL_or_transl:0", {miz|forall p q r. |-- (p --> q) ==> |-- (p --> q || r) by MESON_TAC [GL_or_right_th; GL_imp_trans];
|miz}));;

let GL_or_transr = Miz3_inline.prove
 (`!p q r. |-- (p --> r) ==> |-- (p --> q || r)`,
  ("@binding:GL/gl.ml:441:4:GL_or_transr:0", {miz|forall p q r. |-- (p --> r) ==> |-- (p --> q || r) by MESON_TAC [GL_or_left_th; GL_imp_trans];
|miz}));;

let GL_frege = Miz3_inline.prove
 (`!p q r. |-- (p --> q --> r) /\ |-- (p --> q) ==> |-- (p --> r)`,
  ("@binding:GL/gl.ml:445:4:GL_frege:0", {miz|forall p q r. |-- (p --> q --> r) /\ |-- (p --> q) ==> |-- (p --> r) by MESON_TAC [GL_axiom_distribimp; GL_modusponens; GL_shunt; GL_ante_conj];
|miz}));;

let GL_and_intro = Miz3_inline.prove
(`!p q r. |-- (p --> q) /\ |-- (p --> r) ==> |-- (p --> q && r)`,
 ("@binding:GL/gl.ml:449:4:GL_and_intro:0", {miz|forall p q r. |-- (p --> q) /\ |-- (p --> r) ==> |-- (p --> q && r) by MESON_TAC [GL_and_pair_th; GL_imp_trans_chain_2];
|miz}));;

let GL_not_def = Miz3_inline.prove
 (`!p. |-- (Not p) <=> |-- (p --> False)`,
   ("@binding:GL/gl.ml:453:4:GL_not_def:0", {miz|forall p. |-- (Not p) <=> |-- (p --> False) by MESON_TAC [GL_axiom_not; GL_modusponens; GL_iff_imp1; GL_iff_imp2];
|miz}));;

let GL_NC = Miz3_inline.prove
 (`!p. |-- (p  && Not p) <=> |-- False`,
  ("@binding:GL/gl.ml:457:4:GL_NC:0", {miz|forall p. |-- (p && Not p) <=> |-- False by MESON_TAC [GL_not_def; GL_modusponens; GL_and; GL_ex_falso];
|miz}));;

  let GL_nc_th = Miz3_inline.prove
   (`!p. |-- (p && Not p --> False)`,
    ("@binding:GL/gl.ml:461:6:GL_nc_th:0", {miz|forall p. |-- (p && Not p --> False) by MESON_TAC
  [GL_ante_conj; GL_imp_swap; GL_axiom_not; GL_axiom_iffimp1; GL_modusponens];
|miz}));;

let GL_imp_clauses = Miz3_inline.prove
 (`(!p. |-- (p --> True)) /\
   (!p. |-- (p --> False) <=> |-- (Not p)) /\
   (!p. |-- (True --> p) <=> |-- p) /\
   (!p. |-- (False --> p))`,
  ("@binding:GL/gl.ml:466:4:GL_imp_clauses:0", {miz|(forall p. |-- (p --> True)) /\
(forall p. |-- (p --> False) <=> |-- (Not p)) /\
(forall p. |-- (True --> p) <=> |-- p) /\
(forall p. |-- (False --> p))
proof
  forall p. |-- (True --> p) <=> |-- p [sufficient]
  proof
    let p be form;
    |-- (True --> p) ==> |-- p [forward] by MESON_TAC [GL_modusponens; GL_truth_th];
    |-- p ==> |-- (True --> p) [backward] by MESON_TAC [GL_add_assum];
  qed by EQ_TAC, forward, backward;
qed by SIMP_TAC [GL_truth_th; GL_add_assum; GL_not_def; GL_ex_falso_th], sufficient;
|miz}));;

let GL_and_left_true_th = Miz3_inline.prove
 (`!p. |-- (True && p <-> p)`,
  ("@binding:GL/gl.ml:476:4:GL_and_left_true_th:0", {miz|forall p. |-- (True && p <-> p)
proof
  let p be form;
  |-- (True && p --> p) /\ |-- (p --> True && p) [sufficient]
  proof
    thus |-- (True && p --> p) by MATCH_ACCEPT_TAC GL_and_right_th;
    thus |-- (p --> True && p)
    proof
      |-- (p --> True) /\ |-- (p --> p) [sufficient2] by REWRITE_TAC [GL_imp_refl_th; GL_imp_clauses];
    qed by MATCH_MP_TAC GL_and_intro, sufficient2;
  end;
qed by MATCH_MP_TAC GL_imp_antisym, sufficient;
|miz}));;

let GL_or_and_distr = Miz3_inline.prove
 (`!p q r. |-- ((p || q) && r) ==> |-- ((p && r) || (q && r))`,
  ("@binding:GL/gl.ml:482:4:GL_or_and_distr:0", {miz|forall p q r. |-- ((p || q) && r) ==> |-- (p && r || q && r)
proof
  let p q r be form;
  |-- (p || q) /\ |-- r ==> |-- (p && r || q && r) [sufficient]
  proof
    assume |-- (p || q) /\ |-- r [hyp];
    exists p' q'.
        |-- (p' || q') /\
        |-- (p' --> p && r || q && r) /\
        |-- (q' --> p && r || q && r) [sufficient2]
    proof
      take p;
      take q;
      |-- (p --> p && r || q && r) /\ |-- (q --> p && r || q && r) [sufficient3]
      proof
        thus |-- (p --> p && r || q && r)
        proof
          |-- (p --> p) /\ |-- (p --> r) [sufficient7] by (REWRITE_TAC [GL_imp_refl_th] THEN ASM_SIMP_TAC [GL_add_assum]), hyp;
          |-- (p --> p && r) [sufficient6] by MATCH_MP_TAC GL_and_intro, sufficient7;
        qed by MATCH_MP_TAC GL_or_transl, sufficient6;
        thus |-- (q --> p && r || q && r)
        proof
          |-- (q --> q) /\ |-- (q --> r) [sufficient5] by (REWRITE_TAC [GL_imp_refl_th] THEN ASM_SIMP_TAC [GL_add_assum]), hyp;
          |-- (q --> q && r) [sufficient4] by MATCH_MP_TAC GL_and_intro, sufficient5;
        qed by MATCH_MP_TAC GL_or_transr, sufficient4;
      end;
    qed by ASM_REWRITE_TAC [], hyp, sufficient3;
  qed by MATCH_MP_TAC GL_or_elim, sufficient2;
qed by ONCE_REWRITE_TAC [GL_and], sufficient;
|miz}));;

let GL_and_or_distr = Miz3_inline.prove
 (`!p q r. |-- ((p && q) || r) ==> |-- ((p || r) && (q || r))`,
  ("@binding:GL/gl.ml:492:4:GL_and_or_distr:0", {miz|forall p q r. |-- (p && q || r) ==> |-- ((p || r) && (q || r))
proof
  let p q r be form;
  |-- (p && q || r) ==> |-- (p || r) /\ |-- (q || r) [sufficient]
  proof
    assume |-- (p && q || r) [hyp];
    thus |-- (p || r)
    proof
      |-- (p && q --> p) [sufficient9] by ASM_REWRITE_TAC [GL_and_left_th; GL_and_right_th];
      |-- (p && q --> p || r) [sufficient8] by MATCH_MP_TAC GL_or_transl, sufficient9;
      |-- (p && q || r) /\ |-- (p && q --> p || r) /\ |-- (r --> p || r) [sufficient7] by ASM_REWRITE_TAC [GL_or_left_th], hyp, sufficient8;
      exists p' q. |-- (p' || q) /\ |-- (p' --> p || r) /\ |-- (q --> p || r) [sufficient6] by MAP_EVERY EXISTS_TAC [`p && q`; `r:form`], hyp, sufficient7;
    qed by MATCH_MP_TAC GL_or_elim, sufficient6;
    thus |-- (q || r)
    proof
      |-- (p && q --> q) [sufficient5] by ASM_REWRITE_TAC [GL_and_left_th; GL_and_right_th];
      |-- (p && q --> q || r) [sufficient4] by MATCH_MP_TAC GL_or_transl, sufficient5;
      |-- (p && q || r) /\ |-- (p && q --> q || r) /\ |-- (r --> q || r) [sufficient3] by ASM_REWRITE_TAC [GL_or_left_th], hyp, sufficient4;
      exists p q'. |-- (p || q') /\ |-- (p --> q || r) /\ |-- (q' --> q || r) [sufficient2] by MAP_EVERY EXISTS_TAC [`p && q`; `r:form`], hyp, sufficient3;
    qed by MATCH_MP_TAC GL_or_elim, sufficient2;
  end;
qed by ONCE_REWRITE_TAC [GL_and], sufficient;
|miz}));;

let GL_or_and_distr_inv = Miz3_inline.prove
 (`!p q r. |-- ((p && r) || (q && r)) ==> |-- ((p || q) && r)`,
  ("@binding:GL/gl.ml:500:4:GL_or_and_distr_inv:0", {miz|forall p q r. |-- (p && r || q && r) ==> |-- ((p || q) && r)
proof
  let p q r be form;
  assume |-- (p && r || q && r) [hyp];
  |-- (p && r --> (p || q) && r) /\ |-- (q && r --> (p || q) && r) [sufficient4]
  proof
    thus |-- (p && r --> (p || q) && r)
    proof
      |-- (p && r --> p || q) /\ |-- (p && r --> r) [sufficient7]
      proof
        thus |-- (p && r --> p || q)
        proof
          |-- (p && r --> p) [sufficient8] by MATCH_ACCEPT_TAC GL_and_left_th;
        qed by MATCH_MP_TAC GL_or_transl, sufficient8;
        thus |-- (p && r --> r) by REWRITE_TAC [GL_and_left_th; GL_and_right_th];
      end;
    qed by MATCH_MP_TAC GL_and_intro, sufficient7;
    thus |-- (q && r --> (p || q) && r)
    proof
      |-- (q && r --> p || q) /\ |-- (q && r --> r) [sufficient5]
      proof
        thus |-- (q && r --> p || q)
        proof
          |-- (q && r --> q) [sufficient6] by MATCH_ACCEPT_TAC GL_and_left_th;
        qed by MATCH_MP_TAC GL_or_transr, sufficient6;
        thus |-- (q && r --> r) by REWRITE_TAC [GL_and_left_th; GL_and_right_th];
      end;
    qed by MATCH_MP_TAC GL_and_intro, sufficient5;
  end;
  |-- (p && r --> (p || q) && r) /\ |-- (q && r --> (p || q) && r) [sufficient3] by POP_ASSUM (K ALL_TAC), hyp, sufficient4;
  |-- (p && r || q && r) /\
  |-- (p && r --> (p || q) && r) /\
  |-- (q && r --> (p || q) && r) [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  exists p' q'.
      |-- (p' || q') /\
      |-- (p' --> (p || q) && r) /\
      |-- (q' --> (p || q) && r) [sufficient] by MAP_EVERY EXISTS_TAC [`p && r`; `q && r`], hyp, sufficient2;
qed by MATCH_MP_TAC GL_or_elim, sufficient;
|miz}));;

let GL_or_and_distr_equiv = Miz3_inline.prove
(`!p q r. |-- ((p || q) && r) <=> |-- ((p && r) || (q && r))`,
 ("@binding:GL/gl.ml:509:4:GL_or_and_distr_equiv:0", {miz|forall p q r. |-- ((p || q) && r) <=> |-- (p && r || q && r) by MESON_TAC [GL_or_and_distr; GL_or_and_distr_inv];
|miz}));;

let GL_and_or_distr_inv_prelim = Miz3_inline.prove
 (`!p q r. |-- ((p || r) && (q || r)) ==> |-- (q --> (p && q) || r)`,
  ("@binding:GL/gl.ml:513:4:GL_and_or_distr_inv_prelim:0", {miz|!p q r. |-- ((p || r) && (q || r)) ==> |-- (q --> p && q || r) [1]
proof
  let p q r be form;
  |-- (q || r) ==> |-- (p || r) ==> |-- (q --> p && q || r) [2]
  proof
    assume |-- (q || r) [3];
    assume |-- (p || r) [4];
    |-- (p && q --> p && q || r) [5]
      by MIZ3_HOL_CONTEXT ["qr"] (MATCH_ACCEPT_TAC GL_or_right_th),3;
    |-- (p --> q --> p && q || r) [6]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (MATCH_MP_TAC GL_shunt),3,5;
    |-- (r --> p && q || r) [7]
      by MIZ3_HOL_CONTEXT ["qr"] (MATCH_ACCEPT_TAC GL_or_left_th),3;
    |-- (r --> q --> p && q || r) [8]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (MATCH_MP_TAC GL_imp_insert),3,7;
    |-- (p --> q --> p && q || r) /\ |-- (r --> q --> p && q || r) [9]
      by MIZ3_HOL_BRANCHES ["qr"] 2 (CONJ_TAC),3,6,8;
    |-- (p || r) /\
    |-- (p --> q --> p && q || r) /\
    |-- (r --> q --> p && q || r) [10]
      by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (ASM_REWRITE_TAC []),4,3,9;
  qed
    by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (MATCH_MP_TAC (SPECL [parse_term "p:form"; parse_term "r:form"] GL_or_elim)),4,3,10;
  |-- (p || r) /\ |-- (q || r) ==> |-- (q --> p && q || r) [11]
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "pr qr"),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and]),11;
|miz}));;

let GL_and_or_distr_inv = Miz3_inline.prove
 (`!p q r. |-- ((p || r) && (q || r)) ==> |-- ((p && q) || r)`,
  ("@binding:GL/gl.ml:521:4:GL_and_or_distr_inv:0", {miz|!p q r. |-- ((p || r) && (q || r)) ==> |-- (p && q || r) [1]
proof
  let p q r be form;
  |-- (q || r) ==> |-- (p || r) ==> |-- (p && q || r) [2]
  proof
    assume |-- (q || r) [3];
    assume |-- (p || r) [4];
    |-- (p && q --> p && q || r) [5]
      from MATCH_ACCEPT_TAC GL_or_right_th;
    |-- (p --> q --> p && q || r) [6]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_shunt),5;
    |-- (q --> p --> p && q || r) [7]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_swap),6;
    |-- (r --> p && q || r) [8] from MATCH_ACCEPT_TAC GL_or_left_th;
    |-- (r --> p --> p && q || r) [9]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC GL_imp_insert),8;
    |-- (q --> p --> p && q || r) /\ |-- (r --> p --> p && q || r) [10]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,9;
    |-- (q || r) /\
    |-- (q --> p --> p && q || r) /\
    |-- (r --> p --> p && q || r) [11]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (ASM_REWRITE_TAC []),3,10;
    |-- (p --> p && q || r) [12]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (MATCH_MP_TAC (SPECL [parse_term "q:form"; parse_term "r:form"] GL_or_elim)),3,11;
    |-- (p --> p && q || r) /\ |-- (r --> p && q || r) [13]
      by MIZ3_HOL_BRANCHES ["qr"] 1 (REWRITE_TAC [GL_or_left_th]),3,12;
    |-- (p || r) /\ |-- (p --> p && q || r) /\ |-- (r --> p && q || r) [14]
      by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (ASM_REWRITE_TAC []),4,3,13;
  qed
    by MIZ3_HOL_BRANCHES ["pr"; "qr"] 1 (MATCH_MP_TAC (SPECL [parse_term "p:form"; parse_term "r:form"] GL_or_elim)),4,3,14;
  |-- (p || r) /\ |-- (q || r) ==> |-- (p && q || r) [15]
    by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "pr qr"),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GL_and]),15;
|miz}));;

let GL_and_or_distr_equiv = Miz3_inline.prove
 (`!p q r. |-- ((p && q) || r) <=> |-- ((p || r) && (q || r))`,
  ("@binding:GL/gl.ml:533:4:GL_and_or_distr_equiv:0", {miz|forall p q r. |-- (p && q || r) <=> |-- ((p || r) && (q || r)) by MESON_TAC [GL_and_or_distr; GL_and_or_distr_inv];
|miz}));;

let GL_DOUBLENEG_CL = Miz3_inline.prove
 (`!p. |-- (Not(Not p)) ==> |-- p`,
 ("@binding:GL/gl.ml:537:4:GL_DOUBLENEG_CL:0", {miz|forall p. |-- (Not Not p) ==> |-- p by MESON_TAC [GL_not_not_th; GL_modusponens; GL_iff_imp1; GL_iff_imp2];
|miz}));;

let GL_DOUBLENEG = Miz3_inline.prove
 (`!p. |-- p ==> |-- (Not(Not p))`,
  ("@binding:GL/gl.ml:541:4:GL_DOUBLENEG:0", {miz|forall p. |-- p ==> |-- (Not Not p) by MESON_TAC [GL_not_not_th; GL_modusponens; GL_iff_imp1; GL_iff_imp2];
|miz}));;

let GL_and_eq_or = Miz3_inline.prove
 (`!p q. |-- (p || q) <=> |-- (Not(Not p && Not q))`,
  ("@binding:GL/gl.ml:545:4:GL_and_eq_or:0", {miz|forall p q. |-- (p || q) <=> |-- (Not (Not p && Not q)) by MESON_TAC [GL_modusponens; GL_axiom_or; GL_iff_imp1; GL_iff_imp2];
|miz}));;

let GL_tnd_th = Miz3_inline.prove
 (`!p. |-- (p || Not p)`,
  ("@binding:GL/gl.ml:549:4:GL_tnd_th:0", {miz|forall p. |-- (p || Not p)
proof
  let p be form;
  |-- (Not (Not p && Not Not p)) [sufficient] by (REWRITE_TAC [GL_not_def] THEN MESON_TAC [GL_nc_th]);
qed by REWRITE_TAC [GL_and_eq_or], sufficient;
|miz}));;

let GL_iff_mp = Miz3_inline.prove
 (`!p q. |-- (p <-> q) /\ |-- p ==> |-- q`,
  ("@binding:GL/gl.ml:554:4:GL_iff_mp:0", {miz|forall p q. |-- (p <-> q) /\ |-- p ==> |-- q by MESON_TAC [GL_iff_imp1; GL_modusponens];
|miz}));;

let GL_and_subst = Miz3_inline.prove
 (`!p p' q q'. |-- (p <-> p') /\ |-- (q <-> q')
               ==> (|-- (p && q) <=> |-- (p' && q'))`,
  ("@binding:GL/gl.ml:558:4:GL_and_subst:0", {miz|forall p p' q q'.
    |-- (p <-> p') /\ |-- (q <-> q')
    ==> (|-- (p && q) <=> |-- (p' && q'))
proof
  let p p' q q' be form;
  assume |-- (p <-> p') /\ |-- (q <-> q') [hyp];
qed by (REWRITE_TAC [GL_and] THEN ASM_MESON_TAC [GL_iff_mp; GL_iff_sym]), hyp;
|miz}));;

let GL_imp_mono_th = Miz3_inline.prove
 (`!p p' q q'. |-- ((p' --> p) && (q --> q') --> (p --> q) --> (p' --> q'))`,
  ("@binding:GL/gl.ml:564:4:GL_imp_mono_th:0", {miz|forall p p' q q'.
    |-- ((p' --> p) && (q --> q') --> (p --> q) --> p' --> q')
proof
  let p p' q q' be form;
  |-- ((p' --> p) --> (q --> q') --> (p --> q) --> p' --> q') [sufficient] by MATCH_ACCEPT_TAC
    (Miz3_import_facts.get "@binding:GL/gl.ml:260:4:GL_imp_mono_th:0");
qed by MATCH_MP_TAC GL_ante_conj, sufficient;
|miz}));;

let GL_imp_mono = Miz3_inline.prove
 (`!p p' q q'. |-- (p' --> p) /\ |-- (q --> q')
               ==> |-- ((p --> q) --> (p' --> q'))`,
  ("@binding:GL/gl.ml:569:4:GL_imp_mono:0", {miz|forall p p' q q'.
    |-- (p' --> p) /\ |-- (q --> q') ==> |-- ((p --> q) --> p' --> q') by (REWRITE_TAC [GSYM GL_and] THEN MESON_TAC [GL_modusponens; GL_imp_mono_th]);
|miz}));;

let GL_iff = Miz3_inline.prove
 (`!p q. |-- (p <-> q) ==> (|-- p <=> |-- q)`,
  ("@binding:GL/gl.ml:574:4:GL_iff:0", {miz|forall p q. |-- (p <-> q) ==> (|-- p <=> |-- q) by MESON_TAC [GL_iff_imp1; GL_iff_imp2; GL_modusponens];
|miz}));;

let GL_iff_def = Miz3_inline.prove
 (`!p q. |-- (p <-> q) <=> |-- (p --> q) /\ |-- (q --> p)`,
  ("@binding:GL/gl.ml:578:4:GL_iff_def:0", {miz|forall p q. |-- (p <-> q) <=> |-- (p --> q) /\ |-- (q --> p)
proof
  let p q be form;
  |-- (p <-> q) ==> |-- (p --> q) /\ |-- (q --> p) [forward] by MESON_TAC [GL_iff_imp1; GL_iff_imp2];
  |-- (p --> q) /\ |-- (q --> p) ==> |-- (p <-> q) [backward] by MATCH_ACCEPT_TAC GL_imp_antisym;
qed by EQ_TAC, forward, backward;
|miz}));;

let GL_not_subst = Miz3_inline.prove
 (`!p q. |-- (p <-> q) ==> |-- (Not p <-> Not q)`,
  ("@binding:GL/gl.ml:584:4:GL_not_subst:0", {miz|forall p q. |-- (p <-> q) ==> |-- (Not p <-> Not q) by MESON_TAC [GL_iff_def; GL_iff_imp2; GL_contrapos];
|miz}));;

let GL_and_rigth_true_th = Miz3_inline.prove
 (`!p. |-- (p && True <-> p)`,
  ("@binding:GL/gl.ml:588:4:GL_and_rigth_true_th:0", {miz|forall p. |-- (p && True <-> p)
proof
  let p be form;
  |-- (p && True --> p) /\ |-- (p --> p && True) [sufficient]
  proof
    thus |-- (p && True --> p) by MATCH_ACCEPT_TAC GL_and_left_th;
    thus |-- (p --> p && True)
    proof
      |-- True [sufficient4] by MATCH_ACCEPT_TAC GL_truth_th;
      |-- (p --> True) [sufficient3] by MATCH_MP_TAC GL_add_assum, sufficient4;
      |-- (p --> p) /\ |-- (p --> True) [sufficient2] by REWRITE_TAC [GL_imp_refl_th], sufficient3;
    qed by MATCH_MP_TAC GL_and_intro, sufficient2;
  end;
qed by REWRITE_TAC [GL_iff_def], sufficient;
|miz}));;

let GL_and_comm_th = Miz3_inline.prove
 (`!p q. |-- (p && q <-> q && p)`,
  ("@binding:GL/gl.ml:596:4:GL_and_comm_th:0", {miz|forall p q. |-- (p && q <-> q && p)
proof
  forall p q. |-- (p && q --> q && p) [sufficient] by MESON_TAC [GL_and_intro; GL_and_left_th; GL_and_right_th];
qed by SUBGOAL_THEN `!p q. |-- (p && q --> q && p)`
  (fun th -> MESON_TAC [th; GL_iff_def]), sufficient;
|miz}));;

let GL_and_assoc_th = Miz3_inline.prove
 (`!p q r. |-- ((p && q) && r <-> p && (q && r))`,
  ("@binding:GL/gl.ml:602:4:GL_and_assoc_th:0", {miz|forall p q r. |-- ((p && q) && r <-> p && q && r)
proof
  let p q r be form;
  |-- ((p && q) && r --> p && q && r) /\
  |-- (p && q && r --> (p && q) && r) [sufficient]
  proof
    thus |-- ((p && q) && r --> p && q && r)
    proof
      |-- ((p && q) && r --> p) /\ |-- ((p && q) && r --> q && r) [sufficient3] by MESON_TAC [GL_and_left_th; GL_and_right_th; GL_imp_trans; GL_and_intro];
    qed by MATCH_MP_TAC GL_and_intro, sufficient3;
    thus |-- (p && q && r --> (p && q) && r)
    proof
      |-- (p && q && r --> p && q) /\ |-- (p && q && r --> r) [sufficient2] by MESON_TAC [GL_and_left_th; GL_and_right_th; GL_imp_trans; GL_and_intro];
    qed by MATCH_MP_TAC GL_and_intro, sufficient2;
  end;
qed by MATCH_MP_TAC GL_imp_antisym, sufficient;
|miz}));;

let GL_and_subst_th = Miz3_inline.prove
 (`!p p' q q'. |-- (p <-> p') /\ |-- (q <-> q')
               ==> |-- (p && q <-> p' && q')`,
  ("@binding:GL/gl.ml:608:4:GL_and_subst_th:0", {miz|forall p p' q q'.
    |-- (p <-> p') /\ |-- (q <-> q') ==> |-- (p && q <-> p' && q')
proof
  forall p p' q q'.
      |-- (p <-> p') /\ |-- (q <-> q') ==> |-- (p && q --> p' && q') [sufficient]
  proof
    let p p' q q' be form;
    assume |-- (p <-> p') /\ |-- (q <-> q') [hyp];
    |-- (p && q --> p') /\ |-- (p && q --> q') [sufficient2]
    proof
      thus |-- (p && q --> p')
      proof
        exists q'. |-- (p && q --> q') /\ |-- (q' --> p') [sufficient4]
        proof
          take p;
        qed by (REWRITE_TAC [GL_and_left_th] THEN ASM_SIMP_TAC [GL_iff_imp1]), hyp;
      qed by MATCH_MP_TAC GL_imp_trans, sufficient4;
      thus |-- (p && q --> q')
      proof
        exists q''. |-- (p && q --> q'') /\ |-- (q'' --> q') [sufficient3]
        proof
          take q;
        qed by (REWRITE_TAC [GL_and_right_th] THEN ASM_SIMP_TAC [GL_iff_imp1]), hyp;
      qed by MATCH_MP_TAC GL_imp_trans, sufficient3;
    end;
  qed by MATCH_MP_TAC GL_and_intro, sufficient2;
qed by SUBGOAL_THEN
  `!p p' q q'. |-- (p <-> p') /\ |-- (q <-> q')
                 ==> |-- (p && q --> p' && q')`
  (fun th -> MESON_TAC [th; GL_iff_def]), sufficient;
|miz}));;

let GL_imp_subst = Miz3_inline.prove
 (`!p p' q q'. |-- (p <-> p') /\ |-- (q <-> q')
               ==> |-- ((p --> q) <-> (p' --> q'))`,
  ("@binding:GL/gl.ml:621:4:GL_imp_subst:0", {miz|!p p' q q'.
    |-- (p <-> p') /\ |-- (q <-> q') ==> |-- (p --> q <-> p' --> q') [1]
proof
  !p q p' q'.
      |-- (p <-> p') /\ |-- (q <-> q') ==> |-- (p --> q <-> p' --> q') [2]
  proof
    let p q p' q' be form;
    |-- (q <-> q') ==> |-- (p <-> p') ==> |-- (p --> q <-> p' --> q') [3]
    proof
      assume |-- (q <-> q') [4];
      assume |-- (p <-> p') [5];
      !p q p' q'.
          |-- (p <-> p') /\ |-- (q <-> q')
          ==> |-- ((p --> q) --> p' --> q') [6]
      proof
        let p q p' q' be form;
        |-- (q <-> q')
        ==> |-- (p <-> p')
        ==> |-- ((p --> q) --> p' --> q') [7]
        proof
          assume |-- (q <-> q') [8];
          assume |-- (p <-> p') [9];
          |-- (p' --> p) /\ |-- (q --> q') [10]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [GL_iff_imp1; GL_iff_sym]),9,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GL_imp_mono),9,8,10;
      qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),7;
      |-- (q <-> q') /\ |-- (p <-> p')
      ==> |-- ((p --> q) --> p' --> q') /\
          |-- ((p' --> q') --> p --> q) [11] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!p q p' q'.\r\n                  |-- (p <-> p') /\\ |-- (q <-> q')\r\n                  ==> |-- ((p --> q) --> (p' --> q'))")
  (fun th -> MESON_TAC [th; GL_iff_sym])),6;
      |-- ((p --> q) --> p' --> q') /\ |-- ((p' --> q') --> p --> q) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),5,4,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GL_iff_def]),5,4,12;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let GL_de_morgan_and_th = Miz3_inline.prove
 (`!p q. |-- (Not (p && q) <-> Not p || Not q)`,
  ("@binding:GL/gl.ml:633:4:GL_de_morgan_and_th:0", {miz|forall p q. |-- (Not (p && q) <-> Not p || Not q)
proof
  let p q be form;
  exists q'. |-- (Not (p && q) <-> q') /\ |-- (q' <-> Not p || Not q) [sufficient]
  proof
    take Not (Not Not p && Not Not q);
    thus |-- (Not (p && q) <-> Not (Not Not p && Not Not q))
    proof
      |-- (Not Not p <-> p) /\ |-- (Not Not q <-> q) [sufficient4]
      proof
        thus |-- (Not Not p <-> p) by MATCH_ACCEPT_TAC GL_not_not_th;
        thus |-- (Not Not q <-> q) by MATCH_ACCEPT_TAC GL_not_not_th;
      end;
      |-- (Not Not p && Not Not q <-> p && q) [sufficient3] by MATCH_MP_TAC GL_and_subst_th, sufficient4;
      |-- (p && q <-> Not Not p && Not Not q) [sufficient2] by ONCE_REWRITE_TAC [GL_iff_sym], sufficient3;
    qed by MATCH_MP_TAC GL_not_subst, sufficient2;
    thus |-- (Not (Not Not p && Not Not q) <-> Not p || Not q) by (ONCE_REWRITE_TAC [GL_iff_sym] THEN MATCH_ACCEPT_TAC GL_axiom_or);
  end;
qed by MATCH_MP_TAC GL_iff_trans, sufficient;
|miz}));;

let GL_iff_sym_th = Miz3_inline.prove
 (`!p q. |-- ((p <-> q) <-> (q <-> p))`,
  ("@binding:GL/gl.ml:642:4:GL_iff_sym_th:0", {miz|forall p q. |-- ((p <-> q) <-> q <-> p)
proof
  let p q be form;
  exists q'. |-- ((p <-> q) <-> q') /\ |-- (q' <-> q <-> p) [sufficient]
  proof
    take (p --> q) && (q --> p);
    exists q'.
        |-- ((q <-> p) <-> q') /\ |-- (q' <-> (p --> q) && (q --> p)) [sufficient4]
    proof
      take (q --> p) && (p --> q);
    qed by REWRITE_TAC [GL_iff_def_th; GL_and_comm_th];
    |-- ((q <-> p) <-> (p --> q) && (q --> p)) [sufficient3] by MATCH_MP_TAC GL_iff_trans, sufficient4;
    |-- ((p --> q) && (q --> p) <-> q <-> p) [sufficient2] by ONCE_REWRITE_TAC [GL_iff_sym], sufficient3;
  qed by ASM_REWRITE_TAC [GL_iff_def_th], sufficient2;
qed by MATCH_MP_TAC GL_iff_trans, sufficient;
|miz}));;

let GL_iff_true_th = Miz3_inline.prove
 (`(!p. |-- ((p <-> True) <-> p)) /\
   (!p. |-- ((True <-> p) <-> p))`,
  ("@binding:GL/gl.ml:650:4:GL_iff_true_th:0", {miz|(forall p. |-- ((p <-> True) <-> p)) /\
(forall p. |-- ((True <-> p) <-> p))
proof
  forall p. |-- ((p <-> True) <-> p) [fact]
  proof
    let p be form;
    |-- ((p <-> True) --> p) /\ |-- (p --> (p <-> True)) [sufficient3]
    proof
      thus |-- ((p <-> True) --> p)
      proof
        exists q. |-- ((p <-> True) --> q) /\ |-- (q --> p) [sufficient6]
        proof
          take True --> p;
          thus |-- ((p <-> True) --> True --> p) by MATCH_ACCEPT_TAC GL_axiom_iffimp2;
          thus |-- ((True --> p) --> p)
          proof
            exists q. |-- ((True --> p) --> q) /\ |-- (q --> p) [sufficient7]
            proof
              take (True --> p) && True;
              |-- True [sufficient11] by MATCH_ACCEPT_TAC GL_truth_th;
              |-- ((True --> p) --> True) [sufficient10] by MATCH_MP_TAC GL_add_assum, sufficient11;
              |-- ((True --> p) --> True --> p) /\ |-- ((True --> p) --> True) [sufficient9] by REWRITE_TAC [GL_imp_refl_th], sufficient10;
              |-- ((True --> p) --> (True --> p) && True) [sufficient8] by MATCH_MP_TAC GL_and_intro, sufficient9;
            qed by REWRITE_TAC [GL_modusponens_th], sufficient8;
          qed by MATCH_MP_TAC GL_imp_trans, sufficient7;
        end;
      qed by MATCH_MP_TAC GL_imp_trans, sufficient6;
      thus |-- (p --> (p <-> True))
      proof
        exists q. |-- (p --> q) /\ |-- (q --> (p <-> True)) [sufficient4]
        proof
          take (p --> True) && (True --> p);
          thus |-- (p --> (p --> True) && (True --> p))
          proof
            |-- (p --> p --> True) /\ |-- (p --> True --> p) [sufficient5] by (REWRITE_TAC [GL_axiom_addimp] THEN SIMP_TAC [GL_add_assum; GL_truth_th]);
          qed by MATCH_MP_TAC GL_and_intro, sufficient5;
          thus |-- ((p --> True) && (True --> p) --> (p <-> True)) by MESON_TAC [GL_iff_def_th; GL_iff_imp2];
        end;
      qed by MATCH_MP_TAC GL_imp_trans, sufficient4;
    end;
  qed by MATCH_MP_TAC GL_imp_antisym, sufficient3;
  forall p. |-- ((True <-> p) <-> p) [sufficient]
  proof
    let p be form;
    exists q. |-- ((True <-> p) <-> q) /\ |-- (q <-> p) [sufficient2]
    proof
      take p <-> True;
    qed by ASM_REWRITE_TAC
      [Miz3_import_facts.get "@binding:GL/gl.ml:642:4:GL_iff_sym_th:0"], fact;
  qed by MATCH_MP_TAC GL_iff_trans, sufficient2;
qed by ASM_REWRITE_TAC [], fact, sufficient;
|miz}));;

let GL_or_subst_th = Miz3_inline.prove
 (`!p p' q q'. |-- (p <-> p') /\ |-- (q <-> q')
               ==> |-- (p || q <-> p' || q')`,
  ("@binding:GL/gl.ml:671:4:GL_or_subst_th:0", {miz|forall p p' q q'.
    |-- (p <-> p') /\ |-- (q <-> q') ==> |-- (p || q <-> p' || q')
proof
  forall p p' q q'.
      |-- (p <-> p') /\ |-- (q <-> q') ==> |-- (p || q --> p' || q') [sufficient]
  proof
    let p p' q q' be form;
    assume |-- (p <-> p') /\ |-- (q <-> q') [hyp];
    |-- (p --> p' || q') /\ |-- (q --> p' || q') [sufficient2]
    proof
      thus |-- (p --> p' || q')
      proof
        exists q. |-- (p --> q --> p' || q') /\ |-- (p --> q) [sufficient5]
        proof
          take p';
          thus |-- (p --> p' --> p' || q')
          proof
            |-- (p' --> p' || q') [sufficient6] by MATCH_ACCEPT_TAC GL_or_right_th, hyp;
          qed by MATCH_MP_TAC GL_add_assum, sufficient6;
          thus |-- (p --> p') by ASM_SIMP_TAC [GL_iff_imp1], hyp;
        end;
      qed by MATCH_MP_TAC GL_frege, sufficient5;
      thus |-- (q --> p' || q')
      proof
        exists q''. |-- (q --> q'' --> p' || q') /\ |-- (q --> q'') [sufficient3]
        proof
          take q';
          thus |-- (q --> q' --> p' || q')
          proof
            |-- (q' --> p' || q') [sufficient4] by MATCH_ACCEPT_TAC GL_or_left_th, hyp;
          qed by MATCH_MP_TAC GL_add_assum, sufficient4;
          thus |-- (q --> q') by ASM_SIMP_TAC [GL_iff_imp1], hyp;
        end;
      qed by MATCH_MP_TAC GL_frege, sufficient3;
    end;
  qed by REWRITE_TAC [GL_disj_imp], sufficient2;
qed by SUBGOAL_THEN
  `!p p' q q'. |-- (p <-> p') /\ |-- (q <-> q')
                 ==> |-- (p || q --> p' || q')`
  (fun th -> MESON_TAC [th; GL_iff_sym; GL_iff_def]), sufficient;
|miz}));;

let GL_or_subst_right = Miz3_inline.prove
 (`!p q1 q2. |-- (q1 <-> q2) ==> |-- (p || q1 <-> p || q2)`,
  ("@binding:GL/gl.ml:687:4:GL_or_subst_right:0", {miz|forall p q1 q2. |-- (q1 <-> q2) ==> |-- (p || q1 <-> p || q2)
proof
  let p q1 q2 be form;
  assume |-- (q1 <-> q2) [hyp];
  |-- (p <-> p) /\ |-- (q1 <-> q2) [sufficient] by ASM_REWRITE_TAC [GL_iff_refl_th], hyp;
qed by MATCH_MP_TAC GL_or_subst_th, sufficient;
|miz}));;

let GL_or_rid_th = Miz3_inline.prove
 (`!p. |-- (p || False <-> p)`,
  ("@binding:GL/gl.ml:692:4:GL_or_rid_th:0", {miz|forall p. |-- (p || False <-> p)
proof
  let p be form;
  |-- (p || False --> p) /\ |-- (p --> p || False) [sufficient]
  proof
    thus |-- (p || False --> p) by REWRITE_TAC [GL_disj_imp; GL_imp_refl_th; GL_ex_falso_th];
    thus |-- (p --> p || False) by MATCH_ACCEPT_TAC GL_or_right_th;
  end;
qed by REWRITE_TAC [GL_iff_def], sufficient;
|miz}));;

let GL_or_lid_th = Miz3_inline.prove
 (`!p. |-- (False || p <-> p)`,
  ("@binding:GL/gl.ml:698:4:GL_or_lid_th:0", {miz|forall p. |-- (False || p <-> p)
proof
  let p be form;
  |-- (False || p --> p) /\ |-- (p --> False || p) [sufficient]
  proof
    thus |-- (False || p --> p) by REWRITE_TAC [GL_disj_imp; GL_imp_refl_th; GL_ex_falso_th];
    thus |-- (p --> False || p) by MATCH_ACCEPT_TAC GL_or_left_th;
  end;
qed by REWRITE_TAC [GL_iff_def], sufficient;
|miz}));;

let GL_or_assoc_left_th = Miz3_inline.prove
 (`!p q r. |-- (p || (q || r) --> (p || q) || r)`,
  ("@binding:GL/gl.ml:704:4:GL_or_assoc_left_th:0", {miz|forall p q r. |-- (p || q || r --> (p || q) || r)
proof
  let p q r be form;
qed by (REWRITE_TAC [GL_disj_imp] THEN MESON_TAC [GL_or_left_th; GL_or_right_th; GL_imp_trans]);
|miz}));;

let GL_or_assoc_right_th = Miz3_inline.prove
 (`!p q r. |-- ((p || q) || r --> p || (q || r))`,
  ("@binding:GL/gl.ml:709:4:GL_or_assoc_right_th:0", {miz|forall p q r. |-- ((p || q) || r --> p || q || r)
proof
  let p q r be form;
qed by (REWRITE_TAC [GL_disj_imp] THEN MESON_TAC [GL_or_left_th; GL_or_right_th; GL_imp_trans]);
|miz}));;

let GL_or_assoc_th = Miz3_inline.prove
 (`!p q r. |-- (p || (q || r) <-> (p || q) || r)`,
  ("@binding:GL/gl.ml:714:4:GL_or_assoc_th:0", {miz|forall p q r. |-- (p || q || r <-> (p || q) || r) by REWRITE_TAC [GL_iff_def; GL_or_assoc_left_th; GL_or_assoc_right_th];
|miz}));;

let GL_and_or_ldistrib_th = Miz3_inline.prove
 (`!p q r. |-- (p && (q || r) <-> p && q || p && r)`,
  ("@binding:GL/gl.ml:718:4:GL_and_or_ldistrib_th:0", {miz|forall p q r. |-- (p && (q || r) <-> p && q || p && r)
proof
  let p q r be form;
  |-- (p && (q || r) --> p && q || p && r) [branch]
  proof
    |-- (q --> p --> p && q || p && r) /\
    |-- (r --> p --> p && q || p && r) [sufficient4]
    proof
      thus |-- (q --> p --> p && q || p && r)
      proof
        |-- (p && q --> p && q || p && r) [sufficient8] by MATCH_ACCEPT_TAC GL_or_right_th;
        |-- (p --> q --> p && q || p && r) [sufficient7] by MATCH_MP_TAC GL_shunt, sufficient8;
      qed by MATCH_MP_TAC GL_imp_swap, sufficient7;
      thus |-- (r --> p --> p && q || p && r)
      proof
        |-- (p && r --> p && q || p && r) [sufficient6] by MATCH_ACCEPT_TAC GL_or_left_th;
        |-- (p --> r --> p && q || p && r) [sufficient5] by MATCH_MP_TAC GL_shunt, sufficient6;
      qed by MATCH_MP_TAC GL_imp_swap, sufficient5;
    end;
    |-- (q || r --> p --> p && q || p && r) [sufficient3] by REWRITE_TAC [GL_disj_imp], sufficient4;
    |-- (p --> q || r --> p && q || p && r) [sufficient2] by MATCH_MP_TAC GL_imp_swap, sufficient3;
  qed by MATCH_MP_TAC GL_ante_conj, sufficient2;
  |-- (p && q --> p && (q || r)) [branch2]
  proof
    |-- (p && q --> p) /\ |-- (p && q --> q || r) [sufficient9]
    proof
      thus |-- (p && q --> p)
      proof
        |-- (p --> q --> p) [sufficient12] by MATCH_ACCEPT_TAC GL_axiom_addimp;
      qed by MATCH_MP_TAC GL_ante_conj, sufficient12;
      thus |-- (p && q --> q || r)
      proof
        |-- (q --> q || r) [sufficient11] by MATCH_ACCEPT_TAC GL_or_right_th;
        |-- (p --> q --> q || r) [sufficient10] by MATCH_MP_TAC GL_add_assum, sufficient11;
      qed by MATCH_MP_TAC GL_ante_conj, sufficient10;
    end;
  qed by TRY (MATCH_MP_TAC GL_and_intro), sufficient9;
  |-- (p && r --> p && (q || r)) [branch3]
  proof
    |-- (p && r --> p) /\ |-- (p && r --> q || r) [sufficient13]
    proof
      thus |-- (p && r --> p)
      proof
        |-- (p --> r --> p) [sufficient16] by MATCH_ACCEPT_TAC GL_axiom_addimp;
      qed by MATCH_MP_TAC GL_ante_conj, sufficient16;
      thus |-- (p && r --> q || r)
      proof
        |-- (r --> q || r) [sufficient15] by MATCH_ACCEPT_TAC GL_or_left_th;
        |-- (p --> r --> q || r) [sufficient14] by MATCH_MP_TAC GL_add_assum, sufficient15;
      qed by MATCH_MP_TAC GL_ante_conj, sufficient14;
    end;
  qed by TRY (MATCH_MP_TAC GL_and_intro), sufficient13;
  |-- (p && (q || r) --> p && q || p && r) /\
  |-- (p && q --> p && (q || r)) /\
  |-- (p && r --> p && (q || r)) [sufficient] by REPEAT CONJ_TAC, branch, branch2, branch3;
qed by REWRITE_TAC [GL_iff_def; GL_disj_imp], sufficient;
|miz}));;

let GL_not_true_th = Miz3_inline.prove
 (`|-- (Not True <-> False)`,
  ("@binding:GL/gl.ml:731:4:GL_not_true_th:0", {miz||-- (Not True <-> False)
proof
  exists p. |-- (p <-> Not Not True) /\ |-- p [sufficient2]
  proof
    take True;
    |-- (True <-> Not Not True) [sufficient3] by (ONCE_REWRITE_TAC [GL_iff_sym] THEN MATCH_ACCEPT_TAC GL_not_not_th);
  qed by REWRITE_TAC [GL_truth_th], sufficient3;
  |-- (Not Not True) [sufficient] by MATCH_MP_TAC GL_iff_mp, sufficient2;
qed by REWRITE_TAC [GL_iff_def; GL_ex_falso_th; GSYM GL_not_def], sufficient;
|miz}));;

let GL_and_subst_right_th = Miz3_inline.prove
 (`!p q1 q2. |-- ((q1 <-> q2) --> (p && q1 <-> p && q2))`,
  ("@binding:GL/gl.ml:738:4:GL_and_subst_right_th:0", {miz|forall p q1 q2. |-- ((q1 <-> q2) --> (p && q1 <-> p && q2))
proof
  let p q1 q2 be form;
  exists q. |-- ((q1 <-> q2) --> q) /\ |-- (q --> (p && q1 <-> p && q2)) [sufficient]
  proof
    take (p && q1 --> p && q2) && (p && q2 --> p && q1);
    thus |-- ((q1 <-> q2) --> (p && q1 --> p && q2) && (p && q2 --> p && q1))
    proof
      forall p q1 q2. |-- ((q1 <-> q2) --> p && q1 --> p && q2) [sufficient3]
      proof
        let p q1 q2 be form;
        |-- ((q1 <-> q2) && p && q1 --> p) /\
        |-- ((q1 <-> q2) && p && q1 --> q2) [sufficient5]
        proof
          thus |-- ((q1 <-> q2) && p && q1 --> p) by MESON_TAC [GL_and_left_th; GL_and_right_th; GL_imp_trans];
          thus |-- ((q1 <-> q2) && p && q1 --> q2)
          proof
            exists q. |-- ((q1 <-> q2) && p && q1 --> q) /\ |-- (q --> q2) [sufficient6]
            proof
              take (q1 <-> q2) && q1;
              thus |-- ((q1 <-> q2) && p && q1 --> (q1 <-> q2) && q1)
              proof
                |-- ((q1 <-> q2) && p && q1 --> (q1 <-> q2)) /\
                |-- ((q1 <-> q2) && p && q1 --> q1) [sufficient16] by (REWRITE_TAC [GL_and_left_th] THEN MESON_TAC [GL_and_right_th; GL_imp_trans]);
              qed by MATCH_MP_TAC GL_and_intro, sufficient16;
              thus |-- ((q1 <-> q2) && q1 --> q2)
              proof
                exists q. |-- ((q1 <-> q2) && q1 --> q) /\ |-- (q --> q2) [sufficient7]
                proof
                  take (q1 --> q2) && q1;
                  exists q. |-- ((q1 <-> q2) && q1 --> q) /\ |-- (q --> q1 --> q2) [sufficient11]
                  proof
                    take q1 <-> q2;
                    exists q. |-- ((q1 <-> q2) --> q) /\ |-- (q --> q1 --> q2) [sufficient13]
                    proof
                      take (q1 --> q2) && (q2 --> q1);
                      |-- ((q1 <-> q2) <-> (q1 --> q2) && (q2 --> q1)) [sufficient15] by MATCH_ACCEPT_TAC GL_iff_def_th;
                      |-- ((q1 <-> q2) --> (q1 --> q2) && (q2 --> q1)) [sufficient14] by MATCH_MP_TAC GL_iff_imp1, sufficient15;
                    qed by REWRITE_TAC [GL_and_left_th], sufficient14;
                    |-- ((q1 <-> q2) --> q1 --> q2) [sufficient12] by MATCH_MP_TAC GL_imp_trans, sufficient13;
                  qed by REWRITE_TAC [GL_and_left_th], sufficient12;
                  |-- ((q1 <-> q2) && q1 --> q1 --> q2) [sufficient10] by MATCH_MP_TAC GL_imp_trans, sufficient11;
                  |-- ((q1 <-> q2) && q1 --> q1 --> q2) /\ |-- ((q1 <-> q2) && q1 --> q1) [sufficient9] by REWRITE_TAC [GL_and_right_th], sufficient10;
                  |-- ((q1 <-> q2) && q1 --> (q1 --> q2) && q1) [sufficient8] by MATCH_MP_TAC GL_and_intro, sufficient9;
                qed by REWRITE_TAC [GL_modusponens_th], sufficient8;
              qed by MATCH_MP_TAC GL_imp_trans, sufficient7;
            end;
          qed by MATCH_MP_TAC GL_imp_trans, sufficient6;
        end;
        |-- ((q1 <-> q2) && p && q1 --> p && q2) [sufficient4] by MATCH_MP_TAC GL_and_intro, sufficient5;
      qed by MATCH_MP_TAC GL_shunt, sufficient4;
    qed by SUBGOAL_THEN
      `!p q1 q2. |-- ((q1 <-> q2) --> (p && q1 --> p && q2))`
      (fun th ->
         then_ (MATCH_MP_TAC GL_and_intro)
           (MESON_TAC
              [th;
              GL_and_comm_th;
              GL_imp_trans;
              GL_iff_def_th;
              GL_iff_imp1;
              GL_iff_imp2])), sufficient3;
    thus |--
    ((p && q1 --> p && q2) && (p && q2 --> p && q1) -->
     (p && q1 <-> p && q2))
    proof
      |--
      ((p && q1 <-> p && q2) <->
       (p && q1 --> p && q2) && (p && q2 --> p && q1)) [sufficient2] by MATCH_ACCEPT_TAC GL_iff_def_th;
    qed by MATCH_MP_TAC GL_iff_imp2, sufficient2;
  end;
qed by MATCH_MP_TAC GL_imp_trans, sufficient;
|miz}));;

let GL_and_subst_left_th = Miz3_inline.prove
 (`!p1 p2 q. |-- ((p1 <-> p2) --> (p1 && q <-> p2 && q))`,
  ("@binding:GL/gl.ml:763:4:GL_and_subst_left_th:0", {miz|forall p1 p2 q. |-- ((p1 <-> p2) --> (p1 && q <-> p2 && q))
proof
  let p1 p2 q be form;
  exists q'.
      |-- ((p1 <-> p2) --> q') /\ |-- (q' --> (p1 && q <-> p2 && q)) [sufficient]
  proof
    take (p1 && q --> p2 && q) && (p2 && q --> p1 && q);
    thus |-- ((p1 <-> p2) --> (p1 && q --> p2 && q) && (p2 && q --> p1 && q))
    proof
      forall p1 p2 q. |-- ((p1 <-> p2) --> p1 && q --> p2 && q) [sufficient3]
      proof
        let p1 p2 q be form;
        |-- ((p1 <-> p2) && p1 && q --> p2) /\
        |-- ((p1 <-> p2) && p1 && q --> q) [sufficient5]
        proof
          thus |-- ((p1 <-> p2) && p1 && q --> p2)
          proof
            exists q'. |-- ((p1 <-> p2) && p1 && q --> q') /\ |-- (q' --> p2) [sufficient6]
            proof
              take (p1 <-> p2) && p1;
              thus |-- ((p1 <-> p2) && p1 && q --> (p1 <-> p2) && p1)
              proof
                |-- ((p1 <-> p2) && p1 && q --> (p1 <-> p2)) /\
                |-- ((p1 <-> p2) && p1 && q --> p1) [sufficient16] by (REWRITE_TAC [GL_and_left_th] THEN MESON_TAC [GL_and_right_th; GL_and_left_th; GL_imp_trans]);
              qed by MATCH_MP_TAC GL_and_intro, sufficient16;
              thus |-- ((p1 <-> p2) && p1 --> p2)
              proof
                exists q. |-- ((p1 <-> p2) && p1 --> q) /\ |-- (q --> p2) [sufficient7]
                proof
                  take (p1 --> p2) && p1;
                  exists q. |-- ((p1 <-> p2) && p1 --> q) /\ |-- (q --> p1 --> p2) [sufficient11]
                  proof
                    take p1 <-> p2;
                    exists q. |-- ((p1 <-> p2) --> q) /\ |-- (q --> p1 --> p2) [sufficient13]
                    proof
                      take (p1 --> p2) && (p2 --> p1);
                      |-- ((p1 <-> p2) <-> (p1 --> p2) && (p2 --> p1)) [sufficient15] by MATCH_ACCEPT_TAC GL_iff_def_th;
                      |-- ((p1 <-> p2) --> (p1 --> p2) && (p2 --> p1)) [sufficient14] by MATCH_MP_TAC GL_iff_imp1, sufficient15;
                    qed by REWRITE_TAC [GL_and_left_th], sufficient14;
                    |-- ((p1 <-> p2) --> p1 --> p2) [sufficient12] by MATCH_MP_TAC GL_imp_trans, sufficient13;
                  qed by REWRITE_TAC [GL_and_left_th], sufficient12;
                  |-- ((p1 <-> p2) && p1 --> p1 --> p2) [sufficient10] by MATCH_MP_TAC GL_imp_trans, sufficient11;
                  |-- ((p1 <-> p2) && p1 --> p1 --> p2) /\ |-- ((p1 <-> p2) && p1 --> p1) [sufficient9] by REWRITE_TAC [GL_and_right_th], sufficient10;
                  |-- ((p1 <-> p2) && p1 --> (p1 --> p2) && p1) [sufficient8] by MATCH_MP_TAC GL_and_intro, sufficient9;
                qed by REWRITE_TAC [GL_modusponens_th], sufficient8;
              qed by MATCH_MP_TAC GL_imp_trans, sufficient7;
            end;
          qed by MATCH_MP_TAC GL_imp_trans, sufficient6;
          thus |-- ((p1 <-> p2) && p1 && q --> q) by MESON_TAC [GL_and_left_th; GL_and_right_th; GL_imp_trans];
        end;
        |-- ((p1 <-> p2) && p1 && q --> p2 && q) [sufficient4] by MATCH_MP_TAC GL_and_intro, sufficient5;
      qed by MATCH_MP_TAC GL_shunt, sufficient4;
    qed by SUBGOAL_THEN
      `!p1 p2 q. |-- ((p1 <-> p2) --> (p1 && q --> p2 && q))`
      (fun th ->
         then_ (MATCH_MP_TAC GL_and_intro)
           (MESON_TAC
              [th;
              GL_and_comm_th;
              GL_imp_trans;
              GL_iff_def_th;
              GL_iff_imp1;
              GL_iff_imp2])), sufficient3;
    thus |--
    ((p1 && q --> p2 && q) && (p2 && q --> p1 && q) -->
     (p1 && q <-> p2 && q))
    proof
      |--
      ((p1 && q <-> p2 && q) <->
       (p1 && q --> p2 && q) && (p2 && q --> p1 && q)) [sufficient2] by MATCH_ACCEPT_TAC GL_iff_def_th;
    qed by MATCH_MP_TAC GL_iff_imp2, sufficient2;
  end;
qed by MATCH_MP_TAC GL_imp_trans, sufficient;
|miz}));;

let GL_contrapos_th = Miz3_inline.prove
 (`!p q. |-- ((p --> q) --> (Not q --> Not p))`,
  ("@binding:GL/gl.ml:788:4:GL_contrapos_th:0", {miz|forall p q. |-- ((p --> q) --> Not q --> Not p)
proof
  let p q be form;
  exists q'. |-- (Not q --> q') /\ |-- (q' --> (p --> q) --> Not p) [sufficient2]
  proof
    take q --> False;
    thus |-- (Not q --> q --> False)
    proof
      |-- (Not q <-> q --> False) [sufficient5] by MATCH_ACCEPT_TAC GL_axiom_not;
    qed by MATCH_MP_TAC GL_iff_imp1, sufficient5;
    thus |-- ((q --> False) --> (p --> q) --> Not p)
    proof
      exists q'.
          |-- ((q --> False) && (p --> q) --> q') /\ |-- (q' --> Not p) [sufficient4]
      proof
        take p --> False;
        thus |-- ((q --> False) && (p --> q) --> p --> False) by MESON_TAC [GL_ante_conj; GL_imp_trans_th];
        thus |-- ((p --> False) --> Not p) by MESON_TAC [GL_axiom_not; GL_iff_imp2];
      end;
      |-- ((q --> False) && (p --> q) --> Not p) [sufficient3] by MATCH_MP_TAC GL_imp_trans, sufficient4;
    qed by MATCH_MP_TAC GL_shunt, sufficient3;
  end;
  |-- (Not q --> (p --> q) --> Not p) [sufficient] by MATCH_MP_TAC GL_imp_trans, sufficient2;
qed by MATCH_MP_TAC GL_imp_swap, sufficient;
|miz}));;

let GL_contrapos_eq_th = Miz3_inline.prove
 (`!p q. |-- ((p --> q) <-> (Not q --> Not p))`,
  ("@binding:GL/gl.ml:798:4:GL_contrapos_eq_th:0", {miz|forall p q. |-- (p --> q <-> Not q --> Not p)
proof
  forall p q. |-- ((Not q --> Not p) --> p --> q) [sufficient]
  proof
    let p be form;
    let q be form;
    exists q'. |-- ((Not q --> Not p) --> q') /\ |-- (q' --> p --> q) [sufficient2]
    proof
      take Not Not p --> Not Not q;
      thus |-- ((Not q --> Not p) --> Not Not p --> Not Not q) by MATCH_ACCEPT_TAC GL_contrapos_th;
      thus |-- ((Not Not p --> Not Not q) --> p --> q)
      proof
        |-- (Not Not p <-> p) /\ |-- (Not Not q <-> q) [sufficient4] by MESON_TAC [GL_not_not_th];
        |-- (Not Not p --> Not Not q <-> p --> q) [sufficient3] by MATCH_MP_TAC GL_imp_subst, sufficient4;
      qed by MATCH_MP_TAC GL_iff_imp1, sufficient3;
    end;
  qed by MATCH_MP_TAC GL_imp_trans, sufficient2;
qed by SUBGOAL_THEN `!p q. |-- ((Not q --> Not p) --> (p --> q))`
  (fun th -> MESON_TAC [th; GL_iff_def; GL_contrapos_th]), sufficient;
|miz}));;

let GL_iff_sym_th = Miz3_inline.prove
 (`!p q. |-- ((p <-> q) --> (q <-> p))`,
  ("@binding:GL/gl.ml:808:4:GL_iff_sym_th:0", {miz|forall p q. |-- ((p <-> q) --> (q <-> p))
proof
  let p q be form;
  exists q'. |-- ((p <-> q) --> q') /\ |-- (q' --> (q <-> p)) [sufficient]
  proof
    take (p --> q) && (q --> p);
    thus |-- ((p <-> q) --> (p --> q) && (q --> p)) by MESON_TAC [GL_iff_def_th; GL_iff_imp1];
    thus |-- ((p --> q) && (q --> p) --> (q <-> p))
    proof
      exists q'.
          |-- ((p --> q) && (q --> p) --> q') /\ |-- (q' --> (q <-> p)) [sufficient2]
      proof
        take (q --> p) && (p --> q);
        thus |-- ((p --> q) && (q --> p) --> (q --> p) && (p --> q)) by MESON_TAC [GL_and_comm_th; GL_iff_imp1];
        thus |-- ((q --> p) && (p --> q) --> (q <-> p)) by MESON_TAC [GL_iff_def_th; GL_iff_imp2];
      end;
    qed by MATCH_MP_TAC GL_imp_trans, sufficient2;
  end;
qed by MATCH_MP_TAC GL_imp_trans, sufficient;
|miz}));;

let GL_de_morgan_or_th = Miz3_inline.prove
 (`!p q. |-- (Not (p || q) <-> Not p && Not q)`,
  ("@binding:GL/gl.ml:818:4:GL_de_morgan_or_th:0", {miz|forall p q. |-- (Not (p || q) <-> Not p && Not q)
proof
  let p q be form;
  exists q'. |-- (Not (p || q) <-> q') /\ |-- (q' <-> Not p && Not q) [sufficient]
  proof
    take Not Not (Not p && Not q);
    thus |-- (Not (p || q) <-> Not Not (Not p && Not q))
    proof
      |-- (p || q <-> Not (Not p && Not q)) [sufficient2] by MATCH_ACCEPT_TAC GL_axiom_or;
    qed by MATCH_MP_TAC GL_not_subst, sufficient2;
    thus |-- (Not Not (Not p && Not q) <-> Not p && Not q) by MATCH_ACCEPT_TAC GL_not_not_th;
  end;
qed by MATCH_MP_TAC GL_iff_trans, sufficient;
|miz}));;

let GL_crysippus_th = Miz3_inline.prove
 (`!p q. |-- (Not (p --> q) <-> p && Not q)`,
  ("@binding:GL/gl.ml:825:4:GL_crysippus_th:0", {miz|forall p q. |-- (Not (p --> q) <-> p && Not q)
proof
  let p q be form;
  exists q'. |-- (Not (p --> q) <-> q') /\ |-- (q' <-> p && Not q) [sufficient]
  proof
    take (p --> Not q --> False) --> False;
    thus |-- (Not (p --> q) <-> (p --> Not q --> False) --> False)
    proof
      exists q'.
          |-- (Not (p --> q) <-> q') /\
          |-- (q' <-> (p --> Not q --> False) --> False) [sufficient2]
      proof
        take Not (p --> Not q --> False);
        thus |-- (Not (p --> q) <-> Not (p --> Not q --> False))
        proof
          |-- (p <-> p) /\ |-- (q <-> Not q --> False) [sufficient4]
          proof
            thus |-- (p <-> p) by MATCH_ACCEPT_TAC GL_iff_refl_th;
            thus |-- (q <-> Not q --> False)
            proof
              exists q'. |-- (q <-> q') /\ |-- (q' <-> Not q --> False) [sufficient5]
              proof
                take Not Not q;
                thus |-- (q <-> Not Not q) by MESON_TAC [GL_not_not_th; GL_iff_sym];
                thus |-- (Not Not q <-> Not q --> False) by MATCH_ACCEPT_TAC GL_axiom_not;
              end;
            qed by MATCH_MP_TAC GL_iff_trans, sufficient5;
          end;
          |-- (p --> q <-> p --> Not q --> False) [sufficient3] by MATCH_MP_TAC GL_imp_subst, sufficient4;
        qed by MATCH_MP_TAC GL_not_subst, sufficient3;
        thus |-- (Not (p --> Not q --> False) <-> (p --> Not q --> False) --> False) by MATCH_ACCEPT_TAC GL_axiom_not;
      end;
    qed by MATCH_MP_TAC GL_iff_trans, sufficient2;
    thus |-- ((p --> Not q --> False) --> False <-> p && Not q) by MESON_TAC [GL_axiom_and; GL_iff_sym];
  end;
qed by MATCH_MP_TAC GL_iff_trans, sufficient;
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
  ("@binding:GL/gl.ml:853:4:SUBST_IMP:0", {miz|forall f p. |-- p ==> |-- (SUBST f p)
proof
  let f be (char)list->form;
  (forall p. GLaxiom p ==> |-- (SUBST f p)) /\
  (forall p q.
       |-- (SUBST f p --> SUBST f q) /\ |-- (SUBST f p)
       ==> |-- (SUBST f q)) /\
  (forall p. |-- (SUBST f p) ==> |-- (Box SUBST f p)) [sufficient2]
  proof
    thus forall p. GLaxiom p ==> |-- (SUBST f p)
    proof
      now [branch]
        let q p be form;
        thus |-- (SUBST f (p --> q --> p))
        proof
          GLaxiom (SUBST f (p --> q --> p)) [sufficient4] by REWRITE_TAC [GLaxiom_RULES; SUBST];
        qed by MATCH_MP_TAC (CONJUNCT1 GLproves_RULES), sufficient4;
      end;
      now [branch2]
        let q p r be form;
        thus |-- (SUBST f ((p --> q --> r) --> (p --> q) --> p --> r))
        proof
          GLaxiom (SUBST f ((p --> q --> r) --> (p --> q) --> p --> r)) [sufficient5] by REWRITE_TAC [GLaxiom_RULES; SUBST];
        qed by MATCH_MP_TAC (CONJUNCT1 GLproves_RULES), sufficient5;
      end;
      now [branch3]
        let p be form;
        thus |-- (SUBST f (((p --> False) --> False) --> p))
        proof
          GLaxiom (SUBST f (((p --> False) --> False) --> p)) [sufficient6] by REWRITE_TAC [GLaxiom_RULES; SUBST];
        qed by MATCH_MP_TAC (CONJUNCT1 GLproves_RULES), sufficient6;
      end;
      now [branch4]
        let p q be form;
        thus |-- (SUBST f ((p <-> q) --> p --> q))
        proof
          GLaxiom (SUBST f ((p <-> q) --> p --> q)) [sufficient7] by REWRITE_TAC [GLaxiom_RULES; SUBST];
        qed by MATCH_MP_TAC (CONJUNCT1 GLproves_RULES), sufficient7;
      end;
      now [branch5]
        let q p be form;
        thus |-- (SUBST f ((p <-> q) --> q --> p))
        proof
          GLaxiom (SUBST f ((p <-> q) --> q --> p)) [sufficient8] by REWRITE_TAC [GLaxiom_RULES; SUBST];
        qed by MATCH_MP_TAC (CONJUNCT1 GLproves_RULES), sufficient8;
      end;
      now [branch6]
        let p q be form;
        thus |-- (SUBST f ((p --> q) --> (q --> p) --> (p <-> q)))
        proof
          GLaxiom (SUBST f ((p --> q) --> (q --> p) --> (p <-> q))) [sufficient9] by REWRITE_TAC [GLaxiom_RULES; SUBST];
        qed by MATCH_MP_TAC (CONJUNCT1 GLproves_RULES), sufficient9;
      end;
      |-- (SUBST f (True <-> False --> False)) [branch7]
      proof
        GLaxiom (SUBST f (True <-> False --> False)) [sufficient10] by REWRITE_TAC [GLaxiom_RULES; SUBST];
      qed by MATCH_MP_TAC (CONJUNCT1 GLproves_RULES), sufficient10;
      now [branch8]
        let p be form;
        thus |-- (SUBST f (Not p <-> p --> False))
        proof
          GLaxiom (SUBST f (Not p <-> p --> False)) [sufficient11] by REWRITE_TAC [GLaxiom_RULES; SUBST];
        qed by MATCH_MP_TAC (CONJUNCT1 GLproves_RULES), sufficient11;
      end;
      now [branch9]
        let p q be form;
        thus |-- (SUBST f (p && q <-> (p --> q --> False) --> False))
        proof
          GLaxiom (SUBST f (p && q <-> (p --> q --> False) --> False)) [sufficient12] by REWRITE_TAC [GLaxiom_RULES; SUBST];
        qed by MATCH_MP_TAC (CONJUNCT1 GLproves_RULES), sufficient12;
      end;
      now [branch10]
        let p q be form;
        thus |-- (SUBST f (p || q <-> Not (Not p && Not q)))
        proof
          GLaxiom (SUBST f (p || q <-> Not (Not p && Not q))) [sufficient13] by REWRITE_TAC [GLaxiom_RULES; SUBST];
        qed by MATCH_MP_TAC (CONJUNCT1 GLproves_RULES), sufficient13;
      end;
      now [branch11]
        let p q be form;
        thus |-- (SUBST f (Box (p --> q) --> Box p --> Box q))
        proof
          GLaxiom (SUBST f (Box (p --> q) --> Box p --> Box q)) [sufficient14] by REWRITE_TAC [GLaxiom_RULES; SUBST];
        qed by MATCH_MP_TAC (CONJUNCT1 GLproves_RULES), sufficient14;
      end;
      now [branch12]
        let p be form;
        thus |-- (SUBST f (Box (Box p --> p) --> Box p))
        proof
          GLaxiom (SUBST f (Box (Box p --> p) --> Box p)) [sufficient15] by REWRITE_TAC [GLaxiom_RULES; SUBST];
        qed by MATCH_MP_TAC (CONJUNCT1 GLproves_RULES), sufficient15;
      end;
      (forall p q. |-- (SUBST f (p --> q --> p))) /\
      (forall p q r.
           |-- (SUBST f ((p --> q --> r) --> (p --> q) --> p --> r))) /\
      (forall p. |-- (SUBST f (((p --> False) --> False) --> p))) /\
      (forall p q. |-- (SUBST f ((p <-> q) --> p --> q))) /\
      (forall p q. |-- (SUBST f ((p <-> q) --> q --> p))) /\
      (forall p q. |-- (SUBST f ((p --> q) --> (q --> p) --> (p <-> q)))) /\
      |-- (SUBST f (True <-> False --> False)) /\
      (forall p. |-- (SUBST f (Not p <-> p --> False))) /\
      (forall p q. |-- (SUBST f (p && q <-> (p --> q --> False) --> False))) /\
      (forall p q. |-- (SUBST f (p || q <-> Not (Not p && Not q)))) /\
      (forall p q. |-- (SUBST f (Box (p --> q) --> Box p --> Box q))) /\
      (forall p. |-- (SUBST f (Box (Box p --> p) --> Box p))) [sufficient3] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12;
    qed by MATCH_MP_TAC GLaxiom_INDUCT, sufficient3;
    thus (forall p q.
         |-- (SUBST f p --> SUBST f q) /\ |-- (SUBST f p)
         ==> |-- (SUBST f q)) /\
    (forall p. |-- (SUBST f p) ==> |-- (Box SUBST f p)) by REWRITE_TAC [SUBST; GLproves_RULES];
  end;
  (forall p. GLaxiom p ==> |-- (SUBST f p)) /\
  (forall p q.
       |-- (SUBST f (p --> q)) /\ |-- (SUBST f p) ==> |-- (SUBST f q)) /\
  (forall p. |-- (SUBST f p) ==> |-- (SUBST f (Box p))) [sufficient] by REWRITE_TAC [SUBST], sufficient2;
qed by MATCH_MP_TAC GLproves_INDUCT, sufficient;
|miz}));;

let SUBSTITUTION_LEMMA = Miz3_inline.prove
 (`!f p q. |-- (p <-> q) ==> |-- (SUBST f p <-> SUBST f q)`,
  ("@binding:GL/gl.ml:863:4:SUBSTITUTION_LEMMA:0", {miz|forall f p q. |-- (p <-> q) ==> |-- (SUBST f p <-> SUBST f q) by REWRITE_TAC [GSYM SUBST; SUBST_IMP];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* SUBST_IFF.                                                                *)
(* ------------------------------------------------------------------------- *)

let GL_iff_subst = Miz3_inline.prove
 (`!p p' q q'. |-- (p <-> p') /\ |-- (q <-> q')
               ==> |-- ((p <-> q) <-> (p' <-> q'))`,
  ("@binding:GL/gl.ml:871:4:GL_iff_subst:0", {miz|forall p p' q q'.
    |-- (p <-> p') /\ |-- (q <-> q') ==> |-- ((p <-> q) <-> p' <-> q')
proof
  forall p q p' q'.
      |-- (p <-> p') /\ |-- (q <-> q')
      ==> |-- ((p <-> q) --> (p' <-> q')) [sufficient]
  proof
    let p q p' q' be form;
    assume |-- (p <-> p') /\ |-- (q <-> q') [hyp];
    exists q''. |-- ((p <-> q) --> q'') /\ |-- (q'' --> (p' <-> q')) [sufficient2]
    proof
      take (p --> q) && (q --> p);
      thus |-- ((p <-> q) --> (p --> q) && (q --> p)) by MESON_TAC [GL_iff_def_th; GL_iff_imp1], hyp;
      thus |-- ((p --> q) && (q --> p) --> (p' <-> q'))
      proof
        exists q''.
            |-- ((p --> q) && (q --> p) --> q'') /\ |-- (q'' --> (p' <-> q')) [sufficient3]
        proof
          take (p' --> q') && (q' --> p');
          thus |-- ((p --> q) && (q --> p) --> (p' --> q') && (q' --> p'))
          proof
            |-- ((p --> q) && (q --> p) --> p' --> q') /\
            |-- ((p --> q) && (q --> p) --> q' --> p') [sufficient4]
            proof
              thus |-- ((p --> q) && (q --> p) --> p' --> q')
              proof
                exists q''. |-- (p' --> q'') /\ |-- (q'' --> (p --> q) --> q') [sufficient14]
                proof
                  take p;
                  thus |-- (p' --> p) by ASM_MESON_TAC [GL_iff_imp2], hyp;
                  thus |-- (p --> (p --> q) --> q')
                  proof
                    exists q''. |-- (p && (p --> q) --> q'') /\ |-- (q'' --> q') [sufficient16]
                    proof
                      take q;
                      thus |-- (p && (p --> q) --> q)
                      proof
                        |-- ((p --> q) --> p --> q) [sufficient18] by MATCH_ACCEPT_TAC GL_imp_refl_th, hyp;
                        |-- (p --> (p --> q) --> q) [sufficient17] by MATCH_MP_TAC GL_imp_swap, sufficient18;
                      qed by MATCH_MP_TAC GL_ante_conj, sufficient17;
                      thus |-- (q --> q') by ASM_MESON_TAC [GL_iff_imp1], hyp;
                    end;
                    |-- (p && (p --> q) --> q') [sufficient15] by MATCH_MP_TAC GL_imp_trans, sufficient16;
                  qed by MATCH_MP_TAC GL_shunt, sufficient15;
                end;
                |-- (p' --> (p --> q) --> q') [sufficient13] by MATCH_MP_TAC GL_imp_trans, sufficient14;
                |-- ((p --> q) --> p' --> q') [sufficient12] by MATCH_MP_TAC GL_imp_swap, sufficient13;
                |-- ((p --> q) --> (q --> p) --> p' --> q') [sufficient11] by MATCH_MP_TAC GL_imp_insert, sufficient12;
              qed by MATCH_MP_TAC GL_ante_conj, sufficient11;
              thus |-- ((p --> q) && (q --> p) --> q' --> p')
              proof
                exists q''. |-- (q' --> q'') /\ |-- (q'' --> (q --> p) --> p') [sufficient8]
                proof
                  take q;
                  thus |-- (q' --> q) by ASM_MESON_TAC [GL_iff_imp2], hyp;
                  thus |-- (q --> (q --> p) --> p')
                  proof
                    |-- (p --> p') [sufficient10] by ASM_MESON_TAC [GL_iff_imp1], hyp;
                    |-- ((q --> p) --> q --> p') [sufficient9] by MATCH_MP_TAC GL_imp_add_assum, sufficient10;
                  qed by MATCH_MP_TAC GL_imp_swap, sufficient9;
                end;
                |-- (q' --> (q --> p) --> p') [sufficient7] by MATCH_MP_TAC GL_imp_trans, sufficient8;
                |-- ((q --> p) --> q' --> p') [sufficient6] by MATCH_MP_TAC GL_imp_swap, sufficient7;
                |-- ((p --> q) --> (q --> p) --> q' --> p') [sufficient5] by MATCH_MP_TAC GL_add_assum, sufficient6;
              qed by MATCH_MP_TAC GL_ante_conj, sufficient5;
            end;
          qed by MATCH_MP_TAC GL_and_intro, sufficient4;
          thus |-- ((p' --> q') && (q' --> p') --> (p' <-> q')) by MESON_TAC [GL_iff_def_th; GL_iff_imp2], hyp;
        end;
      qed by MATCH_MP_TAC GL_imp_trans, sufficient3;
    end;
  qed by MATCH_MP_TAC GL_imp_trans, sufficient2;
qed by SUBGOAL_THEN
  `!p q p' q'.
                |-- (p <-> p') /\ |-- (q <-> q')
                ==> |-- ((p <-> q) --> (p' <-> q'))`
  (fun th ->
     then_ (then_ (REPEAT STRIP_TAC) (REWRITE_TAC [GL_iff_def]))
       (ASM_MESON_TAC [th; GL_iff_sym])), sufficient;
|miz}));;

let GL_box_iff_th = Miz3_inline.prove
 (`!p q. |-- (Box (p <-> q) --> (Box p <-> Box q))`,
  ("@binding:GL/gl.ml:900:4:GL_box_iff_th:0", {miz|forall p q. |-- (Box (p <-> q) --> (Box p <-> Box q))
proof
  let p q be form;
  exists q'. |-- (Box (p <-> q) --> q') /\ |-- (q' --> (Box p <-> Box q)) [sufficient]
  proof
    take (Box p --> Box q) && (Box q --> Box p);
    thus |-- (Box (p <-> q) --> (Box p --> Box q) && (Box q --> Box p))
    proof
      |-- (Box (p <-> q) --> Box p --> Box q) /\
      |-- (Box (p <-> q) --> Box q --> Box p) [sufficient3]
      proof
        thus |-- (Box (p <-> q) --> Box p --> Box q)
        proof
          exists q'. |-- (Box (p <-> q) --> q') /\ |-- (q' --> Box p --> Box q) [sufficient7]
          proof
            take Box (p --> q);
            |-- ((p <-> q) --> p --> q) [sufficient9] by MATCH_ACCEPT_TAC GL_axiom_iffimp1;
            |-- (Box (p <-> q) --> Box (p --> q)) [sufficient8] by MATCH_MP_TAC GL_imp_box, sufficient9;
          qed by REWRITE_TAC [GL_axiom_boximp], sufficient8;
        qed by MATCH_MP_TAC GL_imp_trans, sufficient7;
        thus |-- (Box (p <-> q) --> Box q --> Box p)
        proof
          exists q'. |-- (Box (p <-> q) --> q') /\ |-- (q' --> Box q --> Box p) [sufficient4]
          proof
            take Box (q --> p);
            |-- ((p <-> q) --> q --> p) [sufficient6] by MATCH_ACCEPT_TAC GL_axiom_iffimp2;
            |-- (Box (p <-> q) --> Box (q --> p)) [sufficient5] by MATCH_MP_TAC GL_imp_box, sufficient6;
          qed by REWRITE_TAC [GL_axiom_boximp], sufficient5;
        qed by MATCH_MP_TAC GL_imp_trans, sufficient4;
      end;
    qed by MATCH_MP_TAC GL_and_intro, sufficient3;
    thus |-- ((Box p --> Box q) && (Box q --> Box p) --> (Box p <-> Box q))
    proof
      |-- ((Box p <-> Box q) <-> (Box p --> Box q) && (Box q --> Box p)) [sufficient2] by MATCH_ACCEPT_TAC GL_iff_def_th;
    qed by MATCH_MP_TAC GL_iff_imp2, sufficient2;
  end;
qed by MATCH_MP_TAC GL_imp_trans, sufficient;
|miz}));;

let GL_box_iff = Miz3_inline.prove
 (`!p q. |-- (Box (p <-> q)) ==> |-- (Box p <-> Box q)`,
  ("@binding:GL/gl.ml:913:4:GL_box_iff:0", {miz|forall p q. |-- (Box (p <-> q)) ==> |-- (Box p <-> Box q)
proof
  let p q be form;
  assume |-- (Box (p <-> q)) [hyp];
  |-- (Box p --> Box q) /\ |-- (Box q --> Box p) [sufficient]
  proof
    thus |-- (Box p --> Box q)
    proof
      exists p'. |-- (p' --> Box p --> Box q) /\ |-- p' [sufficient5]
      proof
        take Box (p --> q);
        exists p'. |-- (p' --> p --> q) /\ |-- (Box p') [sufficient7]
        proof
          take p <-> q;
        qed by ASM_REWRITE_TAC [GL_axiom_iffimp1], hyp;
        |-- (Box (p --> q)) [sufficient6] by MATCH_MP_TAC GL_box_moduspones, sufficient7;
      qed by REWRITE_TAC [GL_axiom_boximp], sufficient6;
    qed by MATCH_MP_TAC GL_modusponens, sufficient5;
    thus |-- (Box q --> Box p)
    proof
      exists p'. |-- (p' --> Box q --> Box p) /\ |-- p' [sufficient2]
      proof
        take Box (q --> p);
        exists p'. |-- (p' --> q --> p) /\ |-- (Box p') [sufficient4]
        proof
          take p <-> q;
        qed by ASM_REWRITE_TAC [GL_axiom_iffimp2], hyp;
        |-- (Box (q --> p)) [sufficient3] by MATCH_MP_TAC GL_box_moduspones, sufficient4;
      qed by REWRITE_TAC [GL_axiom_boximp], sufficient3;
    qed by MATCH_MP_TAC GL_modusponens, sufficient2;
  end;
qed by MATCH_MP_TAC GL_imp_antisym, sufficient;
|miz}));;

let GL_box_subst = Miz3_inline.prove
 (`!p q. |-- (p <-> q) ==> |-- (Box p <-> Box q)`,
  ("@binding:GL/gl.ml:925:4:GL_box_subst:0", {miz|forall p q. |-- (p <-> q) ==> |-- (Box p <-> Box q) by SIMP_TAC [GL_box_iff; GL_necessitation];
|miz}));;

let SUBST_IFF = Miz3_inline.prove
 (`!f g p. (!a. |-- (f a <-> g a)) ==> |-- (SUBST f p <-> SUBST g p)`,
  ("@binding:GL/gl.ml:929:4:SUBST_IFF:0", {miz|forall f g p.
    (forall a. |-- (f a <-> g a)) ==> |-- (SUBST f p <-> SUBST g p)
proof
  let f be (char)list->form;
  let g be (char)list->form;
  (forall a. |-- (f a <-> g a))
  ==> (forall p. |-- (SUBST f p <-> SUBST g p)) [sufficient]
  proof
    assume forall a. |-- (f a <-> g a) [hyp];
    now [branch]
      let a be form;
      assume |-- (SUBST f a <-> SUBST g a) [hyp2];
      thus |-- (Not SUBST f a <-> Not SUBST g a) by MATCH_MP_TAC GL_not_subst, hyp2;
    end;
    now [branch2]
      let a0 a1 be form;
      assume |-- (SUBST f a0 <-> SUBST g a0) [hyp3];
      assume |-- (SUBST f a1 <-> SUBST g a1) [hyp4];
      thus |-- (SUBST f a0 && SUBST f a1 <-> SUBST g a0 && SUBST g a1)
      proof
        |-- (SUBST f a0 <-> SUBST g a0) /\ |-- (SUBST f a1 <-> SUBST g a1) [sufficient4] by ASM_REWRITE_TAC [], hyp3, hyp4;
      qed by MATCH_MP_TAC GL_and_subst_th, sufficient4;
    end;
    now [branch3]
      let a0 a1 be form;
      assume |-- (SUBST f a0 <-> SUBST g a0) [hyp5];
      assume |-- (SUBST f a1 <-> SUBST g a1) [hyp6];
      thus |-- (SUBST f a0 || SUBST f a1 <-> SUBST g a0 || SUBST g a1)
      proof
        |-- (SUBST f a0 <-> SUBST g a0) /\ |-- (SUBST f a1 <-> SUBST g a1) [sufficient5] by ASM_REWRITE_TAC [], hyp5, hyp6;
      qed by MATCH_MP_TAC GL_or_subst_th, sufficient5;
    end;
    now [branch4]
      let a0 a1 be form;
      assume |-- (SUBST f a0 <-> SUBST g a0) [hyp7];
      assume |-- (SUBST f a1 <-> SUBST g a1) [hyp8];
      thus |-- (SUBST f a0 --> SUBST f a1 <-> SUBST g a0 --> SUBST g a1)
      proof
        |-- (SUBST f a0 <-> SUBST g a0) /\ |-- (SUBST f a1 <-> SUBST g a1) [sufficient6] by ASM_REWRITE_TAC [], hyp7, hyp8;
      qed by MATCH_MP_TAC GL_imp_subst, sufficient6;
    end;
    now [branch5]
      let a0 a1 be form;
      assume |-- (SUBST f a0 <-> SUBST g a0) [hyp9];
      assume |-- (SUBST f a1 <-> SUBST g a1) [hyp10];
      thus |-- ((SUBST f a0 <-> SUBST f a1) <-> SUBST g a0 <-> SUBST g a1)
      proof
        |-- (SUBST f a0 <-> SUBST g a0) /\ |-- (SUBST f a1 <-> SUBST g a1) [sufficient7] by ASM_REWRITE_TAC [], hyp9, hyp10;
      qed by MATCH_MP_TAC GL_iff_subst, sufficient7;
    end;
    now [branch6]
      let a be form;
      assume |-- (SUBST f a <-> SUBST g a) [hyp11];
      thus |-- (Box SUBST f a <-> Box SUBST g a) by MATCH_MP_TAC GL_box_subst, hyp11;
    end;
    (forall a.
         |-- (SUBST f a <-> SUBST g a)
         ==> |-- (Not SUBST f a <-> Not SUBST g a)) /\
    (forall a0 a1.
         |-- (SUBST f a0 <-> SUBST g a0) /\ |-- (SUBST f a1 <-> SUBST g a1)
         ==> |-- (SUBST f a0 && SUBST f a1 <-> SUBST g a0 && SUBST g a1)) /\
    (forall a0 a1.
         |-- (SUBST f a0 <-> SUBST g a0) /\ |-- (SUBST f a1 <-> SUBST g a1)
         ==> |-- (SUBST f a0 || SUBST f a1 <-> SUBST g a0 || SUBST g a1)) /\
    (forall a0 a1.
         |-- (SUBST f a0 <-> SUBST g a0) /\ |-- (SUBST f a1 <-> SUBST g a1)
         ==> |-- (SUBST f a0 --> SUBST f a1 <-> SUBST g a0 --> SUBST g a1)) /\
    (forall a0 a1.
         |-- (SUBST f a0 <-> SUBST g a0) /\ |-- (SUBST f a1 <-> SUBST g a1)
         ==> |--
             ((SUBST f a0 <-> SUBST f a1) <-> SUBST g a0 <-> SUBST g a1)) /\
    (forall a.
         |-- (SUBST f a <-> SUBST g a)
         ==> |-- (Box SUBST f a <-> Box SUBST g a)) [sufficient3] by REPEAT STRIP_TAC, hyp, branch, branch2, branch3, branch4, branch5, branch6;
    |-- (SUBST f False <-> SUBST g False) /\
    |-- (SUBST f True <-> SUBST g True) /\
    (forall a. |-- (SUBST f (Atom a) <-> SUBST g (Atom a))) /\
    (forall a.
         |-- (SUBST f a <-> SUBST g a)
         ==> |-- (SUBST f (Not a) <-> SUBST g (Not a))) /\
    (forall a0 a1.
         |-- (SUBST f a0 <-> SUBST g a0) /\ |-- (SUBST f a1 <-> SUBST g a1)
         ==> |-- (SUBST f (a0 && a1) <-> SUBST g (a0 && a1))) /\
    (forall a0 a1.
         |-- (SUBST f a0 <-> SUBST g a0) /\ |-- (SUBST f a1 <-> SUBST g a1)
         ==> |-- (SUBST f (a0 || a1) <-> SUBST g (a0 || a1))) /\
    (forall a0 a1.
         |-- (SUBST f a0 <-> SUBST g a0) /\ |-- (SUBST f a1 <-> SUBST g a1)
         ==> |-- (SUBST f (a0 --> a1) <-> SUBST g (a0 --> a1))) /\
    (forall a0 a1.
         |-- (SUBST f a0 <-> SUBST g a0) /\ |-- (SUBST f a1 <-> SUBST g a1)
         ==> |-- (SUBST f (a0 <-> a1) <-> SUBST g (a0 <-> a1))) /\
    (forall a.
         |-- (SUBST f a <-> SUBST g a)
         ==> |-- (SUBST f (Box a) <-> SUBST g (Box a))) [sufficient2] by ASM_REWRITE_TAC [SUBST; GL_iff_refl_th], hyp, sufficient3;
  qed by MATCH_MP_TAC form_INDUCT, sufficient2;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

(* ----------------------------------------------------------------------- *)
(* Some modal propositional schemas and derived rules.                     *)
(* ----------------------------------------------------------------------- *)

let GL_box_and_th = Miz3_inline.prove
 (`!p q. |-- (Box(p && q) --> (Box p && Box q))`,
  ("@binding:GL/gl.ml:945:4:GL_box_and_th:0", {miz|forall p q. |-- (Box (p && q) --> Box p && Box q) by MESON_TAC [GL_and_intro; GL_imp_box; GL_and_left_th; GL_and_right_th];
|miz}));;

let GL_box_and_inv_th = Miz3_inline.prove
 (`!p q. |-- ((Box p && Box q) --> Box (p && q))`,
  ("@binding:GL/gl.ml:949:4:GL_box_and_inv_th:0", {miz|forall p q. |-- (Box p && Box q --> Box (p && q)) by MESON_TAC
  [GL_ante_conj;
  GL_imp_trans;
  GL_imp_box;
  GL_and_pair_th;
  GL_axiom_boximp;
  GL_shunt];
|miz}));;

let GL_schema_4 = Miz3_inline.prove
 (`!p. |-- (Box p --> Box (Box p))`,
  ("@binding:GL/gl.ml:954:4:GL_schema_4:0", {miz|!p. |-- (Box p --> Box Box p) [1] by MESON_TAC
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
  ("@binding:GL/gl.ml:959:4:GL_dot_box:0", {miz|forall p. |-- (Box p --> Box p && Box Box p) by MESON_TAC [GL_imp_refl_th; GL_schema_4; GL_and_intro];
|miz}));;

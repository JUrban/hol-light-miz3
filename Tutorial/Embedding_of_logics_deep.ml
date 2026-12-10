let string_INDUCT,string_RECURSION = define_type
 "string = String num";;

parse_as_infix("&&",(16,"right"));;
parse_as_infix("||",(15,"right"));;
parse_as_infix("-->",(14,"right"));;
parse_as_infix("<->",(13,"right"));;

parse_as_prefix "Not";;
parse_as_prefix "Box";;
parse_as_prefix "Diamond";;

let form_INDUCT,form_RECURSION = define_type
 "form = False
       | True
       | Atom string
       | Not form
       | && form form
       | || form form
       | --> form form
       | <-> form form
       | Box form
       | Diamond form";;

let holds = define
 `(holds (W,R) V False w <=> F) /\
  (holds (W,R) V True w <=> T) /\
  (holds (W,R) V (Atom a) w <=> V a w) /\
  (holds (W,R) V (Not p) w <=> ~(holds (W,R) V p w)) /\
  (holds (W,R) V (p && q) w <=> holds (W,R) V p w /\ holds (W,R) V q w) /\
  (holds (W,R) V (p || q) w <=> holds (W,R) V p w \/ holds (W,R) V q w) /\
  (holds (W,R) V (p --> q) w <=> holds (W,R) V p w ==> holds (W,R) V q w) /\
  (holds (W,R) V (p <-> q) w <=> holds (W,R) V p w <=> holds (W,R) V q w) /\
  (holds (W,R) V (Box p) w <=>
        !w'. w' IN W /\ R w w' ==> holds (W,R) V p w') /\
  (holds (W,R) V (Diamond p) w <=>
        ?w'. w' IN W /\ R w w' /\ holds (W,R) V p w')`;;

let holds_in = new_definition
 `holds_in (W,R) p = !V w. w IN W ==> holds (W,R) V p w`;;

parse_as_infix("|=",(11,"right"));;

let valid = new_definition
 `L |= p <=> !f. L f ==> holds_in f p`;;

let S4 = new_definition
 `S4(W,R) <=> ~(W = {}) /\ (!x y. R x y ==> x IN W /\ y IN W) /\
              (!x. x IN W ==> R x x) /\
              (!x y z. R x y /\ R y z ==> R x z)`;;

let LTL = new_definition
 `LTL(W,R) <=> (W = UNIV) /\ !x y:num. R x y <=> x <= y`;;

let GL = new_definition
 `GL(W,R) <=> ~(W = {}) /\ (!x y. R x y ==> x IN W /\ y IN W) /\
              WF(\x y. R y x) /\ (!x y z:num. R x y /\ R y z ==> R x z)`;;

let MODAL_TAC =
  REWRITE_TAC[valid; FORALL_PAIR_THM; holds_in; holds] THEN MESON_TAC[];;

let MODAL_RULE tm = prove(tm,MODAL_TAC);;

let TAUT_1 = (Miz3_inline.theorem "@binding:Tutorial/Embedding_of_logics_deep.ml:64:4:TAUT_1:0" {miz|parameter L be (?143482->bool)#(?143482->?143482->bool)->bool;
L |= Box True by MODAL_RULE;
|miz});;
let TAUT_2 = (Miz3_inline.theorem "@binding:Tutorial/Embedding_of_logics_deep.ml:65:4:TAUT_2:0" {miz|parameter L be (?143487->bool)#(?143487->?143487->bool)->bool;
parameter A B be form;
L |= Box (A --> B) --> Box A --> Box B by MODAL_RULE;
|miz});;
let TAUT_3 = (Miz3_inline.theorem "@binding:Tutorial/Embedding_of_logics_deep.ml:66:4:TAUT_3:0" {miz|parameter L be (?143500->bool)#(?143500->?143500->bool)->bool;
parameter A B be form;
L |= Diamond (A --> B) --> Box A --> Diamond B by MODAL_RULE;
|miz});;
let TAUT_4 = (Miz3_inline.theorem "@binding:Tutorial/Embedding_of_logics_deep.ml:67:4:TAUT_4:0" {miz|parameter L be (?143513->bool)#(?143513->?143513->bool)->bool;
parameter A B be form;
L |= Box (A --> B) --> Diamond A --> Diamond B by MODAL_RULE;
|miz});;
let TAUT_5 = (Miz3_inline.theorem "@binding:Tutorial/Embedding_of_logics_deep.ml:68:4:TAUT_5:0" {miz|parameter L be (?143526->bool)#(?143526->?143526->bool)->bool;
parameter A B be form;
L |= Box (A && B) --> Box A && Box B by MODAL_RULE;
|miz});;
let TAUT_6 = (Miz3_inline.theorem "@binding:Tutorial/Embedding_of_logics_deep.ml:69:4:TAUT_6:0" {miz|parameter L be (?143539->bool)#(?143539->?143539->bool)->bool;
parameter A B be form;
L |= Diamond (A || B) --> Diamond A || Diamond B by MODAL_RULE;
|miz});;

let HOLDS_FORALL_LEMMA = Miz3_inline.prove
 (`!W R P. (!A V. P(holds (W,R) V A)) <=> (!p:W->bool. P p)`,
  ("@binding:Tutorial/Embedding_of_logics_deep.ml:71:4:HOLDS_FORALL_LEMMA:0", {miz|!(W:W->bool) (R:W->W->bool) (P:(W->bool)->bool).
    (!(A:form) (V:(char)list->W->bool).
         (P:(W->bool)->bool)
         ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
          ((W:W->bool),(R:W->W->bool))
          (V:(char)list->W->bool)
         (A:form))) =
    (!(p:W->bool). (P:(W->bool)->bool) (p:W->bool)) [1]
proof
  let W be W->bool;
  let R be W->W->bool;
  let P be (W->bool)->bool;
  (!(A:form) (V:(char)list->W->bool).
       (P:(W->bool)->bool)
       ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
        ((W:W->bool),(R:W->W->bool))
        (V:(char)list->W->bool)
       (A:form)))
  ==> (!(p:W->bool). (P:(W->bool)->bool) (p:W->bool)) [2]
  proof
    assume !(A:form) (V:(char)list->W->bool).
               (P:(W->bool)->bool)
               ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
                ((W:W->bool),(R:W->W->bool))
                (V:(char)list->W->bool)
               (A:form)) [3];
    !(p:W->bool). (P:(W->bool)->bool) (p:W->bool) [4]
    proof
      let p be W->bool;
      !(a:(char)list).
          (P:(W->bool)->bool)
          ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
           ((W:W->bool),(R:W->W->bool))
           (\(a:(char)list). (p:W->bool))
          ((Atom:(char)list->form) (a:(char)list)))
          ==> (P:(W->bool)->bool) (p:W->bool) [5]
      proof
        let a be (char)list;
        (P:(W->bool)->bool) (\(x:W). (p:W->bool) (x:W))
        ==> (P:(W->bool)->bool) (p:W->bool) [6]
          from REWRITE_TAC [ETA_AX];
        (P:(W->bool)->bool)
        (\(x:W).
             (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
             ((W:W->bool),(R:W->W->bool))
             (\(a:(char)list). (p:W->bool))
             ((Atom:(char)list->form) (a:(char)list))
             (x:W))
        ==> (P:(W->bool)->bool) (p:W->bool) [7]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),6;
      qed
        by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM ETA_AX]),7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) MP_TAC
     (SPECL [parse_term "Atom a"; parse_term "\\a:string. (p:W->bool)"]))),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),3,4;
  (!(p:W->bool). (P:(W->bool)->bool) (p:W->bool))
  ==> (!(A:form) (V:(char)list->W->bool).
           (P:(W->bool)->bool)
           ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
            ((W:W->bool),(R:W->W->bool))
            (V:(char)list->W->bool)
           (A:form))) [8] from SIMP_TAC [];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,8;
|miz}));;

let MODAL_SCHEMA_TAC =
  REWRITE_TAC[holds_in; holds] THEN MP_TAC HOLDS_FORALL_LEMMA THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]);;

let MODAL_REFL = Miz3_inline.prove
 (`!W R. (!w:W. w IN W ==> R w w) <=> !A. holds_in (W,R) (Box A --> A)`,
  ("@binding:Tutorial/Embedding_of_logics_deep.ml:83:4:MODAL_REFL:0", {miz|!(W:W->bool) R. ((forall w. w IN W ==> R w w) <=>
(forall A. holds_in (W,R) (Box A --> A)))
proof
  now [sufficient]
    let W be W->bool;
    let R be W->W->bool;
    thus (forall w. w IN W ==> R w w) <=>
    (forall p w.
         w IN W ==> (forall w'. w' IN W /\ R w w' ==> p w') ==> p w) by MESON_TAC [];
  end;
qed by MODAL_SCHEMA_TAC, sufficient;
|miz}));;

let MODAL_TRANS = Miz3_inline.prove
 (`!W R. (!w w' w'':W. w IN W /\ w' IN W /\ w'' IN W /\
                       R w w' /\ R w' w'' ==> R w w'') <=>
         (!A. holds_in (W,R) (Box A --> Box(Box A)))`,
  ("@binding:Tutorial/Embedding_of_logics_deep.ml:87:4:MODAL_TRANS:0", {miz|!(W:W->bool) R. ((forall w w' w''.
     w IN W /\ w' IN W /\ w'' IN W /\ R w w' /\ R w' w'' ==> R w w'') <=>
(forall A. holds_in (W,R) (Box A --> Box Box A)))
proof
  now [sufficient]
    let W be W->bool;
    let R be W->W->bool;
    thus (forall w w' w''.
         w IN W /\ w' IN W /\ w'' IN W /\ R w w' /\ R w' w'' ==> R w w'') <=>
    (forall p w.
         w IN W
         ==> (forall w'. w' IN W /\ R w w' ==> p w')
         ==> (forall w'.
                  w' IN W /\ R w w'
                  ==> (forall w''. w'' IN W /\ R w' w'' ==> p w''))) by MESON_TAC [];
  end;
qed by MODAL_SCHEMA_TAC, sufficient;
|miz}));;

let MODAL_SERIAL = Miz3_inline.prove
 (`!W R. (!w:W. w IN W ==> ?w'. w' IN W /\ R w w') <=>
         (!A. holds_in (W,R) (Box A --> Diamond A))`,
  ("@binding:Tutorial/Embedding_of_logics_deep.ml:93:4:MODAL_SERIAL:0", {miz|!(W:W->bool) R. ((forall w. w IN W ==> (exists w'. w' IN W /\ R w w')) <=>
(forall A. holds_in (W,R) (Box A --> Diamond A)))
proof
  now [sufficient]
    let W be W->bool;
    let R be W->W->bool;
    thus (forall w. w IN W ==> (exists w'. w' IN W /\ R w w')) <=>
    (forall p w.
         w IN W
         ==> (forall w'. w' IN W /\ R w w' ==> p w')
         ==> (exists w'. w' IN W /\ R w w' /\ p w')) by MESON_TAC [];
  end;
qed by MODAL_SCHEMA_TAC, sufficient;
|miz}));;

let MODAL_SYM = Miz3_inline.prove
 (`!W R. (!w w':W. w IN W /\ w' IN W /\ R w w' ==> R w' w) <=>
         (!A. holds_in (W,R) (A --> Box(Diamond A)))`,
  ("@binding:Tutorial/Embedding_of_logics_deep.ml:98:4:MODAL_SYM:0", {miz|!(W:W->bool) R. ((forall w w'. w IN W /\ w' IN W /\ R w w' ==> R w' w) <=>
(forall A. holds_in (W,R) (A --> Box Diamond A)))
proof
  now [sufficient]
    let W be W->bool;
    let R be W->W->bool;
    thus (forall w w'. w IN W /\ w' IN W /\ R w w' ==> R w' w) <=>
    (forall p w.
         w IN W
         ==> p w
         ==> (forall w'.
                  w' IN W /\ R w w'
                  ==> (exists w''. w'' IN W /\ R w' w'' /\ p w'')))
    proof
      (forall w w'. w IN W /\ w' IN W /\ R w w' ==> R w' w)
      ==> (forall p w.
               w IN W
               ==> p w
               ==> (forall w'.
                        w' IN W /\ R w w'
                        ==> (exists w''. w'' IN W /\ R w' w'' /\ p w''))) [forward] by MESON_TAC [];
      now [backward]
        assume forall p w.
            w IN W
            ==> p w
            ==> (forall w'.
                     w' IN W /\ R w w'
                     ==> (exists w''. w'' IN W /\ R w' w'' /\ p w'')) [hyp];
        let w w' be W;
        assume w IN W /\ w' IN W /\ R w w' [hyp2];
        thus R w' w
        proof
          w IN W
          ==> (\v. v = w) w
          ==> (forall w''.
                   w'' IN W /\ R w w''
                   ==> (exists w'''. w''' IN W /\ R w'' w''' /\ (\v. v = w) w''')) [fact] by SPECL [`\v:W. v = w`; `w:W`], hyp;
          (w IN W
           ==> (\v. v = w) w
           ==> (forall w''.
                    w'' IN W /\ R w w''
                    ==> (exists w'''.
                             w''' IN W /\ R w'' w''' /\ (\v. v = w) w''')))
          ==> R w' w [sufficient2] by ASM_MESON_TAC [], hyp2;
        qed by MATCH_MP_TAC, sufficient2, fact;
      end;
    qed by EQ_TAC, forward, backward;
  end;
qed by MODAL_SCHEMA_TAC, sufficient;
|miz}));;

let MODAL_WFTRANS = Miz3_inline.prove
 (`!W R. (!x y z:W. x IN W /\ y IN W /\ z IN W /\ R x y /\ R y z ==> R x z) /\
         WF(\x y. x IN W /\ y IN W /\ R y x) <=>
         (!A. holds_in (W,R) (Box(Box A --> A) --> Box A))`,
  ("@binding:Tutorial/Embedding_of_logics_deep.ml:104:4:MODAL_WFTRANS:0", {miz|!(W:W->bool) (R:W->W->bool).
    ((!(x:W) (y:W) (z:W).
          (x:W) IN (W:W->bool) /\
          (y:W) IN (W:W->bool) /\
          (z:W) IN (W:W->bool) /\
          (R:W->W->bool) (x:W) (y:W) /\
          (R:W->W->bool) (y:W) (z:W)
          ==> (R:W->W->bool) (x:W) (z:W)) /\
     (WF:(W->W->bool)->bool)
     (\(x:W) (y:W).
          (x:W) IN (W:W->bool) /\
          (y:W) IN (W:W->bool) /\
          (R:W->W->bool) (y:W) (x:W))) =
    (!(A:form).
         (holds_in:(W->bool)#(W->W->bool)->form->bool)
         ((W:W->bool),(R:W->W->bool))
         (Box (Box (A:form) --> (A:form)) --> Box (A:form))) [1]
proof
  !(W:W->bool) (R:W->W->bool).
      ((!(x:W) (y:W) (z:W).
            (x:W) IN (W:W->bool) /\
            (y:W) IN (W:W->bool) /\
            (z:W) IN (W:W->bool) /\
            (R:W->W->bool) (x:W) (y:W) /\
            (R:W->W->bool) (y:W) (z:W)
            ==> (R:W->W->bool) (x:W) (z:W)) /\
       (WF:(W->W->bool)->bool)
       (\(x:W) (y:W).
            (x:W) IN (W:W->bool) /\
            (y:W) IN (W:W->bool) /\
            (R:W->W->bool) (y:W) (x:W))) =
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
                    ==> (p:W->bool) (w':W))) [2]
  proof
    let W be W->bool;
    let R be W->W->bool;
    (!(P:W->bool).
    (!(x:W).
    (!(y:W).
         (y:W) IN (W:W->bool) /\
         (x:W) IN (W:W->bool) /\
         (R:W->W->bool) (x:W) (y:W)
         ==> (P:W->bool) (y:W))
    ==> (P:W->bool) (x:W))
    ==> (!(x:W). (P:W->bool) (x:W)))
    ==> (!(x:W) (y:W) (z:W).
    (x:W) IN (W:W->bool) /\
    (y:W) IN (W:W->bool) /\
    (z:W) IN (W:W->bool) /\
    (R:W->W->bool) (x:W) (y:W) /\
    (R:W->W->bool) (y:W) (z:W)
    ==> (R:W->W->bool) (x:W) (z:W))
    ==> (!(p:W->bool) (w:W).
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
            ==> (p:W->bool) (w':W))) [3]
    proof
      assume !(P:W->bool).
                 (!(x:W).
                      (!(y:W).
                           (y:W) IN (W:W->bool) /\
                           (x:W) IN (W:W->bool) /\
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
                   ==> (p:W->bool) (w':W)) [6]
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
                 ==> (p:W->bool) (w':W)) [7]
        proof
          assume !(w':W).
                     (w':W) IN (W:W->bool) /\
                     (R:W->W->bool) (w:W) (w':W)
                     ==> (!(w'':W).
                              (w'':W) IN (W:W->bool) /\
                              (R:W->W->bool) (w':W) (w'':W)
                              ==> (p:W->bool) (w'':W))
                     ==> (p:W->bool) (w':W) [8];
          assume (w:W) IN (W:W->bool) [9];
          !(w':W).
              (!(y:W).
                   (y:W) IN (W:W->bool) /\
                   (w':W) IN (W:W->bool) /\
                   (R:W->W->bool) (w':W) (y:W)
                   ==> (y:W) IN (W:W->bool) /\
                       (R:W->W->bool) (w:W) (y:W)
                   ==> (p:W->bool) (y:W))
              ==> (w':W) IN (W:W->bool) /\ (R:W->W->bool) (w:W) (w':W)
              ==> (p:W->bool) (w':W) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),5,9,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,9,8,10;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT DISCH_TAC),5,4,7;
      !(p:W->bool) (w:W).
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
                   ==> (p:W->bool) (w':W)) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT GEN_TAC),5,4,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT CONJ_TAC),5,4,11;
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
         (y:W) IN (W:W->bool) /\
         (x:W) IN (W:W->bool) /\
         (R:W->W->bool) (x:W) (y:W)
         ==> (P:W->bool) (y:W))
    ==> (P:W->bool) (x:W))
    ==> (!(x:W). (P:W->bool) (x:W)))
    ==> (!(p:W->bool) (w:W).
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
            ==> (p:W->bool) (w':W))) [12]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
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
    ==> (!(x:W) (y:W) (z:W).
    (x:W) IN (W:W->bool) /\
    (y:W) IN (W:W->bool) /\
    (z:W) IN (W:W->bool) /\
    (R:W->W->bool) (x:W) (y:W) /\
    (R:W->W->bool) (y:W) (z:W)
    ==> (R:W->W->bool) (x:W) (z:W)) /\
    (!(P:W->bool).
    (!(x:W).
        (!(y:W).
             (y:W) IN (W:W->bool) /\
             (x:W) IN (W:W->bool) /\
             (R:W->W->bool) (x:W) (y:W)
             ==> (P:W->bool) (y:W))
        ==> (P:W->bool) (x:W))
    ==> (!(x:W). (P:W->bool) (x:W))) [13]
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
                          ==> (p:W->bool) (w':W)) [14];
      !(w:W) (y:W) (z:W).
          (w:W) IN (W:W->bool) /\
          (y:W) IN (W:W->bool) /\
          (z:W) IN (W:W->bool) /\
          (R:W->W->bool) (w:W) (y:W) /\
          (R:W->W->bool) (y:W) (z:W)
          ==> (R:W->W->bool) (w:W) (z:W) [15]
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
                 ==> (R:W->W->bool) (w:W) (z:W)) [16]
          from MIZ3_HOL_RAW (fun () -> (fun _ -> (ASM_MESON_TAC [])));
      qed by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term
           "\\v:W. v IN W /\\ R w v /\\ !w''. w'' IN W /\\ R v w'' ==> R w w''";
        parse_term "w:W"]))),14,16;
      !(x:W) (y:W) (z:W).
          (x:W) IN (W:W->bool) /\
          (y:W) IN (W:W->bool) /\
          (z:W) IN (W:W->bool) /\
          (R:W->W->bool) (x:W) (y:W) /\
          (R:W->W->bool) (y:W) (z:W)
          ==> (R:W->W->bool) (x:W) (z:W) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "w:W")),14,15;
      !(P:W->bool).
          (!(x:W).
               (!(y:W).
                    (y:W) IN (W:W->bool) /\
                    (x:W) IN (W:W->bool) /\
                    (R:W->W->bool) (x:W) (y:W)
                    ==> (P:W->bool) (y:W))
               ==> (P:W->bool) (x:W))
          ==> (!(x:W). (P:W->bool) (x:W)) [18]
      proof
        let P be W->bool;
        (!(x:W).
             (!(y:W).
                  (y:W) IN (W:W->bool) /\
                  (x:W) IN (W:W->bool) /\
                  (R:W->W->bool) (x:W) (y:W)
                  ==> (P:W->bool) (y:W))
             ==> (P:W->bool) (x:W))
        ==> (!(x:W). (P:W->bool) (x:W)) [19]
        proof
          assume !(x:W).
                     (!(y:W).
                          (y:W) IN (W:W->bool) /\
                          (x:W) IN (W:W->bool) /\
                          (R:W->W->bool) (x:W) (y:W)
                          ==> (P:W->bool) (y:W))
                     ==> (P:W->bool) (x:W) [20];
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
              ==> (P:W->bool) (w:W) [21]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [])),20;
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
          ==> (!(x:W). (P:W->bool) (x:W)) [22]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_FORALL)),20,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "\\x:W. !w:W. x IN W /\\ R w x ==> P x")))),14,20,22;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),14,19;
    qed by MIZ3_HOL_BRANCHES [""] 2 (REPEAT CONJ_TAC),14,17,18;
    ((!(x:W) (y:W) (z:W).
    (x:W) IN (W:W->bool) /\
    (y:W) IN (W:W->bool) /\
    (z:W) IN (W:W->bool) /\
    (R:W->W->bool) (x:W) (y:W) /\
    (R:W->W->bool) (y:W) (z:W)
    ==> (R:W->W->bool) (x:W) (z:W)) /\
    (!(P:W->bool).
    (!(x:W).
     (!(y:W).
          (y:W) IN (W:W->bool) /\
          (x:W) IN (W:W->bool) /\
          (R:W->W->bool) (x:W) (y:W)
          ==> (P:W->bool) (y:W))
     ==> (P:W->bool) (x:W))
    ==> (!(x:W). (P:W->bool) (x:W)))) =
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
        ==> (p:W->bool) (w':W))) [23]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),12,13;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_IND]),23;
qed by MIZ3_HOL_BRANCHES [] 1 (MODAL_SCHEMA_TAC),2;
|miz}));;

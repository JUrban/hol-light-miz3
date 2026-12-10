(* ========================================================================= *)
(* Church-Rosser property for combinatory logic (S and K combinators).       *)
(*                                                                           *)
(* This is adapted from a HOL4 develoment, itself derived from an old HOL88  *)
(* example by Tom Melham and Juanito Camilleri. For a detailed discussion,   *)
(* see pp. 29-39 of the following paper:                                     *)
(*                                                                           *)
(*    http://www.comlab.ox.ac.uk/tom.melham/pub/Camilleri-1992-RID.pdf       *)
(* ========================================================================= *)

needs "Examples/reduct.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition of confluence.                                                 *)
(* ------------------------------------------------------------------------- *)

let confluent = define
  `confluent R <=>
        !x y z. RTC R x y /\ RTC R x z ==> ?u. RTC R y u /\ RTC R z u`;;

let confluent_diamond_RTC = Miz3_inline.prove
 (`!R. confluent R <=> CR(RTC R)`,
  ("@binding:Examples/combin.ml:21:4:confluent_diamond_RTC:0", {miz|!(R:?148759->?148759->bool).
    (confluent:(?148759->?148759->bool)->bool)
    (R:?148759->?148759->bool) =
    (CR:(?148759->?148759->bool)->bool)
    ((RTC:(?148759->?148759->bool)->?148759->?148759->bool)
    (R:?148759->?148759->bool)) [1] by REWRITE_TAC [confluent; CR];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic term structure: S and K combinators and function application ("%"). *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("%",(20,"left"));;

let cl_INDUCT,cl_RECURSION = define_type "cl = S | K | % cl cl";;

(* ------------------------------------------------------------------------- *)
(* Reduction relation.                                                       *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("-->",(12,"right"));;

let redn_rules, redn_ind, redn_cases = new_inductive_definition
 `(!x y f. x --> y   ==>    f % x --> f % y) /\
  (!f g x. f --> g   ==>    f % x --> g % x) /\
  (!x y.   K % x % y --> x) /\
  (!f g x. S % f % g % x --> (f % x) % (g % x))`;;

(* ------------------------------------------------------------------------- *)
(* A different, "parallel", reduction relation.                              *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("-||->",(12,"right"));;

let predn_rules, predn_ind, predn_cases = new_inductive_definition
 `(!x. x -||-> x) /\
  (!x y u v. x -||-> y /\ u -||-> v ==> x % u -||-> y % v) /\
  (!x y. K % x % y -||-> x) /\
  (!f g x. S % f % g % x -||-> (f % x) % (g % x))`;;

(* ------------------------------------------------------------------------- *)
(* Abbreviations for their reflexive-transitive closures.                    *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("-->*",(12,"right"));;
parse_as_infix("-||->*",(12,"right"));;

let RTCredn = define `(-->*) = RTC(-->)`;;
let RTCpredn = define `(-||->*) = RTC(-||->)`;;

let RTCredn_rules  = (Miz3_inline.theorem "@binding:Examples/combin.ml:67:4:RTCredn_rules:0" {miz|(!(x:cl) (y:cl). (x:cl) --> (y:cl) ==> (x:cl) -->* (y:cl)) /\
(!(x:cl). (x:cl) -->* (x:cl)) /\
(!(x:cl) (y:cl) (z:cl).
     (x:cl) -->* (y:cl) /\ (y:cl) -->* (z:cl) ==> (x:cl) -->* (z:cl)) [1] by ACCEPT_TAC (REWRITE_RULE [SYM RTCredn] (ISPEC (parse_term "(-->)") RTC_RULES));
|miz});;
let RTCredn_ind    = (Miz3_inline.theorem "@binding:Examples/combin.ml:68:4:RTCredn_ind:0" {miz|!(P:cl->cl->bool).
    (!(x:cl) (y:cl).
         (x:cl) --> (y:cl) ==> (P:cl->cl->bool) (x:cl) (y:cl)) /\
    (!(x:cl). (P:cl->cl->bool) (x:cl) (x:cl)) /\
    (!(x:cl) (y:cl) (z:cl).
         (P:cl->cl->bool) (x:cl) (y:cl) /\
         (P:cl->cl->bool) (y:cl) (z:cl)
         ==> (P:cl->cl->bool) (x:cl) (z:cl))
    ==> (!(x:cl) (y:cl).
             (x:cl) -->* (y:cl) ==> (P:cl->cl->bool) (x:cl) (y:cl)) [1] by ACCEPT_TAC (REWRITE_RULE [SYM RTCredn] (ISPEC (parse_term "(-->)") RTC_INDUCT));
|miz});;
let RTCpredn_rules = (Miz3_inline.theorem "@binding:Examples/combin.ml:69:4:RTCpredn_rules:0" {miz|(!(x:cl) (y:cl). (x:cl) -||-> (y:cl) ==> (x:cl) -||->* (y:cl)) /\
(!(x:cl). (x:cl) -||->* (x:cl)) /\
(!(x:cl) (y:cl) (z:cl).
     (x:cl) -||->* (y:cl) /\ (y:cl) -||->* (z:cl)
     ==> (x:cl) -||->* (z:cl)) [1] by ACCEPT_TAC (REWRITE_RULE [SYM RTCpredn] (ISPEC (parse_term "(-||->)") RTC_RULES));
|miz});;
let RTCpredn_ind   = (Miz3_inline.theorem "@binding:Examples/combin.ml:70:4:RTCpredn_ind:0" {miz|!(P:cl->cl->bool).
    (!(x:cl) (y:cl).
         (x:cl) -||-> (y:cl) ==> (P:cl->cl->bool) (x:cl) (y:cl)) /\
    (!(x:cl). (P:cl->cl->bool) (x:cl) (x:cl)) /\
    (!(x:cl) (y:cl) (z:cl).
         (P:cl->cl->bool) (x:cl) (y:cl) /\
         (P:cl->cl->bool) (y:cl) (z:cl)
         ==> (P:cl->cl->bool) (x:cl) (z:cl))
    ==> (!(x:cl) (y:cl).
             (x:cl) -||->* (y:cl) ==> (P:cl->cl->bool) (x:cl) (y:cl)) [1] by ACCEPT_TAC (REWRITE_RULE [SYM RTCpredn] (ISPEC (parse_term "(-||->)") RTC_INDUCT));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Prove that the two RTCs are actually the same.                            *)
(* ------------------------------------------------------------------------- *)

let RTCredn_RTCpredn = Miz3_inline.prove
 (`!x y. x -->* y ==> x -||->* y`,
  ("@binding:Examples/combin.ml:76:4:RTCredn_RTCpredn:0", {miz|!(x:cl) (y:cl). (x:cl) -->* (y:cl) ==> (x:cl) -||->* (y:cl) [1]
proof
  (!(x:cl) (y:cl) (f:cl).
       (x:cl) -||-> (y:cl) ==> (f:cl) % (x:cl) -||-> (f:cl) % (y:cl)) /\
  (!(f:cl) (g:cl) (x:cl).
       (f:cl) -||-> (g:cl) ==> (f:cl) % (x:cl) -||-> (g:cl) % (x:cl)) /\
  (!(x:cl) (y:cl). (K:cl) % (x:cl) % (y:cl) -||-> (x:cl)) /\
  (!(f:cl) (g:cl) (x:cl).
       (S:cl) % (f:cl) % (g:cl) % (x:cl) -||->
       (f:cl) % (x:cl) % ((g:cl) % (x:cl))) [2]
    by MESON_TAC [predn_rules];
  !(x:cl) (y:cl). (x:cl) --> (y:cl) ==> (x:cl) -||-> (y:cl) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC redn_ind),2;
  !(x:cl) (y:cl).
      (RTC:(cl->cl->bool)->cl->cl->bool) ((-->):cl->cl->bool) (x:cl)
      (y:cl)
      ==> (RTC:(cl->cl->bool)->cl->cl->bool) ((-||->):cl->cl->bool)
          (x:cl)
          (y:cl) [4] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC RTC_MONO),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RTCredn; RTCpredn]),4;
|miz}));;

let RTCredn_ap_monotonic = Miz3_inline.prove
 (`!x y. x -->* y ==> !z. x % z -->* y % z /\ z % x -->* z % y`,
  ("@binding:Examples/combin.ml:81:4:RTCredn_ap_monotonic:0", {miz|!(x:cl) (y:cl).
    (x:cl) -->* (y:cl)
    ==> (!(z:cl).
             (x:cl) % (z:cl) -->* (y:cl) % (z:cl) /\
             (z:cl) % (x:cl) -->* (z:cl) % (y:cl)) [1]
proof
  (!(x:cl) (y:cl).
       (x:cl) --> (y:cl)
       ==> (!(z:cl).
                (x:cl) % (z:cl) -->* (y:cl) % (z:cl) /\
                (z:cl) % (x:cl) -->* (z:cl) % (y:cl))) /\
  (!(x:cl) (z:cl).
       (x:cl) % (z:cl) -->* (x:cl) % (z:cl) /\
       (z:cl) % (x:cl) -->* (z:cl) % (x:cl)) /\
  (!(x:cl) (y:cl) (z:cl).
       (!(z:cl).
            (x:cl) % (z:cl) -->* (y:cl) % (z:cl) /\
            (z:cl) % (x:cl) -->* (z:cl) % (y:cl)) /\
       (!(z':cl).
            (y:cl) % (z':cl) -->* (z:cl) % (z':cl) /\
            (z':cl) % (y:cl) -->* (z':cl) % (z:cl))
       ==> (!(z':cl).
                (x:cl) % (z':cl) -->* (z:cl) % (z':cl) /\
                (z':cl) % (x:cl) -->* (z':cl) % (z:cl))) [2]
    by MESON_TAC [RTCredn_rules; redn_rules];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC RTCredn_ind),2;
|miz}));;

let predn_RTCredn = Miz3_inline.prove
 (`!x y. x -||-> y ==> x -->* y`,
  ("@binding:Examples/combin.ml:85:4:predn_RTCredn:0", {miz|!(x:cl) (y:cl). (x:cl) -||-> (y:cl) ==> (x:cl) -->* (y:cl) [1]
proof
  (!(x:cl). (x:cl) -->* (x:cl)) /\
  (!(x:cl) (y:cl) (u:cl) (v:cl).
       (x:cl) -->* (y:cl) /\ (u:cl) -->* (v:cl)
       ==> (x:cl) % (u:cl) -->* (y:cl) % (v:cl)) /\
  (!(x:cl) (y:cl). (K:cl) % (x:cl) % (y:cl) -->* (x:cl)) /\
  (!(f:cl) (g:cl) (x:cl).
       (S:cl) % (f:cl) % (g:cl) % (x:cl) -->*
       (f:cl) % (x:cl) % ((g:cl) % (x:cl))) [2]
    by MESON_TAC [RTCredn_rules; redn_rules; RTCredn_ap_monotonic];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC predn_ind),2;
|miz}));;

let RTCpredn_RTCredn = Miz3_inline.prove
 (`!x y. x -||->* y ==> x -->* y`,
  ("@binding:Examples/combin.ml:90:4:RTCpredn_RTCredn:0", {miz|!(x:cl) (y:cl). (x:cl) -||->* (y:cl) ==> (x:cl) -->* (y:cl) [1]
proof
  (!(x:cl) (y:cl). (x:cl) -||-> (y:cl) ==> (x:cl) -->* (y:cl)) /\
  (!(x:cl). (x:cl) -->* (x:cl)) /\
  (!(x:cl) (y:cl) (z:cl).
       (x:cl) -->* (y:cl) /\ (y:cl) -->* (z:cl) ==> (x:cl) -->* (z:cl)) [2]
    by MESON_TAC [predn_RTCredn; RTCredn_rules];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC RTCpredn_ind),2;
|miz}));;

let RTCpredn_EQ_RTCredn = Miz3_inline.prove
 (`(-||->*) = (-->*)`,
  ("@binding:Examples/combin.ml:94:4:RTCpredn_EQ_RTCredn:0", {miz|((-||->*):cl->cl->bool) = ((-->*):cl->cl->bool) [1]
proof
  !(x:cl) (x':cl). ((x:cl) -||->* (x':cl)) = ((x:cl) -->* (x':cl)) [2]
    by MESON_TAC [RTCpredn_RTCredn; RTCredn_RTCpredn];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now prove diamond property for "-||->" reduction.                         *)
(* ------------------------------------------------------------------------- *)

let characterise t =
  SIMP_RULE[distinctness "cl"; injectivity "cl"; GSYM EXISTS_REFL;
            RIGHT_EXISTS_AND_THM; GSYM CONJ_ASSOC; UNWIND_THM1]
   (SPEC t predn_cases);;

let Sx_PREDN = Miz3_inline.prove
 (`!x y. S % x -||-> y <=> ?z. y = S % z /\ x -||-> z`,
  ("@binding:Examples/combin.ml:107:4:Sx_PREDN:0", {miz|!(x:cl) (y:cl).
    ((S:cl) % (x:cl) -||-> (y:cl)) =
    (?(z:cl). (y:cl) = (S:cl) % (z:cl) /\ (x:cl) -||-> (z:cl)) [1]
proof
  !(x:cl) (y:cl).
      ((y:cl) = (S:cl) % (x:cl) \/
       (?(y':cl) (v:cl).
            (y:cl) = (y':cl) % (v:cl) /\
            (S:cl) -||-> (y':cl) /\
            (x:cl) -||-> (v:cl))) =
      (?(z:cl). (y:cl) = (S:cl) % (z:cl) /\ (x:cl) -||-> (z:cl)) [2]
    by MESON_TAC [predn_rules; characterise (parse_term "S")];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [characterise (parse_term "S % x")]),2;
|miz}));;

let Kx_PREDN = Miz3_inline.prove
 (`!x y. K % x -||-> y <=> ?z. y = K % z /\ x -||-> z`,
  ("@binding:Examples/combin.ml:112:4:Kx_PREDN:0", {miz|!(x:cl) (y:cl).
    ((K:cl) % (x:cl) -||-> (y:cl)) =
    (?(z:cl). (y:cl) = (K:cl) % (z:cl) /\ (x:cl) -||-> (z:cl)) [1]
proof
  !(x:cl) (y:cl).
      ((y:cl) = (K:cl) % (x:cl) \/
       (?(y':cl) (v:cl).
            (y:cl) = (y':cl) % (v:cl) /\
            (K:cl) -||-> (y':cl) /\
            (x:cl) -||-> (v:cl))) =
      (?(z:cl). (y:cl) = (K:cl) % (z:cl) /\ (x:cl) -||-> (z:cl)) [2]
    by MESON_TAC [predn_rules; characterise (parse_term "K")];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [characterise (parse_term "K % x")]),2;
|miz}));;

let Kxy_PREDN = Miz3_inline.prove
 (`!x y z. K % x % y -||-> z <=>
            (?u v. z = K % u % v /\ x -||-> u /\ y -||-> v) \/ z = x`,
  ("@binding:Examples/combin.ml:117:4:Kxy_PREDN:0", {miz|!(x:cl) (y:cl) (z:cl).
    ((K:cl) % (x:cl) % (y:cl) -||-> (z:cl)) =
    ((?(u:cl) (v:cl).
          (z:cl) = (K:cl) % (u:cl) % (v:cl) /\
          (x:cl) -||-> (u:cl) /\
          (y:cl) -||-> (v:cl)) \/
     (z:cl) = (x:cl)) [1]
proof
  !(x:cl) (y:cl) (z:cl).
      ((z:cl) = (K:cl) % (x:cl) % (y:cl) \/
       (?(y':cl) (v:cl).
            (z:cl) = (y':cl) % (v:cl) /\
            (K:cl) % (x:cl) -||-> (y':cl) /\
            (y:cl) -||-> (v:cl)) \/
       (x:cl) = (z:cl)) =
      ((?(u:cl) (v:cl).
            (z:cl) = (K:cl) % (u:cl) % (v:cl) /\
            (x:cl) -||-> (u:cl) /\
            (y:cl) -||-> (v:cl)) \/
       (z:cl) = (x:cl)) [2] by MESON_TAC [predn_rules; Kx_PREDN];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [characterise (parse_term "K % x % y")]),2;
|miz}));;

let Sxy_PREDN = Miz3_inline.prove
 (`!x y z. S % x % y -||-> z <=>
            ?u v. z = S % u % v /\ x -||-> u /\ y -||-> v`,
  ("@binding:Examples/combin.ml:123:4:Sxy_PREDN:0", {miz|!(x:cl) (y:cl) (z:cl).
    ((S:cl) % (x:cl) % (y:cl) -||-> (z:cl)) =
    (?(u:cl) (v:cl).
         (z:cl) = (S:cl) % (u:cl) % (v:cl) /\
         (x:cl) -||-> (u:cl) /\
         (y:cl) -||-> (v:cl)) [1]
proof
  !(x:cl) (y:cl) (z:cl).
      ((z:cl) = (S:cl) % (x:cl) % (y:cl) \/
       (?(y':cl) (v:cl).
            (z:cl) = (y':cl) % (v:cl) /\
            (S:cl) % (x:cl) -||-> (y':cl) /\
            (y:cl) -||-> (v:cl))) =
      (?(u:cl) (v:cl).
           (z:cl) = (S:cl) % (u:cl) % (v:cl) /\
           (x:cl) -||-> (u:cl) /\
           (y:cl) -||-> (v:cl)) [2]
    by MESON_TAC [predn_rules; characterise (parse_term "S"); Sx_PREDN];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [characterise (parse_term "S % x % y")]),2;
|miz}));;

let Sxyz_PREDN = Miz3_inline.prove
 (`!w x y z. S % w % x % y -||-> z <=>
              (?p q r. z = S % p % q % r /\
                       w -||-> p /\ x -||-> q /\ y -||-> r) \/
              z = (w % y) % (x % y)`,
  ("@binding:Examples/combin.ml:129:4:Sxyz_PREDN:0", {miz|!(w:cl) (x:cl) (y:cl) (z:cl).
    ((S:cl) % (w:cl) % (x:cl) % (y:cl) -||-> (z:cl)) =
    ((?(p:cl) (q:cl) (r:cl).
          (z:cl) = (S:cl) % (p:cl) % (q:cl) % (r:cl) /\
          (w:cl) -||-> (p:cl) /\
          (x:cl) -||-> (q:cl) /\
          (y:cl) -||-> (r:cl)) \/
     (z:cl) = (w:cl) % (y:cl) % ((x:cl) % (y:cl))) [1]
proof
  !(w:cl) (x:cl) (y:cl) (z:cl).
      ((z:cl) = (S:cl) % (w:cl) % (x:cl) % (y:cl) \/
       (?(y':cl) (v:cl).
            (z:cl) = (y':cl) % (v:cl) /\
            (S:cl) % (w:cl) % (x:cl) -||-> (y':cl) /\
            (y:cl) -||-> (v:cl)) \/
       (z:cl) = (w:cl) % (y:cl) % ((x:cl) % (y:cl))) =
      ((?(p:cl) (q:cl) (r:cl).
            (z:cl) = (S:cl) % (p:cl) % (q:cl) % (r:cl) /\
            (w:cl) -||-> (p:cl) /\
            (x:cl) -||-> (q:cl) /\
            (y:cl) -||-> (r:cl)) \/
       (z:cl) = (w:cl) % (y:cl) % ((x:cl) % (y:cl))) [2]
    by MESON_TAC [predn_rules; Sxy_PREDN];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [characterise (parse_term "S % w % x % y")]),2;
|miz}));;

let predn_diamond_lemma = Miz3_inline.prove
 (`!x y. x -||-> y ==> !z. x -||-> z ==> ?u. y -||-> u /\ z -||-> u`,
  ("@binding:Examples/combin.ml:137:4:predn_diamond_lemma:0", {miz|!(x:cl) (y:cl).
    (x:cl) -||-> (y:cl)
    ==> (!(z:cl).
             (x:cl) -||-> (z:cl)
             ==> (?(u:cl). (y:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl))) [1]
proof
  !(x:cl) (z:cl).
      (x:cl) -||-> (z:cl)
      ==> (?(u:cl). (x:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)) [2]
    by MESON_TAC [predn_rules];
  !(u:cl) (x:cl) (y:cl) (v:cl) (z:cl).
      (x:cl) % (u:cl) -||-> (z:cl)
      ==> (!(z:cl).
               (u:cl) -||-> (z:cl)
               ==> (?(u:cl).
                        (v:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)))
      ==> (u:cl) -||-> (v:cl)
      ==> (!(z:cl).
               (x:cl) -||-> (z:cl)
               ==> (?(u:cl).
                        (y:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)))
      ==> (x:cl) -||-> (y:cl)
      ==> (?(u:cl).
               (y:cl) % (v:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)) [3]
  proof
    let u x y v z be cl;
    assume (x:cl) % (u:cl) -||-> (z:cl) [4];
    assume !(z:cl).
               (u:cl) -||-> (z:cl)
               ==> (?(u:cl).
                        (v:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)) [5];
    assume (u:cl) -||-> (v:cl) [6];
    assume !(z:cl).
               (x:cl) -||-> (z:cl)
               ==> (?(u:cl).
                        (y:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)) [7];
    assume (x:cl) -||-> (y:cl) [8];
    (z:cl) = (x:cl) % (u:cl)
    ==> (?(u:cl). (y:cl) % (v:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)) [9]
    proof
      assume (z:cl) = (x:cl) % (u:cl) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [predn_rules]),8,7,6,5,10;
    !(y':cl) (v':cl).
        (u:cl) -||-> (v':cl)
        ==> (x:cl) -||-> (y':cl)
        ==> (z:cl) = (y':cl) % (v':cl)
        ==> (?(u:cl).
                 (y:cl) % (v:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)) [11]
    proof
      let y' v' be cl;
      assume (u:cl) -||-> (v':cl) [12];
      assume (x:cl) -||-> (y':cl) [13];
      assume (z:cl) = (y':cl) % (v':cl) [14];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [predn_rules]),8,7,6,5,14,13,12;
    (x:cl) = (K:cl) % (z:cl)
    ==> (?(u:cl). (y:cl) % (v:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)) [15]
    proof
      assume (x:cl) = (K:cl) % (z:cl) [16];
      ?(w:cl). (y:cl) = (K:cl) % (w:cl) /\ (z:cl) -||-> (w:cl) [17]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [Kx_PREDN; Sxy_PREDN; predn_rules]),8,7,6,5,16;
      (?(w:cl). (y:cl) = (K:cl) % (w:cl) /\ (z:cl) -||-> (w:cl))
      ==> (?(u:cl).
               (y:cl) % (v:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)) [18]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [Kx_PREDN; Sxy_PREDN; predn_rules]),8,7,6,5,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?w. y = K % w /\\ z -||-> w") MP_TAC),8,7,6,5,16,17,18;
    !(f:cl) (g:cl).
        (z:cl) = (f:cl) % (u:cl) % ((g:cl) % (u:cl))
        ==> (x:cl) = (S:cl) % (f:cl) % (g:cl)
        ==> (?(u:cl).
                 (y:cl) % (v:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)) [19]
    proof
      let f g be cl;
      assume (z:cl) = (f:cl) % (u:cl) % ((g:cl) % (u:cl)) [20];
      assume (x:cl) = (S:cl) % (f:cl) % (g:cl) [21];
      ?(p:cl) (q:cl).
          (y:cl) = (S:cl) % (p:cl) % (q:cl) /\
          (f:cl) -||-> (p:cl) /\
          (g:cl) -||-> (q:cl) [22]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [Kx_PREDN; Sxy_PREDN; predn_rules]),8,7,6,5,21,20;
      (?(p:cl) (q:cl).
           (y:cl) = (S:cl) % (p:cl) % (q:cl) /\
           (f:cl) -||-> (p:cl) /\
           (g:cl) -||-> (q:cl))
      ==> (?(u:cl).
               (y:cl) % (v:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)) [23]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [Kx_PREDN; Sxy_PREDN; predn_rules]),8,7,6,5,21,20;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?p q. y = S % p % q /\\ f -||-> p /\\ g -||-> q")
  MP_TAC),8,7,6,5,21,20,22,23;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 4 (UNDISCH_THEN (parse_term "x % u -||-> z")
  ((o) STRIP_ASSUME_TAC (SIMP_RULE [characterise (parse_term "x % y")]))),8,7,6,5,4,9,11,15,19;
  !(x:cl) (y:cl) (u:cl) (v:cl).
      ((x:cl) -||-> (y:cl) /\
       (!(z:cl).
            (x:cl) -||-> (z:cl)
            ==> (?(u:cl). (y:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)))) /\
      (u:cl) -||-> (v:cl) /\
      (!(z:cl).
           (u:cl) -||-> (z:cl)
           ==> (?(u:cl). (v:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)))
      ==> (!(z:cl).
               (x:cl) % (u:cl) -||-> (z:cl)
               ==> (?(u:cl).
                        (y:cl) % (v:cl) -||-> (u:cl) /\
                        (z:cl) -||-> (u:cl))) [24]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  !(x:cl) (y:cl) (z:cl).
      (?(u:cl) (v:cl).
           (z:cl) = (K:cl) % (u:cl) % (v:cl) /\
           (x:cl) -||-> (u:cl) /\
           (y:cl) -||-> (v:cl)) \/
      (z:cl) = (x:cl)
      ==> (?(u:cl). (x:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)) [25]
    by MESON_TAC [predn_rules];
  !(x:cl) (y:cl) (z:cl).
      (K:cl) % (x:cl) % (y:cl) -||-> (z:cl)
      ==> (?(u:cl). (x:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)) [26]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Kxy_PREDN]),25;
  !(f:cl) (g:cl) (x:cl) (z:cl).
      (?(p:cl) (q:cl) (r:cl).
           (z:cl) = (S:cl) % (p:cl) % (q:cl) % (r:cl) /\
           (f:cl) -||-> (p:cl) /\
           (g:cl) -||-> (q:cl) /\
           (x:cl) -||-> (r:cl)) \/
      (z:cl) = (f:cl) % (x:cl) % ((g:cl) % (x:cl))
      ==> (?(u:cl).
               (f:cl) % (x:cl) % ((g:cl) % (x:cl)) -||-> (u:cl) /\
               (z:cl) -||-> (u:cl)) [27] by MESON_TAC [predn_rules];
  !(f:cl) (g:cl) (x:cl) (z:cl).
      (S:cl) % (f:cl) % (g:cl) % (x:cl) -||-> (z:cl)
      ==> (?(u:cl).
               (f:cl) % (x:cl) % ((g:cl) % (x:cl)) -||-> (u:cl) /\
               (z:cl) -||-> (u:cl)) [28]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Sxyz_PREDN]),27;
  (!(x:cl) (z:cl).
       (x:cl) -||-> (z:cl)
       ==> (?(u:cl). (x:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl))) /\
  (!(x:cl) (y:cl) (u:cl) (v:cl).
       ((x:cl) -||-> (y:cl) /\
        (!(z:cl).
             (x:cl) -||-> (z:cl)
             ==> (?(u:cl). (y:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)))) /\
       (u:cl) -||-> (v:cl) /\
       (!(z:cl).
            (u:cl) -||-> (z:cl)
            ==> (?(u:cl). (v:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)))
       ==> (!(z:cl).
                (x:cl) % (u:cl) -||-> (z:cl)
                ==> (?(u:cl).
                         (y:cl) % (v:cl) -||-> (u:cl) /\
                         (z:cl) -||-> (u:cl)))) /\
  (!(x:cl) (y:cl) (z:cl).
       (K:cl) % (x:cl) % (y:cl) -||-> (z:cl)
       ==> (?(u:cl). (x:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl))) /\
  (!(f:cl) (g:cl) (x:cl) (z:cl).
       (S:cl) % (f:cl) % (g:cl) % (x:cl) -||-> (z:cl)
       ==> (?(u:cl).
                (f:cl) % (x:cl) % ((g:cl) % (x:cl)) -||-> (u:cl) /\
                (z:cl) -||-> (u:cl))) [29]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),2,24,26,28;
  (!(x:cl).
       (x:cl) -||-> (x:cl) /\
       (!(z:cl).
            (x:cl) -||-> (z:cl)
            ==> (?(u:cl). (x:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)))) /\
  (!(x:cl) (y:cl) (u:cl) (v:cl).
       ((x:cl) -||-> (y:cl) /\
        (!(z:cl).
             (x:cl) -||-> (z:cl)
             ==> (?(u:cl). (y:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)))) /\
       (u:cl) -||-> (v:cl) /\
       (!(z:cl).
            (u:cl) -||-> (z:cl)
            ==> (?(u:cl). (v:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)))
       ==> (x:cl) % (u:cl) -||-> (y:cl) % (v:cl) /\
           (!(z:cl).
                (x:cl) % (u:cl) -||-> (z:cl)
                ==> (?(u:cl).
                         (y:cl) % (v:cl) -||-> (u:cl) /\
                         (z:cl) -||-> (u:cl)))) /\
  (!(x:cl) (y:cl).
       (K:cl) % (x:cl) % (y:cl) -||-> (x:cl) /\
       (!(z:cl).
            (K:cl) % (x:cl) % (y:cl) -||-> (z:cl)
            ==> (?(u:cl). (x:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl)))) /\
  (!(f:cl) (g:cl) (x:cl).
       (S:cl) % (f:cl) % (g:cl) % (x:cl) -||->
       (f:cl) % (x:cl) % ((g:cl) % (x:cl)) /\
       (!(z:cl).
            (S:cl) % (f:cl) % (g:cl) % (x:cl) -||-> (z:cl)
            ==> (?(u:cl).
                     (f:cl) % (x:cl) % ((g:cl) % (x:cl)) -||-> (u:cl) /\
                     (z:cl) -||-> (u:cl)))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [predn_rules]),29;
  !(x:cl) (y:cl).
      (x:cl) -||-> (y:cl)
      ==> (x:cl) -||-> (y:cl) /\
          (!(z:cl).
               (x:cl) -||-> (z:cl)
               ==> (?(u:cl).
                        (y:cl) -||-> (u:cl) /\ (z:cl) -||-> (u:cl))) [31]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC predn_ind),30;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b <=> a ==> a /\\ b")]),31;
|miz}));;

let predn_diamond = Miz3_inline.prove
 (`CR (-||->)`,
  ("@binding:Examples/combin.ml:152:4:predn_diamond:0", {miz|(CR:(cl->cl->bool)->bool) ((-||->):cl->cl->bool) [1] by MESON_TAC [CR; predn_diamond_lemma];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence we have confluence of the main reduction.                           *)
(* ------------------------------------------------------------------------- *)

let confluent_redn = Miz3_inline.prove
 (`confluent(-->)`,
  ("@binding:Examples/combin.ml:160:4:confluent_redn:0", {miz|(confluent:(cl->cl->bool)->bool) ((-->):cl->cl->bool) [1] by MESON_TAC
  [confluent_diamond_RTC;
  RTCpredn_EQ_RTCredn;
  RTCredn;
  RTCpredn;
  RTC_CR;
  predn_diamond];
|miz}));;

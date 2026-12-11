(* ========================================================================= *)
(* Very basic set theory (using predicates as sets).                         *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2016                       *)
(*              (c) Copyright, Marco Maggesi 2012-2017                       *)
(*             (c) Copyright, Andrea Gabrielli 2012-2017                     *)
(* ========================================================================= *)

needs "int.ml";;

(* ------------------------------------------------------------------------- *)
(* Infix symbols for set operations.                                         *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("IN",(11,"right"));;
parse_as_infix("SUBSET",(12,"right"));;
parse_as_infix("PSUBSET",(12,"right"));;
parse_as_infix("INTER",(20,"right"));;
parse_as_infix("UNION",(16,"right"));;
parse_as_infix("DIFF",(18,"left"));;
parse_as_infix("INSERT",(21,"right"));;
parse_as_infix("DELETE",(21,"left"));;

parse_as_infix("HAS_SIZE",(12,"right"));;
parse_as_infix("<=_c",(12,"right"));;
parse_as_infix("<_c",(12,"right"));;
parse_as_infix(">=_c",(12,"right"));;
parse_as_infix(">_c",(12,"right"));;
parse_as_infix("=_c",(12,"right"));;

(* ------------------------------------------------------------------------- *)
(* Set membership.                                                           *)
(* ------------------------------------------------------------------------- *)

let IN = new_definition
  `!P:A->bool. !x. x IN P <=> P x`;;

(* ------------------------------------------------------------------------- *)
(* Axiom of extensionality in this framework.                                *)
(* ------------------------------------------------------------------------- *)

let EXTENSION = Miz3_inline.prove
 (`!s t. (s = t) <=> !x:A. x IN s <=> x IN t`,
  ("@binding:sets.ml:45:4:EXTENSION:0", {miz|!(s:A->bool) t. (s = t <=> (forall x. x IN s <=> x IN t)) by REWRITE_TAC [IN; FUN_EQ_THM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General specification.                                                    *)
(* ------------------------------------------------------------------------- *)

let GSPEC = new_definition
  `GSPEC (p:A->bool) = p`;;

let SETSPEC = new_definition
  `SETSPEC (v:A) P t <=> P /\ (v = t)`;;

(* ------------------------------------------------------------------------- *)
(* Rewrite rule for eliminating set-comprehension membership assertions.     *)
(* ------------------------------------------------------------------------- *)

let IN_ELIM_THM = Miz3_inline.prove
 (`(!P x:A. x IN GSPEC (\v. P (SETSPEC v)) <=> P (\p t. p /\ (x = t))) /\
   (!p x:A. x IN GSPEC (\v. ?y. SETSPEC v (p y) y) <=> p x) /\
   (!P x:A. GSPEC (\v. P (SETSPEC v)) x <=> P (\p t. p /\ (x = t))) /\
   (!p x:A. GSPEC (\v. ?y. SETSPEC v (p y) y) x <=> p x) /\
   (!p x:A. x IN (\y. p y) <=> p x)`,
  ("@binding:sets.ml:63:4:IN_ELIM_THM:0", {miz|(forall P (x :A).
     (x :A) IN GSPEC (\v. P (SETSPEC v)) <=> P (\p t. p /\ (x :A) = t)) /\
(forall p (x :A). (x :A) IN {y | p y} <=> p (x :A)) /\
(forall P (x :A).
     GSPEC (\v. P (SETSPEC v)) (x :A) <=> P (\p t. p /\ (x :A) = t)) /\
(forall p (x :A). {y | p y} (x :A) <=> p (x :A)) /\
(forall p (x :A). (x :A) IN (\y. p y) <=> p (x :A))
proof
  now [branch]
    let P be (bool->A->bool)->bool;
    let x be A;
    thus x IN GSPEC (\v. P (SETSPEC v)) <=> P (\p t. p /\ x = t)
    proof
      forall x' x''. SETSPEC x x' x'' <=> x' /\ x = x'' [sufficient2] by REWRITE_TAC [SETSPEC];
      P (SETSPEC x) <=> P (\p t. p /\ x = t) [sufficient] by TRY (then_ AP_TERM_TAC (REWRITE_TAC [FUN_EQ_THM])), sufficient2;
    qed by REWRITE_TAC [IN; GSPEC], sufficient;
  end;
  now [branch2]
    let p be A->bool;
    let x be A;
    thus x IN {y | p y} <=> p x
    proof
      (exists y. SETSPEC x (p y) y) <=> p x [sufficient3] by (REWRITE_TAC [SETSPEC] THEN MESON_TAC []);
    qed by REWRITE_TAC [IN; GSPEC], sufficient3;
  end;
  now [branch3]
    let P be (bool->A->bool)->bool;
    let x be A;
    thus GSPEC (\v. P (SETSPEC v)) x <=> P (\p t. p /\ x = t)
    proof
      forall x' x''. SETSPEC x x' x'' <=> x' /\ x = x'' [sufficient5] by REWRITE_TAC [SETSPEC];
      P (SETSPEC x) <=> P (\p t. p /\ x = t) [sufficient4] by TRY (then_ AP_TERM_TAC (REWRITE_TAC [FUN_EQ_THM])), sufficient5;
    qed by REWRITE_TAC [IN; GSPEC], sufficient4;
  end;
  now [branch4]
    let p be A->bool;
    let x be A;
    thus {y | p y} x <=> p x
    proof
      (exists y. SETSPEC x (p y) y) <=> p x [sufficient6] by (REWRITE_TAC [SETSPEC] THEN MESON_TAC []);
    qed by REWRITE_TAC [IN; GSPEC], sufficient6;
  end;
  now [branch5]
    let p be A->bool;
    let x be A;
    thus x IN (\y. p y) <=> p x by REWRITE_TAC [IN; GSPEC];
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* These two definitions are needed first, for the parsing of enumerations.  *)
(* ------------------------------------------------------------------------- *)

let EMPTY = new_definition
  `EMPTY = (\x:A. F)`;;

let INSERT_DEF = new_definition
  `x INSERT s = \y:A. y IN s \/ (y = x)`;;

(* ------------------------------------------------------------------------- *)
(* The other basic operations.                                               *)
(* ------------------------------------------------------------------------- *)

let UNIV = new_definition
  `UNIV = (\x:A. T)`;;

let UNION = new_definition
  `s UNION t = {x:A | x IN s \/ x IN t}`;;

let UNIONS = new_definition
  `UNIONS s = {x:A | ?u. u IN s /\ x IN u}`;;

let INTER = new_definition
  `s INTER t = {x:A | x IN s /\ x IN t}`;;

let INTERS = new_definition
  `INTERS s = {x:A | !u. u IN s ==> x IN u}`;;

let DIFF = new_definition
  `s DIFF t =  {x:A | x IN s /\ ~(x IN t)}`;;

let INSERT = Miz3_inline.prove
 (`x INSERT s = {y:A | y IN s \/ (y = x)}`,
  ("@binding:sets.ml:105:4:INSERT:0", {miz|parameter s be A->bool;
parameter x be A;
x INSERT s = {y | y IN s \/ y = x} by REWRITE_TAC [EXTENSION; INSERT_DEF; IN_ELIM_THM];
|miz}));;

let DELETE = new_definition
  `s DELETE x = {y:A | y IN s /\ ~(y = x)}`;;

(* ------------------------------------------------------------------------- *)
(* Other basic predicates.                                                   *)
(* ------------------------------------------------------------------------- *)

let SUBSET = new_definition
  `s SUBSET t <=> !x:A. x IN s ==> x IN t`;;

let PSUBSET = new_definition
  `(s:A->bool) PSUBSET t <=> s SUBSET t /\ ~(s = t)`;;

let DISJOINT = new_definition
  `DISJOINT (s:A->bool) t <=> (s INTER t = EMPTY)`;;

let SING = new_definition
  `SING s = ?x:A. s = {x}`;;

(* ------------------------------------------------------------------------- *)
(* Finiteness.                                                               *)
(* ------------------------------------------------------------------------- *)

let FINITE_RULES,FINITE_INDUCT,FINITE_CASES =
  new_inductive_definition
    `FINITE (EMPTY:A->bool) /\
     !(x:A) s. FINITE s ==> FINITE (x INSERT s)`;;

let INFINITE = new_definition
  `INFINITE (s:A->bool) <=> ~(FINITE s)`;;

(* ------------------------------------------------------------------------- *)
(* Stuff concerned with functions.                                           *)
(* ------------------------------------------------------------------------- *)

let IMAGE = new_definition
  `IMAGE (f:A->B) s = { y | ?x. x IN s /\ (y = f x)}`;;

let INJ = new_definition
  `INJ (f:A->B) s t <=>
     (!x. x IN s ==> (f x) IN t) /\
     (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y))`;;

let SURJ = new_definition
  `SURJ (f:A->B) s t <=>
     (!x. x IN s ==> (f x) IN t) /\
     (!x. (x IN t) ==> ?y. y IN s /\ (f y = x))`;;

let BIJ = new_definition
  `BIJ (f:A->B) s t <=> INJ f s t /\ SURJ f s t`;;

(* ------------------------------------------------------------------------- *)
(* Another funny thing.                                                      *)
(* ------------------------------------------------------------------------- *)

let CHOICE = new_definition
  `CHOICE s = @x:A. x IN s`;;

let REST = new_definition
  `REST (s:A->bool) = s DELETE (CHOICE s)`;;

(* ------------------------------------------------------------------------- *)
(* Basic membership properties.                                              *)
(* ------------------------------------------------------------------------- *)

let NOT_IN_EMPTY = Miz3_inline.prove
 (`!x:A. ~(x IN EMPTY)`,
  ("@binding:sets.ml:174:4:NOT_IN_EMPTY:0", {miz|!(x:A). (~(x IN {})) by REWRITE_TAC [IN; EMPTY];
|miz}));;

let IN_UNIV = Miz3_inline.prove
 (`!x:A. x IN UNIV`,
  ("@binding:sets.ml:178:4:IN_UNIV:0", {miz|!x. (x IN (:A)) by REWRITE_TAC [UNIV; IN];
|miz}));;

let IN_UNION = Miz3_inline.prove
 (`!s t (x:A). x IN (s UNION t) <=> x IN s \/ x IN t`,
  ("@binding:sets.ml:182:4:IN_UNION:0", {miz|!(s:A->bool) t x. (x IN s UNION t <=> x IN s \/ x IN t) by REWRITE_TAC [IN_ELIM_THM; UNION];
|miz}));;

let IN_UNIONS = Miz3_inline.prove
 (`!s (x:A). x IN (UNIONS s) <=> ?t. t IN s /\ x IN t`,
  ("@binding:sets.ml:186:4:IN_UNIONS:0", {miz|!(s:(A->bool)->bool) x. (x IN UNIONS s <=> (exists t. t IN s /\ x IN t)) by REWRITE_TAC [IN_ELIM_THM; UNIONS];
|miz}));;

let IN_INTER = Miz3_inline.prove
 (`!s t (x:A). x IN (s INTER t) <=> x IN s /\ x IN t`,
  ("@binding:sets.ml:190:4:IN_INTER:0", {miz|!(s:A->bool) t x. (x IN s INTER t <=> x IN s /\ x IN t) by REWRITE_TAC [IN_ELIM_THM; INTER];
|miz}));;

let IN_INTERS = Miz3_inline.prove
 (`!s (x:A). x IN (INTERS s) <=> !t. t IN s ==> x IN t`,
  ("@binding:sets.ml:194:4:IN_INTERS:0", {miz|!(s:(A->bool)->bool) x. (x IN INTERS s <=> (forall t. t IN s ==> x IN t)) by REWRITE_TAC [IN_ELIM_THM; INTERS];
|miz}));;

let IN_DIFF = Miz3_inline.prove
 (`!(s:A->bool) t x. x IN (s DIFF t) <=> x IN s /\ ~(x IN t)`,
  ("@binding:sets.ml:198:4:IN_DIFF:0", {miz|!(s:A->bool) t x. (x IN s DIFF t <=> x IN s /\ ~(x IN t)) by REWRITE_TAC [IN_ELIM_THM; DIFF];
|miz}));;

let IN_INSERT = Miz3_inline.prove
 (`!x:A. !y s. x IN (y INSERT s) <=> (x = y) \/ x IN s`,
  ("@binding:sets.ml:202:4:IN_INSERT:0", {miz|!(x:A) y s. (x IN y INSERT s <=> x = y \/ x IN s) by (ONCE_REWRITE_TAC [DISJ_SYM] THEN REWRITE_TAC [IN_ELIM_THM; INSERT]);
|miz}));;

let IN_DELETE = Miz3_inline.prove
 (`!s. !x:A. !y. x IN (s DELETE y) <=> x IN s /\ ~(x = y)`,
  ("@binding:sets.ml:206:4:IN_DELETE:0", {miz|!(s:A->bool) x y. (x IN s DELETE y <=> x IN s /\ ~(x = y)) by REWRITE_TAC [IN_ELIM_THM; DELETE];
|miz}));;

let IN_SING = Miz3_inline.prove
 (`!x y. x IN {y:A} <=> (x = y)`,
  ("@binding:sets.ml:210:4:IN_SING:0", {miz|!(x:A) y. (x IN {y} <=> x = y) by REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY];
|miz}));;

let IN_IMAGE = Miz3_inline.prove
 (`!y:B. !s f. (y IN (IMAGE f s)) <=> ?x:A. (y = f x) /\ x IN s`,
  ("@binding:sets.ml:214:4:IN_IMAGE:0", {miz|!(y:B) (s:A->bool) f. (y IN IMAGE f s <=> (exists x. y = f x /\ x IN s)) by (ONCE_REWRITE_TAC [CONJ_SYM] THEN REWRITE_TAC [IN_ELIM_THM; IMAGE]);
|miz}));;

let IN_REST = Miz3_inline.prove
 (`!x:A. !s. x IN (REST s) <=> x IN s /\ ~(x = CHOICE s)`,
  ("@binding:sets.ml:218:4:IN_REST:0", {miz|!(x:A) s. (x IN REST s <=> x IN s /\ ~(x = CHOICE s)) by REWRITE_TAC [REST; IN_DELETE];
|miz}));;

let FORALL_IN_INSERT = Miz3_inline.prove
 (`!P a s. (!x:A. x IN (a INSERT s) ==> P x) <=> P a /\ (!x. x IN s ==> P x)`,
  ("@binding:sets.ml:222:4:FORALL_IN_INSERT:0", {miz|!(P:A->bool) a s. ((forall x. x IN a INSERT s ==> P x) <=>
P a /\ (forall x. x IN s ==> P x)) by (REWRITE_TAC [IN_INSERT] THEN MESON_TAC []);
|miz}));;

let EXISTS_IN_INSERT = Miz3_inline.prove
 (`!P a s. (?x:A. x IN (a INSERT s) /\ P x) <=> P a \/ ?x. x IN s /\ P x`,
  ("@binding:sets.ml:226:4:EXISTS_IN_INSERT:0", {miz|!(P:A->bool) a s. ((exists x. x IN a INSERT s /\ P x) <=> P a \/ (exists x. x IN s /\ P x)) by (REWRITE_TAC [IN_INSERT] THEN MESON_TAC []);
|miz}));;

let FORALL_IN_UNION = Miz3_inline.prove
 (`!P s t:A->bool.
        (!x. x IN s UNION t ==> P x) <=>
        (!x. x IN s ==> P x) /\ (!x. x IN t ==> P x)`,
  ("@binding:sets.ml:230:4:FORALL_IN_UNION:0", {miz|!(P:A->bool) s t. ((forall x. x IN s UNION t ==> P x) <=>
(forall x. x IN s ==> P x) /\ (forall x. x IN t ==> P x)) by (REWRITE_TAC [IN_UNION] THEN MESON_TAC []);
|miz}));;

let EXISTS_IN_UNION = Miz3_inline.prove
 (`!P s t:A->bool.
        (?x. x IN s UNION t /\ P x) <=>
        (?x. x IN s /\ P x) \/ (?x. x IN t /\ P x)`,
  ("@binding:sets.ml:236:4:EXISTS_IN_UNION:0", {miz|!(P:A->bool) s t. ((exists x. x IN s UNION t /\ P x) <=>
(exists x. x IN s /\ P x) \/ (exists x. x IN t /\ P x)) by (REWRITE_TAC [IN_UNION] THEN MESON_TAC []);
|miz}));;

let FORALL_IN_IMAGE = Miz3_inline.prove
 (`!(f:A->B) s. (!y. y IN IMAGE f s ==> P y) <=> (!x. x IN s ==> P(f x))`,
  ("@binding:sets.ml:242:4:FORALL_IN_IMAGE:0", {miz|parameter P be B->bool;
!(f:A->B) s. ((forall y. y IN IMAGE f s ==> P y) <=> (forall x. x IN s ==> P (f x))) by (REWRITE_TAC [IN_IMAGE] THEN MESON_TAC []);
|miz}));;

let EXISTS_IN_IMAGE = Miz3_inline.prove
 (`!(f:A->B) s. (?y. y IN IMAGE f s /\ P y) <=> ?x. x IN s /\ P(f x)`,
  ("@binding:sets.ml:246:4:EXISTS_IN_IMAGE:0", {miz|parameter P be B->bool;
!(f:A->B) s. ((exists y. y IN IMAGE f s /\ P y) <=> (exists x. x IN s /\ P (f x))) by (REWRITE_TAC [IN_IMAGE] THEN MESON_TAC []);
|miz}));;

let FORALL_IN_GSPEC = Miz3_inline.prove
 (`(!P Q (f:A->B). (!z. z IN {f x | P x} ==> Q z) <=> (!x. P x ==> Q(f x))) /\
   (!P Q (f:A->B->C).
        (!z. z IN {f x y | P x y} ==> Q z) <=>
        (!x y. P x y ==> Q(f x y))) /\
   (!P Q (f:A->B->C->D).
        (!z. z IN {f w x y | P w x y} ==> Q z) <=>
        (!w x y. P w x y ==> Q(f w x y))) /\
   (!P Q (f:A->B->C->D->E).
        (!z. z IN {f v w x y | P v w x y} ==> Q z) <=>
        (!v w x y. P v w x y ==> Q(f v w x y)))`,
  ("@binding:sets.ml:250:4:FORALL_IN_GSPEC:0", {miz|((((/\) :bool->bool->bool)
  (((!) :((A->bool)->bool)->bool)
   (\(P :A->bool).
    (((!) :((B->bool)->bool)->bool)
     (\(Q :B->bool).
      (((!) :((A->B)->bool)->bool)
       (\(f :A->B).
        ((((=) :bool->bool->bool)
          (((!) :(B->bool)->bool)
           (\(z :B).
            ((((==>) :bool->bool->bool)
              ((((IN) :B->(B->bool)->bool) (z :B))
               ((GSPEC :(B->bool)->B->bool)
                (\(v :B).
                 (((?) :(A->bool)->bool)
                  (\(x :A).
                   ((((SETSPEC :B->bool->B->bool) (v :B))
                     ((P :A->bool) (x :A))) ((f :A->B) (x :A)))))))))
             ((Q :B->bool) (z :B))))))
         (((!) :(A->bool)->bool)
          (\(x :A).
           ((((==>) :bool->bool->bool) ((P :A->bool) (x :A)))
            ((Q :B->bool) ((f :A->B) (x :A))))))))))))))
 ((((/\) :bool->bool->bool)
   (((!) :((A->B->bool)->bool)->bool)
    (\(P :A->B->bool).
     (((!) :((C->bool)->bool)->bool)
      (\(Q :C->bool).
       (((!) :((A->B->C)->bool)->bool)
        (\(f :A->B->C).
         ((((=) :bool->bool->bool)
           (((!) :(C->bool)->bool)
            (\(z :C).
             ((((==>) :bool->bool->bool)
               ((((IN) :C->(C->bool)->bool) (z :C))
                ((GSPEC :(C->bool)->C->bool)
                 (\(v :C).
                  (((?) :(A->bool)->bool)
                   (\(x :A).
                    (((?) :(B->bool)->bool)
                     (\(y :B).
                      ((((SETSPEC :C->bool->C->bool) (v :C))
                        (((P :A->B->bool) (x :A)) (y :B)))
                       (((f :A->B->C) (x :A)) (y :B)))))))))))
              ((Q :C->bool) (z :C))))))
          (((!) :(A->bool)->bool)
           (\(x :A).
            (((!) :(B->bool)->bool)
             (\(y :B).
              ((((==>) :bool->bool->bool)
                (((P :A->B->bool) (x :A)) (y :B)))
               ((Q :C->bool) (((f :A->B->C) (x :A)) (y :B))))))))))))))))
  ((((/\) :bool->bool->bool)
    (((!) :((A->B->C->bool)->bool)->bool)
     (\(P :A->B->C->bool).
      (((!) :((D->bool)->bool)->bool)
       (\(Q :D->bool).
        (((!) :((A->B->C->D)->bool)->bool)
         (\(f :A->B->C->D).
          ((((=) :bool->bool->bool)
            (((!) :(D->bool)->bool)
             (\(z :D).
              ((((==>) :bool->bool->bool)
                ((((IN) :D->(D->bool)->bool) (z :D))
                 ((GSPEC :(D->bool)->D->bool)
                  (\(v :D).
                   (((?) :(A->bool)->bool)
                    (\(w :A).
                     (((?) :(B->bool)->bool)
                      (\(x :B).
                       (((?) :(C->bool)->bool)
                        (\(y :C).
                         ((((SETSPEC :D->bool->D->bool) (v :D))
                           ((((P :A->B->C->bool) (w :A)) (x :B))
                            (y :C)))
                          ((((f :A->B->C->D) (w :A)) (x :B)) (y :C)))))))))))))
               ((Q :D->bool) (z :D))))))
           (((!) :(A->bool)->bool)
            (\(w :A).
             (((!) :(B->bool)->bool)
              (\(x :B).
               (((!) :(C->bool)->bool)
                (\(y :C).
                 ((((==>) :bool->bool->bool)
                   ((((P :A->B->C->bool) (w :A)) (x :B)) (y :C)))
                  ((Q :D->bool)
                   ((((f :A->B->C->D) (w :A)) (x :B)) (y :C))))))))))))))))))
   (((!) :((A->B->C->D->bool)->bool)->bool)
    (\(P :A->B->C->D->bool).
     (((!) :((E->bool)->bool)->bool)
      (\(Q :E->bool).
       (((!) :((A->B->C->D->E)->bool)->bool)
        (\(f :A->B->C->D->E).
         ((((=) :bool->bool->bool)
           (((!) :(E->bool)->bool)
            (\(z :E).
             ((((==>) :bool->bool->bool)
               ((((IN) :E->(E->bool)->bool) (z :E))
                ((GSPEC :(E->bool)->E->bool)
                 (\(v :E).
                  (((?) :(A->bool)->bool)
                   (\(v' :A).
                    (((?) :(B->bool)->bool)
                     (\(w :B).
                      (((?) :(C->bool)->bool)
                       (\(x :C).
                        (((?) :(D->bool)->bool)
                         (\(y :D).
                          ((((SETSPEC :E->bool->E->bool) (v :E))
                            (((((P :A->B->C->D->bool) (v' :A)) (w :B))
                              (x :C)) (y :D)))
                           (((((f :A->B->C->D->E) (v' :A)) (w :B))
                             (x :C)) (y :D)))))))))))))))
              ((Q :E->bool) (z :E))))))
          (((!) :(A->bool)->bool)
           (\(v :A).
            (((!) :(B->bool)->bool)
             (\(w :B).
              (((!) :(C->bool)->bool)
               (\(x :C).
                (((!) :(D->bool)->bool)
                 (\(y :D).
                  ((((==>) :bool->bool->bool)
                    (((((P :A->B->C->D->bool) (v :A)) (w :B)) (x :C))
                     (y :D)))
                   ((Q :E->bool)
                    (((((f :A->B->C->D->E) (v :A)) (w :B)) (x :C))
                     (y :D)))))))))))))))))))))) by (REWRITE_TAC [GSPEC; IN_ELIM_THM] THEN MESON_TAC []);
|miz}));;

let EXISTS_IN_GSPEC = Miz3_inline.prove
 (`(!P Q (f:A->B). (?z. z IN {f x | P x} /\ Q z) <=> (?x. P x /\ Q(f x))) /\
   (!P Q (f:A->B->C).
        (?z. z IN {f x y | P x y} /\ Q z) <=>
        (?x y. P x y /\ Q(f x y))) /\
   (!P Q (f:A->B->C->D).
        (?z. z IN {f w x y | P w x y} /\ Q z) <=>
        (?w x y. P w x y /\ Q(f w x y))) /\
   (!P Q (f:A->B->C->D->E).
        (?z. z IN {f v w x y | P v w x y} /\ Q z) <=>
        (?v w x y. P v w x y /\ Q(f v w x y)))`,
  ("@binding:sets.ml:263:4:EXISTS_IN_GSPEC:0", {miz|((((/\) :bool->bool->bool)
  (((!) :((A->bool)->bool)->bool)
   (\(P :A->bool).
    (((!) :((B->bool)->bool)->bool)
     (\(Q :B->bool).
      (((!) :((A->B)->bool)->bool)
       (\(f :A->B).
        ((((=) :bool->bool->bool)
          (((?) :(B->bool)->bool)
           (\(z :B).
            ((((/\) :bool->bool->bool)
              ((((IN) :B->(B->bool)->bool) (z :B))
               ((GSPEC :(B->bool)->B->bool)
                (\(v :B).
                 (((?) :(A->bool)->bool)
                  (\(x :A).
                   ((((SETSPEC :B->bool->B->bool) (v :B))
                     ((P :A->bool) (x :A))) ((f :A->B) (x :A)))))))))
             ((Q :B->bool) (z :B))))))
         (((?) :(A->bool)->bool)
          (\(x :A).
           ((((/\) :bool->bool->bool) ((P :A->bool) (x :A)))
            ((Q :B->bool) ((f :A->B) (x :A))))))))))))))
 ((((/\) :bool->bool->bool)
   (((!) :((A->B->bool)->bool)->bool)
    (\(P :A->B->bool).
     (((!) :((C->bool)->bool)->bool)
      (\(Q :C->bool).
       (((!) :((A->B->C)->bool)->bool)
        (\(f :A->B->C).
         ((((=) :bool->bool->bool)
           (((?) :(C->bool)->bool)
            (\(z :C).
             ((((/\) :bool->bool->bool)
               ((((IN) :C->(C->bool)->bool) (z :C))
                ((GSPEC :(C->bool)->C->bool)
                 (\(v :C).
                  (((?) :(A->bool)->bool)
                   (\(x :A).
                    (((?) :(B->bool)->bool)
                     (\(y :B).
                      ((((SETSPEC :C->bool->C->bool) (v :C))
                        (((P :A->B->bool) (x :A)) (y :B)))
                       (((f :A->B->C) (x :A)) (y :B)))))))))))
              ((Q :C->bool) (z :C))))))
          (((?) :(A->bool)->bool)
           (\(x :A).
            (((?) :(B->bool)->bool)
             (\(y :B).
              ((((/\) :bool->bool->bool)
                (((P :A->B->bool) (x :A)) (y :B)))
               ((Q :C->bool) (((f :A->B->C) (x :A)) (y :B))))))))))))))))
  ((((/\) :bool->bool->bool)
    (((!) :((A->B->C->bool)->bool)->bool)
     (\(P :A->B->C->bool).
      (((!) :((D->bool)->bool)->bool)
       (\(Q :D->bool).
        (((!) :((A->B->C->D)->bool)->bool)
         (\(f :A->B->C->D).
          ((((=) :bool->bool->bool)
            (((?) :(D->bool)->bool)
             (\(z :D).
              ((((/\) :bool->bool->bool)
                ((((IN) :D->(D->bool)->bool) (z :D))
                 ((GSPEC :(D->bool)->D->bool)
                  (\(v :D).
                   (((?) :(A->bool)->bool)
                    (\(w :A).
                     (((?) :(B->bool)->bool)
                      (\(x :B).
                       (((?) :(C->bool)->bool)
                        (\(y :C).
                         ((((SETSPEC :D->bool->D->bool) (v :D))
                           ((((P :A->B->C->bool) (w :A)) (x :B))
                            (y :C)))
                          ((((f :A->B->C->D) (w :A)) (x :B)) (y :C)))))))))))))
               ((Q :D->bool) (z :D))))))
           (((?) :(A->bool)->bool)
            (\(w :A).
             (((?) :(B->bool)->bool)
              (\(x :B).
               (((?) :(C->bool)->bool)
                (\(y :C).
                 ((((/\) :bool->bool->bool)
                   ((((P :A->B->C->bool) (w :A)) (x :B)) (y :C)))
                  ((Q :D->bool)
                   ((((f :A->B->C->D) (w :A)) (x :B)) (y :C))))))))))))))))))
   (((!) :((A->B->C->D->bool)->bool)->bool)
    (\(P :A->B->C->D->bool).
     (((!) :((E->bool)->bool)->bool)
      (\(Q :E->bool).
       (((!) :((A->B->C->D->E)->bool)->bool)
        (\(f :A->B->C->D->E).
         ((((=) :bool->bool->bool)
           (((?) :(E->bool)->bool)
            (\(z :E).
             ((((/\) :bool->bool->bool)
               ((((IN) :E->(E->bool)->bool) (z :E))
                ((GSPEC :(E->bool)->E->bool)
                 (\(v :E).
                  (((?) :(A->bool)->bool)
                   (\(v' :A).
                    (((?) :(B->bool)->bool)
                     (\(w :B).
                      (((?) :(C->bool)->bool)
                       (\(x :C).
                        (((?) :(D->bool)->bool)
                         (\(y :D).
                          ((((SETSPEC :E->bool->E->bool) (v :E))
                            (((((P :A->B->C->D->bool) (v' :A)) (w :B))
                              (x :C)) (y :D)))
                           (((((f :A->B->C->D->E) (v' :A)) (w :B))
                             (x :C)) (y :D)))))))))))))))
              ((Q :E->bool) (z :E))))))
          (((?) :(A->bool)->bool)
           (\(v :A).
            (((?) :(B->bool)->bool)
             (\(w :B).
              (((?) :(C->bool)->bool)
               (\(x :C).
                (((?) :(D->bool)->bool)
                 (\(y :D).
                  ((((/\) :bool->bool->bool)
                    (((((P :A->B->C->D->bool) (v :A)) (w :B)) (x :C))
                     (y :D)))
                   ((Q :E->bool)
                    (((((f :A->B->C->D->E) (v :A)) (w :B)) (x :C))
                     (y :D)))))))))))))))))))))) by (REWRITE_TAC [GSPEC; IN_ELIM_THM] THEN MESON_TAC []);
|miz}));;

let UNIONS_IMAGE = Miz3_inline.prove
 (`!(f:A->B->bool) s. UNIONS (IMAGE f s) = {y | ?x. x IN s /\ y IN f x}`,
  ("@binding:sets.ml:276:4:UNIONS_IMAGE:0", {miz|!(f:A->B->bool) s. (UNIONS (IMAGE f s) = {y | exists x. x IN s /\ y IN f x})
proof
  let f be A->B->bool;
  let s be A->bool;
  forall x.
      x IN UNIONS (IMAGE f s) <=> x IN {y | exists x. x IN s /\ y IN f x} [sufficient] by (REWRITE_TAC [IN_UNIONS; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC []);
qed by GEN_REWRITE_TAC I [EXTENSION], sufficient;
|miz}));;

let INTERS_IMAGE = Miz3_inline.prove
 (`!(f:A->B->bool) s. INTERS (IMAGE f s) = {y | !x. x IN s ==> y IN f x}`,
  ("@binding:sets.ml:281:4:INTERS_IMAGE:0", {miz|!(f:A->B->bool) s. (INTERS (IMAGE f s) = {y | forall x. x IN s ==> y IN f x})
proof
  let f be A->B->bool;
  let s be A->bool;
  forall x.
      x IN INTERS (IMAGE f s) <=>
      x IN {y | forall x. x IN s ==> y IN f x} [sufficient] by (REWRITE_TAC [IN_INTERS; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC []);
qed by GEN_REWRITE_TAC I [EXTENSION], sufficient;
|miz}));;

let UNIONS_GSPEC = Miz3_inline.prove
 (`(!P (f:A->B->bool).
        UNIONS {f x | P x} = {a | ?x. P x /\ a IN (f x)}) /\
   (!P (f:A->B->C->bool).
        UNIONS {f x y | P x y} = {a | ?x y. P x y /\ a IN (f x y)}) /\
   (!P (f:A->B->C->D->bool).
        UNIONS {f x y z | P x y z} =
        {a | ?x y z. P x y z /\ a IN (f x y z)})`,
  ("@binding:sets.ml:286:4:UNIONS_GSPEC:0", {miz|(forall P f.
     UNIONS {f (x :A) | P (x :A)} =
     {(a :B) | exists (x :A). P (x :A) /\ (a :B) IN f (x :A)}) /\
(forall P f.
     UNIONS {f (x :A) (y :B) | P (x :A) (y :B)} =
     {(a :C) | exists (x :A) (y :B).
                   P (x :A) (y :B) /\ (a :C) IN f (x :A) (y :B)}) /\
(forall P f.
     UNIONS {f (x :A) (y :B) (z :C) | P (x :A) (y :B) (z :C)} =
     {(a :D) | exists (x :A) (y :B) (z :C).
                   P (x :A) (y :B) (z :C) /\
                   (a :D) IN f (x :A) (y :B) (z :C)})
proof
  now [branch]
    let P be A->bool;
    let f be A->B->bool;
    thus UNIONS {f x | P x} = {a | exists x. P x /\ a IN f x}
    proof
      forall x.
          x IN UNIONS {f x | P x} <=> x IN {a | exists x. P x /\ a IN f x} [sufficient] by (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM] THEN MESON_TAC []);
    qed by GEN_REWRITE_TAC I [EXTENSION], sufficient;
  end;
  now [branch2]
    let P be A->B->bool;
    let f be A->B->C->bool;
    thus UNIONS {f x y | P x y} = {a | exists x y. P x y /\ a IN f x y}
    proof
      forall x.
          x IN UNIONS {f x y | P x y} <=>
          x IN {a | exists x y. P x y /\ a IN f x y} [sufficient2] by (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM] THEN MESON_TAC []);
    qed by GEN_REWRITE_TAC I [EXTENSION], sufficient2;
  end;
  now [branch3]
    let P be A->B->C->bool;
    let f be A->B->C->D->bool;
    thus UNIONS {f x y z | P x y z} =
    {a | exists x y z. P x y z /\ a IN f x y z}
    proof
      forall x.
          x IN UNIONS {f x y z | P x y z} <=>
          x IN {a | exists x y z. P x y z /\ a IN f x y z} [sufficient3] by (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM] THEN MESON_TAC []);
    qed by GEN_REWRITE_TAC I [EXTENSION], sufficient3;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz}));;

let INTERS_GSPEC = Miz3_inline.prove
 (`(!P (f:A->B->bool).
        INTERS {f x | P x} = {a | !x. P x ==> a IN (f x)}) /\
   (!P (f:A->B->C->bool).
        INTERS {f x y | P x y} = {a | !x y. P x y ==> a IN (f x y)}) /\
   (!P (f:A->B->C->D->bool).
        INTERS {f x y z | P x y z} =
        {a | !x y z. P x y z ==> a IN (f x y z)})`,
  ("@binding:sets.ml:297:4:INTERS_GSPEC:0", {miz|(forall P f.
     INTERS {f (x :A) | P (x :A)} =
     {(a :B) | forall (x :A). P (x :A) ==> (a :B) IN f (x :A)}) /\
(forall P f.
     INTERS {f (x :A) (y :B) | P (x :A) (y :B)} =
     {(a :C) | forall (x :A) (y :B).
                   P (x :A) (y :B) ==> (a :C) IN f (x :A) (y :B)}) /\
(forall P f.
     INTERS {f (x :A) (y :B) (z :C) | P (x :A) (y :B) (z :C)} =
     {(a :D) | forall (x :A) (y :B) (z :C).
                   P (x :A) (y :B) (z :C)
                   ==> (a :D) IN f (x :A) (y :B) (z :C)})
proof
  now [branch]
    let P be A->bool;
    let f be A->B->bool;
    thus INTERS {f x | P x} = {a | forall x. P x ==> a IN f x}
    proof
      forall x.
          x IN INTERS {f x | P x} <=> x IN {a | forall x. P x ==> a IN f x} [sufficient] by (REWRITE_TAC [IN_INTERS; IN_ELIM_THM] THEN MESON_TAC []);
    qed by GEN_REWRITE_TAC I [EXTENSION], sufficient;
  end;
  now [branch2]
    let P be A->B->bool;
    let f be A->B->C->bool;
    thus INTERS {f x y | P x y} = {a | forall x y. P x y ==> a IN f x y}
    proof
      forall x.
          x IN INTERS {f x y | P x y} <=>
          x IN {a | forall x y. P x y ==> a IN f x y} [sufficient2] by (REWRITE_TAC [IN_INTERS; IN_ELIM_THM] THEN MESON_TAC []);
    qed by GEN_REWRITE_TAC I [EXTENSION], sufficient2;
  end;
  now [branch3]
    let P be A->B->C->bool;
    let f be A->B->C->D->bool;
    thus INTERS {f x y z | P x y z} =
    {a | forall x y z. P x y z ==> a IN f x y z}
    proof
      forall x.
          x IN INTERS {f x y z | P x y z} <=>
          x IN {a | forall x y z. P x y z ==> a IN f x y z} [sufficient3] by (REWRITE_TAC [IN_INTERS; IN_ELIM_THM] THEN MESON_TAC []);
    qed by GEN_REWRITE_TAC I [EXTENSION], sufficient3;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic property of the choice function.                                    *)
(* ------------------------------------------------------------------------- *)

let CHOICE_DEF = Miz3_inline.prove
 (`!s:A->bool. ~(s = EMPTY) ==> (CHOICE s) IN s`,
  ("@binding:sets.ml:312:4:CHOICE_DEF:0", {miz|!(s:A->bool). (~(s = {}) ==> CHOICE s IN s) by REWRITE_TAC [CHOICE; EXTENSION; NOT_IN_EMPTY; NOT_FORALL_THM; EXISTS_THM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Tactic to automate some routine set theory by reduction to FOL.           *)
(* ------------------------------------------------------------------------- *)

let SET_TAC =
  let PRESET_CONV =
    REWRITE_CONV[INTERS_IMAGE; INTERS_GSPEC; UNIONS_IMAGE; UNIONS_GSPEC] THENC
    REWRITE_CONV[EXTENSION; SUBSET; PSUBSET; DISJOINT; SING;
                 BIJ; INJ; SURJ] THENC
    REWRITE_CONV[NOT_IN_EMPTY; IN_UNIV; IN_UNION; IN_INTER; IN_DIFF; IN_INSERT;
                 IN_DELETE; IN_REST; IN_INTERS; IN_UNIONS; IN_IMAGE;
                 IN_ELIM_THM; IN] in
  fun ths ->
    MAP_EVERY MP_TAC ths THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    REPEAT(COND_CASES_TAC THEN POP_ASSUM MP_TAC) THEN
    CONV_TAC PRESET_CONV THEN MAP_EVERY MP_TAC
     (filter (fun th -> CONV_RULE PRESET_CONV th = TRUTH) ths) THEN
    REWRITE_TAC[IN] THEN MESON_TAC[];;

let SET_RULE tm = prove(tm,SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Misc. theorems.                                                           *)
(* ------------------------------------------------------------------------- *)

let NOT_EQUAL_SETS = Miz3_inline.prove
 (`!s:A->bool. !t. ~(s = t) <=> ?x. x IN t <=> ~(x IN s)`,
  ("@binding:sets.ml:341:4:NOT_EQUAL_SETS:0", {miz|!(s:A->bool) t. (~(s = t) <=> (exists x. x IN t <=> ~(x IN s))) by SET_TAC [];
|miz}));;

let INSERT_RESTRICT = Miz3_inline.prove
 (`!P s a:A.
        {x | x IN a INSERT s /\ P x} =
        if P a then a INSERT {x | x IN s /\ P x} else {x | x IN s /\ P x}`,
  ("@binding:sets.ml:345:4:INSERT_RESTRICT:0", {miz|!(P:A->bool) s a. ({x | x IN a INSERT s /\ P x} =
(if P a then a INSERT {x | x IN s /\ P x} else {x | x IN s /\ P x}))
proof
  let P s be A->bool;
  let a be A;
  cases;
  suppose P a [case_hyp];
    {x | x IN a INSERT s /\ P x} = a INSERT {x | x IN s /\ P x} [reduced] by ASM SET_TAC [], case_hyp;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~P a [case_hyp2];
    {x | x IN a INSERT s /\ P x} = {x | x IN s /\ P x} [reduced2] by ASM SET_TAC [], case_hyp2;
  qed by REWRITE_TAC, case_hyp2, reduced2;
end;
|miz}));;

let UNIV_1 = Miz3_inline.prove
 (`(:1) = {one}`,
  ("@binding:sets.ml:351:4:UNIV_1:0", {miz|(:1) = {one} by SET_TAC [one];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The empty set.                                                            *)
(* ------------------------------------------------------------------------- *)

let MEMBER_NOT_EMPTY = Miz3_inline.prove
 (`!s:A->bool. (?x. x IN s) <=> ~(s = EMPTY)`,
  ("@binding:sets.ml:359:4:MEMBER_NOT_EMPTY:0", {miz|!(s:A->bool). ((exists x. x IN s) <=> ~(s = {})) by SET_TAC [];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The universal set.                                                        *)
(* ------------------------------------------------------------------------- *)

let UNIV_NOT_EMPTY = Miz3_inline.prove
 (`~(UNIV:A->bool = EMPTY)`,
  ("@binding:sets.ml:367:4:UNIV_NOT_EMPTY:0", {miz|~((:A) = {}) by SET_TAC [];
|miz}));;

let EMPTY_NOT_UNIV = Miz3_inline.prove
 (`~(EMPTY:A->bool = UNIV)`,
  ("@binding:sets.ml:371:4:EMPTY_NOT_UNIV:0", {miz|~({} = (:A)) by SET_TAC [];
|miz}));;

let EQ_UNIV = Miz3_inline.prove
 (`(!x:A. x IN s) <=> (s = UNIV)`,
  ("@binding:sets.ml:375:4:EQ_UNIV:0", {miz|parameter s be A->bool;
(forall x. x IN s) <=> s = (:A) by SET_TAC [];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Set inclusion.                                                            *)
(* ------------------------------------------------------------------------- *)

let SUBSET_TRANS = Miz3_inline.prove
 (`!(s:A->bool) t u. s SUBSET t /\ t SUBSET u ==> s SUBSET u`,
  ("@binding:sets.ml:383:4:SUBSET_TRANS:0", {miz|!(s:A->bool) t u. (s SUBSET t /\ t SUBSET u ==> s SUBSET u) by SET_TAC [];
|miz}));;

let SUBSET_REFL = Miz3_inline.prove
 (`!s:A->bool. s SUBSET s`,
  ("@binding:sets.ml:387:4:SUBSET_REFL:0", {miz|!(s:A->bool). (s SUBSET s) by SET_TAC [];
|miz}));;

let SUBSET_ANTISYM = Miz3_inline.prove
 (`!(s:A->bool) t. s SUBSET t /\ t SUBSET s ==> s = t`,
  ("@binding:sets.ml:391:4:SUBSET_ANTISYM:0", {miz|!(s:A->bool) t. (s SUBSET t /\ t SUBSET s ==> s = t) by SET_TAC [];
|miz}));;

let SUBSET_ANTISYM_EQ = Miz3_inline.prove
 (`!(s:A->bool) t. s SUBSET t /\ t SUBSET s <=> s = t`,
  ("@binding:sets.ml:395:4:SUBSET_ANTISYM_EQ:0", {miz|!(s:A->bool) t. (s SUBSET t /\ t SUBSET s <=> s = t) by SET_TAC [];
|miz}));;

let EMPTY_SUBSET = Miz3_inline.prove
 (`!s:A->bool. EMPTY SUBSET s`,
  ("@binding:sets.ml:399:4:EMPTY_SUBSET:0", {miz|!(s:A->bool). ({} SUBSET s) by SET_TAC [];
|miz}));;

let SUBSET_EMPTY = Miz3_inline.prove
 (`!s:A->bool. s SUBSET EMPTY <=> (s = EMPTY)`,
  ("@binding:sets.ml:403:4:SUBSET_EMPTY:0", {miz|!(s:A->bool). (s SUBSET {} <=> s = {}) by SET_TAC [];
|miz}));;

let SUBSET_UNIV = Miz3_inline.prove
 (`!s:A->bool. s SUBSET UNIV`,
  ("@binding:sets.ml:407:4:SUBSET_UNIV:0", {miz|!s. (s SUBSET (:A)) by SET_TAC [];
|miz}));;

let UNIV_SUBSET = Miz3_inline.prove
 (`!s:A->bool. UNIV SUBSET s <=> (s = UNIV)`,
  ("@binding:sets.ml:411:4:UNIV_SUBSET:0", {miz|!s. ((:A) SUBSET s <=> s = (:A)) by SET_TAC [];
|miz}));;

let SING_SUBSET = Miz3_inline.prove
 (`!s x:A. {x} SUBSET s <=> x IN s`,
  ("@binding:sets.ml:415:4:SING_SUBSET:0", {miz|!(s:A->bool) x. ({x} SUBSET s <=> x IN s) by SET_TAC [];
|miz}));;

let SUBSET_RESTRICT = Miz3_inline.prove
 (`!s P. {x:A | x IN s /\ P x} SUBSET s`,
  ("@binding:sets.ml:419:4:SUBSET_RESTRICT:0", {miz|!(s:A->bool) P. ({x | x IN s /\ P x} SUBSET s) by SIMP_TAC [SUBSET; IN_ELIM_THM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proper subset.                                                            *)
(* ------------------------------------------------------------------------- *)

let PSUBSET_TRANS = Miz3_inline.prove
 (`!(s:A->bool) t u. s PSUBSET t /\ t PSUBSET u ==> s PSUBSET u`,
  ("@binding:sets.ml:427:4:PSUBSET_TRANS:0", {miz|!(s:A->bool) t u. (s PSUBSET t /\ t PSUBSET u ==> s PSUBSET u) by SET_TAC [];
|miz}));;

let PSUBSET_SUBSET_TRANS = Miz3_inline.prove
 (`!(s:A->bool) t u. s PSUBSET t /\ t SUBSET u ==> s PSUBSET u`,
  ("@binding:sets.ml:431:4:PSUBSET_SUBSET_TRANS:0", {miz|!(s:A->bool) t u. (s PSUBSET t /\ t SUBSET u ==> s PSUBSET u) by SET_TAC [];
|miz}));;

let SUBSET_PSUBSET_TRANS = Miz3_inline.prove
 (`!(s:A->bool) t u. s SUBSET t /\ t PSUBSET u ==> s PSUBSET u`,
  ("@binding:sets.ml:435:4:SUBSET_PSUBSET_TRANS:0", {miz|!(s:A->bool) t u. (s SUBSET t /\ t PSUBSET u ==> s PSUBSET u) by SET_TAC [];
|miz}));;

let PSUBSET_IRREFL = Miz3_inline.prove
 (`!s:A->bool. ~(s PSUBSET s)`,
  ("@binding:sets.ml:439:4:PSUBSET_IRREFL:0", {miz|!(s:A->bool). (~(s PSUBSET s)) by SET_TAC [];
|miz}));;

let NOT_PSUBSET_EMPTY = Miz3_inline.prove
 (`!s:A->bool. ~(s PSUBSET EMPTY)`,
  ("@binding:sets.ml:443:4:NOT_PSUBSET_EMPTY:0", {miz|!(s:A->bool). (~(s PSUBSET {})) by SET_TAC [];
|miz}));;

let NOT_UNIV_PSUBSET = Miz3_inline.prove
 (`!s:A->bool. ~(UNIV PSUBSET s)`,
  ("@binding:sets.ml:447:4:NOT_UNIV_PSUBSET:0", {miz|!s. (~((:A) PSUBSET s)) by SET_TAC [];
|miz}));;

let PSUBSET_UNIV = Miz3_inline.prove
 (`!s:A->bool. s PSUBSET UNIV <=> ?x. ~(x IN s)`,
  ("@binding:sets.ml:451:4:PSUBSET_UNIV:0", {miz|!s. (s PSUBSET (:A) <=> (exists x. ~(x IN s))) by SET_TAC [];
|miz}));;

let PSUBSET_ALT = Miz3_inline.prove
 (`!s t:A->bool. s PSUBSET t <=> s SUBSET t /\ (?a. a IN t /\ ~(a IN s))`,
  ("@binding:sets.ml:455:4:PSUBSET_ALT:0", {miz|!(s:A->bool) t. (s PSUBSET t <=> s SUBSET t /\ (exists a. a IN t /\ ~(a IN s))) by (REWRITE_TAC [PSUBSET] THEN SET_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Union.                                                                    *)
(* ------------------------------------------------------------------------- *)

let UNION_ASSOC = Miz3_inline.prove
 (`!(s:A->bool) t u. (s UNION t) UNION u = s UNION (t UNION u)`,
  ("@binding:sets.ml:463:4:UNION_ASSOC:0", {miz|!(s:A->bool) t u. ((s UNION t) UNION u = s UNION t UNION u) by SET_TAC [];
|miz}));;

let UNION_IDEMPOT = Miz3_inline.prove
 (`!s:A->bool. s UNION s = s`,
  ("@binding:sets.ml:467:4:UNION_IDEMPOT:0", {miz|!(s:A->bool). (s UNION s = s) by SET_TAC [];
|miz}));;

let UNION_COMM = Miz3_inline.prove
 (`!(s:A->bool) t. s UNION t = t UNION s`,
  ("@binding:sets.ml:471:4:UNION_COMM:0", {miz|!(s:A->bool) t. (s UNION t = t UNION s) by SET_TAC [];
|miz}));;

let SUBSET_UNION = Miz3_inline.prove
 (`(!s:A->bool. !t. s SUBSET (s UNION t)) /\
   (!s:A->bool. !t. s SUBSET (t UNION s))`,
  ("@binding:sets.ml:475:4:SUBSET_UNION:0", {miz|(forall (s :A->bool) t. (s :A->bool) SUBSET (s :A->bool) UNION t) /\
(forall (s :A->bool) t. (s :A->bool) SUBSET t UNION (s :A->bool)) by SET_TAC [];
|miz}));;

let SUBSET_UNION_ABSORPTION = Miz3_inline.prove
 (`!s:A->bool. !t. s SUBSET t <=> (s UNION t = t)`,
  ("@binding:sets.ml:480:4:SUBSET_UNION_ABSORPTION:0", {miz|!(s:A->bool) t. (s SUBSET t <=> s UNION t = t) by SET_TAC [];
|miz}));;

let UNION_EMPTY = Miz3_inline.prove
 (`(!s:A->bool. EMPTY UNION s = s) /\
   (!s:A->bool. s UNION EMPTY = s)`,
  ("@binding:sets.ml:484:4:UNION_EMPTY:0", {miz|(forall (s :A->bool). {} UNION (s :A->bool) = (s :A->bool)) /\
(forall (s :A->bool). (s :A->bool) UNION {} = (s :A->bool)) by SET_TAC [];
|miz}));;

let UNION_UNIV = Miz3_inline.prove
 (`(!s:A->bool. UNIV UNION s = UNIV) /\
   (!s:A->bool. s UNION UNIV = UNIV)`,
  ("@binding:sets.ml:489:4:UNION_UNIV:0", {miz|(forall s. (:A) UNION s = (:A)) /\ (forall s. s UNION (:A) = (:A)) by SET_TAC [];
|miz}));;

let EMPTY_UNION = Miz3_inline.prove
 (`!s:A->bool. !t. (s UNION t = EMPTY) <=> (s = EMPTY) /\ (t = EMPTY)`,
  ("@binding:sets.ml:494:4:EMPTY_UNION:0", {miz|!(s:A->bool) t. (s UNION t = {} <=> s = {} /\ t = {}) by SET_TAC [];
|miz}));;

let UNION_SUBSET = Miz3_inline.prove
 (`!s t u:A->bool. (s UNION t) SUBSET u <=> s SUBSET u /\ t SUBSET u`,
  ("@binding:sets.ml:498:4:UNION_SUBSET:0", {miz|!(s:A->bool) t u. (s UNION t SUBSET u <=> s SUBSET u /\ t SUBSET u) by SET_TAC [];
|miz}));;

let UNION_RESTRICT = Miz3_inline.prove
 (`!P s t:A->bool.
        {x | x IN (s UNION t) /\ P x} =
        {x | x IN s /\ P x} UNION {x | x IN t /\ P x}`,
  ("@binding:sets.ml:502:4:UNION_RESTRICT:0", {miz|!(P:A->bool) s t. ({x | x IN s UNION t /\ P x} =
{x | x IN s /\ P x} UNION {x | x IN t /\ P x}) by SET_TAC [];
|miz}));;

let FORALL_SUBSET_UNION = Miz3_inline.prove
 (`!t u:A->bool.
        (!s. s SUBSET t UNION u ==> P s) <=>
        (!t' u'. t' SUBSET t /\ u' SUBSET u ==> P(t' UNION u'))`,
  ("@binding:sets.ml:508:4:FORALL_SUBSET_UNION:0", {miz|parameter P be (A->bool)->bool;
forall t u.
    (forall s. s SUBSET t UNION u ==> P s) <=>
    (forall t' u'. t' SUBSET t /\ u' SUBSET u ==> P (t' UNION u'))
proof
  let t u be A->bool;
  now [forward]
    assume forall s. s SUBSET t UNION u ==> P s [hyp];
    let t' u' be A->bool;
    assume t' SUBSET t /\ u' SUBSET u [hyp2];
    thus P (t' UNION u')
    proof
      t' UNION u' SUBSET t UNION u [sufficient] by ASM SET_TAC [], hyp2;
    qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, sufficient;
  end;
  now [backward]
    assume forall t' u'. t' SUBSET t /\ u' SUBSET u ==> P (t' UNION u') [hyp3];
    thus forall s. s SUBSET t UNION u ==> P s
    proof
      let s be A->bool;
      assume s SUBSET t UNION u [hyp4];
      s INTER t SUBSET t /\ s INTER u SUBSET u
      ==> P (s INTER t UNION s INTER u) [fact] by SPECL [`s INTER t:A->bool`; `s INTER u:A->bool`], hyp3;
      (s INTER t SUBSET t /\ s INTER u SUBSET u
       ==> P (s INTER t UNION s INTER u))
      ==> P s [sufficient2]
      proof
        s INTER t SUBSET t /\ s INTER u SUBSET u [first] by ASM SET_TAC [], hyp3, hyp4;
        P (s INTER t UNION s INTER u) ==> P s [second]
        proof
          P (s INTER t UNION s INTER u) <=> P s [sufficient3] by (AP_TERM_TAC THEN ASM SET_TAC []), hyp3, hyp4;
        qed by MATCH_MP_TAC EQ_IMP, sufficient3;
      qed by ANTS_TAC, hyp3, hyp4, first, second;
    qed by MATCH_MP_TAC, sufficient2, fact;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let EXISTS_SUBSET_UNION = Miz3_inline.prove
 (`!t u:A->bool.
        (?s. s SUBSET t UNION u /\ P s) <=>
        (?t' u'. t' SUBSET t /\ u' SUBSET u /\ P(t' UNION u'))`,
  ("@binding:sets.ml:519:4:EXISTS_SUBSET_UNION:0", {miz|parameter P be (A->bool)->bool;
forall t u.
    (exists s. s SUBSET t UNION u /\ P s) <=>
    (exists t' u'. t' SUBSET t /\ u' SUBSET u /\ P (t' UNION u'))
proof
  forall t u.
      ~(forall s. s SUBSET t UNION u ==> ~P s) <=>
      (exists t'.
           ~(forall u'.
                 t' SUBSET t ==> ~(u' SUBSET u /\ P (t' UNION u')))) [sufficient] by (REWRITE_TAC [FORALL_SUBSET_UNION] THEN MESON_TAC []);
qed by REWRITE_TAC
  [MESON [] `(?x. P x /\ Q x) <=> ~(!x. P x ==> ~Q x)`], sufficient;
|miz}));;

let FORALL_SUBSET_INSERT = Miz3_inline.prove
 (`!a:A t. (!s. s SUBSET a INSERT t ==> P s) <=>
           (!s. s SUBSET t ==> P s /\ P (a INSERT s))`,
  ("@binding:sets.ml:526:4:FORALL_SUBSET_INSERT:0", {miz|parameter P be (A->bool)->bool;
forall a t.
    (forall s. s SUBSET a INSERT t ==> P s) <=>
    (forall s. s SUBSET t ==> P s /\ P (a INSERT s))
proof
  let a be A;
  let t be A->bool;
  (forall s. s SUBSET {a} UNION t ==> P s) <=>
  (forall s. s SUBSET t ==> P s /\ P ({a} UNION s)) [sufficient] by (REWRITE_TAC
    [FORALL_SUBSET_UNION;
    SET_RULE `s SUBSET {a} <=> s = {} \/ s = {a}`] THEN MESON_TAC [UNION_EMPTY]);
qed by ONCE_REWRITE_TAC [SET_RULE `a INSERT s = {a} UNION s`], sufficient;
|miz}));;

let EXISTS_SUBSET_INSERT = Miz3_inline.prove
 (`!a:A t. (?s. s SUBSET a INSERT t /\ P s) <=>
           (?s. s SUBSET t /\ (P s \/ P (a INSERT s)))`,
  ("@binding:sets.ml:535:4:EXISTS_SUBSET_INSERT:0", {miz|parameter P be (A->bool)->bool;
forall a t.
    (exists s. s SUBSET a INSERT t /\ P s) <=>
    (exists s. s SUBSET t /\ (P s \/ P (a INSERT s)))
proof
  forall a t.
      ~(forall s. s SUBSET a INSERT t ==> ~P s) <=>
      ~(forall s. s SUBSET t ==> ~(P s \/ P (a INSERT s))) [sufficient] by (REWRITE_TAC [FORALL_SUBSET_INSERT] THEN MESON_TAC []);
qed by REWRITE_TAC
  [MESON [] `(?x. P x /\ Q x) <=> ~(!x. P x ==> ~Q x)`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Intersection.                                                             *)
(* ------------------------------------------------------------------------- *)

let INTER_ASSOC = Miz3_inline.prove
 (`!(s:A->bool) t u. (s INTER t) INTER u = s INTER (t INTER u)`,
  ("@binding:sets.ml:545:4:INTER_ASSOC:0", {miz|!(s:A->bool) t u. ((s INTER t) INTER u = s INTER t INTER u) by SET_TAC [];
|miz}));;

let INTER_IDEMPOT = Miz3_inline.prove
 (`!s:A->bool. s INTER s = s`,
  ("@binding:sets.ml:549:4:INTER_IDEMPOT:0", {miz|!(s:A->bool). (s INTER s = s) by SET_TAC [];
|miz}));;

let INTER_COMM = Miz3_inline.prove
 (`!(s:A->bool) t. s INTER t = t INTER s`,
  ("@binding:sets.ml:553:4:INTER_COMM:0", {miz|!(s:A->bool) t. (s INTER t = t INTER s) by SET_TAC [];
|miz}));;

let INTER_SUBSET = Miz3_inline.prove
 (`(!s:A->bool. !t. (s INTER t) SUBSET s) /\
   (!s:A->bool. !t. (t INTER s) SUBSET s)`,
  ("@binding:sets.ml:557:4:INTER_SUBSET:0", {miz|(forall (s :A->bool) t. (s :A->bool) INTER t SUBSET (s :A->bool)) /\
(forall (s :A->bool) t. t INTER (s :A->bool) SUBSET (s :A->bool)) by SET_TAC [];
|miz}));;

let SUBSET_INTER_ABSORPTION = Miz3_inline.prove
 (`!s:A->bool. !t. s SUBSET t <=> (s INTER t = s)`,
  ("@binding:sets.ml:562:4:SUBSET_INTER_ABSORPTION:0", {miz|!(s:A->bool) t. (s SUBSET t <=> s INTER t = s) by SET_TAC [];
|miz}));;

let INTER_EMPTY = Miz3_inline.prove
 (`(!s:A->bool. EMPTY INTER s = EMPTY) /\
   (!s:A->bool. s INTER EMPTY = EMPTY)`,
  ("@binding:sets.ml:566:4:INTER_EMPTY:0", {miz|(forall (s :A->bool). {} INTER (s :A->bool) = {}) /\
(forall (s :A->bool). (s :A->bool) INTER {} = {}) by SET_TAC [];
|miz}));;

let INTER_UNIV = Miz3_inline.prove
 (`(!s:A->bool. UNIV INTER s = s) /\
   (!s:A->bool. s INTER UNIV = s)`,
  ("@binding:sets.ml:571:4:INTER_UNIV:0", {miz|(forall s. (:A) INTER s = s) /\ (forall s. s INTER (:A) = s) by SET_TAC [];
|miz}));;

let SUBSET_INTER = Miz3_inline.prove
 (`!s t u:A->bool. s SUBSET (t INTER u) <=> s SUBSET t /\ s SUBSET u`,
  ("@binding:sets.ml:576:4:SUBSET_INTER:0", {miz|!(s:A->bool) t u. (s SUBSET t INTER u <=> s SUBSET t /\ s SUBSET u) by SET_TAC [];
|miz}));;

let INTER_RESTRICT = Miz3_inline.prove
 (`!P s (t:A->bool).
        {x | x IN (s INTER t) /\ P x} =
        {x | x IN s /\ P x} INTER {x | x IN t /\ P x}`,
  ("@binding:sets.ml:580:4:INTER_RESTRICT:0", {miz|!(P:A->bool) s t. ({x | x IN s INTER t /\ P x} =
{x | x IN s /\ P x} INTER {x | x IN t /\ P x}) by SET_TAC [];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Distributivity.                                                           *)
(* ------------------------------------------------------------------------- *)

let UNION_OVER_INTER = Miz3_inline.prove
 (`!s:A->bool. !t u. s INTER (t UNION u) = (s INTER t) UNION (s INTER u)`,
  ("@binding:sets.ml:590:4:UNION_OVER_INTER:0", {miz|!(s:A->bool) t u. (s INTER (t UNION u) = s INTER t UNION s INTER u) by SET_TAC [];
|miz}));;

let INTER_OVER_UNION = Miz3_inline.prove
 (`!s:A->bool. !t u. s UNION (t INTER u) = (s UNION t) INTER (s UNION u)`,
  ("@binding:sets.ml:594:4:INTER_OVER_UNION:0", {miz|!(s:A->bool) t u. (s UNION t INTER u = (s UNION t) INTER (s UNION u)) by SET_TAC [];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Disjoint sets.                                                            *)
(* ------------------------------------------------------------------------- *)

let IN_DISJOINT = Miz3_inline.prove
 (`!s:A->bool. !t. DISJOINT s t <=> ~(?x. x IN s /\ x IN t)`,
  ("@binding:sets.ml:602:4:IN_DISJOINT:0", {miz|!(s:A->bool) t. (DISJOINT s t <=> ~(exists x. x IN s /\ x IN t)) by SET_TAC [];
|miz}));;

let DISJOINT_SYM = Miz3_inline.prove
 (`!s:A->bool. !t. DISJOINT s t <=> DISJOINT t s`,
  ("@binding:sets.ml:606:4:DISJOINT_SYM:0", {miz|!(s:A->bool) t. (DISJOINT s t <=> DISJOINT t s) by SET_TAC [];
|miz}));;

let DISJOINT_EMPTY = Miz3_inline.prove
 (`!s:A->bool. DISJOINT EMPTY s /\ DISJOINT s EMPTY`,
  ("@binding:sets.ml:610:4:DISJOINT_EMPTY:0", {miz|!(s:A->bool). (DISJOINT {} s /\ DISJOINT s {}) by SET_TAC [];
|miz}));;

let DISJOINT_EMPTY_REFL = Miz3_inline.prove
 (`!s:A->bool. (s = EMPTY) <=> (DISJOINT s s)`,
  ("@binding:sets.ml:614:4:DISJOINT_EMPTY_REFL:0", {miz|!(s:A->bool). (s = {} <=> DISJOINT s s) by SET_TAC [];
|miz}));;

let DISJOINT_UNION = Miz3_inline.prove
 (`!s:A->bool. !t u. DISJOINT (s UNION t) u <=> DISJOINT s u /\ DISJOINT t u`,
  ("@binding:sets.ml:618:4:DISJOINT_UNION:0", {miz|!(s:A->bool) t u. (DISJOINT (s UNION t) u <=> DISJOINT s u /\ DISJOINT t u) by SET_TAC [];
|miz}));;

let DISJOINT_SING = Miz3_inline.prove
 (`(!s a:A. DISJOINT s {a} <=> ~(a IN s)) /\
   (!s a:A. DISJOINT {a} s <=> ~(a IN s))`,
  ("@binding:sets.ml:622:4:DISJOINT_SING:0", {miz|(forall (s :A->bool) a.
     DISJOINT (s :A->bool) {a} <=> ~(a IN (s :A->bool))) /\
(forall (s :A->bool) a.
     DISJOINT {a} (s :A->bool) <=> ~(a IN (s :A->bool))) by SET_TAC [];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Set difference.                                                           *)
(* ------------------------------------------------------------------------- *)

let DIFF_EMPTY = Miz3_inline.prove
 (`!s:A->bool. s DIFF EMPTY = s`,
  ("@binding:sets.ml:631:4:DIFF_EMPTY:0", {miz|!(s:A->bool). (s DIFF {} = s) by SET_TAC [];
|miz}));;

let EMPTY_DIFF = Miz3_inline.prove
 (`!s:A->bool. EMPTY DIFF s = EMPTY`,
  ("@binding:sets.ml:635:4:EMPTY_DIFF:0", {miz|!(s:A->bool). ({} DIFF s = {}) by SET_TAC [];
|miz}));;

let DIFF_UNIV = Miz3_inline.prove
 (`!s:A->bool. s DIFF UNIV = EMPTY`,
  ("@binding:sets.ml:639:4:DIFF_UNIV:0", {miz|!s. (s DIFF (:A) = {}) by SET_TAC [];
|miz}));;

let DIFF_DIFF = Miz3_inline.prove
 (`!s:A->bool. !t. (s DIFF t) DIFF t = s DIFF t`,
  ("@binding:sets.ml:643:4:DIFF_DIFF:0", {miz|!(s:A->bool) t. (s DIFF t DIFF t = s DIFF t) by SET_TAC [];
|miz}));;

let DIFF_EQ_EMPTY = Miz3_inline.prove
 (`!s:A->bool. s DIFF s = EMPTY`,
  ("@binding:sets.ml:647:4:DIFF_EQ_EMPTY:0", {miz|!(s:A->bool). (s DIFF s = {}) by SET_TAC [];
|miz}));;

let SUBSET_DIFF = Miz3_inline.prove
 (`!s t:A->bool. (s DIFF t) SUBSET s`,
  ("@binding:sets.ml:651:4:SUBSET_DIFF:0", {miz|!(s:A->bool) t. (s DIFF t SUBSET s) by SET_TAC [];
|miz}));;

let COMPL_COMPL = Miz3_inline.prove
 (`!s. (:A) DIFF ((:A) DIFF s) = s`,
  ("@binding:sets.ml:655:4:COMPL_COMPL:0", {miz|!s. ((:A) DIFF ((:A) DIFF s) = s) by SET_TAC [];
|miz}));;

let DIFF_RESTRICT = Miz3_inline.prove
 (`!P s (t:A->bool).
        {x | x IN (s DIFF t) /\ P x} =
        {x | x IN s /\ P x} DIFF {x | x IN t /\ P x}`,
  ("@binding:sets.ml:659:4:DIFF_RESTRICT:0", {miz|!(P:A->bool) s t. ({x | x IN s DIFF t /\ P x} =
{x | x IN s /\ P x} DIFF {x | x IN t /\ P x}) by SET_TAC [];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Insertion and deletion.                                                   *)
(* ------------------------------------------------------------------------- *)

let COMPONENT = Miz3_inline.prove
 (`!x:A. !s. x IN (x INSERT s)`,
  ("@binding:sets.ml:669:4:COMPONENT:0", {miz|!(x:A) s. (x IN x INSERT s) by SET_TAC [];
|miz}));;

let DECOMPOSITION = Miz3_inline.prove
 (`!s:A->bool. !x. x IN s <=> ?t. (s = x INSERT t) /\ ~(x IN t)`,
  ("@binding:sets.ml:673:4:DECOMPOSITION:0", {miz|!(s:A->bool) (x:A).
    ((x:A) IN (s:A->bool)) =
    (?(t:A->bool).
         (s:A->bool) = (x:A) INSERT (t:A->bool) /\
         ~((x:A) IN (t:A->bool))) [1]
proof
  let s be A->bool;
  let x be A;
  (x:A) IN (s:A->bool)
  ==> (?(t:A->bool).
           (s:A->bool) = (x:A) INSERT (t:A->bool) /\
           ~((x:A) IN (t:A->bool))) [2]
  proof
    assume (x:A) IN (s:A->bool) [3];
    (x:A) IN (s:A->bool)
    ==> (s:A->bool) = (x:A) INSERT ((s:A->bool) DELETE (x:A)) /\
        ~((x:A) IN (s:A->bool) DELETE (x:A)) [4] from SET_TAC [];
    (s:A->bool) = (x:A) INSERT ((s:A->bool) DELETE (x:A)) /\
    ~((x:A) IN (s:A->bool) DELETE (x:A)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,4;
    ?(t:A->bool).
        (s:A->bool) = (x:A) INSERT (t:A->bool) /\
        ~((x:A) IN (t:A->bool)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "s DELETE x:A")),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [IN_INSERT]),3,6;
  !(t:A->bool).
      ~((x:A) IN (t:A->bool))
      ==> (s:A->bool) = (x:A) INSERT (t:A->bool)
      ==> (x:A) IN (s:A->bool) [7]
  proof
    let t be A->bool;
    assume ~((x:A) IN (t:A->bool)) [8];
    assume (s:A->bool) = (x:A) INSERT (t:A->bool) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [IN_INSERT]),9,8;
  (?(t:A->bool).
       (s:A->bool) = (x:A) INSERT (t:A->bool) /\
       ~((x:A) IN (t:A->bool)))
  ==> (x:A) IN (s:A->bool) [10] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,10;
|miz}));;

let SET_CASES = Miz3_inline.prove
 (`!s:A->bool. (s = EMPTY) \/ ?x:A. ?t. (s = x INSERT t) /\ ~(x IN t)`,
  ("@binding:sets.ml:679:4:SET_CASES:0", {miz|!(s:A->bool). (s = {} \/ (exists x t. s = x INSERT t /\ ~(x IN t))) by MESON_TAC [MEMBER_NOT_EMPTY; DECOMPOSITION];
|miz}));;

let ABSORPTION = Miz3_inline.prove
 (`!x:A. !s. x IN s <=> (x INSERT s = s)`,
  ("@binding:sets.ml:683:4:ABSORPTION:0", {miz|!(x:A) s. (x IN s <=> x INSERT s = s) by SET_TAC [];
|miz}));;

let INSERT_INSERT = Miz3_inline.prove
 (`!x:A. !s. x INSERT (x INSERT s) = x INSERT s`,
  ("@binding:sets.ml:687:4:INSERT_INSERT:0", {miz|!(x:A) s. (x INSERT x INSERT s = x INSERT s) by SET_TAC [];
|miz}));;

let INSERT_COMM = Miz3_inline.prove
 (`!x:A. !y s. x INSERT (y INSERT s) = y INSERT (x INSERT s)`,
  ("@binding:sets.ml:691:4:INSERT_COMM:0", {miz|!(x:A) y s. (x INSERT y INSERT s = y INSERT x INSERT s) by SET_TAC [];
|miz}));;

let INSERT_UNIV = Miz3_inline.prove
 (`!x:A. x INSERT UNIV = UNIV`,
  ("@binding:sets.ml:695:4:INSERT_UNIV:0", {miz|!x. (x INSERT (:A) = (:A)) by SET_TAC [];
|miz}));;

let NOT_INSERT_EMPTY = Miz3_inline.prove
 (`!x:A. !s. ~(x INSERT s = EMPTY)`,
  ("@binding:sets.ml:699:4:NOT_INSERT_EMPTY:0", {miz|!(x:A) s. (~(x INSERT s = {})) by SET_TAC [];
|miz}));;

let NOT_EMPTY_INSERT = Miz3_inline.prove
 (`!x:A. !s. ~(EMPTY = x INSERT s)`,
  ("@binding:sets.ml:703:4:NOT_EMPTY_INSERT:0", {miz|!(x:A) s. (~({} = x INSERT s)) by SET_TAC [];
|miz}));;

let INSERT_UNION = Miz3_inline.prove
 (`!x:A. !s t. (x INSERT s) UNION t =
               if x IN t then s UNION t else x INSERT (s UNION t)`,
  ("@binding:sets.ml:707:4:INSERT_UNION:0", {miz|!(x:A) s t. (x INSERT s UNION t =
(if x IN t then s UNION t else x INSERT (s UNION t)))
proof
  let x be A;
  let s t be A->bool;
  cases;
  suppose x IN t [case_hyp];
  qed by SET_TAC, case_hyp;
  suppose ~(x IN t) [case_hyp2];
  qed by SET_TAC, case_hyp2;
end;
|miz}));;

let INSERT_UNION_EQ = Miz3_inline.prove
 (`!x:A. !s t. (x INSERT s) UNION t = x INSERT (s UNION t)`,
  ("@binding:sets.ml:713:4:INSERT_UNION_EQ:0", {miz|!(x:A) s t. (x INSERT s UNION t = x INSERT (s UNION t)) by SET_TAC [];
|miz}));;

let INSERT_INTER = Miz3_inline.prove
 (`!x:A. !s t. (x INSERT s) INTER t =
               if x IN t then x INSERT (s INTER t) else s INTER t`,
  ("@binding:sets.ml:717:4:INSERT_INTER:0", {miz|!(x:A) s t. (x INSERT s INTER t =
(if x IN t then x INSERT (s INTER t) else s INTER t))
proof
  let x be A;
  let s t be A->bool;
  cases;
  suppose x IN t [case_hyp];
  qed by SET_TAC, case_hyp;
  suppose ~(x IN t) [case_hyp2];
  qed by SET_TAC, case_hyp2;
end;
|miz}));;

let DISJOINT_INSERT = Miz3_inline.prove
 (`!(x:A) s t. DISJOINT (x INSERT s) t <=> (DISJOINT s t) /\ ~(x IN t)`,
  ("@binding:sets.ml:723:4:DISJOINT_INSERT:0", {miz|!(x:A) s t. (DISJOINT (x INSERT s) t <=> DISJOINT s t /\ ~(x IN t)) by SET_TAC [];
|miz}));;

let INSERT_SUBSET = Miz3_inline.prove
 (`!x:A. !s t. (x INSERT s) SUBSET t <=> (x IN t /\ s SUBSET t)`,
  ("@binding:sets.ml:727:4:INSERT_SUBSET:0", {miz|!(x:A) s t. (x INSERT s SUBSET t <=> x IN t /\ s SUBSET t) by SET_TAC [];
|miz}));;

let SUBSET_INSERT = Miz3_inline.prove
 (`!x:A. !s. ~(x IN s) ==> !t. s SUBSET (x INSERT t) <=> s SUBSET t`,
  ("@binding:sets.ml:731:4:SUBSET_INSERT:0", {miz|!(x:A) s. (~(x IN s) ==> (forall t. s SUBSET x INSERT t <=> s SUBSET t)) by SET_TAC [];
|miz}));;

let INSERT_DIFF = Miz3_inline.prove
 (`!s t. !x:A. (x INSERT s) DIFF t =
               if x IN t then s DIFF t else x INSERT (s DIFF t)`,
  ("@binding:sets.ml:735:4:INSERT_DIFF:0", {miz|!(s:A->bool) t x. (x INSERT s DIFF t = (if x IN t then s DIFF t else x INSERT (s DIFF t)))
proof
  let s t be A->bool;
  let x be A;
  cases;
  suppose x IN t [case_hyp];
  qed by SET_TAC, case_hyp;
  suppose ~(x IN t) [case_hyp2];
  qed by SET_TAC, case_hyp2;
end;
|miz}));;

let INSERT_AC = Miz3_inline.prove
 (`(x:A) INSERT (y INSERT s) = y INSERT (x INSERT s) /\
   x INSERT (x INSERT s) = x INSERT s`,
  ("@binding:sets.ml:741:4:INSERT_AC:0", {miz|parameter y x be A;
parameter s be A->bool;
x INSERT y INSERT s = y INSERT x INSERT s /\
x INSERT x INSERT s = x INSERT s by REWRITE_TAC [INSERT_COMM; INSERT_INSERT];
|miz}));;

let INTER_ACI = Miz3_inline.prove
 (`((p:A->bool) INTER q = q INTER p) /\
   ((p INTER q) INTER r = p INTER q INTER r) /\
   (p INTER q INTER r = q INTER p INTER r) /\
   (p INTER p = p) /\
   (p INTER p INTER q = p INTER q)`,
  ("@binding:sets.ml:746:4:INTER_ACI:0", {miz|parameter r p q be A->bool;
p INTER q = q INTER p /\
(p INTER q) INTER r = p INTER q INTER r /\
p INTER q INTER r = q INTER p INTER r /\
p INTER p = p /\
p INTER p INTER q = p INTER q by SET_TAC [];
|miz}));;

let UNION_ACI = Miz3_inline.prove
 (`((p:A->bool) UNION q = q UNION p) /\
   ((p UNION q) UNION r = p UNION q UNION r) /\
   (p UNION q UNION r = q UNION p UNION r) /\
   (p UNION p = p) /\
   (p UNION p UNION q = p UNION q)`,
  ("@binding:sets.ml:754:4:UNION_ACI:0", {miz|parameter r p q be A->bool;
p UNION q = q UNION p /\
(p UNION q) UNION r = p UNION q UNION r /\
p UNION q UNION r = q UNION p UNION r /\
p UNION p = p /\
p UNION p UNION q = p UNION q by SET_TAC [];
|miz}));;

let DELETE_NON_ELEMENT = Miz3_inline.prove
 (`!x:A. !s. ~(x IN s) <=> (s DELETE x = s)`,
  ("@binding:sets.ml:762:4:DELETE_NON_ELEMENT:0", {miz|!(x:A) s. (~(x IN s) <=> s DELETE x = s) by SET_TAC [];
|miz}));;

let IN_DELETE_EQ = Miz3_inline.prove
 (`!s x. !x':A.
     (x IN s <=> x' IN s) <=> (x IN (s DELETE x') <=> x' IN (s DELETE x))`,
  ("@binding:sets.ml:766:4:IN_DELETE_EQ:0", {miz|!(s:A->bool) x x'. ((x IN s <=> x' IN s) <=> x IN s DELETE x' <=> x' IN s DELETE x) by SET_TAC [];
|miz}));;

let EMPTY_DELETE = Miz3_inline.prove
 (`!x:A. EMPTY DELETE x = EMPTY`,
  ("@binding:sets.ml:771:4:EMPTY_DELETE:0", {miz|!(x:A). ({} DELETE x = {}) by SET_TAC [];
|miz}));;

let DELETE_DELETE = Miz3_inline.prove
 (`!x:A. !s. (s DELETE x) DELETE x = s DELETE x`,
  ("@binding:sets.ml:775:4:DELETE_DELETE:0", {miz|!(x:A) s. (s DELETE x DELETE x = s DELETE x) by SET_TAC [];
|miz}));;

let DELETE_COMM = Miz3_inline.prove
 (`!x:A. !y. !s. (s DELETE x) DELETE y = (s DELETE y) DELETE x`,
  ("@binding:sets.ml:779:4:DELETE_COMM:0", {miz|!(x:A) y s. (s DELETE x DELETE y = s DELETE y DELETE x) by SET_TAC [];
|miz}));;

let DELETE_SUBSET = Miz3_inline.prove
 (`!x:A. !s. (s DELETE x) SUBSET s`,
  ("@binding:sets.ml:783:4:DELETE_SUBSET:0", {miz|!(x:A) s. (s DELETE x SUBSET s) by SET_TAC [];
|miz}));;

let SUBSET_DELETE = Miz3_inline.prove
 (`!x:A. !s t. s SUBSET (t DELETE x) <=> ~(x IN s) /\ (s SUBSET t)`,
  ("@binding:sets.ml:787:4:SUBSET_DELETE:0", {miz|!(x:A) s t. (s SUBSET t DELETE x <=> ~(x IN s) /\ s SUBSET t) by SET_TAC [];
|miz}));;

let SUBSET_INSERT_DELETE = Miz3_inline.prove
 (`!x:A. !s t. s SUBSET (x INSERT t) <=> ((s DELETE x) SUBSET t)`,
  ("@binding:sets.ml:791:4:SUBSET_INSERT_DELETE:0", {miz|!(x:A) s t. (s SUBSET x INSERT t <=> s DELETE x SUBSET t) by SET_TAC [];
|miz}));;

let DIFF_INSERT = Miz3_inline.prove
 (`!s t. !x:A. s DIFF (x INSERT t) = (s DELETE x) DIFF t`,
  ("@binding:sets.ml:795:4:DIFF_INSERT:0", {miz|!(s:A->bool) t x. (s DIFF x INSERT t = s DELETE x DIFF t) by SET_TAC [];
|miz}));;

let PSUBSET_INSERT_SUBSET = Miz3_inline.prove
 (`!s t. s PSUBSET t <=> ?x:A. ~(x IN s) /\ (x INSERT s) SUBSET t`,
  ("@binding:sets.ml:799:4:PSUBSET_INSERT_SUBSET:0", {miz|!(s:A->bool) t. (s PSUBSET t <=> (exists x. ~(x IN s) /\ x INSERT s SUBSET t)) by SET_TAC [];
|miz}));;

let DELETE_INSERT = Miz3_inline.prove
 (`!x:A. !y s.
      (x INSERT s) DELETE y =
        if x = y then s DELETE y else x INSERT (s DELETE y)`,
  ("@binding:sets.ml:803:4:DELETE_INSERT:0", {miz|!(x:A) y s. ((x INSERT s) DELETE y =
(if x = y then s DELETE y else x INSERT (s DELETE y)))
proof
  let x y be A;
  let s be A->bool;
  cases;
  suppose x = y [case_hyp];
  qed by SET_TAC, case_hyp;
  suppose ~(x = y) [case_hyp2];
  qed by SET_TAC, case_hyp2;
end;
|miz}));;

let INSERT_DELETE = Miz3_inline.prove
 (`!x:A. !s. x IN s ==> (x INSERT (s DELETE x) = s)`,
  ("@binding:sets.ml:810:4:INSERT_DELETE:0", {miz|!(x:A) s. (x IN s ==> x INSERT (s DELETE x) = s) by SET_TAC [];
|miz}));;

let DELETE_INTER = Miz3_inline.prove
 (`!s t. !x:A. (s DELETE x) INTER t = (s INTER t) DELETE x`,
  ("@binding:sets.ml:814:4:DELETE_INTER:0", {miz|!(s:A->bool) t x. (s DELETE x INTER t = (s INTER t) DELETE x) by SET_TAC [];
|miz}));;

let DISJOINT_DELETE_SYM = Miz3_inline.prove
 (`!s t. !x:A. DISJOINT (s DELETE x) t = DISJOINT (t DELETE x) s`,
  ("@binding:sets.ml:818:4:DISJOINT_DELETE_SYM:0", {miz|!(s:A->bool) t x. (DISJOINT (s DELETE x) t <=> DISJOINT (t DELETE x) s) by SET_TAC [];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Multiple union.                                                           *)
(* ------------------------------------------------------------------------- *)

let UNIONS_0 = Miz3_inline.prove
 (`UNIONS {}:A->bool = {}`,
  ("@binding:sets.ml:826:4:UNIONS_0:0", {miz|(UNIONS :((A->bool)->bool)->A->bool) {} = {} by SET_TAC [];
|miz}));;

let UNIONS_1 = Miz3_inline.prove
 (`!s:A->bool. UNIONS {s} = s`,
  ("@binding:sets.ml:830:4:UNIONS_1:0", {miz|!(s:A->bool). (UNIONS {s} = s) by SET_TAC [];
|miz}));;

let UNIONS_2 = Miz3_inline.prove
 (`!s (t:A->bool). UNIONS {s,t} = s UNION t`,
  ("@binding:sets.ml:834:4:UNIONS_2:0", {miz|!(s:A->bool) t. (UNIONS {s, t} = s UNION t) by SET_TAC [];
|miz}));;

let UNIONS_INSERT = Miz3_inline.prove
 (`!(s:A->bool) u. UNIONS (s INSERT u) = s UNION (UNIONS u)`,
  ("@binding:sets.ml:838:4:UNIONS_INSERT:0", {miz|!(s:A->bool) u. (UNIONS (s INSERT u) = s UNION UNIONS u) by SET_TAC [];
|miz}));;

let FORALL_IN_UNIONS = Miz3_inline.prove
 (`!P s. (!x:A. x IN UNIONS s ==> P x) <=> !t x. t IN s /\ x IN t ==> P x`,
  ("@binding:sets.ml:842:4:FORALL_IN_UNIONS:0", {miz|!(P:A->bool) s. ((forall x. x IN UNIONS s ==> P x) <=>
(forall t x. t IN s /\ x IN t ==> P x)) by SET_TAC [];
|miz}));;

let EXISTS_IN_UNIONS = Miz3_inline.prove
 (`!P s. (?x:A. x IN UNIONS s /\ P x) <=> (?t x. t IN s /\ x IN t /\ P x)`,
  ("@binding:sets.ml:846:4:EXISTS_IN_UNIONS:0", {miz|!(P:A->bool) s. ((exists x. x IN UNIONS s /\ P x) <=>
(exists t x. t IN s /\ x IN t /\ P x)) by SET_TAC [];
|miz}));;

let EMPTY_UNIONS = Miz3_inline.prove
 (`!s. (UNIONS s = {}) <=> !t:A->bool. t IN s ==> t = {}`,
  ("@binding:sets.ml:850:4:EMPTY_UNIONS:0", {miz|!(s:(A->bool)->bool). (UNIONS s = {} <=> (forall t. t IN s ==> t = {})) by SET_TAC [];
|miz}));;

let INTER_UNIONS = Miz3_inline.prove
 (`(!s (t:A->bool). UNIONS s INTER t = UNIONS {x INTER t | x IN s}) /\
   (!s (t:A->bool). t INTER UNIONS s = UNIONS {t INTER x | x IN s})`,
  ("@binding:sets.ml:854:4:INTER_UNIONS:0", {miz|(forall (s :(A->bool)->bool) t.
     UNIONS (s :(A->bool)->bool) INTER t =
     UNIONS {x INTER t | x IN (s :(A->bool)->bool)}) /\
(forall (s :(A->bool)->bool) t.
     t INTER UNIONS (s :(A->bool)->bool) =
     UNIONS {t INTER x | x IN (s :(A->bool)->bool)})
proof
  (forall s t (x :A).
       (x :A) IN UNIONS s INTER t <=>
       (x :A) IN UNIONS {x INTER t | x IN s}) /\
  (forall s t (x :A).
       (x :A) IN t INTER UNIONS s <=>
       (x :A) IN UNIONS {t INTER x | x IN s}) [sufficient] by (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM; IN_INTER] THEN MESON_TAC [IN_INTER]);
qed by ONCE_REWRITE_TAC [EXTENSION], sufficient;
|miz}));;

let UNIONS_SUBSET = Miz3_inline.prove
 (`!f (t:A->bool). UNIONS f SUBSET t <=> !s. s IN f ==> s SUBSET t`,
  ("@binding:sets.ml:861:4:UNIONS_SUBSET:0", {miz|!(f:(A->bool)->bool) t. (UNIONS f SUBSET t <=> (forall s. s IN f ==> s SUBSET t)) by SET_TAC [];
|miz}));;

let SUBSET_UNIONS = Miz3_inline.prove
 (`!(f:(A->bool)->bool) g. f SUBSET g ==> UNIONS f SUBSET UNIONS g`,
  ("@binding:sets.ml:865:4:SUBSET_UNIONS:0", {miz|!(f:(A->bool)->bool) g. (f SUBSET g ==> UNIONS f SUBSET UNIONS g) by SET_TAC [];
|miz}));;

let UNIONS_UNION = Miz3_inline.prove
 (`!s t:(A->bool)->bool. UNIONS(s UNION t) = (UNIONS s) UNION (UNIONS t)`,
  ("@binding:sets.ml:869:4:UNIONS_UNION:0", {miz|!(s:(A->bool)->bool) t. (UNIONS (s UNION t) = UNIONS s UNION UNIONS t) by SET_TAC [];
|miz}));;

let INTERS_UNION = Miz3_inline.prove
 (`!s t:(A->bool)->bool. INTERS (s UNION t) = INTERS s INTER INTERS t`,
  ("@binding:sets.ml:873:4:INTERS_UNION:0", {miz|!(s:(A->bool)->bool) t. (INTERS (s UNION t) = INTERS s INTER INTERS t) by SET_TAC [];
|miz}));;

let UNIONS_MONO = Miz3_inline.prove
 (`!s t:(A->bool)->bool.
    (!x. x IN s ==> ?y. y IN t /\ x SUBSET y) ==> UNIONS s SUBSET UNIONS t`,
  ("@binding:sets.ml:877:4:UNIONS_MONO:0", {miz|!(s:(A->bool)->bool) t. ((forall x. x IN s ==> (exists y. y IN t /\ x SUBSET y))
==> UNIONS s SUBSET UNIONS t) by SET_TAC [];
|miz}));;

let UNIONS_MONO_IMAGE = Miz3_inline.prove
 (`!(f:A->B->bool) g s.
        (!x. x IN s ==> f x SUBSET g x)
        ==> UNIONS(IMAGE f s) SUBSET UNIONS(IMAGE g s)`,
  ("@binding:sets.ml:882:4:UNIONS_MONO_IMAGE:0", {miz|!(f:A->B->bool) g s. ((forall x. x IN s ==> f x SUBSET g x)
==> UNIONS (IMAGE f s) SUBSET UNIONS (IMAGE g s)) by SET_TAC [];
|miz}));;

let UNIONS_UNIV = Miz3_inline.prove
 (`UNIONS (:A->bool) = (:A)`,
  ("@binding:sets.ml:888:4:UNIONS_UNIV:0", {miz|UNIONS (:A->bool) = (:A) by (REWRITE_TAC [EXTENSION; IN_UNIONS; IN_UNIV] THEN MESON_TAC [IN_SING]);
|miz}));;

let UNIONS_INSERT_EMPTY = Miz3_inline.prove
 (`!s:(A->bool)->bool. UNIONS({} INSERT s) = UNIONS s`,
  ("@binding:sets.ml:893:4:UNIONS_INSERT_EMPTY:0", {miz|!(s:(A->bool)->bool). (UNIONS ({} INSERT s) = UNIONS s)
proof
  forall s (x :A). (x :A) IN UNIONS ({} INSERT s) <=> (x :A) IN UNIONS s [sufficient] by (REWRITE_TAC [IN_UNIONS; IN_INSERT] THEN MESON_TAC [NOT_IN_EMPTY]);
qed by ONCE_REWRITE_TAC [EXTENSION], sufficient;
|miz}));;

let UNIONS_DELETE_EMPTY = Miz3_inline.prove
 (`!s:(A->bool)->bool. UNIONS(s DELETE {}) = UNIONS s`,
  ("@binding:sets.ml:898:4:UNIONS_DELETE_EMPTY:0", {miz|!(s:(A->bool)->bool). (UNIONS (s DELETE {}) = UNIONS s)
proof
  forall s (x :A). (x :A) IN UNIONS (s DELETE {}) <=> (x :A) IN UNIONS s [sufficient] by (REWRITE_TAC [IN_UNIONS; IN_DELETE] THEN MESON_TAC [NOT_IN_EMPTY]);
qed by ONCE_REWRITE_TAC [EXTENSION], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Multiple intersection.                                                    *)
(* ------------------------------------------------------------------------- *)

let INTERS_0 = Miz3_inline.prove
 (`INTERS {} = (:A)`,
  ("@binding:sets.ml:907:4:INTERS_0:0", {miz|INTERS {} = (:A) by SET_TAC [];
|miz}));;

let INTERS_1 = Miz3_inline.prove
 (`!s:A->bool. INTERS {s} = s`,
  ("@binding:sets.ml:911:4:INTERS_1:0", {miz|!(s:A->bool). (INTERS {s} = s) by SET_TAC [];
|miz}));;

let INTERS_2 = Miz3_inline.prove
 (`!s (t:A->bool). INTERS {s,t} = s INTER t`,
  ("@binding:sets.ml:915:4:INTERS_2:0", {miz|!(s:A->bool) t. (INTERS {s, t} = s INTER t) by SET_TAC [];
|miz}));;

let INTERS_INSERT = Miz3_inline.prove
 (`!(s:A->bool) u. INTERS (s INSERT u) = s INTER (INTERS u)`,
  ("@binding:sets.ml:919:4:INTERS_INSERT:0", {miz|!(s:A->bool) u. (INTERS (s INSERT u) = s INTER INTERS u) by SET_TAC [];
|miz}));;

let SUBSET_INTERS = Miz3_inline.prove
 (`!(s:A->bool) f. s SUBSET INTERS f <=> (!t. t IN f ==> s SUBSET t)`,
  ("@binding:sets.ml:923:4:SUBSET_INTERS:0", {miz|!(s:A->bool) f. (s SUBSET INTERS f <=> (forall t. t IN f ==> s SUBSET t)) by SET_TAC [];
|miz}));;

let INTERS_SUBSET = Miz3_inline.prove
 (`!u s:A->bool.
    ~(u = {}) /\ (!t. t IN u ==> t SUBSET s) ==> INTERS u SUBSET s`,
  ("@binding:sets.ml:927:4:INTERS_SUBSET:0", {miz|!(u:(A->bool)->bool) s. (~(u = {}) /\ (forall t. t IN u ==> t SUBSET s) ==> INTERS u SUBSET s) by SET_TAC [];
|miz}));;

let INTERS_SUBSET_STRONG = Miz3_inline.prove
 (`!u s:A->bool. (?t. t IN u /\ t SUBSET s) ==> INTERS u SUBSET s`,
  ("@binding:sets.ml:932:4:INTERS_SUBSET_STRONG:0", {miz|!(u:(A->bool)->bool) s. ((exists t. t IN u /\ t SUBSET s) ==> INTERS u SUBSET s) by SET_TAC [];
|miz}));;

let INTERS_ANTIMONO = Miz3_inline.prove
 (`!(f:(A->bool)->bool) g. g SUBSET f ==> INTERS f SUBSET INTERS g`,
  ("@binding:sets.ml:936:4:INTERS_ANTIMONO:0", {miz|!(f:(A->bool)->bool) g. (g SUBSET f ==> INTERS f SUBSET INTERS g) by SET_TAC [];
|miz}));;

let INTERS_EQ_UNIV = Miz3_inline.prove
 (`!f. INTERS f = (:A) <=> !s. s IN f ==> s = (:A)`,
  ("@binding:sets.ml:940:4:INTERS_EQ_UNIV:0", {miz|!f. (INTERS f = (:A) <=> (forall s. s IN f ==> s = (:A))) by SET_TAC [];
|miz}));;

let INTERS_ANTIMONO_GEN = Miz3_inline.prove
 (`!s (t:(A->bool)->bool).
        (!y. y IN t ==> ?x. x IN s /\ x SUBSET y)
        ==> INTERS s SUBSET INTERS t`,
  ("@binding:sets.ml:944:4:INTERS_ANTIMONO_GEN:0", {miz|!(s:(A->bool)->bool) t. ((forall y. y IN t ==> (exists x. x IN s /\ x SUBSET y))
==> INTERS s SUBSET INTERS t) by SET_TAC [];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Image.                                                                    *)
(* ------------------------------------------------------------------------- *)

let IMAGE_CLAUSES = Miz3_inline.prove
 (`(IMAGE (f:A->B) {} = {}) /\
   (IMAGE f (x INSERT s) = (f x) INSERT (IMAGE f s))`,
  ("@binding:sets.ml:954:4:IMAGE_CLAUSES:0", {miz|parameter x be A;
parameter f be A->B;
parameter s be A->bool;
IMAGE f {} = {} /\ IMAGE f (x INSERT s) = f x INSERT IMAGE f s by (REWRITE_TAC [IMAGE; IN_ELIM_THM; NOT_IN_EMPTY; IN_INSERT; EXTENSION] THEN MESON_TAC []);
|miz}));;

let IMAGE_UNION = Miz3_inline.prove
 (`!(f:A->B) s t. IMAGE f (s UNION t) = (IMAGE f s) UNION (IMAGE f t)`,
  ("@binding:sets.ml:960:4:IMAGE_UNION:0", {miz|!(f:A->B) s t. (IMAGE f (s UNION t) = IMAGE f s UNION IMAGE f t) by (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_UNION] THEN MESON_TAC []);
|miz}));;

let IMAGE_ID = Miz3_inline.prove
 (`!s:A->bool. IMAGE (\x. x) s = s`,
  ("@binding:sets.ml:964:4:IMAGE_ID:0", {miz|!(s:A->bool). (IMAGE (\x. x) s = s) by REWRITE_TAC [EXTENSION; IN_IMAGE; UNWIND_THM1];
|miz}));;

let IMAGE_I = Miz3_inline.prove
 (`!s:A->bool. IMAGE I s = s`,
  ("@binding:sets.ml:968:4:IMAGE_I:0", {miz|!(s:A->bool). (IMAGE I s = s) by REWRITE_TAC [I_DEF; IMAGE_ID];
|miz}));;

let IMAGE_o = Miz3_inline.prove
 (`!(f:B->C) (g:A->B) s. IMAGE (f o g) s = IMAGE f (IMAGE g s)`,
  ("@binding:sets.ml:972:4:IMAGE_o:0", {miz|!(f:B->C) (g:A->B) s. (IMAGE (f o g) s = IMAGE f (IMAGE g s)) by (REWRITE_TAC [EXTENSION; IN_IMAGE; o_THM] THEN MESON_TAC []);
|miz}));;

let IMAGE_SUBSET = Miz3_inline.prove
 (`!(f:A->B) s t. s SUBSET t ==> (IMAGE f s) SUBSET (IMAGE f t)`,
  ("@binding:sets.ml:976:4:IMAGE_SUBSET:0", {miz|!(f:A->B) s t. (s SUBSET t ==> IMAGE f s SUBSET IMAGE f t) by (REWRITE_TAC [SUBSET; IN_IMAGE] THEN MESON_TAC []);
|miz}));;

let IMAGE_INTER_INJ = Miz3_inline.prove
 (`!(f:A->B) s t.
        (!x y. f(x) = f(y) ==> x = y)
        ==> (IMAGE f (s INTER t) = (IMAGE f s) INTER (IMAGE f t))`,
  ("@binding:sets.ml:980:4:IMAGE_INTER_INJ:0", {miz|!(f:A->B) s t. ((forall x y. f x = f y ==> x = y)
==> IMAGE f (s INTER t) = IMAGE f s INTER IMAGE f t) by (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_INTER] THEN MESON_TAC []);
|miz}));;

let IMAGE_DIFF_INJ = Miz3_inline.prove
 (`!f:A->B s t.
        (!x y. x IN s /\ y IN t /\ f x = f y ==> x = y)
        ==> IMAGE f (s DIFF t) = IMAGE f s DIFF IMAGE f t`,
  ("@binding:sets.ml:986:4:IMAGE_DIFF_INJ:0", {miz|!(f:A->B) s t. ((forall x y. x IN s /\ y IN t /\ f x = f y ==> x = y)
==> IMAGE f (s DIFF t) = IMAGE f s DIFF IMAGE f t) by SET_TAC [];
|miz}));;

let IMAGE_DIFF_INJ_ALT = Miz3_inline.prove
 (`!f:A->B s t.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ t SUBSET s
        ==> IMAGE f (s DIFF t) = IMAGE f s DIFF IMAGE f t`,
  ("@binding:sets.ml:992:4:IMAGE_DIFF_INJ_ALT:0", {miz|!(f:A->B) s t. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ t SUBSET s
==> IMAGE f (s DIFF t) = IMAGE f s DIFF IMAGE f t) by SET_TAC [];
|miz}));;

let IMAGE_DELETE_INJ = Miz3_inline.prove
 (`!f:A->B s a.
        (!x. x IN s /\ f x = f a ==> x = a)
        ==> IMAGE f (s DELETE a) = IMAGE f s DELETE f a`,
  ("@binding:sets.ml:998:4:IMAGE_DELETE_INJ:0", {miz|!(f:A->B) s a. ((forall x. x IN s /\ f x = f a ==> x = a)
==> IMAGE f (s DELETE a) = IMAGE f s DELETE f a) by SET_TAC [];
|miz}));;

let IMAGE_DELETE_INJ_ALT = Miz3_inline.prove
 (`!f:A->B s a.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ a IN s
        ==> IMAGE f (s DELETE a) = IMAGE f s DELETE f a`,
  ("@binding:sets.ml:1004:4:IMAGE_DELETE_INJ_ALT:0", {miz|!(f:A->B) s a. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ a IN s
==> IMAGE f (s DELETE a) = IMAGE f s DELETE f a) by SET_TAC [];
|miz}));;

let IMAGE_EQ_EMPTY = Miz3_inline.prove
 (`!(f:A->B) s. (IMAGE f s = {}) <=> (s = {})`,
  ("@binding:sets.ml:1010:4:IMAGE_EQ_EMPTY:0", {miz|!(f:A->B) s. (IMAGE f s = {} <=> s = {}) by (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; IN_IMAGE] THEN MESON_TAC []);
|miz}));;

let FORALL_IN_IMAGE_2 = Miz3_inline.prove
 (`!(f:A->B) P s. (!x y. x IN IMAGE f s /\ y IN IMAGE f s ==> P x y) <=>
                 (!x y. x IN s /\ y IN s ==> P (f x) (f y))`,
  ("@binding:sets.ml:1014:4:FORALL_IN_IMAGE_2:0", {miz|!(f:A->B) P s. ((forall x y. x IN IMAGE f s /\ y IN IMAGE f s ==> P x y) <=>
(forall x y. x IN s /\ y IN s ==> P (f x) (f y))) by SET_TAC [];
|miz}));;

let IMAGE_CONST = Miz3_inline.prove
 (`!(s:A->bool) (c:B). IMAGE (\x. c) s = if s = {} then {} else {c}`,
  ("@binding:sets.ml:1019:4:IMAGE_CONST:0", {miz|!(s:A->bool) (c:B). (IMAGE (\x. c) s = (if s = {} then {} else {c}))
proof
  let s be A->bool;
  let c be B;
  cases;
  suppose s = {} [case_hyp];
  qed by ASM_REWRITE_TAC [IMAGE_CLAUSES], case_hyp;
  suppose ~(s = {}) [case_hyp2];
    IMAGE (\x. c) s = {c} [reduced] by (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_SING] THEN ASM_MESON_TAC [MEMBER_NOT_EMPTY]), case_hyp2;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
|miz}));;

let SIMPLE_IMAGE = Miz3_inline.prove
 (`!(f:A->B) s. {f x | x IN s} = IMAGE f s`,
  ("@binding:sets.ml:1026:4:SIMPLE_IMAGE:0", {miz|!(f:A->B) s. ({f x | x IN s} = IMAGE f s) by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC []);
|miz}));;

let SIMPLE_IMAGE_GEN = Miz3_inline.prove
 (`!(f:A->B) P. {f x | P x} = IMAGE f {x | P x}`,
  ("@binding:sets.ml:1030:4:SIMPLE_IMAGE_GEN:0", {miz|!(f:A->B) P. ({f x | P x} = IMAGE f {x | P x}) by SET_TAC [];
|miz}));;

let IMAGE_UNIONS = Miz3_inline.prove
 (`!(f:A->B) s. IMAGE f (UNIONS s) = UNIONS (IMAGE (IMAGE f) s)`,
  ("@binding:sets.ml:1034:4:IMAGE_UNIONS:0", {miz|!(f:A->B) s. (IMAGE f (UNIONS s) = UNIONS (IMAGE (IMAGE f) s))
proof
  forall (f :A->B) s x.
      (exists x'. x = (f :A->B) x' /\ (exists t. t IN s /\ x' IN t)) <=>
      (exists x' t. (t = IMAGE (f :A->B) x' /\ x' IN s) /\ x IN t) [sufficient4] by (REWRITE_TAC [GSYM CONJ_ASSOC; UNWIND_THM2; IN_IMAGE] THEN MESON_TAC []);
  forall (f :A->B) s x.
      (exists x'. x = (f :A->B) x' /\ (exists t. t IN s /\ x' IN t)) <=>
      (exists t x'. (t = IMAGE (f :A->B) x' /\ x' IN s) /\ x IN t) [sufficient3] by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient4;
  forall (f :A->B) s x.
      (exists x'. x = (f :A->B) x' /\ (exists t. t IN s /\ x' IN t)) <=>
      (exists t. (exists x. t = IMAGE (f :A->B) x /\ x IN s) /\ x IN t) [sufficient2] by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient3;
  forall (f :A->B) s x.
      x IN IMAGE (f :A->B) (UNIONS s) <=>
      x IN UNIONS (IMAGE (IMAGE (f :A->B)) s) [sufficient] by REWRITE_TAC [IN_UNIONS; IN_IMAGE], sufficient2;
qed by ONCE_REWRITE_TAC [EXTENSION], sufficient;
|miz}));;

let FUN_IN_IMAGE = Miz3_inline.prove
 (`!(f:A->B) s x. x IN s ==> f(x) IN IMAGE f s`,
  ("@binding:sets.ml:1042:4:FUN_IN_IMAGE:0", {miz|!(f:A->B) s x. (x IN s ==> f x IN IMAGE f s) by SET_TAC [];
|miz}));;

let SURJECTIVE_IMAGE_EQ = Miz3_inline.prove
 (`!(f:A->B) s t.
        (!y. y IN t ==> ?x. f x = y) /\ (!x. (f x) IN t <=> x IN s)
        ==> IMAGE f s = t`,
  ("@binding:sets.ml:1046:4:SURJECTIVE_IMAGE_EQ:0", {miz|!(f:A->B) s t. ((forall y. y IN t ==> (exists x. f x = y)) /\
(forall x. f x IN t <=> x IN s)
==> IMAGE f s = t) by SET_TAC [];
|miz}));;

let IMAGE_EQ = Miz3_inline.prove
 (`!(f:A->B) g s. (!x. x IN s ==> f x = g x) ==> IMAGE f s = IMAGE g s`,
  ("@binding:sets.ml:1052:4:IMAGE_EQ:0", {miz|!(f:A->B) g s. ((forall x. x IN s ==> f x = g x) ==> IMAGE f s = IMAGE g s) by SET_TAC [];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Misc lemmas.                                                              *)
(* ------------------------------------------------------------------------- *)

let EMPTY_GSPEC = Miz3_inline.prove
 (`{x:A | F} = {}`,
  ("@binding:sets.ml:1060:4:EMPTY_GSPEC:0", {miz|{(x :A) | false} = {} by SET_TAC [];
|miz}));;

let UNIV_GSPEC = Miz3_inline.prove
 (`{x | T} = (:A)`,
  ("@binding:sets.ml:1064:4:UNIV_GSPEC:0", {miz|{x | true} = (:A) by SET_TAC [];
|miz}));;

let SING_GSPEC = Miz3_inline.prove
 (`(!a:A. {x | x = a} = {a}) /\
   (!a:A. {x | a = x} = {a})`,
  ("@binding:sets.ml:1068:4:SING_GSPEC:0", {miz|(forall a. {(x :A) | (x :A) = a} = {a}) /\
(forall a. {(x :A) | a = (x :A)} = {a}) by SET_TAC [];
|miz}));;

let SING_ALT = Miz3_inline.prove
 (`!s:A->bool. (?x. s = {x}) <=> ?!x. x IN s`,
  ("@binding:sets.ml:1073:4:SING_ALT:0", {miz|!(s:A->bool). ((exists x. s = {x}) <=> (existsunique x. x IN s)) by SET_TAC [];
|miz}));;

let IN_GSPEC = Miz3_inline.prove
 (`!s:A->bool. {x | x IN s} = s`,
  ("@binding:sets.ml:1077:4:IN_GSPEC:0", {miz|!(s:A->bool). ({x | x IN s} = s) by SET_TAC [];
|miz}));;

let IN_ELIM_PAIR_THM = Miz3_inline.prove
 (`!(P:A->B->bool) a b. (a,b) IN {(x,y) | P x y} <=> P a b`,
  ("@binding:sets.ml:1081:4:IN_ELIM_PAIR_THM:0", {miz|!(P:A->B->bool) a b. (a,b IN {x,y | P x y} <=> P a b) by (REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC [PAIR_EQ]);
|miz}));;

let IN_ELIM_TRIPLE_THM = Miz3_inline.prove
 (`(!(P:A->B->C->bool) a b c. (a,b,c) IN {(x,y,z) | P x y z} <=> P a b c) /\
   (!(P:A->B->C->bool) a b c. ((a,b),c) IN {((x,y),z) | P x y z} <=> P a b c)`,
  ("@binding:sets.ml:1085:4:IN_ELIM_TRIPLE_THM:0", {miz|(forall P (a :A) (b :B) (c :C).
     (a :A),(b :B),(c :C) IN {x,y,z | P x y z} <=>
     P (a :A) (b :B) (c :C)) /\
(forall P (a :A) (b :B) (c :C).
     ((a :A),(b :B)),(c :C) IN {(x,y),z | P x y z} <=>
     P (a :A) (b :B) (c :C)) by (REWRITE_TAC [IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC []);
|miz}));;

let IN_ELIM_QUAD_THM = Miz3_inline.prove
 (`(!(P:A->B->C->D->bool) a b c d.
        (a,b,c,d) IN {w,x,y,z | P w x y z} <=> P a b c d) /\
   (!(P:A->B->C->D->bool) a b c d.
        ((a,b),(c,d)) IN {(w,x),(y,z) | P w x y z} <=> P a b c d) /\
   (!(P:A->B->C->D->bool) a b c d.
        (((a,b),c),d) IN {(((w,x),y),z) | P w x y z} <=> P a b c d)`,
  ("@binding:sets.ml:1090:4:IN_ELIM_QUAD_THM:0", {miz|(forall P (a :A) (b :B) (c :C) (d :D).
     (a :A),(b :B),(c :C),(d :D) IN {w,x,y,z | P w x y z} <=>
     P (a :A) (b :B) (c :C) (d :D)) /\
(forall P (a :A) (b :B) (c :C) (d :D).
     ((a :A),(b :B)),(c :C),(d :D) IN {(w,x),y,z | P w x y z} <=>
     P (a :A) (b :B) (c :C) (d :D)) /\
(forall P (a :A) (b :B) (c :C) (d :D).
     (((a :A),(b :B)),(c :C)),(d :D) IN {((w,x),y),z | P w x y z} <=>
     P (a :A) (b :B) (c :C) (d :D)) by (REWRITE_TAC [IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC []);
|miz}));;

let SET_PAIR_THM = Miz3_inline.prove
 (`!(P:A#B->bool). {p | P p} = {(a,b) | P(a,b)}`,
  ("@binding:sets.ml:1099:4:SET_PAIR_THM:0", {miz|!(P:A#B->bool). ({p | P p} = {a,b | P (a,b)}) by REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_ELIM_PAIR_THM];
|miz}));;

let SET_PROVE_CASES = Miz3_inline.prove
 (`!P:(A->bool)->bool.
       P {} /\ (!a s. ~(a IN s) ==> P(a INSERT s))
       ==> !s. P s`,
  ("@binding:sets.ml:1103:4:SET_PROVE_CASES:0", {miz|!(P:(A->bool)->bool). (P {} /\ (forall a s. ~(a IN s) ==> P (a INSERT s)) ==> (forall s. P s)) by MESON_TAC [SET_CASES];
|miz}));;

let UNIONS_SINGS_GEN = Miz3_inline.prove
 (`!P:A->bool. UNIONS {{x} | P x} = {x | P x}`,
  ("@binding:sets.ml:1109:4:UNIONS_SINGS_GEN:0", {miz|!(P:A->bool). (UNIONS {{x} | P x} = {x | P x}) by (REWRITE_TAC [UNIONS_GSPEC] THEN SET_TAC []);
|miz}));;

let UNIONS_SINGS = Miz3_inline.prove
 (`!s:A->bool. UNIONS {{x} | x IN s} = s`,
  ("@binding:sets.ml:1113:4:UNIONS_SINGS:0", {miz|!(s:A->bool). (UNIONS {{x} | x IN s} = s) by (REWRITE_TAC [UNIONS_GSPEC] THEN SET_TAC []);
|miz}));;

let IMAGE_INTERS = Miz3_inline.prove
 (`!(f:A->B) s.
        ~(s = {}) /\
        (!x y. x IN UNIONS s /\ y IN UNIONS s /\ f x = f y ==> x = y)
        ==> IMAGE f (INTERS s) = INTERS(IMAGE (IMAGE f) s)`,
  ("@binding:sets.ml:1117:4:IMAGE_INTERS:0", {miz|!(f:A->B) s. (~(s = {}) /\
(forall x y. x IN UNIONS s /\ y IN UNIONS s /\ f x = f y ==> x = y)
==> IMAGE f (INTERS s) = INTERS (IMAGE (IMAGE f) s)) by (REWRITE_TAC [INTERS_IMAGE] THEN SET_TAC []);
|miz}));;

let DIFF_INTERS = Miz3_inline.prove
 (`!(u:A->bool) s. u DIFF INTERS s = UNIONS {u DIFF t | t IN s}`,
  ("@binding:sets.ml:1124:4:DIFF_INTERS:0", {miz|!(u:A->bool) s. (u DIFF INTERS s = UNIONS {u DIFF t | t IN s}) by (REWRITE_TAC [UNIONS_GSPEC] THEN SET_TAC []);
|miz}));;

let INTERS_UNIONS = Miz3_inline.prove
 (`!s. INTERS s = UNIV DIFF (UNIONS {(:A) DIFF t | t IN s})`,
  ("@binding:sets.ml:1128:4:INTERS_UNIONS:0", {miz|!s. (INTERS s = (:A) DIFF UNIONS {(:A) DIFF t | t IN s}) by (REWRITE_TAC [GSYM DIFF_INTERS] THEN SET_TAC []);
|miz}));;

let UNIONS_INTERS = Miz3_inline.prove
 (`!s. UNIONS s = UNIV DIFF (INTERS {(:A) DIFF t | t IN s})`,
  ("@binding:sets.ml:1132:4:UNIONS_INTERS:0", {miz|!s. (UNIONS s = (:A) DIFF INTERS {(:A) DIFF t | t IN s})
proof
  let s be (A->bool)->bool;
  forall x.
      x IN UNIONS s <=> x IN (:A) DIFF INTERS {(:A) DIFF t | t IN s} [sufficient] by (REWRITE_TAC [IN_UNIONS; IN_UNIV; IN_DIFF; INTERS_GSPEC; IN_ELIM_THM] THEN MESON_TAC []);
qed by GEN_REWRITE_TAC I [EXTENSION], sufficient;
|miz}));;

let UNIONS_DIFF = Miz3_inline.prove
 (`!s t:A->bool. UNIONS s DIFF t = UNIONS {x DIFF t | x IN s}`,
  ("@binding:sets.ml:1138:4:UNIONS_DIFF:0", {miz|!(s:(A->bool)->bool) t. (UNIONS s DIFF t = UNIONS {x DIFF t | x IN s}) by (REWRITE_TAC [UNIONS_GSPEC] THEN SET_TAC []);
|miz}));;

let DIFF_UNIONS = Miz3_inline.prove
 (`!(u:A->bool) s. u DIFF UNIONS s = u INTER INTERS {u DIFF t | t IN s}`,
  ("@binding:sets.ml:1142:4:DIFF_UNIONS:0", {miz|!(u:A->bool) s. (u DIFF UNIONS s = u INTER INTERS {u DIFF t | t IN s}) by (REWRITE_TAC [INTERS_GSPEC] THEN SET_TAC []);
|miz}));;

let DIFF_UNIONS_NONEMPTY = Miz3_inline.prove
 (`!(u:A->bool) s. ~(s = {}) ==> u DIFF UNIONS s = INTERS {u DIFF t | t IN s}`,
  ("@binding:sets.ml:1146:4:DIFF_UNIONS_NONEMPTY:0", {miz|!(u:A->bool) s. (~(s = {}) ==> u DIFF UNIONS s = INTERS {u DIFF t | t IN s}) by (REWRITE_TAC [INTERS_GSPEC] THEN SET_TAC []);
|miz}));;

let INTERS_OVER_UNIONS = Miz3_inline.prove
 (`!f:A->(B->bool)->bool s.
        INTERS { UNIONS(f x) | x IN s} =
        UNIONS { INTERS {g x | x IN s} |g| !x. x IN s ==> g x IN f x}`,
  ("@binding:sets.ml:1150:4:INTERS_OVER_UNIONS:0", {miz|!(f:A->(B->bool)->bool) s. (INTERS {UNIONS (f x) | x IN s} =
UNIONS {INTERS {g x | x IN s} | g | forall x. x IN s ==> g x IN f x})
proof
  let f be A->(B->bool)->bool;
  let s be A->bool;
  forall x.
      x IN INTERS {UNIONS (f x) | x IN s} <=>
      x IN
      UNIONS
      {INTERS {g x | x IN s} | g | forall x. x IN s ==> g x IN f x} [sufficient]
  proof
    forall x.
        x IN {y | forall x. x IN s ==> y IN UNIONS (f x)} <=>
        x IN
        {a | exists g.
                 (forall x. x IN s ==> g x IN f x) /\
                 a IN {y | forall x. x IN s ==> y IN g x}} [sufficient2]
    proof
      forall x.
          (forall x'. x' IN s ==> (exists t. t IN f x' /\ x IN t)) <=>
          (exists g.
               (forall x. x IN s ==> g x IN f x) /\
               (forall x'. x' IN s ==> x IN g x')) [sufficient3]
      proof
        now [sufficient4]
          let b be B;
          thus (forall x. x IN s ==> (exists t. t IN f x /\ b IN t)) <=>
          (exists g.
               (forall x. x IN s ==> g x IN f x) /\
               (forall x. x IN s ==> b IN g x)) by (REWRITE_TAC [RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN MESON_TAC []);
        end;
      qed by X_GEN_TAC `b:B`, sufficient4;
    qed by REWRITE_TAC [IN_UNIONS; IN_ELIM_THM], sufficient3;
  qed by REWRITE_TAC [SIMPLE_IMAGE; INTERS_IMAGE; UNIONS_IMAGE; UNIONS_GSPEC], sufficient2;
qed by GEN_REWRITE_TAC I [EXTENSION], sufficient;
|miz}));;

let INTER_INTERS = Miz3_inline.prove
 (`(!f s:A->bool.
        s INTER INTERS f =
        if f = {} then s else INTERS {s INTER t | t IN f}) /\
   (!f s:A->bool.
        INTERS f INTER s =
        if f = {} then s else INTERS {t INTER s | t IN f})`,
  ("@binding:sets.ml:1160:4:INTER_INTERS:0", {miz|(forall f (s :A->bool).
     (s :A->bool) INTER INTERS f =
     (if f = {}
      then (s :A->bool)
      else INTERS {(s :A->bool) INTER t | t IN f})) /\
(forall f (s :A->bool).
     INTERS f INTER (s :A->bool) =
     (if f = {}
      then (s :A->bool)
      else INTERS {t INTER (s :A->bool) | t IN f}))
proof
  now [first]
    let f be (A->bool)->bool;
    let s be A->bool;
    thus s INTER INTERS f = (if f = {} then s else INTERS {s INTER t | t IN f})
    proof
      cases;
      suppose f = {} [case_hyp];
      qed by ASM_REWRITE_TAC [INTERS_0; INTER_UNIV; INTERS_GSPEC], case_hyp;
      suppose ~(f = {}) [case_hyp2];
        s INTER INTERS f = INTERS {s INTER t | t IN f} [reduced] by (ASM_REWRITE_TAC [INTERS_0; INTER_UNIV; INTERS_GSPEC] THEN ASM SET_TAC []), case_hyp2;
      qed by REWRITE_TAC, case_hyp2, reduced;
    end;
  end;
  now [second]
    let f be (A->bool)->bool;
    let s be A->bool;
    thus INTERS f INTER s = (if f = {} then s else INTERS {t INTER s | t IN f})
    proof
      cases;
      suppose f = {} [case_hyp3];
      qed by ASM_REWRITE_TAC [INTERS_0; INTER_UNIV; INTERS_GSPEC], case_hyp3;
      suppose ~(f = {}) [case_hyp4];
        INTERS f INTER s = INTERS {t INTER s | t IN f} [reduced2] by (ASM_REWRITE_TAC [INTERS_0; INTER_UNIV; INTERS_GSPEC] THEN ASM SET_TAC []), case_hyp4;
      qed by REWRITE_TAC, case_hyp4, reduced2;
    end;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

let UNIONS_OVER_INTERS = Miz3_inline.prove
 (`!f:A->(B->bool)->bool s.
        UNIONS { INTERS(f x) | x IN s} =
        INTERS { UNIONS {g x | x IN s} |g| !x. x IN s ==> g x IN f x}`,
  ("@binding:sets.ml:1171:4:UNIONS_OVER_INTERS:0", {miz|!(f:A->(B->bool)->bool) s. (UNIONS {INTERS (f x) | x IN s} =
INTERS {UNIONS {g x | x IN s} | g | forall x. x IN s ==> g x IN f x})
proof
  let f be A->(B->bool)->bool;
  let s be A->bool;
  forall x.
      x IN UNIONS {INTERS (f x) | x IN s} <=>
      x IN
      INTERS
      {UNIONS {g x | x IN s} | g | forall x. x IN s ==> g x IN f x} [sufficient]
  proof
    forall x.
        x IN {y | exists x. x IN s /\ y IN INTERS (f x)} <=>
        x IN
        {a | forall g.
                 (forall x. x IN s ==> g x IN f x)
                 ==> a IN {y | exists x. x IN s /\ y IN g x}} [sufficient2]
    proof
      forall x.
          (exists x'. x' IN s /\ (forall t. t IN f x' ==> x IN t)) <=>
          (forall g.
               (forall x. x IN s ==> g x IN f x)
               ==> (exists x'. x' IN s /\ x IN g x')) [sufficient3]
      proof
        let x be B;
        (forall x'. ~(x' IN s /\ (forall t. t IN f x' ==> x IN t))) <=>
        (exists g.
             (forall x. x IN s ==> g x IN f x) /\
             (forall x'. ~(x' IN s /\ x IN g x'))) [sufficient5] by (REWRITE_TAC [AND_FORALL_THM; GSYM SKOLEM_THM] THEN MESON_TAC []);
        ~(exists x'. x' IN s /\ (forall t. t IN f x' ==> x IN t)) <=>
        ~(forall g.
              (forall x. x IN s ==> g x IN f x)
              ==> (exists x'. x' IN s /\ x IN g x')) [sufficient4] by REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; NOT_EXISTS_THM], sufficient5;
      qed by ONCE_REWRITE_TAC [TAUT `(p <=> q) <=> (~p <=> ~q)`], sufficient4;
    qed by REWRITE_TAC [IN_INTERS; IN_ELIM_THM], sufficient3;
  qed by REWRITE_TAC [SIMPLE_IMAGE; INTERS_IMAGE; UNIONS_IMAGE; INTERS_GSPEC], sufficient2;
qed by GEN_REWRITE_TAC I [EXTENSION], sufficient;
|miz}));;

let UNIONS_EQ_INTERS = Miz3_inline.prove
 (`!f:(A->bool)->bool. UNIONS f = INTERS f <=> ?s. f = {s}`,
  ("@binding:sets.ml:1182:4:UNIONS_EQ_INTERS:0", {miz|!(f:(A->bool)->bool). (UNIONS f = INTERS f <=> (exists s. f = {s})) by (REWRITE_TAC
  [SET_RULE
     `(?s. f = {s}) <=> ~(f = {}) /\ !s t. s IN f /\ t IN f ==> s = t`] THEN SET_TAC []);
|miz}));;

let EXISTS_UNIQUE_UNIONS_INTERS = Miz3_inline.prove
 (`!P. (?!s:A->bool. P s) <=> UNIONS {s | P s} = INTERS {s | P s}`,
  ("@binding:sets.ml:1188:4:EXISTS_UNIQUE_UNIONS_INTERS:0", {miz|!(P:(A->bool)->bool). ((existsunique s. P s) <=> UNIONS {s | P s} = INTERS {s | P s}) by (REWRITE_TAC [UNIONS_EQ_INTERS] THEN SET_TAC []);
|miz}));;

let IMAGE_INTERS_SUBSET = Miz3_inline.prove
 (`!(f:A->B) g. IMAGE f (INTERS g) SUBSET INTERS (IMAGE (IMAGE f) g)`,
  ("@binding:sets.ml:1192:4:IMAGE_INTERS_SUBSET:0", {miz|!(f:A->B) g. (IMAGE f (INTERS g) SUBSET INTERS (IMAGE (IMAGE f) g)) by (REWRITE_TAC [INTERS_IMAGE] THEN SET_TAC []);
|miz}));;

let IMAGE_INTER_SUBSET = Miz3_inline.prove
 (`!(f:A->B) s t. IMAGE f (s INTER t) SUBSET IMAGE f s INTER IMAGE f t`,
  ("@binding:sets.ml:1196:4:IMAGE_INTER_SUBSET:0", {miz|!(f:A->B) s t. (IMAGE f (s INTER t) SUBSET IMAGE f s INTER IMAGE f t) by SET_TAC [];
|miz}));;

let IMAGE_INTER_SATURATED_GEN = Miz3_inline.prove
 (`!f:A->B s t u.
        {x | x IN u /\ f(x) IN IMAGE f s} SUBSET s /\ t SUBSET u \/
        {x | x IN u /\ f(x) IN IMAGE f t} SUBSET t /\ s SUBSET u
        ==> IMAGE f (s INTER t) = IMAGE f s INTER IMAGE f t`,
  ("@binding:sets.ml:1200:4:IMAGE_INTER_SATURATED_GEN:0", {miz|!(f:A->B) s t u. ({x | x IN u /\ f x IN IMAGE f s} SUBSET s /\ t SUBSET u \/
{x | x IN u /\ f x IN IMAGE f t} SUBSET t /\ s SUBSET u
==> IMAGE f (s INTER t) = IMAGE f s INTER IMAGE f t) by SET_TAC [];
|miz}));;

let IMAGE_INTERS_SATURATED_GEN = Miz3_inline.prove
 (`!f:A->B g s u.
        ~(g = {}) /\
        (!t. t IN g ==> t SUBSET u) /\
        (!t. t IN g DELETE s ==> {x | x IN u /\ f(x) IN IMAGE f t} SUBSET t)
        ==> IMAGE f (INTERS g) = INTERS (IMAGE (IMAGE f) g)`,
  ("@binding:sets.ml:1207:4:IMAGE_INTERS_SATURATED_GEN:0", {miz|!(f:A->B) (g:(A->bool)->bool) (s:A->bool) (u:A->bool).
    ~((g:(A->bool)->bool) = {}) /\
    (!(t:A->bool).
         (t:A->bool) IN (g:(A->bool)->bool)
         ==> (t:A->bool) SUBSET (u:A->bool)) /\
    (!(t:A->bool).
         (t:A->bool) IN (g:(A->bool)->bool) DELETE (s:A->bool)
         ==> {(x:A) | (x:A) IN (u:A->bool) /\
                      (f:A->B) (x:A) IN
                      (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                      (t:A->bool)} SUBSET
             (t:A->bool))
    ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
        ((INTERS:((A->bool)->bool)->A->bool) (g:(A->bool)->bool)) =
        (INTERS:((B->bool)->bool)->B->bool)
        ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
         ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
        (g:(A->bool)->bool)) [1]
proof
  !(s:A->bool) (u:A->bool) (f:A->B) (g:(A->bool)->bool).
      ~((g:(A->bool)->bool) = {}) /\
      (!(t:A->bool).
           (t:A->bool) IN (g:(A->bool)->bool)
           ==> (t:A->bool) SUBSET (u:A->bool)) /\
      (!(t:A->bool).
           (t:A->bool) IN (g:(A->bool)->bool) DELETE (s:A->bool)
           ==> {(x:A) | (x:A) IN (u:A->bool) /\
                        (f:A->B) (x:A) IN
                        (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                        (t:A->bool)} SUBSET
               (t:A->bool))
      ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
          ((INTERS:((A->bool)->bool)->A->bool) (g:(A->bool)->bool)) =
          (INTERS:((B->bool)->bool)->B->bool)
          ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
           ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
          (g:(A->bool)->bool)) [2]
  proof
    let s u be A->bool;
    let f be A->B;
    let g be (A->bool)->bool;
    (s:A->bool) IN (g:(A->bool)->bool)
    ==> ~((g:(A->bool)->bool) = {}) /\
        (!(t:A->bool).
             (t:A->bool) IN (g:(A->bool)->bool)
             ==> (t:A->bool) SUBSET (u:A->bool)) /\
        (!(t:A->bool).
             (t:A->bool) IN (g:(A->bool)->bool) DELETE (s:A->bool)
             ==> {(x:A) | (x:A) IN (u:A->bool) /\
                          (f:A->B) (x:A) IN
                          (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                          (t:A->bool)} SUBSET
                 (t:A->bool))
    ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
        ((INTERS:((A->bool)->bool)->A->bool) (g:(A->bool)->bool)) =
        (INTERS:((B->bool)->bool)->B->bool)
        ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
         ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
        (g:(A->bool)->bool)) [3]
    proof
      assume (s:A->bool) IN (g:(A->bool)->bool) [4];
      (!(t:A->bool).
           (t:A->bool) IN (g:(A->bool)->bool) DELETE (s:A->bool)
           ==> {(x:A) | (x:A) IN (u:A->bool) /\
                        (f:A->B) (x:A) IN
                        (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                        (t:A->bool)} SUBSET
               (t:A->bool))
      ==> ~((g:(A->bool)->bool) = {}) /\
          (!(t:A->bool).
               (t:A->bool) IN (g:(A->bool)->bool)
               ==> (t:A->bool) SUBSET (u:A->bool))
      ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
          ((INTERS:((A->bool)->bool)->A->bool) (g:(A->bool)->bool)) =
          (INTERS:((B->bool)->bool)->B->bool)
          ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
           ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
          (g:(A->bool)->bool)) [5]
      proof
        assume !(t:A->bool).
                   (t:A->bool) IN
                   (g:(A->bool)->bool) DELETE (s:A->bool)
                   ==> {(x:A) | (x:A) IN (u:A->bool) /\
                                (f:A->B) (x:A) IN
                                (IMAGE:(A->B)->(A->bool)->B->bool)
                                (f:A->B)
                                (t:A->bool)} SUBSET
                       (t:A->bool) [6];
        (!(t:A->bool).
             (t:A->bool) IN (g:(A->bool)->bool) DELETE (s:A->bool)
             ==> (t:A->bool) SUBSET (u:A->bool))
        ==> (s:A->bool) SUBSET (u:A->bool)
        ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
            ((INTERS:((A->bool)->bool)->A->bool)
            ((s:A->bool) INSERT
             ((g:(A->bool)->bool) DELETE (s:A->bool)))) =
            (INTERS:((B->bool)->bool)->B->bool)
            ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
             ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
            ((s:A->bool) INSERT
             ((g:(A->bool)->bool) DELETE (s:A->bool)))) [7]
        proof
          assume !(t:A->bool).
                     (t:A->bool) IN
                     (g:(A->bool)->bool) DELETE (s:A->bool)
                     ==> (t:A->bool) SUBSET (u:A->bool) [8];
          assume (s:A->bool) SUBSET (u:A->bool) [9];
          (g:(A->bool)->bool) DELETE (s:A->bool) = {}
          ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
              ((INTERS:((A->bool)->bool)->A->bool)
              ((s:A->bool) INSERT
               ((g:(A->bool)->bool) DELETE (s:A->bool)))) =
              (INTERS:((B->bool)->bool)->B->bool)
              ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
               ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
              ((s:A->bool) INSERT
               ((g:(A->bool)->bool) DELETE (s:A->bool)))) [10]
          proof
            assume (g:(A->bool)->bool) DELETE (s:A->bool) = {} [11];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [IMAGE_CLAUSES; INTERS_0; INTERS_1]),6,9,8,11;
          ~((g:(A->bool)->bool) DELETE (s:A->bool) = {})
          ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
              ((INTERS:((A->bool)->bool)->A->bool)
              ((s:A->bool) INSERT
               ((g:(A->bool)->bool) DELETE (s:A->bool)))) =
              (INTERS:((B->bool)->bool)->B->bool)
              ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
               ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
              ((s:A->bool) INSERT
               ((g:(A->bool)->bool) DELETE (s:A->bool)))) [12]
          proof
            assume ~((g:(A->bool)->bool) DELETE (s:A->bool) = {}) [13];
            {(x:A) | (x:A) IN (u:A->bool) /\
                     (f:A->B) (x:A) IN
                     (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                     (s:A->bool)} SUBSET
            (s:A->bool) /\
            (INTERS:((A->bool)->bool)->A->bool)
            ((g:(A->bool)->bool) DELETE (s:A->bool)) SUBSET
            (u:A->bool) \/
            {(x:A) | (x:A) IN (u:A->bool) /\
                     (f:A->B) (x:A) IN
                     (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                     ((INTERS:((A->bool)->bool)->A->bool)
                     ((g:(A->bool)->bool) DELETE (s:A->bool)))} SUBSET
            (INTERS:((A->bool)->bool)->A->bool)
            ((g:(A->bool)->bool) DELETE (s:A->bool)) /\
            (s:A->bool) SUBSET (u:A->bool) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),6,9,8,13;
            ?(u:A->bool).
                {(x:A) | (x:A) IN (u:A->bool) /\
                         (f:A->B) (x:A) IN
                         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                         (s:A->bool)} SUBSET
                (s:A->bool) /\
                (INTERS:((A->bool)->bool)->A->bool)
                ((g:(A->bool)->bool) DELETE (s:A->bool)) SUBSET
                (u:A->bool) \/
                {(x:A) | (x:A) IN (u:A->bool) /\
                         (f:A->B) (x:A) IN
                         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                         ((INTERS:((A->bool)->bool)->A->bool)
                         ((g:(A->bool)->bool) DELETE (s:A->bool)))} SUBSET
                (INTERS:((A->bool)->bool)->A->bool)
                ((g:(A->bool)->bool) DELETE (s:A->bool)) /\
                (s:A->bool) SUBSET (u:A->bool) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A->bool")),6,9,8,13,14;
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
            ((s:A->bool) INTER
             (INTERS:((A->bool)->bool)->A->bool)
             ((g:(A->bool)->bool) DELETE (s:A->bool))) =
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) INTER
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
            ((INTERS:((A->bool)->bool)->A->bool)
            ((g:(A->bool)->bool) DELETE (s:A->bool))) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC IMAGE_INTER_SATURATED_GEN),6,9,8,13,15;
            ~((g:(A->bool)->bool) DELETE (s:A->bool) = {}) /\
            (!(t:A->bool).
                 (t:A->bool) IN (g:(A->bool)->bool) DELETE (s:A->bool)
                 ==> (t:A->bool) SUBSET (u:A->bool) /\
                     {(x:A) | (x:A) IN (u:A->bool) /\
                              (f:A->B) (x:A) IN
                              (IMAGE:(A->B)->(A->bool)->B->bool)
                              (f:A->B)
                              (t:A->bool)} SUBSET
                     (t:A->bool)) [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),6,9,8,13;
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
            ((INTERS:((A->bool)->bool)->A->bool)
            ((g:(A->bool)->bool) DELETE (s:A->bool))) =
            (INTERS:((B->bool)->bool)->B->bool)
            ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
             ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
            ((g:(A->bool)->bool) DELETE (s:A->bool))) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(g = {}) /\\\\\\n     (!t. t IN g ==> t SUBSET u /\\\\ {x | x IN u /\\\\ f(x) IN IMAGE f t} SUBSET t)\\n     ==> IMAGE f (INTERS g) = INTERS (IMAGE (IMAGE f) g)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_ (ONCE_REWRITE_TAC [EXTENSION])\n                     (REWRITE_TAC [INTERS_IMAGE; IN_INTERS; IN_IMAGE]))\n                  (REWRITE_TAC\n                     [LEFT_IMP_EXISTS_THM; IN_ELIM_THM; NOT_IN_EMPTY]))\n               (ONCE_REWRITE_TAC [SWAP_FORALL_THM]))\n            (REWRITE_TAC [IMP_CONJ; FORALL_UNWIND_THM2])) (SET_TAC []))) in\nMATCH_MP_TAC lemma"),6,9,8,13,17;
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
            ((s:A->bool) INTER
             (INTERS:((A->bool)->bool)->A->bool)
             ((g:(A->bool)->bool) DELETE (s:A->bool))) =
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) INTER
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
            ((INTERS:((A->bool)->bool)->A->bool)
            ((g:(A->bool)->bool) DELETE (s:A->bool))) /\
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
            ((INTERS:((A->bool)->bool)->A->bool)
            ((g:(A->bool)->bool) DELETE (s:A->bool))) =
            (INTERS:((B->bool)->bool)->B->bool)
            ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
             ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
            ((g:(A->bool)->bool) DELETE (s:A->bool))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,9,8,13,16,18;
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
            ((s:A->bool) INTER
             (INTERS:((A->bool)->bool)->A->bool)
             ((g:(A->bool)->bool) DELETE (s:A->bool))) =
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) INTER
            (INTERS:((B->bool)->bool)->B->bool)
            ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
             ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
            ((g:(A->bool)->bool) DELETE (s:A->bool))) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "IMAGE f (s INTER t) = IMAGE f s INTER IMAGE f t /\\\n    IMAGE f t = u ==> IMAGE f (s INTER t) = IMAGE f s INTER u"))),6,9,8,13,19;
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
            ((INTERS:((A->bool)->bool)->A->bool)
            ((s:A->bool) INSERT
             ((g:(A->bool)->bool) DELETE (s:A->bool)))) =
            (INTERS:((B->bool)->bool)->B->bool)
            ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) INSERT
             (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
             ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
             ((g:(A->bool)->bool) DELETE (s:A->bool))) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IMAGE_CLAUSES; INTERS_INSERT]),6,9,8,13,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IMAGE_CLAUSES; INTERS_0; INTERS_1]),6,9,8,13,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "g DELETE (s:A->bool) = {}")),6,9,8,10,12;
        (s:A->bool) SUBSET (u:A->bool) /\
        (!(t:A->bool).
             (t:A->bool) IN (g:(A->bool)->bool) DELETE (s:A->bool)
             ==> (t:A->bool) SUBSET (u:A->bool))
        ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
            ((INTERS:((A->bool)->bool)->A->bool)
            ((s:A->bool) INSERT
             ((g:(A->bool)->bool) DELETE (s:A->bool)))) =
            (INTERS:((B->bool)->bool)->B->bool)
            ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
             ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
            ((s:A->bool) INSERT
             ((g:(A->bool)->bool) DELETE (s:A->bool)))) [22]
          by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
        ~((s:A->bool) INSERT ((g:(A->bool)->bool) DELETE (s:A->bool)) =
          {}) /\
        (!(t:A->bool).
             (t:A->bool) IN
             (s:A->bool) INSERT
             ((g:(A->bool)->bool) DELETE (s:A->bool))
             ==> (t:A->bool) SUBSET (u:A->bool))
        ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
            ((INTERS:((A->bool)->bool)->A->bool)
            ((s:A->bool) INSERT
             ((g:(A->bool)->bool) DELETE (s:A->bool)))) =
            (INTERS:((B->bool)->bool)->B->bool)
            ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
             ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
            ((s:A->bool) INSERT
             ((g:(A->bool)->bool) DELETE (s:A->bool)))) [23]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORALL_IN_INSERT; NOT_INSERT_EMPTY]),6,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN s ==> s = x INSERT (s DELETE x)"))))),4,6,23;
      (~((g:(A->bool)->bool) = {}) /\
       (!(t:A->bool).
            (t:A->bool) IN (g:(A->bool)->bool)
            ==> (t:A->bool) SUBSET (u:A->bool))) /\
      (!(t:A->bool).
           (t:A->bool) IN (g:(A->bool)->bool) DELETE (s:A->bool)
           ==> {(x:A) | (x:A) IN (u:A->bool) /\
                        (f:A->B) (x:A) IN
                        (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                        (t:A->bool)} SUBSET
               (t:A->bool))
      ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
          ((INTERS:((A->bool)->bool)->A->bool) (g:(A->bool)->bool)) =
          (INTERS:((B->bool)->bool)->B->bool)
          ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
           ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
          (g:(A->bool)->bool)) [24]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),4,5;
      ~((g:(A->bool)->bool) = {}) /\
      (!(t:A->bool).
           (t:A->bool) IN (g:(A->bool)->bool)
           ==> (t:A->bool) SUBSET (u:A->bool)) /\
      (!(t:A->bool).
           (t:A->bool) IN (g:(A->bool)->bool) DELETE (s:A->bool)
           ==> {(x:A) | (x:A) IN (u:A->bool) /\
                        (f:A->B) (x:A) IN
                        (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                        (t:A->bool)} SUBSET
               (t:A->bool))
      ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
          ((INTERS:((A->bool)->bool)->A->bool) (g:(A->bool)->bool)) =
          (INTERS:((B->bool)->bool)->B->bool)
          ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
           ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
          (g:(A->bool)->bool)) [25]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJ_ASSOC]),4,24;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SET_RULE (parse_term "~(s IN g) ==> g DELETE s = g")]),4,25;
    ~((s:A->bool) IN (g:(A->bool)->bool))
    ==> ~((g:(A->bool)->bool) = {}) /\
        (!(t:A->bool).
             (t:A->bool) IN (g:(A->bool)->bool)
             ==> (t:A->bool) SUBSET (u:A->bool)) /\
        (!(t:A->bool).
             (t:A->bool) IN (g:(A->bool)->bool) DELETE (s:A->bool)
             ==> {(x:A) | (x:A) IN (u:A->bool) /\
                          (f:A->B) (x:A) IN
                          (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                          (t:A->bool)} SUBSET
                 (t:A->bool))
    ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
        ((INTERS:((A->bool)->bool)->A->bool) (g:(A->bool)->bool)) =
        (INTERS:((B->bool)->bool)->B->bool)
        ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
         ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
        (g:(A->bool)->bool)) [26]
    proof
      assume ~((s:A->bool) IN (g:(A->bool)->bool)) [27];
      ~((g:(A->bool)->bool) = {}) /\
      (!(t:A->bool).
           (t:A->bool) IN (g:(A->bool)->bool)
           ==> (t:A->bool) SUBSET (u:A->bool)) /\
      (!(t:A->bool).
           (t:A->bool) IN (g:(A->bool)->bool)
           ==> {(x:A) | (x:A) IN (u:A->bool) /\
                        (f:A->B) (x:A) IN
                        (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                        (t:A->bool)} SUBSET
               (t:A->bool))
      ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
          ((INTERS:((A->bool)->bool)->A->bool) (g:(A->bool)->bool)) =
          (INTERS:((B->bool)->bool)->B->bool)
          ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
           ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B))
          (g:(A->bool)->bool)) [28]
        by MIZ3_HOL_CONTEXT [""] (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"~(g = {}) /\\\\\\n     (!t. t IN g ==> t SUBSET u /\\\\ {x | x IN u /\\\\ f(x) IN IMAGE f t} SUBSET t)\\n     ==> IMAGE f (INTERS g) = INTERS (IMAGE (IMAGE f) g)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_ (ONCE_REWRITE_TAC [EXTENSION])\n                     (REWRITE_TAC [INTERS_IMAGE; IN_INTERS; IN_IMAGE]))\n                  (REWRITE_TAC\n                     [LEFT_IMP_EXISTS_THM; IN_ELIM_THM; NOT_IN_EMPTY]))\n               (ONCE_REWRITE_TAC [SWAP_FORALL_THM]))\n            (REWRITE_TAC [IMP_CONJ; FORALL_UNWIND_THM2])) (SET_TAC []))) in\nMESON_TAC [lemma]"),27;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SET_RULE (parse_term "~(s IN g) ==> g DELETE s = g")]),27,28;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "(s:A->bool) IN g")),3,26;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let IMAGE_INTER_SATURATED = Miz3_inline.prove
 (`!f:A->B s t.
        {x | f(x) IN IMAGE f s} SUBSET s \/ {x | f(x) IN IMAGE f t} SUBSET t
         ==> IMAGE f (s INTER t) = IMAGE f s INTER IMAGE f t`,
  ("@binding:sets.ml:1241:4:IMAGE_INTER_SATURATED:0", {miz|!(f:A->B) s t. ({x | f x IN IMAGE f s} SUBSET s \/ {x | f x IN IMAGE f t} SUBSET t
==> IMAGE f (s INTER t) = IMAGE f s INTER IMAGE f t) by SET_TAC [];
|miz}));;

let IMAGE_INTERS_SATURATED = Miz3_inline.prove
 (`!f:A->B g s.
        ~(g = {}) /\ (!t. t IN g DELETE s ==> {x | f(x) IN IMAGE f t} SUBSET t)
        ==> IMAGE f (INTERS g) = INTERS (IMAGE (IMAGE f) g)`,
  ("@binding:sets.ml:1247:4:IMAGE_INTERS_SATURATED:0", {miz|!(f:A->B) g s. (~(g = {}) /\
(forall t. t IN g DELETE s ==> {x | f x IN IMAGE f t} SUBSET t)
==> IMAGE f (INTERS g) = INTERS (IMAGE (IMAGE f) g))
proof
  let f be A->B;
  let g be (A->bool)->bool;
  let s be A->bool;
  assume ~(g = {}) /\
  (forall t. t IN g DELETE s ==> {x | f x IN IMAGE f t} SUBSET t) [hyp];
  exists s u.
      ~(g = {}) /\
      (forall t. t IN g ==> t SUBSET u) /\
      (forall t.
           t IN g DELETE s ==> {x | x IN u /\ f x IN IMAGE f t} SUBSET t) [sufficient] by (MAP_EVERY EXISTS_TAC [`s:A->bool`; `(:A)`] THEN ASM_REWRITE_TAC [IN_UNIV; SUBSET_UNIV]), hyp;
qed by MATCH_MP_TAC IMAGE_INTERS_SATURATED_GEN, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Stronger form of induction is sometimes handy.                            *)
(* ------------------------------------------------------------------------- *)

let FINITE_INDUCT_STRONG = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        P {} /\ (!x s. P s /\ ~(x IN s) /\ FINITE s ==> P(x INSERT s))
        ==> !s. FINITE s ==> P s`,
  ("@binding:sets.ml:1259:4:FINITE_INDUCT_STRONG:0", {miz|!(P:(A->bool)->bool). (P {} /\ (forall x s. P s /\ ~(x IN s) /\ FINITE s ==> P (x INSERT s))
==> (forall s. FINITE s ==> P s))
proof
  let P be (A->bool)->bool;
  assume P {} /\ (forall x s. P s /\ ~(x IN s) /\ FINITE s ==> P (x INSERT s)) [hyp];
  P {} [part] by MESON_TAC, hyp;
  forall x s. P s /\ ~(x IN s) /\ FINITE s ==> P (x INSERT s) [part2] by MESON_TAC, hyp;
  forall s. FINITE s ==> FINITE s /\ P s [first]
  proof
    ((FINITE :(A->bool)->bool) {} /\ P {}) /\
    (forall x s.
         (FINITE :(A->bool)->bool) s /\ P s
         ==> (FINITE :(A->bool)->bool) (x INSERT s) /\ P (x INSERT s)) [sufficient]
    proof
      forall x s. FINITE s /\ P s ==> P (x INSERT s) [sufficient2]
      proof
        let x be A;
        let s be A->bool;
        assume FINITE s /\ P s [hyp2];
        FINITE s [part3] by MESON_TAC, hyp2;
        P s [part4] by MESON_TAC, hyp2;
        cases;
        suppose x IN s [case_hyp];
          x INSERT s = s [sufficient3] by SET_TAC, case_hyp;
        qed by SUBGOAL_THEN `x:A INSERT s = s` (fun th -> ASM_REWRITE_TAC [th]), part, part2, part3, part4, case_hyp, sufficient3;
        suppose ~(x IN s) [case_hyp2];
        qed by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), part, part2, part3, part4, case_hyp2;
      end;
    qed by ASM_SIMP_TAC [FINITE_RULES], part, part2, sufficient2;
  qed by MATCH_MP_TAC FINITE_INDUCT, sufficient;
  (forall s. FINITE s ==> FINITE s /\ P s)
  ==> (forall s. FINITE s ==> P s) [second] by MESON_TAC [], part, part2;
qed by SUBGOAL_THEN `!s:A->bool. FINITE s ==> FINITE s /\ P s` MP_TAC, part, part2, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful general properties of functions.                                   *)
(* ------------------------------------------------------------------------- *)

let INJECTIVE_ON_ALT = Miz3_inline.prove
 (`!P f:A->B.
        (!x y. P x /\ P y /\ f x = f y ==> x = y) <=>
        (!x y. P x /\ P y ==> (f x = f y <=> x = y))`,
  ("@binding:sets.ml:1276:4:INJECTIVE_ON_ALT:0", {miz|!P (f:A->B). ((forall x y. P x /\ P y /\ f x = f y ==> x = y) <=>
(forall x y. P x /\ P y ==> (f x = f y <=> x = y))) by MESON_TAC [];
|miz}));;

let INJECTIVE_ALT = Miz3_inline.prove
 (`!f:A->B. (!x y. f x = f y ==> x = y) <=> (!x y. f x = f y <=> x = y)`,
  ("@binding:sets.ml:1282:4:INJECTIVE_ALT:0", {miz|!(f:A->B). ((forall x y. f x = f y ==> x = y) <=> (forall x y. f x = f y <=> x = y)) by MESON_TAC [];
|miz}));;

let SURJECTIVE_ON_RIGHT_INVERSE = Miz3_inline.prove
 (`!(f:A->B) t.
        (!y. y IN t ==> ?x. x IN s /\ (f(x) = y)) <=>
        (?g. !y. y IN t ==> g(y) IN s /\ (f(g(y)) = y))`,
  ("@binding:sets.ml:1286:4:SURJECTIVE_ON_RIGHT_INVERSE:0", {miz|parameter s be A->bool;
!(f:A->B) t. ((forall y. y IN t ==> (exists x. x IN s /\ f x = y)) <=>
(exists g. forall y. y IN t ==> g y IN s /\ f (g y) = y)) by REWRITE_TAC [RIGHT_IMP_EXISTS_THM; SKOLEM_THM];
|miz}));;

let INJECTIVE_ON_LEFT_INVERSE = Miz3_inline.prove
 (`!(f:A->B) s. (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)) <=>
         (?g. !x. x IN s ==> (g(f(x)) = x))`,
  ("@binding:sets.ml:1292:4:INJECTIVE_ON_LEFT_INVERSE:0", {miz|!(f:A->B) (s:A->bool).
    (!(x:A) (y:A).
         (x:A) IN (s:A->bool) /\
         (y:A) IN (s:A->bool) /\
         (f:A->B) (x:A) = (f:A->B) (y:A)
         ==> (x:A) = (y:A)) =
    (?(g:B->A).
         !(x:A).
             (x:A) IN (s:A->bool) ==> (g:B->A) ((f:A->B) (x:A)) = (x:A)) [1]
proof
  !(f:A->B) (s:A->bool).
      (!(x:A) (y:A).
           (x:A) IN (s:A->bool) /\
           (y:A) IN (s:A->bool) /\
           (f:A->B) (x:A) = (f:A->B) (y:A)
           ==> (x:A) = (y:A)) =
      (!(y:B).
           ?(g:A).
               !(x:A).
                   (x:A) IN (s:A->bool) /\ (y:B) = (f:A->B) (x:A)
                   ==> (g:A) = (x:A)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  MESON []\n    (parse_term\n       \"(!x. x IN s ==> (g(f(x)) = x)) <=>\\n    (!y x. x IN s /\\\\ (y = (f:A->B) x) ==> (g y = x))\") in\nREWRITE_TAC [lemma; GSYM SKOLEM_THM]"),2;
|miz}));;

let BIJECTIVE_ON_LEFT_RIGHT_INVERSE = Miz3_inline.prove
 (`!(f:A->B) s t.
        (!x. x IN s ==> f(x) IN t)
        ==> ((!x y. x IN s /\ y IN s /\ f(x) = f(y) ==> x = y) /\
             (!y. y IN t ==> ?x. x IN s /\ f x = y) <=>
            ?g. (!y. y IN t ==> g(y) IN s) /\
                (!y. y IN t ==> (f(g(y)) = y)) /\
                (!x. x IN s ==> (g(f(x)) = x)))`,
  ("@binding:sets.ml:1300:4:BIJECTIVE_ON_LEFT_RIGHT_INVERSE:0", {miz|!(f:A->B) s t. ((forall x. x IN s ==> f x IN t)
==> ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
     (forall y. y IN t ==> (exists x. x IN s /\ f x = y)) <=>
     (exists g.
          (forall y. y IN t ==> g y IN s) /\
          (forall y. y IN t ==> f (g y) = y) /\
          (forall x. x IN s ==> g (f x) = x))))
proof
  let f be A->B;
  let s be A->bool;
  let t be B->bool;
  assume forall x. x IN s ==> f x IN t [hyp];
  (exists g. forall x. x IN s ==> g (f x) = x) /\
  (exists g. forall y. y IN t ==> g y IN s /\ f (g y) = y) <=>
  (exists g.
       (forall y. y IN t ==> g y IN s) /\
       (forall y. y IN t ==> f (g y) = y) /\
       (forall x. x IN s ==> g (f x) = x)) [sufficient]
  proof
    (exists g.
         (exists g. forall x. x IN s ==> g (f x) = x) /\
         (forall y. y IN t ==> g y IN s /\ f (g y) = y)) <=>
    (exists g.
         (forall y. y IN t ==> g y IN s) /\
         (forall y. y IN t ==> f (g y) = y) /\
         (forall x. x IN s ==> g (f x) = x)) [sufficient2]
    proof
      (\g.
           (exists g. forall x. x IN s ==> g (f x) = x) /\
           (forall y. y IN t ==> g y IN s /\ f (g y) = y)) =
      (\g.
           (forall y. y IN t ==> g y IN s) /\
           (forall y. y IN t ==> f (g y) = y) /\
           (forall x. x IN s ==> g (f x) = x)) [sufficient3]
      proof
        now [sufficient4]
          let g be B->A;
          thus (exists g. forall x. x IN s ==> g (f x) = x) /\
          (forall y. y IN t ==> g y IN s /\ f (g y) = y) <=>
          (forall y. y IN t ==> g y IN s) /\
          (forall y. y IN t ==> f (g y) = y) /\
          (forall x. x IN s ==> g (f x) = x)
          proof
            (exists g. forall x. x IN s ==> g (f x) = x) /\
            (forall y. y IN t ==> g y IN s /\ f (g y) = y)
            ==> (forall y. y IN t ==> g y IN s) /\
                (forall y. y IN t ==> f (g y) = y) /\
                (forall x. x IN s ==> g (f x) = x) [forward] by ASM_MESON_TAC [], hyp;
            (forall y. y IN t ==> g y IN s) /\
            (forall y. y IN t ==> f (g y) = y) /\
            (forall x. x IN s ==> g (f x) = x)
            ==> (exists g. forall x. x IN s ==> g (f x) = x) /\
                (forall y. y IN t ==> g y IN s /\ f (g y) = y) [backward] by ASM_MESON_TAC [], hyp;
          qed by EQ_TAC, forward, backward;
        end;
      qed by ABS_TAC, hyp, sufficient4;
    qed by AP_TERM_TAC, sufficient3;
  qed by REWRITE_TAC [RIGHT_AND_EXISTS_THM], sufficient2;
qed by REWRITE_TAC [INJECTIVE_ON_LEFT_INVERSE; SURJECTIVE_ON_RIGHT_INVERSE], sufficient;
|miz}));;

let SURJECTIVE_RIGHT_INVERSE = Miz3_inline.prove
 (`!f:A->B. (!y. ?x. f(x) = y) <=> (?g. !y. f(g(y)) = y)`,
  ("@binding:sets.ml:1313:4:SURJECTIVE_RIGHT_INVERSE:0", {miz|!(f:A->B). ((forall y. exists x. f x = y) <=> (exists g. forall y. f (g y) = y)) by MESON_TAC [SURJECTIVE_ON_RIGHT_INVERSE; IN_UNIV];
|miz}));;

let INJECTIVE_LEFT_INVERSE = Miz3_inline.prove
 (`!f:A->B. (!x y. f x = f y ==> x = y) <=> (?g. !x. g(f(x)) = x)`,
  ("@binding:sets.ml:1317:4:INJECTIVE_LEFT_INVERSE:0", {miz|!(f:A->B).
    (!(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A) ==> (x:A) = (y:A)) =
    (?(g:B->A). !(x:A). (g:B->A) ((f:A->B) (x:A)) = (x:A)) [1] by exec_tactic "let th =\n  REWRITE_RULE [IN_UNIV]\n    (ISPECL [parse_term \"f:A->B\"; parse_term \"UNIV:A->bool\"]\n       INJECTIVE_ON_LEFT_INVERSE) in\nREWRITE_TAC [th]";
|miz}));;

let BIJECTIVE_LEFT_RIGHT_INVERSE = Miz3_inline.prove
 (`!f:A->B.
       (!x y. f(x) = f(y) ==> x = y) /\ (!y. ?x. f x = y) <=>
       ?g. (!y. f(g(y)) = y) /\ (!x. g(f(x)) = x)`,
  ("@binding:sets.ml:1323:4:BIJECTIVE_LEFT_RIGHT_INVERSE:0", {miz|!(f:A->B). ((forall x y. f x = f y ==> x = y) /\ (forall y. exists x. f x = y) <=>
(exists g. (forall y. f (g y) = y) /\ (forall x. g (f x) = x)))
proof
  let f be A->B;
  ((forall x. x IN (:A) ==> f x IN (:B))
   ==> ((forall x y. x IN (:A) /\ y IN (:A) /\ f x = f y ==> x = y) /\
        (forall y. y IN (:B) ==> (exists x. x IN (:A) /\ f x = y)) <=>
        (exists g.
             (forall y. y IN (:B) ==> g y IN (:A)) /\
             (forall y. y IN (:B) ==> f (g y) = y) /\
             (forall x. x IN (:A) ==> g (f x) = x))))
  ==> ((forall x y. f x = f y ==> x = y) /\ (forall y. exists x. f x = y) <=>
       (exists g. (forall y. f (g y) = y) /\ (forall x. g (f x) = x))) [sufficient] by REWRITE_TAC [IN_UNIV];
qed by MP_TAC
  (ISPECL [`f:A->B`; `(:A)`; `(:B)`]
     BIJECTIVE_ON_LEFT_RIGHT_INVERSE), sufficient;
|miz}));;

let FUNCTION_FACTORS_LEFT_GEN = Miz3_inline.prove
 (`!P (f:A->B) (g:A->C).
        (!x y. P x /\ P y /\ g x = g y ==> f x = f y) <=>
        (?h. !x. P x ==> f(x) = h(g x))`,
  ("@binding:sets.ml:1331:4:FUNCTION_FACTORS_LEFT_GEN:0", {miz|!P (f:A->B) (g:A->C). ((forall x y. P x /\ P y /\ g x = g y ==> f x = f y) <=>
(exists h. forall x. P x ==> f x = h (g x)))
proof
  forall P (f :A->B) (g :A->C).
      (forall x y y'.
           (P x /\ P y' /\ (g :A->C) x = (g :A->C) y') /\ y = y'
           ==> (f :A->B) x = (f :A->B) y) <=>
      (exists h.
           forall y x. P x /\ y = (g :A->C) x ==> (f :A->B) x = h y) [sufficient] by (REWRITE_TAC [GSYM SKOLEM_THM] THEN MESON_TAC []);
qed by ONCE_REWRITE_TAC
  [MESON []
     `(!x. P x ==> f(x) = g(k x)) <=> (!y x. P x /\ y = k x ==> f x = g y)`], sufficient;
|miz}));;

let FUNCTION_FACTORS_LEFT = Miz3_inline.prove
 (`!(f:A->B) (g:A->C). (!x y. g x = g y ==> f x = f y) <=> ?h. f = h o g`,
  ("@binding:sets.ml:1339:4:FUNCTION_FACTORS_LEFT:0", {miz|!(f:A->B) (g:A->C). ((forall x y. g x = g y ==> f x = f y) <=> (exists h. f = h o g)) by REWRITE_TAC
  [FUN_EQ_THM;
  o_THM;
  GSYM
    (REWRITE_RULE [] (ISPEC `\x. T` FUNCTION_FACTORS_LEFT_GEN))];
|miz}));;

let FUNCTION_FACTORS_RIGHT_GEN = Miz3_inline.prove
 (`!P (f:A->C) (g:B->C).
        (!x. P x ==> ?y. g(y) = f(x)) <=>
        (?h. !x. P x ==> f(x) = g(h x))`,
  ("@binding:sets.ml:1344:4:FUNCTION_FACTORS_RIGHT_GEN:0", {miz|!(P:A->bool) f (g:B->C). ((forall x. P x ==> (exists y. g y = f x)) <=>
(exists h. forall x. P x ==> f x = g (h x))) by (REWRITE_TAC [GSYM SKOLEM_THM] THEN MESON_TAC []);
|miz}));;

let FUNCTION_FACTORS_RIGHT = Miz3_inline.prove
 (`!(f:A->C) (g:B->C). (!x. ?y. g(y) = f(x)) <=> ?h. f = g o h`,
  ("@binding:sets.ml:1350:4:FUNCTION_FACTORS_RIGHT:0", {miz|!(f:A->C) (g:B->C). ((forall x. exists y. g y = f x) <=> (exists h. f = g o h)) by (REWRITE_TAC [FUN_EQ_THM; o_THM; GSYM SKOLEM_THM] THEN MESON_TAC []);
|miz}));;

let SURJECTIVE_FORALL_THM = Miz3_inline.prove
 (`!f:A->B. (!y. ?x. f x = y) <=> (!P. (!x. P(f x)) <=> (!y. P y))`,
  ("@binding:sets.ml:1354:4:SURJECTIVE_FORALL_THM:0", {miz|!(f:A->B). ((forall y. exists x. f x = y) <=>
(forall P. (forall x. P (f x)) <=> (forall y. P y)))
proof
  let f be A->B;
  (forall y. exists x. f x = y)
  ==> (forall P. (forall x. P (f x)) <=> (forall y. P y)) [forward] by MESON_TAC [];
  (forall P. (forall x. P (f x)) <=> (forall y. P y))
  ==> (forall y. exists x. f x = y) [backward] by (DISCH_THEN (fun th -> ONCE_REWRITE_TAC [GSYM th]) THEN MESON_TAC []);
qed by EQ_TAC, forward, backward;
|miz}));;

let SURJECTIVE_EXISTS_THM = Miz3_inline.prove
 (`!f:A->B. (!y. ?x. f x = y) <=> (!P. (?x. P(f x)) <=> (?y. P y))`,
  ("@binding:sets.ml:1359:4:SURJECTIVE_EXISTS_THM:0", {miz|!(f:A->B). ((forall y. exists x. f x = y) <=>
(forall P. (exists x. P (f x)) <=> (exists y. P y)))
proof
  let f be A->B;
  (forall y. exists x. f x = y)
  ==> (forall P. (exists x. P (f x)) <=> (exists y. P y)) [forward] by MESON_TAC [];
  (forall P. (exists x. P (f x)) <=> (exists y. P y))
  ==> (forall y. exists x. f x = y) [backward] by (DISCH_THEN ((o) MP_TAC (SPEC `\y:B. !x:A. ~(f x = y)`)) THEN MESON_TAC []);
qed by EQ_TAC, forward, backward;
|miz}));;

let SURJECTIVE_IMAGE_THM = Miz3_inline.prove
 (`!f:A->B. (!y. ?x. f x = y) <=> (!P. IMAGE f {x | P(f x)} = {x | P x})`,
  ("@binding:sets.ml:1364:4:SURJECTIVE_IMAGE_THM:0", {miz|!(f:A->B). ((forall y. exists x. f x = y) <=>
(forall P. IMAGE f {x | P (f x)} = {x | P x}))
proof
  let f be A->B;
  (forall y. exists x. f x = y)
  ==> (forall P x. (exists x'. x = f x' /\ P (f x')) <=> P x) [forward] by MESON_TAC [];
  (forall P x. (exists x'. x = f x' /\ P (f x')) <=> P x)
  ==> (forall y. exists x. f x = y) [backward] by (DISCH_THEN ((o) MP_TAC (SPEC `\y:B. T`)) THEN MESON_TAC []);
  (forall y. exists x. f x = y) <=>
  (forall P x. (exists x'. x = f x' /\ P (f x')) <=> P x) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM], sufficient;
|miz}));;

let IMAGE_INJECTIVE_IMAGE_OF_SUBSET = Miz3_inline.prove
 (`!f:A->B s.
     ?t. t SUBSET s /\
         IMAGE f s = IMAGE f t /\
         (!x y. x IN t /\ y IN t /\ f x = f y ==> x = y)`,
  ("@binding:sets.ml:1370:4:IMAGE_INJECTIVE_IMAGE_OF_SUBSET:0", {miz|!(f:A->B) s. (exists t.
    t SUBSET s /\
    IMAGE f s = IMAGE f t /\
    (forall x y. x IN t /\ y IN t /\ f x = f y ==> x = y))
proof
  let f be A->B;
  let s be A->bool;
  exists g. forall y. y IN IMAGE f s ==> g y IN s /\ f (g y) = y [first] by (REWRITE_TAC [GSYM SURJECTIVE_ON_RIGHT_INVERSE] THEN SET_TAC []);
  now [second]
    let g be B->A;
    assume forall y. y IN IMAGE f s ==> g y IN s /\ f (g y) = y [hyp];
    thus exists t.
        t SUBSET s /\
        IMAGE f s = IMAGE f t /\
        (forall x y. x IN t /\ y IN t /\ f x = f y ==> x = y)
    proof
      take IMAGE g (IMAGE f s);
    qed by ASM SET_TAC [], hyp;
  end;
qed by SUBGOAL_THEN
  `?g. !y. y IN IMAGE (f:A->B) s ==> g(y) IN s /\ f(g(y)) = y`
  STRIP_ASSUME_TAC, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic combining theorems for finite sets.                                 *)
(* ------------------------------------------------------------------------- *)

let FINITE_EMPTY = Miz3_inline.prove
 (`FINITE ({}:A->bool)`,
  ("@binding:sets.ml:1386:4:FINITE_EMPTY:0", {miz|(FINITE :(A->bool)->bool) {} by REWRITE_TAC [FINITE_RULES];
|miz}));;

let FINITE_SUBSET = Miz3_inline.prove
 (`!(s:A->bool) t. FINITE t /\ s SUBSET t ==> FINITE s`,
  ("@binding:sets.ml:1390:4:FINITE_SUBSET:0", {miz|!(s:A->bool) t. (FINITE t /\ s SUBSET t ==> FINITE s)
proof
  forall (t :A->bool) s.
      FINITE (t :A->bool) /\ s SUBSET (t :A->bool) ==> FINITE s [sufficient]
  proof
    forall (t :A->bool) s.
        FINITE (t :A->bool) ==> s SUBSET (t :A->bool) ==> FINITE s [sufficient2]
    proof
      forall (t :A->bool).
          FINITE (t :A->bool)
          ==> (forall s. s SUBSET (t :A->bool) ==> FINITE s) [sufficient3]
      proof
        (forall (s :A->bool). (s :A->bool) SUBSET {} ==> FINITE (s :A->bool)) /\
        (forall x (s :A->bool).
             (forall s'. s' SUBSET (s :A->bool) ==> FINITE s')
             ==> (forall s'. s' SUBSET x INSERT (s :A->bool) ==> FINITE s')) [sufficient4]
        proof
          thus forall (s :A->bool). (s :A->bool) SUBSET {} ==> FINITE (s :A->bool) by MESON_TAC [SUBSET_EMPTY; FINITE_RULES];
          thus forall x s.
              (forall (s' :A->bool).
                   (s' :A->bool) SUBSET s ==> FINITE (s' :A->bool))
              ==> (forall (s' :A->bool).
                       (s' :A->bool) SUBSET x INSERT s ==> FINITE (s' :A->bool))
          proof
            let x be A;
            now [sufficient5]
              let u be A->bool;
              thus (forall s'. s' SUBSET u ==> FINITE s')
              ==> (forall s'. s' SUBSET x INSERT u ==> FINITE s')
              proof
                assume forall s'. s' SUBSET u ==> FINITE s' [hyp];
                now [sufficient6]
                  let t be A->bool;
                  thus t SUBSET x INSERT u ==> FINITE t
                  proof
                    assume t SUBSET x INSERT u [hyp2];
                    FINITE (x INSERT (t DELETE x)) [fact]
                    proof
                      t DELETE x SUBSET u [sufficient10] by SET_TAC, hyp2;
                      FINITE (t DELETE x) [sufficient9] by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, sufficient10;
                    qed by MATCH_MP_TAC (CONJUNCT2 FINITE_RULES), sufficient9;
                    cases;
                    suppose x IN t [case_hyp];
                      x INSERT (t DELETE x) = t [first] by SET_TAC, case_hyp;
                      now [second]
                        assume FINITE t [hyp3];
                        thus FINITE t by ASM_REWRITE_TAC [], hyp3;
                      end;
                    qed by SUBGOAL_THEN `x:A INSERT (t DELETE x) = t` SUBST_ALL_TAC, hyp, hyp2, fact, case_hyp, first, second;
                    suppose ~(x IN t) [case_hyp2];
                      t SUBSET x INSERT u ==> t SUBSET u [sufficient8] by SET_TAC, case_hyp2;
                      t SUBSET u [sufficient7] by MATCH_MP_TAC, sufficient8, hyp2;
                    qed by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, fact, case_hyp2, sufficient7;
                  end;
                end;
              qed by X_GEN_TAC `t:A->bool`, hyp, sufficient6;
            end;
          qed by X_GEN_TAC `u:A->bool`, sufficient5;
        end;
      qed by MATCH_MP_TAC FINITE_INDUCT, sufficient4;
    qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient3;
  qed by REWRITE_TAC [IMP_CONJ], sufficient2;
qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient;
|miz}));;

let FINITE_RESTRICT = Miz3_inline.prove
 (`!s:A->bool P. FINITE s ==> FINITE {x | x IN s /\ P x}`,
  ("@binding:sets.ml:1409:4:FINITE_RESTRICT:0", {miz|!(s:A->bool) P. (FINITE s ==> FINITE {x | x IN s /\ P x}) by MESON_TAC [SUBSET_RESTRICT; FINITE_SUBSET];
|miz}));;

let FINITE_UNION_IMP = Miz3_inline.prove
 (`!(s:A->bool) t. FINITE s /\ FINITE t ==> FINITE (s UNION t)`,
  ("@binding:sets.ml:1413:4:FINITE_UNION_IMP:0", {miz|!(s:A->bool) t. (FINITE s /\ FINITE t ==> FINITE (s UNION t))
proof
  forall (x :A) s t. (x :A) INSERT s UNION t = (x :A) INSERT (s UNION t) [first] by SET_TAC [];
  forall x s.
      (forall (t :A->bool).
           FINITE (t :A->bool) ==> FINITE (s UNION (t :A->bool)))
      ==> (forall (t :A->bool).
               FINITE (t :A->bool)
               ==> FINITE (x INSERT (s UNION (t :A->bool)))) [second] by MESON_TAC [FINITE_RULES];
  forall x s.
      (forall (t :A->bool).
           FINITE (t :A->bool) ==> FINITE (s UNION (t :A->bool)))
      ==> (forall (t :A->bool).
               FINITE (t :A->bool)
               ==> FINITE (x INSERT s UNION (t :A->bool))) [sufficient4] by SUBGOAL_THEN
    `!x s t. (x:A INSERT s) UNION t = x INSERT (s UNION t)`
    (fun th -> REWRITE_TAC [th]), first, second;
  (forall (t :A->bool).
       FINITE (t :A->bool) ==> FINITE ({} UNION (t :A->bool))) /\
  (forall x s.
       (forall (t :A->bool).
            FINITE (t :A->bool) ==> FINITE (s UNION (t :A->bool)))
       ==> (forall (t :A->bool).
                FINITE (t :A->bool)
                ==> FINITE (x INSERT s UNION (t :A->bool)))) [sufficient3] by REWRITE_TAC [UNION_EMPTY], sufficient4;
  forall (s :A->bool).
      FINITE (s :A->bool)
      ==> (forall t. FINITE t ==> FINITE ((s :A->bool) UNION t)) [sufficient2] by MATCH_MP_TAC FINITE_INDUCT, sufficient3;
  forall (s :A->bool) t.
      FINITE (s :A->bool) ==> FINITE t ==> FINITE ((s :A->bool) UNION t) [sufficient] by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let FINITE_UNION = Miz3_inline.prove
 (`!(s:A->bool) t. FINITE(s UNION t) <=> FINITE(s) /\ FINITE(t)`,
  ("@binding:sets.ml:1422:4:FINITE_UNION:0", {miz|!(s:A->bool) t. (FINITE (s UNION t) <=> FINITE s /\ FINITE t)
proof
  let s t be A->bool;
  FINITE (s UNION t) ==> FINITE s /\ FINITE t [forward]
  proof
    now [first]
      assume FINITE (s UNION t) [hyp];
      thus FINITE s
      proof
        exists t. FINITE t /\ s SUBSET t [sufficient]
        proof
          take s UNION t;
        qed by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp;
      qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
    end;
    now [second]
      assume FINITE (s UNION t) [hyp2];
      thus FINITE t
      proof
        exists t'. FINITE t' /\ t SUBSET t' [sufficient2]
        proof
          take s UNION t;
        qed by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp2;
      qed by MATCH_MP_TAC FINITE_SUBSET, sufficient2;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  FINITE s /\ FINITE t ==> FINITE (s UNION t) [backward] by MATCH_ACCEPT_TAC FINITE_UNION_IMP;
qed by EQ_TAC, forward, backward;
|miz}));;

let FINITE_INTER = Miz3_inline.prove
 (`!(s:A->bool) t. FINITE s \/ FINITE t ==> FINITE (s INTER t)`,
  ("@binding:sets.ml:1429:4:FINITE_INTER:0", {miz|!(s:A->bool) t. (FINITE s \/ FINITE t ==> FINITE (s INTER t)) by MESON_TAC [INTER_SUBSET; FINITE_SUBSET];
|miz}));;

let FINITE_INSERT = Miz3_inline.prove
 (`!(s:A->bool) x. FINITE (x INSERT s) <=> FINITE s`,
  ("@binding:sets.ml:1433:4:FINITE_INSERT:0", {miz|!(s:A->bool) x. (FINITE (x INSERT s) <=> FINITE s)
proof
  let s be A->bool;
  let x be A;
  now [forward]
    assume FINITE (x INSERT s) [hyp];
    thus FINITE s
    proof
      exists t. FINITE t /\ s SUBSET t [sufficient]
      proof
        take x INSERT s;
      qed by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp;
    qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
  end;
  now [backward]
    assume FINITE s [hyp2];
    thus FINITE (x INSERT s) by MATCH_MP_TAC (CONJUNCT2 FINITE_RULES), hyp2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let FINITE_SING = Miz3_inline.prove
 (`!a:A. FINITE {a}`,
  ("@binding:sets.ml:1441:4:FINITE_SING:0", {miz|!(a:A). (FINITE {a}) by REWRITE_TAC [FINITE_INSERT; FINITE_RULES];
|miz}));;

let FINITE_DELETE_IMP = Miz3_inline.prove
 (`!(s:A->bool) x. FINITE s ==> FINITE (s DELETE x)`,
  ("@binding:sets.ml:1445:4:FINITE_DELETE_IMP:0", {miz|!(s:A->bool) x. (FINITE s ==> FINITE (s DELETE x))
proof
  let s be A->bool;
  let x be A;
  assume FINITE s [hyp];
  exists t. FINITE t /\ s DELETE x SUBSET t [sufficient] by ASM SET_TAC [], hyp;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let FINITE_DELETE = Miz3_inline.prove
 (`!(s:A->bool) x. FINITE (s DELETE x) <=> FINITE s`,
  ("@binding:sets.ml:1450:4:FINITE_DELETE:0", {miz|!(s:A->bool) x. (FINITE (s DELETE x) <=> FINITE s)
proof
  let s be A->bool;
  let x be A;
  FINITE (s DELETE x) ==> FINITE s [forward]
  proof
    cases;
    suppose x IN s [case_hyp];
      s = x INSERT (s DELETE x) [first] by SET_TAC, case_hyp;
      FINITE (s DELETE x) ==> FINITE (x INSERT (s DELETE x)) [second] by REWRITE_TAC [FINITE_INSERT];
    qed by SUBGOAL_THEN `s = x INSERT (s DELETE x:A)`
      (fun th -> GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [th]), case_hyp, first, second;
    suppose ~(x IN s) [case_hyp2];
      s DELETE x = s [sufficient] by SET_TAC, case_hyp2;
    qed by SUBGOAL_THEN `s DELETE x:A = s` (fun th -> REWRITE_TAC [th]), case_hyp2, sufficient;
  end;
  FINITE s ==> FINITE (s DELETE x) [backward] by REWRITE_TAC [FINITE_DELETE_IMP];
qed by EQ_TAC, forward, backward;
|miz}));;

let FINITE_FINITE_UNIONS = Miz3_inline.prove
 (`!s:(A->bool)->bool.
        FINITE(s) ==> (FINITE(UNIONS s) <=> (!t. t IN s ==> FINITE(t)))`,
  ("@binding:sets.ml:1460:4:FINITE_FINITE_UNIONS:0", {miz|!(s:(A->bool)->bool). (FINITE s ==> (FINITE (UNIONS s) <=> (forall t. t IN s ==> FINITE t)))
proof
  (FINITE :(A->bool)->bool) {} /\
  (forall x s.
       ((FINITE :(A->bool)->bool) (UNIONS s) <=>
        (forall t. t IN s ==> (FINITE :(A->bool)->bool) t))
       ==> ((FINITE :(A->bool)->bool) (x UNION UNIONS s) <=>
            (forall t. t = x \/ t IN s ==> (FINITE :(A->bool)->bool) t))) [sufficient2] by (REWRITE_TAC [FINITE_UNION; FINITE_RULES] THEN MESON_TAC []);
  ((FINITE :(A->bool)->bool) (UNIONS {}) <=>
   (forall t. t IN {} ==> (FINITE :(A->bool)->bool) t)) /\
  (forall x s.
       ((FINITE :(A->bool)->bool) (UNIONS s) <=>
        (forall t. t IN s ==> (FINITE :(A->bool)->bool) t))
       ==> ((FINITE :(A->bool)->bool) (UNIONS (x INSERT s)) <=>
            (forall t. t IN x INSERT s ==> (FINITE :(A->bool)->bool) t))) [sufficient] by REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; UNIONS_0; UNIONS_INSERT], sufficient2;
qed by MATCH_MP_TAC FINITE_INDUCT, sufficient;
|miz}));;

let FINITE_IMAGE_EXPAND = Miz3_inline.prove
 (`!(f:A->B) s. FINITE s ==> FINITE {y | ?x. x IN s /\ (y = f x)}`,
  ("@binding:sets.ml:1467:4:FINITE_IMAGE_EXPAND:0", {miz|!(f:A->B) s. (FINITE s ==> FINITE {y | exists x. x IN s /\ y = f x})
proof
  let f be A->B;
  FINITE {y | exists x. x IN {} /\ y = f x} /\
  (forall x s.
       FINITE {y | exists x. x IN s /\ y = f x}
       ==> FINITE {y | exists x'. x' IN x INSERT s /\ y = f x'}) [sufficient]
  proof
    forall x s.
        FINITE {y | exists x. x IN s /\ y = f x}
        ==> FINITE {y | exists x'. x' IN x INSERT s /\ y = f x'} [sufficient2]
    proof
      let x be A;
      let s be A->bool;
      {y | exists z. z IN x INSERT s /\ y = f z} =
      {y | exists z. z IN s /\ y = f z} UNION {f x} [first] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; IN_UNION; NOT_IN_EMPTY] THEN MESON_TAC []);
      FINITE {y | exists x. x IN s /\ y = f x}
      ==> FINITE ({y | exists x'. x' IN s /\ y = f x'} UNION {f x}) [second] by REWRITE_TAC [FINITE_UNION; FINITE_INSERT; FINITE_RULES];
    qed by SUBGOAL_THEN
      `{y | ?z. z IN (x INSERT s) /\ (y = (f:A->B) z)} =
                    {y | ?z. z IN s /\ (y = f z)} UNION {(f x)}`
      (fun th -> REWRITE_TAC [th]), first, second;
  qed by REWRITE_TAC [NOT_IN_EMPTY; REWRITE_RULE [] EMPTY_GSPEC; FINITE_RULES], sufficient2;
qed by MATCH_MP_TAC FINITE_INDUCT, sufficient;
|miz}));;

let FINITE_IMAGE = Miz3_inline.prove
 (`!(f:A->B) s. FINITE s ==> FINITE (IMAGE f s)`,
  ("@binding:sets.ml:1479:4:FINITE_IMAGE:0", {miz|!(f:A->B) s. (FINITE s ==> FINITE (IMAGE f s)) by REWRITE_TAC [IMAGE; FINITE_IMAGE_EXPAND];
|miz}));;

let FINITE_IMAGE_INJ_GENERAL = Miz3_inline.prove
 (`!(f:A->B) A s.
        (!x y. x IN s /\ y IN s /\ f(x) = f(y) ==> x = y) /\
        FINITE A
        ==> FINITE {x | x IN s /\ f(x) IN A}`,
  ("@binding:sets.ml:1483:4:FINITE_IMAGE_INJ_GENERAL:0", {miz|!(f:A->B) A s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ FINITE A
==> FINITE {x | x IN s /\ f x IN A})
proof
  let f be A->B;
  let A be B->bool;
  let s be A->bool;
  assume (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ FINITE A [hyp];
  forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [part] by MESON_TAC, hyp;
  FINITE A [part2] by MESON_TAC, hyp;
  (exists g. forall x. x IN s ==> g (f x) = x)
  ==> FINITE {x | x IN s /\ f x IN A} [sufficient]
  proof
    assume exists g. forall x. x IN s ==> g (f x) = x [given];
    consider g such that forall x. x IN s ==> g (f x) = x [given_fact] by MESON_TAC, given;
    exists t. FINITE t /\ {x | x IN s /\ f x IN A} SUBSET t [sufficient2]
    proof
      take IMAGE g A;
    qed by (ASM_SIMP_TAC [FINITE_IMAGE] THEN ASM SET_TAC []), part2, given_fact;
  qed by MATCH_MP_TAC FINITE_SUBSET, sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE])), part, part2, sufficient;
|miz}));;

let FINITE_FINITE_PREIMAGE_GENERAL = Miz3_inline.prove
 (`!f:A->B s t.
        FINITE t /\
        (!y. y IN t ==> FINITE {x | x IN s /\ f(x) = y})
        ==> FINITE {x | x IN s /\ f(x) IN t}`,
  ("@binding:sets.ml:1494:4:FINITE_FINITE_PREIMAGE_GENERAL:0", {miz|!(f:A->B) s t. (FINITE t /\ (forall y. y IN t ==> FINITE {x | x IN s /\ f x = y})
==> FINITE {x | x IN s /\ f x IN t})
proof
  let f be A->B;
  let s be A->bool;
  let t be B->bool;
  assume FINITE t /\ (forall y. y IN t ==> FINITE {x | x IN s /\ f x = y}) [hyp];
  {x | x IN s /\ f x IN t} =
  UNIONS (IMAGE (\a. {x | x IN s /\ f x = a}) t) [first]
  proof
    forall x.
        x IN s /\ f x IN t <=>
        (exists t'. t' IN IMAGE (\a. {x | x IN s /\ f x = a}) t /\ x IN t') [sufficient2] by (REWRITE_TAC [EXISTS_IN_IMAGE] THEN SET_TAC []), hyp;
    forall x.
        x IN {x | x IN s /\ f x IN t} <=>
        x IN UNIONS (IMAGE (\a. {x | x IN s /\ f x = a}) t) [sufficient] by REWRITE_TAC [IN_ELIM_THM; IN_UNIONS], sufficient2;
  qed by GEN_REWRITE_TAC I [EXTENSION], hyp, sufficient;
  FINITE (UNIONS (IMAGE (\a. {x | x IN s /\ f x = a}) t)) [second] by ASM_SIMP_TAC [FINITE_FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE], hyp;
qed by SUBGOAL_THEN
  `{x | x IN s /\ (f:A->B)(x) IN t} =
    UNIONS (IMAGE (\a. {x | x IN s /\ f x = a}) t)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

let FINITE_FINITE_PREIMAGE = Miz3_inline.prove
 (`!f:A->B t.
        FINITE t /\
        (!y. y IN t ==> FINITE {x | f(x) = y})
        ==> FINITE {x | f(x) IN t}`,
  ("@binding:sets.ml:1508:4:FINITE_FINITE_PREIMAGE:0", {miz|!(f:A->B) t. (FINITE t /\ (forall y. y IN t ==> FINITE {x | f x = y})
==> FINITE {x | f x IN t})
proof
  let f be A->B;
  let t be B->bool;
  (FINITE t /\ (forall y. y IN t ==> FINITE {x | x IN (:A) /\ f x = y})
   ==> FINITE {x | x IN (:A) /\ f x IN t})
  ==> FINITE t /\ (forall y. y IN t ==> FINITE {x | f x = y})
  ==> FINITE {x | f x IN t} [sufficient] by REWRITE_TAC [IN_UNIV];
qed by MP_TAC
  (ISPECL [`f:A->B`; `(:A)`; `t:B->bool`]
     FINITE_FINITE_PREIMAGE_GENERAL), sufficient;
|miz}));;

let FINITE_IMAGE_INJ_EQ = Miz3_inline.prove
 (`!(f:A->B) s.
        (!x y. x IN s /\ y IN s /\ f(x) = f(y) ==> x = y)
        ==> (FINITE(IMAGE f s) <=> FINITE s)`,
  ("@binding:sets.ml:1517:4:FINITE_IMAGE_INJ_EQ:0", {miz|!(f:A->B) s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> (FINITE (IMAGE f s) <=> FINITE s))
proof
  let f be A->B;
  let s be A->bool;
  assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp];
  FINITE (IMAGE f s) ==> FINITE s [forward]
  proof
    FINITE {x | x IN s /\ f x IN IMAGE f s} <=> FINITE s [sufficient4] by (AP_TERM_TAC THEN SET_TAC []);
    FINITE {x | x IN s /\ f x IN IMAGE f s} ==> FINITE s [sufficient3] by MATCH_MP_TAC EQ_IMP, sufficient4;
    (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
    FINITE (IMAGE f s)
    ==> FINITE s [sufficient2] by DISCH_THEN ((o) MP_TAC (MATCH_MP FINITE_IMAGE_INJ_GENERAL)), sufficient3;
    (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
    ==> FINITE (IMAGE f s)
    ==> FINITE s [sufficient] by REWRITE_TAC [IMP_IMP], sufficient2;
  qed by MATCH_MP_TAC, sufficient, hyp;
  FINITE s ==> FINITE (IMAGE f s) [backward] by ASM_SIMP_TAC [FINITE_IMAGE];
qed by EQ_TAC, forward, backward;
|miz}));;

let FINITE_IMAGE_INJ = Miz3_inline.prove
 (`!(f:A->B) A.
        (!x y. f(x) = f(y) ==> x = y) /\ FINITE A
        ==> FINITE {x | f(x) IN A}`,
  ("@binding:sets.ml:1526:4:FINITE_IMAGE_INJ:0", {miz|!(f:A->B) A. ((forall x y. f x = f y ==> x = y) /\ FINITE A ==> FINITE {x | f x IN A})
proof
  let f be A->B;
  let A be B->bool;
  ((forall x y. x IN (:A) /\ y IN (:A) /\ f x = f y ==> x = y) /\
   FINITE A
   ==> FINITE {x | x IN (:A) /\ f x IN A})
  ==> (forall x y. f x = f y ==> x = y) /\ FINITE A
  ==> FINITE {x | f x IN A} [sufficient] by REWRITE_TAC [IN_UNIV];
qed by MP_TAC
  (SPECL
     [`f:A->B`; `A:B->bool`; `UNIV:A->bool`]
     FINITE_IMAGE_INJ_GENERAL), sufficient;
|miz}));;

let FINITE_IMAGE_GEN = Miz3_inline.prove
 (`!(f:A->B) (g:A->C) s t.
        IMAGE f s SUBSET t /\ FINITE t /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y)
        ==> FINITE(IMAGE g s)`,
  ("@binding:sets.ml:1534:4:FINITE_IMAGE_GEN:0", {miz|!(f:A->B) (g:A->C) s t. (IMAGE f s SUBSET t /\
FINITE t /\
(forall x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y)
==> FINITE (IMAGE g s))
proof
  let f be A->B;
  let g be A->C;
  let s be A->bool;
  let t be B->bool;
  assume IMAGE f s SUBSET t /\
  FINITE t /\
  (forall x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y) [hyp];
  IMAGE f s SUBSET t [part] by MESON_TAC, hyp;
  FINITE t [part2] by MESON_TAC, hyp;
  forall x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y [part3] by MESON_TAC, hyp;
  (exists h. forall x. x IN s ==> g x = h (f x)) ==> FINITE (IMAGE g s) [sufficient]
  proof
    assume exists h. forall x. x IN s ==> g x = h (f x) [given];
    consider h such that forall x. x IN s ==> g x = h (f x) [given_fact] by MESON_TAC, given;
    IMAGE g s = IMAGE h (IMAGE f s) [first] by ASM SET_TAC [], part, part2, given_fact;
    FINITE (IMAGE h (IMAGE f s)) [second] by ASM_MESON_TAC [FINITE_IMAGE; FINITE_SUBSET], part, part2, given_fact;
  qed by SUBGOAL_THEN `IMAGE g s = IMAGE (h:B->C) (IMAGE (f:A->B) s)`
    SUBST1_TAC, part, part2, given_fact, first, second;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [FUNCTION_FACTORS_LEFT_GEN])), part, part2, part3, sufficient;
|miz}));;

let INFINITE_IMAGE = Miz3_inline.prove
 (`!f:A->B s.
        INFINITE s /\ (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> INFINITE (IMAGE f s)`,
  ("@binding:sets.ml:1545:4:INFINITE_IMAGE:0", {miz|!(f:A->B) s. (INFINITE s /\ (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> INFINITE (IMAGE f s))
proof
  let f be A->B;
  let s be A->bool;
  (exists g. forall x. x IN s ==> g (f x) = x)
  ==> INFINITE s
  ==> INFINITE (IMAGE f s) [sufficient]
  proof
    assume exists g. forall x. x IN s ==> g (f x) = x [given];
    consider g such that forall x. x IN s ==> g (f x) = x [given_fact] by MESON_TAC, given;
    FINITE (IMAGE f s) ==> FINITE s [sufficient2]
    proof
      assume FINITE (IMAGE f s) [hyp];
      s = IMAGE g (IMAGE f s) [first] by ASM SET_TAC [], given_fact, hyp;
      FINITE (IMAGE g (IMAGE f s)) [second] by MATCH_MP_TAC FINITE_IMAGE, hyp;
    qed by SUBGOAL_THEN `s = IMAGE (g:B->A) (IMAGE f s)` SUBST1_TAC, given_fact, hyp, first, second;
  qed by REWRITE_TAC [INFINITE; CONTRAPOS_THM], sufficient2;
qed by REWRITE_TAC [IMP_CONJ_ALT; INJECTIVE_ON_LEFT_INVERSE], sufficient;
|miz}));;

let INFINITE_IMAGE_INJ = Miz3_inline.prove
 (`!f:A->B. (!x y. (f x = f y) ==> (x = y))
            ==> !s. INFINITE s ==> INFINITE(IMAGE f s)`,
  ("@binding:sets.ml:1555:4:INFINITE_IMAGE_INJ:0", {miz|!(f:A->B). ((forall x y. f x = f y ==> x = y)
==> (forall s. INFINITE s ==> INFINITE (IMAGE f s))) by MESON_TAC [INFINITE_IMAGE];
|miz}));;

let INFINITE_NONEMPTY = Miz3_inline.prove
 (`!s:A->bool. INFINITE(s) ==> ~(s = EMPTY)`,
  ("@binding:sets.ml:1560:4:INFINITE_NONEMPTY:0", {miz|!(s:A->bool). (INFINITE s ==> ~(s = {})) by MESON_TAC [INFINITE; FINITE_RULES];
|miz}));;

let INFINITE_DIFF_FINITE = Miz3_inline.prove
 (`!s:A->bool t. INFINITE(s) /\ FINITE(t) ==> INFINITE(s DIFF t)`,
  ("@binding:sets.ml:1564:4:INFINITE_DIFF_FINITE:0", {miz|!(s:A->bool) t. (INFINITE s /\ FINITE t ==> INFINITE (s DIFF t))
proof
  let s t be A->bool;
  FINITE t /\ ~INFINITE (s DIFF t) ==> ~INFINITE s [sufficient]
  proof
    FINITE t /\ FINITE (s DIFF t) ==> FINITE s [sufficient2]
    proof
      assume FINITE t /\ FINITE (s DIFF t) [hyp];
      exists t. FINITE t /\ s SUBSET t [sufficient3]
      proof
        take t UNION s DIFF t;
      qed by (ASM_REWRITE_TAC [FINITE_UNION] THEN SET_TAC []), hyp;
    qed by MATCH_MP_TAC FINITE_SUBSET, sufficient3;
  qed by REWRITE_TAC [INFINITE], sufficient2;
qed by MATCH_MP_TAC (TAUT `(b /\ ~c ==> ~a) ==> a /\ b ==> c`), sufficient;
|miz}));;

let SUBSET_IMAGE_INJ = Miz3_inline.prove
 (`!f:A->B s t.
        s SUBSET (IMAGE f t) <=>
        ?u. u SUBSET t /\
            (!x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) /\
            s = IMAGE f u`,
  ("@binding:sets.ml:1573:4:SUBSET_IMAGE_INJ:0", {miz|!(f:A->B) s t. (s SUBSET IMAGE f t <=>
(exists u.
     u SUBSET t /\
     (forall x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) /\
     s = IMAGE f u))
proof
  let f be A->B;
  let s be B->bool;
  let t be A->bool;
  s SUBSET IMAGE f t
  ==> (exists u.
           u SUBSET t /\
           (forall x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) /\
           s = IMAGE f u) [forward]
  proof
    assume s SUBSET IMAGE f t [hyp];
    forall x. x IN s ==> (exists y. y IN t /\ f y = x) [fact] by MATCH_MP
      (SET_RULE
         `s SUBSET IMAGE f t ==> !x. x IN s ==> ?y. y IN t /\ f y = x`), hyp;
    (forall x. x IN s ==> (exists y. y IN t /\ f y = x))
    ==> (exists u.
             u SUBSET t /\
             (forall x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) /\
             s = IMAGE f u) [sufficient]
    proof
      (exists g. forall x. x IN s ==> g x IN t /\ f (g x) = x)
      ==> (exists u.
               u SUBSET t /\
               (forall x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) /\
               s = IMAGE f u) [sufficient2]
      proof
        assume exists g. forall x. x IN s ==> g x IN t /\ f (g x) = x [given];
        consider g such that forall x. x IN s ==> g x IN t /\ f (g x) = x [given_fact] by MESON_TAC, given;
        take IMAGE g s;
      qed by ASM SET_TAC [], hyp, given_fact;
    qed by REWRITE_TAC [SURJECTIVE_ON_RIGHT_INVERSE], sufficient2;
  qed by MATCH_MP_TAC, sufficient, fact;
  (exists u.
       u SUBSET t /\
       (forall x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) /\
       s = IMAGE f u)
  ==> s SUBSET IMAGE f t [backward] by MESON_TAC [IMAGE_SUBSET];
qed by EQ_TAC, forward, backward;
|miz}));;

let SUBSET_IMAGE = Miz3_inline.prove
 (`!f:A->B s t. s SUBSET (IMAGE f t) <=> ?u. u SUBSET t /\ (s = IMAGE f u)`,
  ("@binding:sets.ml:1586:4:SUBSET_IMAGE:0", {miz|!(f:A->B) s t. (s SUBSET IMAGE f t <=> (exists u. u SUBSET t /\ s = IMAGE f u))
proof
  let f be A->B;
  let s be B->bool;
  let t be A->bool;
  s SUBSET IMAGE f t ==> (exists u. u SUBSET t /\ s = IMAGE f u) [forward]
  proof
    forall u.
        u SUBSET t /\
        (forall x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) /\
        s = IMAGE f u
        ==> u SUBSET t /\ s = IMAGE f u [sufficient2] by SET_TAC [];
    (exists u.
         u SUBSET t /\
         (forall x y. x IN u /\ y IN u ==> (f x = f y <=> x = y)) /\
         s = IMAGE f u)
    ==> (exists u. u SUBSET t /\ s = IMAGE f u) [sufficient] by MATCH_MP_TAC MONO_EXISTS, sufficient2;
  qed by REWRITE_TAC [SUBSET_IMAGE_INJ], sufficient;
  (exists u. u SUBSET t /\ s = IMAGE f u) ==> s SUBSET IMAGE f t [backward] by MESON_TAC [IMAGE_SUBSET];
qed by EQ_TAC, forward, backward;
|miz}));;

let EXISTS_SUBSET_IMAGE = Miz3_inline.prove
 (`!P (f:A->B) s.
    (?t. t SUBSET IMAGE f s /\ P t) <=> (?t. t SUBSET s /\ P (IMAGE f t))`,
  ("@binding:sets.ml:1591:4:EXISTS_SUBSET_IMAGE:0", {miz|!P (f:A->B) s. ((exists t. t SUBSET IMAGE f s /\ P t) <=>
(exists t. t SUBSET s /\ P (IMAGE f t))) by (REWRITE_TAC [SUBSET_IMAGE] THEN MESON_TAC []);
|miz}));;

let FORALL_SUBSET_IMAGE = Miz3_inline.prove
 (`!P (f:A->B) s.
        (!t. t SUBSET IMAGE f s ==> P t) <=>
        (!t. t SUBSET s ==> P(IMAGE f t))`,
  ("@binding:sets.ml:1596:4:FORALL_SUBSET_IMAGE:0", {miz|!P (f:A->B) s. ((forall t. t SUBSET IMAGE f s ==> P t) <=>
(forall t. t SUBSET s ==> P (IMAGE f t))) by (REWRITE_TAC [SUBSET_IMAGE] THEN MESON_TAC []);
|miz}));;

let EXISTS_SUBSET_IMAGE_INJ = Miz3_inline.prove
 (`!P (f:A->B) s.
    (?t. t SUBSET IMAGE f s /\ P t) <=>
    (?t. t SUBSET s /\
         (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         P (IMAGE f t))`,
  ("@binding:sets.ml:1602:4:EXISTS_SUBSET_IMAGE_INJ:0", {miz|!P (f:A->B) s. ((exists t. t SUBSET IMAGE f s /\ P t) <=>
(exists t.
     t SUBSET s /\
     (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
     P (IMAGE f t))) by (REWRITE_TAC [SUBSET_IMAGE_INJ] THEN MESON_TAC []);
|miz}));;

let FORALL_SUBSET_IMAGE_INJ = Miz3_inline.prove
 (`!P (f:A->B) s.
        (!t. t SUBSET IMAGE f s ==> P t) <=>
        (!t. t SUBSET s /\
             (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
             ==> P(IMAGE f t))`,
  ("@binding:sets.ml:1610:4:FORALL_SUBSET_IMAGE_INJ:0", {miz|!P (f:A->B) s. ((forall t. t SUBSET IMAGE f s ==> P t) <=>
(forall t.
     t SUBSET s /\
     (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
     ==> P (IMAGE f t)))
proof
  let P be (B->bool)->bool;
  let f be A->B;
  let s be A->bool;
  ~(exists t. ~(t SUBSET IMAGE f s ==> P t)) <=>
  ~(exists t.
        ~(t SUBSET s /\
          (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
          ==> P (IMAGE f t))) [sufficient] by REWRITE_TAC [NOT_IMP; EXISTS_SUBSET_IMAGE_INJ; GSYM CONJ_ASSOC];
qed by ONCE_REWRITE_TAC [MESON [] `(!t. p t) <=> ~(?t. ~p t)`], sufficient;
|miz}));;

let EXISTS_FINITE_SUBSET_IMAGE_INJ = Miz3_inline.prove
 (`!P (f:A->B) s.
    (?t. FINITE t /\ t SUBSET IMAGE f s /\ P t) <=>
    (?t. FINITE t /\ t SUBSET s /\
         (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         P (IMAGE f t))`,
  ("@binding:sets.ml:1620:4:EXISTS_FINITE_SUBSET_IMAGE_INJ:0", {miz|!P (f:A->B) s. ((exists t. FINITE t /\ t SUBSET IMAGE f s /\ P t) <=>
(exists t.
     FINITE t /\
     t SUBSET s /\
     (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
     P (IMAGE f t)))
proof
  forall P (f :A->B) s.
      (exists t. t SUBSET IMAGE (f :A->B) s /\ FINITE t /\ P t) <=>
      (exists t.
           t SUBSET s /\
           FINITE t /\
           (forall x y.
                x IN t /\ y IN t
                ==> ((f :A->B) x = (f :A->B) y <=> x = y)) /\
           P (IMAGE (f :A->B) t)) [sufficient]
  proof
    let P be (B->bool)->bool;
    let f be A->B;
    let s be A->bool;
    (exists t.
         t SUBSET s /\
         (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         FINITE (IMAGE f t) /\
         P (IMAGE f t)) <=>
    (exists t.
         t SUBSET s /\
         FINITE t /\
         (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         P (IMAGE f t)) [sufficient2]
    proof
      (\t.
           t SUBSET s /\
           (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
           FINITE (IMAGE f t) /\
           P (IMAGE f t)) =
      (\t.
           t SUBSET s /\
           FINITE t /\
           (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
           P (IMAGE f t)) [sufficient3]
      proof
        now [sufficient4]
          let t be A->bool;
          thus t SUBSET s /\
          (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
          FINITE (IMAGE f t) /\
          P (IMAGE f t) <=>
          t SUBSET s /\
          FINITE t /\
          (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
          P (IMAGE f t) by MESON_TAC [FINITE_IMAGE_INJ_EQ];
        end;
      qed by ABS_TAC, sufficient4;
    qed by AP_TERM_TAC, sufficient3;
  qed by REWRITE_TAC [EXISTS_SUBSET_IMAGE_INJ], sufficient2;
qed by ONCE_REWRITE_TAC [TAUT `p /\ q /\ r <=> q /\ p /\ r`], sufficient;
|miz}));;

let FORALL_FINITE_SUBSET_IMAGE_INJ = Miz3_inline.prove
 (`!P (f:A->B) s.
        (!t. FINITE t /\ t SUBSET IMAGE f s ==> P t) <=>
        (!t. FINITE t /\ t SUBSET s /\
             (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
             ==> P(IMAGE f t))`,
  ("@binding:sets.ml:1630:4:FORALL_FINITE_SUBSET_IMAGE_INJ:0", {miz|!P (f:A->B) s. ((forall t. FINITE t /\ t SUBSET IMAGE f s ==> P t) <=>
(forall t.
     FINITE t /\
     t SUBSET s /\
     (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
     ==> P (IMAGE f t)))
proof
  let P be (B->bool)->bool;
  let f be A->B;
  let s be A->bool;
  ~(exists t. ~(FINITE t /\ t SUBSET IMAGE f s ==> P t)) <=>
  ~(exists t.
        ~(FINITE t /\
          t SUBSET s /\
          (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
          ==> P (IMAGE f t))) [sufficient] by REWRITE_TAC [NOT_IMP; EXISTS_FINITE_SUBSET_IMAGE_INJ; GSYM CONJ_ASSOC];
qed by ONCE_REWRITE_TAC [MESON [] `(!t. p t) <=> ~(?t. ~p t)`], sufficient;
|miz}));;

let EXISTS_FINITE_SUBSET_IMAGE = Miz3_inline.prove
 (`!P (f:A->B) s.
    (?t. FINITE t /\ t SUBSET IMAGE f s /\ P t) <=>
    (?t. FINITE t /\ t SUBSET s /\ P (IMAGE f t))`,
  ("@binding:sets.ml:1640:4:EXISTS_FINITE_SUBSET_IMAGE:0", {miz|!P (f:A->B) s. ((exists t. FINITE t /\ t SUBSET IMAGE f s /\ P t) <=>
(exists t. FINITE t /\ t SUBSET s /\ P (IMAGE f t)))
proof
  let P be (B->bool)->bool;
  let f be A->B;
  let s be A->bool;
  (exists t. FINITE t /\ t SUBSET IMAGE f s /\ P t)
  ==> (exists t. FINITE t /\ t SUBSET s /\ P (IMAGE f t)) [forward] by (REWRITE_TAC [EXISTS_FINITE_SUBSET_IMAGE_INJ] THEN MESON_TAC []);
  (exists t. FINITE t /\ t SUBSET s /\ P (IMAGE f t))
  ==> (exists t. FINITE t /\ t SUBSET IMAGE f s /\ P t) [backward] by MESON_TAC [FINITE_IMAGE; IMAGE_SUBSET];
qed by EQ_TAC, forward, backward;
|miz}));;

let FORALL_FINITE_SUBSET_IMAGE = Miz3_inline.prove
 (`!P (f:A->B) s.
        (!t. FINITE t /\ t SUBSET IMAGE f s ==> P t) <=>
        (!t. FINITE t /\ t SUBSET s ==> P(IMAGE f t))`,
  ("@binding:sets.ml:1648:4:FORALL_FINITE_SUBSET_IMAGE:0", {miz|!P (f:A->B) s. ((forall t. FINITE t /\ t SUBSET IMAGE f s ==> P t) <=>
(forall t. FINITE t /\ t SUBSET s ==> P (IMAGE f t)))
proof
  let P be (B->bool)->bool;
  let f be A->B;
  let s be A->bool;
  ~(exists t. ~(FINITE t /\ t SUBSET IMAGE f s ==> P t)) <=>
  ~(exists t. ~(FINITE t /\ t SUBSET s ==> P (IMAGE f t))) [sufficient] by REWRITE_TAC [NOT_IMP; GSYM CONJ_ASSOC; EXISTS_FINITE_SUBSET_IMAGE];
qed by ONCE_REWRITE_TAC [MESON [] `(!x. P x) <=> ~(?x. ~P x)`], sufficient;
|miz}));;

let FINITE_SUBSET_IMAGE = Miz3_inline.prove
 (`!f:A->B s t.
        FINITE(t) /\ t SUBSET (IMAGE f s) <=>
        ?s'. FINITE s' /\ s' SUBSET s /\ (t = IMAGE f s')`,
  ("@binding:sets.ml:1656:4:FINITE_SUBSET_IMAGE:0", {miz|!(f:A->B) s t. (FINITE t /\ t SUBSET IMAGE f s <=>
(exists s'. FINITE s' /\ s' SUBSET s /\ t = IMAGE f s'))
proof
  let f be A->B;
  let s be A->bool;
  let t be B->bool;
  FINITE t /\ t SUBSET IMAGE f s
  ==> (exists s'. FINITE s' /\ s' SUBSET s /\ t = IMAGE f s') [forward]
  proof
    forall t.
        FINITE t /\ t SUBSET IMAGE f s
        ==> (exists s'. FINITE s' /\ s' SUBSET s /\ t = IMAGE f s') [sufficient] by (REWRITE_TAC [FORALL_FINITE_SUBSET_IMAGE] THEN MESON_TAC []);
  qed by SPEC_TAC (`t:B->bool`, `t:B->bool`), sufficient;
  (exists s'. FINITE s' /\ s' SUBSET s /\ t = IMAGE f s')
  ==> FINITE t /\ t SUBSET IMAGE f s [backward] by ASM_MESON_TAC [FINITE_IMAGE; IMAGE_SUBSET];
qed by EQ_TAC, forward, backward;
|miz}));;

let FINITE_SUBSET_IMAGE_IMP = Miz3_inline.prove
 (`!f:A->B s t.
        FINITE(t) /\ t SUBSET (IMAGE f s)
        ==> ?s'. FINITE s' /\ s' SUBSET s /\ t SUBSET (IMAGE f s')`,
  ("@binding:sets.ml:1665:4:FINITE_SUBSET_IMAGE_IMP:0", {miz|!(f:A->B) s t. (FINITE t /\ t SUBSET IMAGE f s
==> (exists s'. FINITE s' /\ s' SUBSET s /\ t SUBSET IMAGE f s')) by MESON_TAC [SUBSET_REFL; FINITE_SUBSET_IMAGE];
|miz}));;

let FINITE_IMAGE_EQ = Miz3_inline.prove
 (`!(f:A->B) s. FINITE(IMAGE f s) <=>
                ?t. FINITE t /\ t SUBSET s /\ IMAGE f s = IMAGE f t`,
  ("@binding:sets.ml:1671:4:FINITE_IMAGE_EQ:0", {miz|!(f:A->B) s. (FINITE (IMAGE f s) <=>
(exists t. FINITE t /\ t SUBSET s /\ IMAGE f s = IMAGE f t)) by MESON_TAC [FINITE_SUBSET_IMAGE; FINITE_IMAGE; SUBSET_REFL];
|miz}));;

let FINITE_IMAGE_EQ_INJ = Miz3_inline.prove
 (`!(f:A->B) s. FINITE(IMAGE f s) <=>
                ?t. FINITE t /\ t SUBSET s /\ IMAGE f s = IMAGE f t /\
                    (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))`,
  ("@binding:sets.ml:1676:4:FINITE_IMAGE_EQ_INJ:0", {miz|!(f:A->B) (s:A->bool).
    (FINITE:(B->bool)->bool)
    ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) =
    (?(t:A->bool).
         (FINITE:(A->bool)->bool) (t:A->bool) /\
         (t:A->bool) SUBSET (s:A->bool) /\
         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (t:A->bool) /\
         (!(x:A) (y:A).
              (x:A) IN (t:A->bool) /\ (y:A) IN (t:A->bool)
              ==> ((f:A->B) (x:A) = (f:A->B) (y:A)) = (x:A) = (y:A))) [1]
proof
  !(s:A->bool) (f:A->B).
      (FINITE:(B->bool)->bool)
      ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) =
      (?(t:A->bool).
           (FINITE:(A->bool)->bool) (t:A->bool) /\
           (t:A->bool) SUBSET (s:A->bool) /\
           (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
           (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (t:A->bool) /\
           (!(x:A) (y:A).
                (x:A) IN (t:A->bool) /\ (y:A) IN (t:A->bool)
                ==> ((f:A->B) (x:A) = (f:A->B) (y:A)) = (x:A) = (y:A))) [2]
  proof
    let s be A->bool;
    let f be A->B;
    (FINITE:(B->bool)->bool)
    ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
    ==> (?(t:A->bool).
             (FINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
             (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (t:A->bool) /\
             (!(x:A) (y:A).
                  (x:A) IN (t:A->bool) /\ (y:A) IN (t:A->bool)
                  ==> ((f:A->B) (x:A) = (f:A->B) (y:A)) = (x:A) = (y:A))) [3]
    proof
      assume (FINITE:(B->bool)->bool)
             ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) [4];
      !(u:A->bool).
          (u:A->bool) SUBSET (s:A->bool) /\
          (!(x:A) (y:A).
               (x:A) IN (u:A->bool) /\ (y:A) IN (u:A->bool)
               ==> ((f:A->B) (x:A) = (f:A->B) (y:A)) = (x:A) = (y:A)) /\
          (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
          (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (u:A->bool)
          ==> (FINITE:(A->bool)->bool) (u:A->bool) /\
              (u:A->bool) SUBSET (s:A->bool) /\
              (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
              (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (u:A->bool) /\
              (!(x:A) (y:A).
                   (x:A) IN (u:A->bool) /\ (y:A) IN (u:A->bool)
                   ==> ((f:A->B) (x:A) = (f:A->B) (y:A)) =
                       (x:A) =
                       (y:A)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_METIS_TAC [FINITE_IMAGE_INJ_EQ]),4;
      (?(u:A->bool).
           (u:A->bool) SUBSET (s:A->bool) /\
           (!(x:A) (y:A).
                (x:A) IN (u:A->bool) /\ (y:A) IN (u:A->bool)
                ==> ((f:A->B) (x:A) = (f:A->B) (y:A)) = (x:A) = (y:A)) /\
           (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
           (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (u:A->bool))
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
               (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (t:A->bool) /\
               (!(x:A) (y:A).
                    (x:A) IN (t:A->bool) /\ (y:A) IN (t:A->bool)
                    ==> ((f:A->B) (x:A) = (f:A->B) (y:A)) =
                        (x:A) =
                        (y:A))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,5;
      ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) SUBSET
       (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) =
      (?(u:A->bool).
           (u:A->bool) SUBSET (s:A->bool) /\
           (!(x:A) (y:A).
                (x:A) IN (u:A->bool) /\ (y:A) IN (u:A->bool)
                ==> ((f:A->B) (x:A) = (f:A->B) (y:A)) = (x:A) = (y:A)) /\
           (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
           (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (u:A->bool))
      ==> (?(t:A->bool).
               (FINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
               (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (t:A->bool) /\
               (!(x:A) (y:A).
                    (x:A) IN (t:A->bool) /\ (y:A) IN (t:A->bool)
                    ==> ((f:A->B) (x:A) = (f:A->B) (y:A)) =
                        (x:A) =
                        (y:A))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUBSET_REFL]),4,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:A->B";
     parse_term "IMAGE (f:A->B) s";
     parse_term "s:A->bool"] SUBSET_IMAGE_INJ)),4,7;
    (?(t:A->bool).
         (FINITE:(A->bool)->bool) (t:A->bool) /\
         (t:A->bool) SUBSET (s:A->bool) /\
         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (t:A->bool) /\
         (!(x:A) (y:A).
              (x:A) IN (t:A->bool) /\ (y:A) IN (t:A->bool)
              ==> ((f:A->B) (x:A) = (f:A->B) (y:A)) = (x:A) = (y:A)))
    ==> (FINITE:(B->bool)->bool)
        ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) [8]
      from MESON_TAC [FINITE_IMAGE];
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FINITE_DIFF = Miz3_inline.prove
 (`!s t:A->bool. FINITE s ==> FINITE(s DIFF t)`,
  ("@binding:sets.ml:1687:4:FINITE_DIFF:0", {miz|!(s:A->bool) t. (FINITE s ==> FINITE (s DIFF t)) by MESON_TAC [FINITE_SUBSET; SUBSET_DIFF];
|miz}));;

let INFINITE_SUPERSET = Miz3_inline.prove
 (`!s t:A->bool. INFINITE s /\ s SUBSET t ==> INFINITE t`,
  ("@binding:sets.ml:1691:4:INFINITE_SUPERSET:0", {miz|!(s:A->bool) t. (INFINITE s /\ s SUBSET t ==> INFINITE t) by (REWRITE_TAC [INFINITE] THEN MESON_TAC [FINITE_SUBSET]);
|miz}));;

let FINITE_TRANSITIVITY_CHAIN = Miz3_inline.prove
 (`!R s:A->bool.
        FINITE s /\
        (!x. ~(R x x)) /\
        (!x y z. R x y /\ R y z ==> R x z) /\
        (!x. x IN s ==> ?y. y IN s /\ R x y)
        ==> s = {}`,
  ("@binding:sets.ml:1695:4:FINITE_TRANSITIVITY_CHAIN:0", {miz|!(R:A->A->bool) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A). ~(R:A->A->bool) (x:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
         ==> (R:A->A->bool) (x:A) (z:A)) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (?(y:A).
                  (y:A) IN (s:A->bool) /\ (R:A->A->bool) (x:A) (y:A)))
    ==> (s:A->bool) = {} [1]
proof
  let R be A->A->bool;
  !(x:A) (s:A->bool).
      ((!(x:A). ~(R:A->A->bool) (x:A) (x:A)) /\
       (!(x:A) (y:A) (z:A).
            (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
            ==> (R:A->A->bool) (x:A) (z:A)) /\
       (!(x:A).
            (x:A) IN (s:A->bool)
            ==> (?(y:A).
                     (y:A) IN (s:A->bool) /\ (R:A->A->bool) (x:A) (y:A)))
       ==> (s:A->bool) = {}) /\
      ~((x:A) IN (s:A->bool)) /\
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(x:A). ~(R:A->A->bool) (x:A) (x:A)) /\
          (!(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A)) /\
          (!(x':A).
               (x':A) IN (x:A) INSERT (s:A->bool)
               ==> (?(y:A).
                        (y:A) IN (x:A) INSERT (s:A->bool) /\
                        (R:A->A->bool) (x':A) (y:A)))
      ==> (x:A) INSERT (s:A->bool) = {} [2] by SET_TAC [];
  ((((/\) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :(A->bool)->bool)
         (\(x :A).
          (((~) :bool->bool) (((R :A->A->bool) (x :A)) (x :A))))))
       ((((/\) :bool->bool->bool)
         (((!) :(A->bool)->bool)
          (\(x :A).
           (((!) :(A->bool)->bool)
            (\(y :A).
             (((!) :(A->bool)->bool)
              (\(z :A).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((R :A->A->bool) (x :A)) (y :A)))
                  (((R :A->A->bool) (y :A)) (z :A))))
                (((R :A->A->bool) (x :A)) (z :A))))))))))
        (((!) :(A->bool)->bool)
         (\(x :A).
          ((((==>) :bool->bool->bool)
            ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
           (((?) :(A->bool)->bool)
            (\(y :A).
             ((((/\) :bool->bool->bool)
               ((((IN) :A->(A->bool)->bool) (y :A)) (EMPTY :A->bool)))
              (((R :A->A->bool) (x :A)) (y :A)))))))))))
     ((((=) :(A->bool)->(A->bool)->bool) (EMPTY :A->bool))
      (EMPTY :A->bool))))
   (((!) :(A->bool)->bool)
    (\(x :A).
     (((!) :((A->bool)->bool)->bool)
      (\(s :A->bool).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :(A->bool)->bool)
                (\(x :A).
                 (((~) :bool->bool) (((R :A->A->bool) (x :A)) (x :A))))))
              ((((/\) :bool->bool->bool)
                (((!) :(A->bool)->bool)
                 (\(x :A).
                  (((!) :(A->bool)->bool)
                   (\(y :A).
                    (((!) :(A->bool)->bool)
                     (\(z :A).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          (((R :A->A->bool) (x :A)) (y :A)))
                         (((R :A->A->bool) (y :A)) (z :A))))
                       (((R :A->A->bool) (x :A)) (z :A))))))))))
               (((!) :(A->bool)->bool)
                (\(x :A).
                 ((((==>) :bool->bool->bool)
                   ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                  (((?) :(A->bool)->bool)
                   (\(y :A).
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (y :A))
                       (s :A->bool)))
                     (((R :A->A->bool) (x :A)) (y :A)))))))))))
            ((((=) :(A->bool)->(A->bool)->bool) (s :A->bool))
             (EMPTY :A->bool))))
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
           ((FINITE :(A->bool)->bool) (s :A->bool)))))
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :(A->bool)->bool)
             (\(x :A).
              (((~) :bool->bool) (((R :A->A->bool) (x :A)) (x :A))))))
           ((((/\) :bool->bool->bool)
             (((!) :(A->bool)->bool)
              (\(x :A).
               (((!) :(A->bool)->bool)
                (\(y :A).
                 (((!) :(A->bool)->bool)
                  (\(z :A).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       (((R :A->A->bool) (x :A)) (y :A)))
                      (((R :A->A->bool) (y :A)) (z :A))))
                    (((R :A->A->bool) (x :A)) (z :A))))))))))
            (((!) :(A->bool)->bool)
             (\(x' :A).
              ((((==>) :bool->bool->bool)
                ((((IN) :A->(A->bool)->bool) (x' :A))
                 ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                  (s :A->bool))))
               (((?) :(A->bool)->bool)
                (\(y :A).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A->(A->bool)->bool) (y :A))
                    ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                     (s :A->bool))))
                  (((R :A->A->bool) (x' :A)) (y :A)))))))))))
         ((((=) :(A->bool)->(A->bool)->bool)
           ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool)))
          (EMPTY :A->bool))))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IN_EMPTY]),2;
  !(s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(x:A). ~(R:A->A->bool) (x:A) (x:A)) /\
          (!(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A)) /\
          (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (?(y:A).
                        (y:A) IN (s:A->bool) /\
                        (R:A->A->bool) (x:A) (y:A)))
      ==> (s:A->bool) = {} [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),4;
|miz}));;

let UNIONS_MAXIMAL_SETS = Miz3_inline.prove
 (`!f. FINITE f
       ==> UNIONS {t:A->bool | t IN f /\ !u. u IN f ==> ~(t PSUBSET u)} =
           UNIONS f`,
  ("@binding:sets.ml:1706:4:UNIONS_MAXIMAL_SETS:0", {miz|!(f:(A->bool)->bool).
    (FINITE:((A->bool)->bool)->bool) (f:(A->bool)->bool)
    ==> (UNIONS:((A->bool)->bool)->A->bool)
        {(t:A->bool) | (t:A->bool) IN (f:(A->bool)->bool) /\
                       (!(u:A->bool).
                            (u:A->bool) IN (f:(A->bool)->bool)
                            ==> ~((t:A->bool) PSUBSET (u:A->bool)))} =
        (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) [1]
proof
  !(f:(A->bool)->bool).
      (FINITE:((A->bool)->bool)->bool) (f:(A->bool)->bool)
      ==> (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) SUBSET
          (UNIONS:((A->bool)->bool)->A->bool)
          {(t:A->bool) | (t:A->bool) IN (f:(A->bool)->bool) /\
                         (!(u:A->bool).
                              (u:A->bool) IN (f:(A->bool)->bool)
                              ==> ~((t:A->bool) PSUBSET (u:A->bool)))} [2]
  proof
    let f be (A->bool)->bool;
    assume (FINITE:((A->bool)->bool)->bool) (f:(A->bool)->bool) [3];
    !(s:A->bool).
        (s:A->bool) IN (f:(A->bool)->bool)
        ==> (?(y:A->bool).
                 (y:A->bool) IN
                 {(t:A->bool) | (t:A->bool) IN (f:(A->bool)->bool) /\
                                (!(u:A->bool).
                                     (u:A->bool) IN (f:(A->bool)->bool)
                                     ==> ~((t:A->bool) PSUBSET
                                           (u:A->bool)))} /\
                 (s:A->bool) SUBSET (y:A->bool)) [4]
    proof
      let s be A->bool;
      (s:A->bool) IN (f:(A->bool)->bool)
      ==> (?(y:A->bool).
               (y:A->bool) IN
               {(t:A->bool) | (t:A->bool) IN (f:(A->bool)->bool) /\
                              (!(u:A->bool).
                                   (u:A->bool) IN (f:(A->bool)->bool)
                                   ==> ~((t:A->bool) PSUBSET
                                         (u:A->bool)))} /\
               (s:A->bool) SUBSET (y:A->bool)) [5]
      proof
        assume (s:A->bool) IN (f:(A->bool)->bool) [6];
        ~(?(t:A->bool).
              ((t:A->bool) IN (f:(A->bool)->bool) /\
               (!(u:A->bool).
                    (u:A->bool) IN (f:(A->bool)->bool)
                    ==> ~((t:A->bool) PSUBSET (u:A->bool)))) /\
              (s:A->bool) SUBSET (t:A->bool))
        ==> (F:bool) [7]
        proof
          assume ~(?(t:A->bool).
                       ((t:A->bool) IN (f:(A->bool)->bool) /\
                        (!(u:A->bool).
                             (u:A->bool) IN (f:(A->bool)->bool)
                             ==> ~((t:A->bool) PSUBSET (u:A->bool)))) /\
                       (s:A->bool) SUBSET (t:A->bool)) [8];
          !(x:A->bool).
              ~((s:A->bool) SUBSET (x:A->bool) /\
                (x:A->bool) PSUBSET (x:A->bool)) [9]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),3,6,8;
          !(x:A->bool) (y:A->bool) (z:A->bool).
              ((s:A->bool) SUBSET (x:A->bool) /\
               (x:A->bool) PSUBSET (y:A->bool)) /\
              (s:A->bool) SUBSET (y:A->bool) /\
              (y:A->bool) PSUBSET (z:A->bool)
              ==> (x:A->bool) PSUBSET (z:A->bool) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),3,6,8;
          !(t:A->bool).
              (t:A->bool) IN (f:(A->bool)->bool) /\
              (s:A->bool) SUBSET (t:A->bool)
              ==> (?(t':A->bool).
                       ((t':A->bool) IN (f:(A->bool)->bool) /\
                        (s:A->bool) SUBSET (t':A->bool)) /\
                       (t:A->bool) PSUBSET (t':A->bool)) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PSUBSET_TRANS; SUBSET_PSUBSET_TRANS; PSUBSET]),3,6,8;
          ~({(t:A->bool) | (t:A->bool) IN (f:(A->bool)->bool) /\
                           (s:A->bool) SUBSET (t:A->bool)} =
            {}) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),3,6,8;
          ((!(x:A->bool).
                ~((s:A->bool) SUBSET (x:A->bool) /\
                  (x:A->bool) PSUBSET (x:A->bool))) /\
           (!(x:A->bool) (y:A->bool) (z:A->bool).
                ((s:A->bool) SUBSET (x:A->bool) /\
                 (x:A->bool) PSUBSET (y:A->bool)) /\
                (s:A->bool) SUBSET (y:A->bool) /\
                (y:A->bool) PSUBSET (z:A->bool)
                ==> (x:A->bool) PSUBSET (z:A->bool)) /\
           (!(t:A->bool).
                (t:A->bool) IN (f:(A->bool)->bool) /\
                (s:A->bool) SUBSET (t:A->bool)
                ==> (?(t':A->bool).
                         ((t':A->bool) IN (f:(A->bool)->bool) /\
                          (s:A->bool) SUBSET (t':A->bool)) /\
                         (t:A->bool) PSUBSET (t':A->bool)))) /\
          ~({(t:A->bool) | (t:A->bool) IN (f:(A->bool)->bool) /\
                           (s:A->bool) SUBSET (t:A->bool)} =
            {}) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 4 (REPEAT CONJ_TAC),3,6,8,9,10,11,12;
          ((FINITE:((A->bool)->bool)->bool)
           {(t:A->bool) | (t:A->bool) IN (f:(A->bool)->bool) /\
                          (s:A->bool) SUBSET (t:A->bool)} /\
           (!(x:A->bool).
                ~(\(t:A->bool) (u:A->bool).
                      (s:A->bool) SUBSET (t:A->bool) /\
                      (t:A->bool) PSUBSET (u:A->bool))
                 (x:A->bool)
                 (x:A->bool)) /\
           (!(x:A->bool) (y:A->bool) (z:A->bool).
                (\(t:A->bool) (u:A->bool).
                     (s:A->bool) SUBSET (t:A->bool) /\
                     (t:A->bool) PSUBSET (u:A->bool))
                (x:A->bool)
                (y:A->bool) /\
                (\(t:A->bool) (u:A->bool).
                     (s:A->bool) SUBSET (t:A->bool) /\
                     (t:A->bool) PSUBSET (u:A->bool))
                (y:A->bool)
                (z:A->bool)
                ==> (\(t:A->bool) (u:A->bool).
                         (s:A->bool) SUBSET (t:A->bool) /\
                         (t:A->bool) PSUBSET (u:A->bool))
                    (x:A->bool)
                    (z:A->bool)) /\
           (!(x:A->bool).
                (x:A->bool) IN
                {(t:A->bool) | (t:A->bool) IN (f:(A->bool)->bool) /\
                               (s:A->bool) SUBSET (t:A->bool)}
                ==> (?(y:A->bool).
                         (y:A->bool) IN
                         {(t:A->bool) | (t:A->bool) IN
                                        (f:(A->bool)->bool) /\
                                        (s:A->bool) SUBSET (t:A->bool)} /\
                         (\(t:A->bool) (u:A->bool).
                              (s:A->bool) SUBSET (t:A->bool) /\
                              (t:A->bool) PSUBSET (u:A->bool))
                         (x:A->bool)
                         (y:A->bool)))
           ==> {(t:A->bool) | (t:A->bool) IN (f:(A->bool)->bool) /\
                              (s:A->bool) SUBSET (t:A->bool)} =
               {})
          ==> (F:bool) [14]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [NOT_IMP; FINITE_RESTRICT; FORALL_IN_GSPEC; EXISTS_IN_GSPEC])),3,6,8,13;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\t u:A->bool. s SUBSET t /\\ t PSUBSET u";
     parse_term "{t:A->bool | t IN f /\\ s SUBSET t}"]
     FINITE_TRANSITIVITY_CHAIN)),3,6,8,14;
        ~ ~(?(t:A->bool).
                ((t:A->bool) IN (f:(A->bool)->bool) /\
                 (!(u:A->bool).
                      (u:A->bool) IN (f:(A->bool)->bool)
                      ==> ~((t:A->bool) PSUBSET (u:A->bool)))) /\
                (s:A->bool) SUBSET (t:A->bool)) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),3,6,7;
        ?(t:A->bool).
            ((t:A->bool) IN (f:(A->bool)->bool) /\
             (!(u:A->bool).
                  (u:A->bool) IN (f:(A->bool)->bool)
                  ==> ~((t:A->bool) PSUBSET (u:A->bool)))) /\
            (s:A->bool) SUBSET (t:A->bool) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC I [TAUT (parse_term "p <=> ~ ~ p")]),3,6,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXISTS_IN_GSPEC]),3,6,16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),3,5;
    !(x:A->bool).
        (x:A->bool) IN (f:(A->bool)->bool)
        ==> (?(y:A->bool).
                 (y:A->bool) IN
                 {(t:A->bool) | (t:A->bool) IN (f:(A->bool)->bool) /\
                                (!(u:A->bool).
                                     (u:A->bool) IN (f:(A->bool)->bool)
                                     ==> ~((t:A->bool) PSUBSET
                                           (u:A->bool)))} /\
                 (x:A->bool) SUBSET (y:A->bool)) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "s:A->bool")),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC UNIONS_MONO),3,17;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM SUBSET_ANTISYM_EQ; SUBSET_UNIONS; SUBSET_RESTRICT]),2;
|miz}));;

let FINITE_SUBSET_UNIONS = Miz3_inline.prove
 (`!f s:A->bool.
        FINITE s /\ s SUBSET UNIONS f
        ==> ?f'. FINITE f' /\ f' SUBSET f /\ s SUBSET UNIONS f'`,
  ("@binding:sets.ml:1720:4:FINITE_SUBSET_UNIONS:0", {miz|!(f:(A->bool)->bool) s. (FINITE s /\ s SUBSET UNIONS f
==> (exists f'. FINITE f' /\ f' SUBSET f /\ s SUBSET UNIONS f'))
proof
  let f be (A->bool)->bool;
  let s be A->bool;
  assume FINITE s /\ s SUBSET UNIONS f [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  s SUBSET UNIONS f [part2] by MESON_TAC, hyp;
  (forall x. x IN s ==> x IN UNIONS f)
  ==> (exists f'. FINITE f' /\ f' SUBSET f /\ s SUBSET UNIONS f') [sufficient]
  proof
    (forall x. exists t. x IN s ==> t IN f /\ x IN t)
    ==> (exists f'. FINITE f' /\ f' SUBSET f /\ s SUBSET UNIONS f') [sufficient2]
    proof
      forall t.
          (forall x. x IN s ==> t x IN f /\ x IN t x)
          ==> (exists f'. FINITE f' /\ f' SUBSET f /\ s SUBSET UNIONS f') [sufficient3]
      proof
        now [sufficient4]
          let u be A->A->bool;
          thus (forall x. x IN s ==> u x IN f /\ x IN u x)
          ==> (exists f'. FINITE f' /\ f' SUBSET f /\ s SUBSET UNIONS f')
          proof
            assume forall x. x IN s ==> u x IN f /\ x IN u x [hyp2];
            take IMAGE u s;
          qed by (ASM_SIMP_TAC [FINITE_IMAGE; UNIONS_IMAGE] THEN ASM SET_TAC []), part, hyp2;
        end;
      qed by X_GEN_TAC `u:A->A->bool`, part, sufficient4;
    qed by REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM], sufficient3;
  qed by GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
    [IN_UNIONS; RIGHT_IMP_EXISTS_THM], part, sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [SUBSET])), part, part2, sufficient;
|miz}));;

let UNIONS_IN_CHAIN = Miz3_inline.prove
 (`!f:(A->bool)->bool.
        FINITE f /\ ~(f = {}) /\
        (!s t. s IN f /\ t IN f ==> s SUBSET t \/ t SUBSET s)
        ==> UNIONS f IN f`,
  ("@binding:sets.ml:1733:4:UNIONS_IN_CHAIN:0", {miz|!(f:(A->bool)->bool). (FINITE f /\
~(f = {}) /\
(forall s t. s IN f /\ t IN f ==> s SUBSET t \/ t SUBSET s)
==> UNIONS f IN f)
proof
  forall (f :(A->bool)->bool).
      FINITE (f :(A->bool)->bool)
      ==> ~((f :(A->bool)->bool) = {})
      ==> (forall s t.
               s IN (f :(A->bool)->bool)
               ==> t IN (f :(A->bool)->bool)
               ==> s SUBSET t \/ t SUBSET s)
      ==> UNIONS (f :(A->bool)->bool) IN (f :(A->bool)->bool) [sufficient]
  proof
    ((((/\) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
           (EMPTY :(A->bool)->bool)) (EMPTY :(A->bool)->bool))))
       ((((==>) :bool->bool->bool)
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           (((!) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((==>) :bool->bool->bool)
               ((((IN) :(A->bool)->((A->bool)->bool)->bool) (s :A->bool))
                (EMPTY :(A->bool)->bool)))
              ((((==>) :bool->bool->bool)
                ((((IN) :(A->bool)->((A->bool)->bool)->bool) (t :A->bool))
                 (EMPTY :(A->bool)->bool)))
               ((((\/) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (s :A->bool))
                  (t :A->bool)))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool))))))))))
        ((((IN) :(A->bool)->((A->bool)->bool)->bool)
          ((UNIONS :((A->bool)->bool)->A->bool) (EMPTY :(A->bool)->bool)))
         (EMPTY :(A->bool)->bool)))))
     (((!) :((A->bool)->bool)->bool)
      (\(x :A->bool).
       (((!) :(((A->bool)->bool)->bool)->bool)
        (\(s :(A->bool)->bool).
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                (s :(A->bool)->bool)) (EMPTY :(A->bool)->bool))))
            ((((==>) :bool->bool->bool)
              (((!) :((A->bool)->bool)->bool)
               (\(s' :A->bool).
                (((!) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                      (s' :A->bool)) (s :(A->bool)->bool)))
                   ((((==>) :bool->bool->bool)
                     ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                       (t :A->bool)) (s :(A->bool)->bool)))
                    ((((\/) :bool->bool->bool)
                      ((((SUBSET) :(A->bool)->(A->bool)->bool)
                        (s' :A->bool)) (t :A->bool)))
                     ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                      (s' :A->bool))))))))))
             ((((IN) :(A->bool)->((A->bool)->bool)->bool)
               ((UNIONS :((A->bool)->bool)->A->bool) (s :(A->bool)->bool)))
              (s :(A->bool)->bool)))))
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
               ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                 (x :A->bool)) (s :(A->bool)->bool)))
              (EMPTY :(A->bool)->bool))))
           ((((==>) :bool->bool->bool)
             (((!) :((A->bool)->bool)->bool)
              (\(s' :A->bool).
               (((!) :((A->bool)->bool)->bool)
                (\(t :A->bool).
                 ((((==>) :bool->bool->bool)
                   ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                     (s' :A->bool))
                    ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                      (x :A->bool)) (s :(A->bool)->bool))))
                  ((((==>) :bool->bool->bool)
                    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                      (t :A->bool))
                     ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                       (x :A->bool)) (s :(A->bool)->bool))))
                   ((((\/) :bool->bool->bool)
                     ((((SUBSET) :(A->bool)->(A->bool)->bool)
                       (s' :A->bool)) (t :A->bool)))
                    ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                     (s' :A->bool))))))))))
            ((((IN) :(A->bool)->((A->bool)->bool)->bool)
              ((UNIONS :((A->bool)->bool)->A->bool)
               ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                 (x :A->bool)) (s :(A->bool)->bool))))
             ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
               (x :A->bool)) (s :(A->bool)->bool))))))))))) [sufficient2]
    proof
      forall x (s :(A->bool)->bool).
          (~((s :(A->bool)->bool) = {})
           ==> (forall s'.
                    s' IN (s :(A->bool)->bool)
                    ==> (forall t.
                             t IN (s :(A->bool)->bool)
                             ==> s' SUBSET t \/ t SUBSET s'))
           ==> UNIONS (s :(A->bool)->bool) IN (s :(A->bool)->bool))
          ==> ~(x INSERT (s :(A->bool)->bool) = {})
          ==> (x SUBSET x /\
               (forall t.
                    t IN (s :(A->bool)->bool) ==> x SUBSET t \/ t SUBSET x)) /\
              (forall s'.
                   s' IN (s :(A->bool)->bool)
                   ==> (s' SUBSET x \/ x SUBSET s') /\
                       (forall t.
                            t IN (s :(A->bool)->bool)
                            ==> s' SUBSET t \/ t SUBSET s'))
          ==> x UNION UNIONS (s :(A->bool)->bool) IN
              x INSERT (s :(A->bool)->bool) [sufficient3]
      proof
        forall x (s :(A->bool)->bool).
            (~((s :(A->bool)->bool) = {})
             ==> (forall s'.
                      s' IN (s :(A->bool)->bool)
                      ==> (forall t.
                               t IN (s :(A->bool)->bool)
                               ==> s' SUBSET t \/ t SUBSET s'))
             ==> UNIONS (s :(A->bool)->bool) IN (s :(A->bool)->bool))
            ==> (x SUBSET x /\
                 (forall t.
                      t IN (s :(A->bool)->bool) ==> x SUBSET t \/ t SUBSET x)) /\
                (forall s'.
                     s' IN (s :(A->bool)->bool) ==> s' SUBSET x \/ x SUBSET s') /\
                (forall s'.
                     s' IN (s :(A->bool)->bool)
                     ==> (forall t.
                              t IN (s :(A->bool)->bool)
                              ==> s' SUBSET t \/ t SUBSET s'))
            ==> x UNION UNIONS (s :(A->bool)->bool) IN
                x INSERT (s :(A->bool)->bool) [sufficient4]
        proof
          now [sufficient5]
            let s be A->bool;
            let f be (A->bool)->bool;
            thus (~(f = {})
             ==> (forall s.
                      s IN f ==> (forall t. t IN f ==> s SUBSET t \/ t SUBSET s))
             ==> UNIONS f IN f)
            ==> (s SUBSET s /\ (forall t. t IN f ==> s SUBSET t \/ t SUBSET s)) /\
                (forall s'. s' IN f ==> s' SUBSET s \/ s SUBSET s') /\
                (forall s.
                     s IN f ==> (forall t. t IN f ==> s SUBSET t \/ t SUBSET s))
            ==> s UNION UNIONS f IN s INSERT f
            proof
              cases;
              suppose f = {} [case_hyp];
              qed by ASM_REWRITE_TAC [UNIONS_0; IN_INSERT; UNION_EMPTY], case_hyp;
              suppose ~(f = {}) [case_hyp2];
                ((forall s. s IN f ==> (forall t. t IN f ==> s SUBSET t \/ t SUBSET s))
                 ==> UNIONS f IN f)
                ==> (s SUBSET s /\ (forall t. t IN f ==> s SUBSET t \/ t SUBSET s)) /\
                    (forall s'. s' IN f ==> s' SUBSET s \/ s SUBSET s') /\
                    (forall s.
                         s IN f ==> (forall t. t IN f ==> s SUBSET t \/ t SUBSET s))
                ==> s UNION UNIONS f = s \/ s UNION UNIONS f IN f [sufficient6]
                proof
                  now [sufficient7]
                    assume s SUBSET s [hyp];
                    assume forall t. t IN f ==> s SUBSET t \/ t SUBSET s [hyp2];
                    assume forall s'. s' IN f ==> s' SUBSET s \/ s SUBSET s' [hyp3];
                    assume forall s. s IN f ==> (forall t. t IN f ==> s SUBSET t \/ t SUBSET s) [hyp4];
                    thus ((forall s. s IN f ==> (forall t. t IN f ==> s SUBSET t \/ t SUBSET s))
                     ==> UNIONS f IN f)
                    ==> s UNION UNIONS f = s \/ s UNION UNIONS f IN f
                    proof
                      s UNION UNIONS f = s \/ s UNION UNIONS f = UNIONS f [sufficient9] by ASM SET_TAC [], case_hyp2, hyp, hyp2, hyp3, hyp4;
                      UNIONS f IN f ==> s UNION UNIONS f = s \/ s UNION UNIONS f IN f [sufficient8] by MATCH_MP_TAC
                        (MESON []
                           `s UNION t = s \/ s UNION t = t
                          ==> t IN f ==> s UNION t = s \/ s UNION t IN f`), sufficient9;
                    qed by ASM_REWRITE_TAC [], case_hyp2, hyp, hyp2, hyp3, hyp4, sufficient8;
                  end;
                qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), case_hyp2, sufficient7;
              qed by ASM_REWRITE_TAC [UNIONS_0; IN_INSERT; UNION_EMPTY], case_hyp2, sufficient6;
            end;
          end;
        qed by MAP_EVERY X_GEN_TAC [`s:A->bool`; `f:(A->bool)->bool`], sufficient5;
      qed by REWRITE_TAC
        [FORALL_AND_THM;
        TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`;
        NOT_INSERT_EMPTY], sufficient4;
    qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT; UNIONS_INSERT], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let INTERS_IN_CHAIN = Miz3_inline.prove
 (`!f:(A->bool)->bool.
        FINITE f /\ ~(f = {}) /\
        (!s t. s IN f /\ t IN f ==> s SUBSET t \/ t SUBSET s)
        ==> INTERS f IN f`,
  ("@binding:sets.ml:1751:4:INTERS_IN_CHAIN:0", {miz|!(f:(A->bool)->bool). (FINITE f /\
~(f = {}) /\
(forall s t. s IN f /\ t IN f ==> s SUBSET t \/ t SUBSET s)
==> INTERS f IN f)
proof
  forall (f :(A->bool)->bool).
      FINITE (f :(A->bool)->bool)
      ==> ~((f :(A->bool)->bool) = {})
      ==> (forall s t.
               s IN (f :(A->bool)->bool)
               ==> t IN (f :(A->bool)->bool)
               ==> s SUBSET t \/ t SUBSET s)
      ==> INTERS (f :(A->bool)->bool) IN (f :(A->bool)->bool) [sufficient]
  proof
    ((((/\) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
           (EMPTY :(A->bool)->bool)) (EMPTY :(A->bool)->bool))))
       ((((==>) :bool->bool->bool)
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           (((!) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((==>) :bool->bool->bool)
               ((((IN) :(A->bool)->((A->bool)->bool)->bool) (s :A->bool))
                (EMPTY :(A->bool)->bool)))
              ((((==>) :bool->bool->bool)
                ((((IN) :(A->bool)->((A->bool)->bool)->bool) (t :A->bool))
                 (EMPTY :(A->bool)->bool)))
               ((((\/) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (s :A->bool))
                  (t :A->bool)))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool))))))))))
        ((((IN) :(A->bool)->((A->bool)->bool)->bool)
          ((INTERS :((A->bool)->bool)->A->bool) (EMPTY :(A->bool)->bool)))
         (EMPTY :(A->bool)->bool)))))
     (((!) :((A->bool)->bool)->bool)
      (\(x :A->bool).
       (((!) :(((A->bool)->bool)->bool)->bool)
        (\(s :(A->bool)->bool).
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                (s :(A->bool)->bool)) (EMPTY :(A->bool)->bool))))
            ((((==>) :bool->bool->bool)
              (((!) :((A->bool)->bool)->bool)
               (\(s' :A->bool).
                (((!) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                      (s' :A->bool)) (s :(A->bool)->bool)))
                   ((((==>) :bool->bool->bool)
                     ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                       (t :A->bool)) (s :(A->bool)->bool)))
                    ((((\/) :bool->bool->bool)
                      ((((SUBSET) :(A->bool)->(A->bool)->bool)
                        (s' :A->bool)) (t :A->bool)))
                     ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                      (s' :A->bool))))))))))
             ((((IN) :(A->bool)->((A->bool)->bool)->bool)
               ((INTERS :((A->bool)->bool)->A->bool) (s :(A->bool)->bool)))
              (s :(A->bool)->bool)))))
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
               ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                 (x :A->bool)) (s :(A->bool)->bool)))
              (EMPTY :(A->bool)->bool))))
           ((((==>) :bool->bool->bool)
             (((!) :((A->bool)->bool)->bool)
              (\(s' :A->bool).
               (((!) :((A->bool)->bool)->bool)
                (\(t :A->bool).
                 ((((==>) :bool->bool->bool)
                   ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                     (s' :A->bool))
                    ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                      (x :A->bool)) (s :(A->bool)->bool))))
                  ((((==>) :bool->bool->bool)
                    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                      (t :A->bool))
                     ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                       (x :A->bool)) (s :(A->bool)->bool))))
                   ((((\/) :bool->bool->bool)
                     ((((SUBSET) :(A->bool)->(A->bool)->bool)
                       (s' :A->bool)) (t :A->bool)))
                    ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                     (s' :A->bool))))))))))
            ((((IN) :(A->bool)->((A->bool)->bool)->bool)
              ((INTERS :((A->bool)->bool)->A->bool)
               ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                 (x :A->bool)) (s :(A->bool)->bool))))
             ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
               (x :A->bool)) (s :(A->bool)->bool))))))))))) [sufficient2]
    proof
      forall x (s :(A->bool)->bool).
          (~((s :(A->bool)->bool) = {})
           ==> (forall s'.
                    s' IN (s :(A->bool)->bool)
                    ==> (forall t.
                             t IN (s :(A->bool)->bool)
                             ==> s' SUBSET t \/ t SUBSET s'))
           ==> INTERS (s :(A->bool)->bool) IN (s :(A->bool)->bool))
          ==> ~(x INSERT (s :(A->bool)->bool) = {})
          ==> (x SUBSET x /\
               (forall t.
                    t IN (s :(A->bool)->bool) ==> x SUBSET t \/ t SUBSET x)) /\
              (forall s'.
                   s' IN (s :(A->bool)->bool)
                   ==> (s' SUBSET x \/ x SUBSET s') /\
                       (forall t.
                            t IN (s :(A->bool)->bool)
                            ==> s' SUBSET t \/ t SUBSET s'))
          ==> x INTER INTERS (s :(A->bool)->bool) IN
              x INSERT (s :(A->bool)->bool) [sufficient3]
      proof
        forall x (s :(A->bool)->bool).
            (~((s :(A->bool)->bool) = {})
             ==> (forall s'.
                      s' IN (s :(A->bool)->bool)
                      ==> (forall t.
                               t IN (s :(A->bool)->bool)
                               ==> s' SUBSET t \/ t SUBSET s'))
             ==> INTERS (s :(A->bool)->bool) IN (s :(A->bool)->bool))
            ==> (x SUBSET x /\
                 (forall t.
                      t IN (s :(A->bool)->bool) ==> x SUBSET t \/ t SUBSET x)) /\
                (forall s'.
                     s' IN (s :(A->bool)->bool) ==> s' SUBSET x \/ x SUBSET s') /\
                (forall s'.
                     s' IN (s :(A->bool)->bool)
                     ==> (forall t.
                              t IN (s :(A->bool)->bool)
                              ==> s' SUBSET t \/ t SUBSET s'))
            ==> x INTER INTERS (s :(A->bool)->bool) IN
                x INSERT (s :(A->bool)->bool) [sufficient4]
        proof
          now [sufficient5]
            let s be A->bool;
            let f be (A->bool)->bool;
            thus (~(f = {})
             ==> (forall s.
                      s IN f ==> (forall t. t IN f ==> s SUBSET t \/ t SUBSET s))
             ==> INTERS f IN f)
            ==> (s SUBSET s /\ (forall t. t IN f ==> s SUBSET t \/ t SUBSET s)) /\
                (forall s'. s' IN f ==> s' SUBSET s \/ s SUBSET s') /\
                (forall s.
                     s IN f ==> (forall t. t IN f ==> s SUBSET t \/ t SUBSET s))
            ==> s INTER INTERS f IN s INSERT f
            proof
              cases;
              suppose f = {} [case_hyp];
              qed by ASM_REWRITE_TAC [INTERS_0; IN_INSERT; INTER_UNIV], case_hyp;
              suppose ~(f = {}) [case_hyp2];
                ((forall s. s IN f ==> (forall t. t IN f ==> s SUBSET t \/ t SUBSET s))
                 ==> INTERS f IN f)
                ==> (s SUBSET s /\ (forall t. t IN f ==> s SUBSET t \/ t SUBSET s)) /\
                    (forall s'. s' IN f ==> s' SUBSET s \/ s SUBSET s') /\
                    (forall s.
                         s IN f ==> (forall t. t IN f ==> s SUBSET t \/ t SUBSET s))
                ==> s INTER INTERS f = s \/ s INTER INTERS f IN f [sufficient6]
                proof
                  now [sufficient7]
                    assume s SUBSET s [hyp];
                    assume forall t. t IN f ==> s SUBSET t \/ t SUBSET s [hyp2];
                    assume forall s'. s' IN f ==> s' SUBSET s \/ s SUBSET s' [hyp3];
                    assume forall s. s IN f ==> (forall t. t IN f ==> s SUBSET t \/ t SUBSET s) [hyp4];
                    thus ((forall s. s IN f ==> (forall t. t IN f ==> s SUBSET t \/ t SUBSET s))
                     ==> INTERS f IN f)
                    ==> s INTER INTERS f = s \/ s INTER INTERS f IN f
                    proof
                      s INTER INTERS f = s \/ s INTER INTERS f = INTERS f [sufficient9] by ASM SET_TAC [], case_hyp2, hyp, hyp2, hyp3, hyp4;
                      INTERS f IN f ==> s INTER INTERS f = s \/ s INTER INTERS f IN f [sufficient8] by MATCH_MP_TAC
                        (MESON []
                           `s INTER t = s \/ s INTER t = t
                          ==> t IN f ==> s INTER t = s \/ s INTER t IN f`), sufficient9;
                    qed by ASM_REWRITE_TAC [], case_hyp2, hyp, hyp2, hyp3, hyp4, sufficient8;
                  end;
                qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), case_hyp2, sufficient7;
              qed by ASM_REWRITE_TAC [INTERS_0; IN_INSERT; INTER_UNIV], case_hyp2, sufficient6;
            end;
          end;
        qed by MAP_EVERY X_GEN_TAC [`s:A->bool`; `f:(A->bool)->bool`], sufficient5;
      qed by REWRITE_TAC
        [FORALL_AND_THM;
        TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`;
        NOT_INSERT_EMPTY], sufficient4;
    qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT; INTERS_INSERT], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let FINITE_SUBSET_UNIONS_DIRECTED_EQ = Miz3_inline.prove
 (`!f s:A->bool.
        ~(f = {}) /\
        (!t u. t IN f /\ u IN f
               ==> ?v. v IN f /\ t SUBSET v /\ u SUBSET v) /\
        FINITE s
        ==> (s SUBSET UNIONS f <=> ?t. t IN f /\ s SUBSET t)`,
  ("@binding:sets.ml:1769:4:FINITE_SUBSET_UNIONS_DIRECTED_EQ:0", {miz|!(f:(A->bool)->bool) s. (~(f = {}) /\
(forall t u.
     t IN f /\ u IN f
     ==> (exists v. v IN f /\ t SUBSET v /\ u SUBSET v)) /\
FINITE s
==> (s SUBSET UNIONS f <=> (exists t. t IN f /\ s SUBSET t)))
proof
  forall (f :(A->bool)->bool).
      ~((f :(A->bool)->bool) = {})
      ==> (forall t.
               t IN (f :(A->bool)->bool)
               ==> (forall u.
                        u IN (f :(A->bool)->bool)
                        ==> (exists v.
                                 v IN (f :(A->bool)->bool) /\
                                 t SUBSET v /\
                                 u SUBSET v)))
      ==> (forall s.
               FINITE s
               ==> (s SUBSET UNIONS (f :(A->bool)->bool) <=>
                    (exists t. t IN (f :(A->bool)->bool) /\ s SUBSET t))) [sufficient]
  proof
    let f be (A->bool)->bool;
    assume ~(f = {}) [hyp];
    assume forall t.
        t IN f
        ==> (forall u.
                 u IN f ==> (exists v. v IN f /\ t SUBSET v /\ u SUBSET v)) [hyp2];
    ({} SUBSET UNIONS f <=> (exists t. t IN f /\ {} SUBSET t)) /\
    (forall x s.
         (s SUBSET UNIONS f <=> (exists t. t IN f /\ s SUBSET t)) /\
         ~(x IN s) /\
         FINITE s
         ==> (x INSERT s SUBSET UNIONS f <=>
              (exists t. t IN f /\ x INSERT s SUBSET t))) [sufficient2] by (SIMP_TAC [INSERT_SUBSET] THEN ASM SET_TAC []), hyp, hyp2;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let FINITE_SUBSET_UNIONS_CHAIN_EQ = time Miz3_inline.prove
 (`!f s:A->bool.
        ~(f = {}) /\
        (!t u. t IN f /\ u IN f ==> t SUBSET u \/ u SUBSET t) /\
        FINITE s
        ==> (s SUBSET UNIONS f <=> ?t. t IN f /\ s SUBSET t)`,
  ("@binding:sets.ml:1780:4:FINITE_SUBSET_UNIONS_CHAIN_EQ:0", {miz|!(f:(A->bool)->bool) s. (~(f = {}) /\
(forall t u. t IN f /\ u IN f ==> t SUBSET u \/ u SUBSET t) /\
FINITE s
==> (s SUBSET UNIONS f <=> (exists t. t IN f /\ s SUBSET t)))
proof
  let f be (A->bool)->bool;
  let s be A->bool;
  assume ~(f = {}) /\
  (forall t u. t IN f /\ u IN f ==> t SUBSET u \/ u SUBSET t) /\
  FINITE s [hyp];
  ~(f = {}) /\
  (forall t u.
       t IN f /\ u IN f
       ==> (exists v. v IN f /\ t SUBSET v /\ u SUBSET v)) /\
  FINITE s [sufficient] by ASM_MESON_TAC [SUBSET_REFL], hyp;
qed by MATCH_MP_TAC FINITE_SUBSET_UNIONS_DIRECTED_EQ, sufficient;
|miz}));;

let FINITE_SUBSET_UNIONS_CHAIN = Miz3_inline.prove
 (`!f s:A->bool.
        FINITE s /\ s SUBSET UNIONS f /\ ~(f = {}) /\
        (!t u. t IN f /\ u IN f ==> t SUBSET u \/ u SUBSET t)
        ==> ?t. t IN f /\ s SUBSET t`,
  ("@binding:sets.ml:1789:4:FINITE_SUBSET_UNIONS_CHAIN:0", {miz|!(f:(A->bool)->bool) s. (FINITE s /\
s SUBSET UNIONS f /\
~(f = {}) /\
(forall t u. t IN f /\ u IN f ==> t SUBSET u \/ u SUBSET t)
==> (exists t. t IN f /\ s SUBSET t)) by MESON_TAC [FINITE_SUBSET_UNIONS_CHAIN_EQ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Recursion over finite sets; based on Ching-Tsun's code (archive 713).     *)
(* ------------------------------------------------------------------------- *)

let FINREC = new_recursive_definition num_RECURSION
  `(FINREC (f:A->B->B) b s a 0 <=> (s = {}) /\ (a = b)) /\
   (FINREC (f:A->B->B) b s a (SUC n) <=>
                ?x c. x IN s /\
                      FINREC f b (s DELETE x) c n  /\
                      (a = f x c))`;;

let FINREC_1_LEMMA = Miz3_inline.prove
 (`!(f:A->B->B) b s a. FINREC f b s a (SUC 0) <=> ?x. s = {x} /\ a = f x b`,
  ("@binding:sets.ml:1807:4:FINREC_1_LEMMA:0", {miz|!(f:A->B->B) b s a. (FINREC f b s a (SUC 0) <=> (exists x. s = {x} /\ a = f x b))
proof
  forall f b s (a :B).
      (exists (x :A) (c :B).
           (x :A) IN s /\
           (s DELETE (x :A) = {} /\ (c :B) = b) /\
           (a :B) = f (x :A) (c :B)) <=>
      (exists (x :A). s = {(x :A)} /\ (a :B) = f (x :A) b) [sufficient]
  proof
    let f be A->B->B;
    let b be B;
    let s be A->bool;
    let a be B;
    (\x. exists c. x IN s /\ (s DELETE x = {} /\ c = b) /\ a = f x c) =
    (\x. s = {x} /\ a = f x b) [sufficient2]
    proof
      now [sufficient3]
        let x be A;
        thus (exists c. x IN s /\ (s DELETE x = {} /\ c = b) /\ a = f x c) <=>
        s = {x} /\ a = f x b by SET_TAC [];
      end;
    qed by ABS_TAC, sufficient3;
  qed by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [FINREC], sufficient;
|miz}));;

let FINREC_SUC_LEMMA = Miz3_inline.prove
 (`!(f:A->B->B) b.
         (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s)))
         ==> !n s z.
                FINREC f b s z (SUC n)
                ==> !x. x IN s ==> ?w. FINREC f b (s DELETE x) w n /\
                                       (z = f x w)`,
  ("@binding:sets.ml:1812:4:FINREC_SUC_LEMMA:0", {miz|!(f:A->B->B) (b:B).
    (!(x:A) (y:A) (s:B).
         ~((x:A) = (y:A))
         ==> (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (s:B)) =
             (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (s:B)))
    ==> (!(n:num) (s:A->bool) (z:B).
             (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B)
             (b:B)
             (s:A->bool)
             (z:B)
             ((SUC:num->num) (n:num))
             ==> (!(x:A).
                      (x:A) IN (s:A->bool)
                      ==> (?(w:B).
                               (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                               (f:A->B->B)
                               (b:B)
                               ((s:A->bool) DELETE (x:A))
                               (w:B)
                               (n:num) /\
                               (z:B) = (f:A->B->B) (x:A) (w:B)))) [1]
proof
  !(b:B) (f:A->B->B).
      (!(x:A) (y:A) (s:B).
           ~((x:A) = (y:A))
           ==> (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (s:B)) =
               (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (s:B)))
      ==> (!(n:num) (s:A->bool) (z:B).
               (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
               (f:A->B->B)
               (b:B)
               (s:A->bool)
               (z:B)
               ((SUC:num->num) (n:num))
               ==> (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (?(w:B).
                                 (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                                 (f:A->B->B)
                                 (b:B)
                                 ((s:A->bool) DELETE (x:A))
                                 (w:B)
                                 (n:num) /\
                                 (z:B) = (f:A->B->B) (x:A) (w:B)))) [2]
  proof
    let b be B;
    let f be A->B->B;
    (!(x:A) (y:A) (s:B).
         ~((x:A) = (y:A))
         ==> (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (s:B)) =
             (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (s:B)))
    ==> (!(n:num) (s:A->bool) (z:B).
             (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B)
             (b:B)
             (s:A->bool)
             (z:B)
             ((SUC:num->num) (n:num))
             ==> (!(x:A).
                      (x:A) IN (s:A->bool)
                      ==> (?(w:B).
                               (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                               (f:A->B->B)
                               (b:B)
                               ((s:A->bool) DELETE (x:A))
                               (w:B)
                               (n:num) /\
                               (z:B) = (f:A->B->B) (x:A) (w:B)))) [3]
    proof
      assume !(x:A) (y:A) (s:B).
                 ~((x:A) = (y:A))
                 ==> (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (s:B)) =
                     (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (s:B)) [4];
      !(s:A->bool) (z:B).
          (?(x:A).
               (s:A->bool) = {(x:A)} /\ (z:B) = (f:A->B->B) (x:A) (b:B))
          ==> (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (?(w:B).
                            ((s:A->bool) DELETE (x:A) = {} /\
                             (w:B) = (b:B)) /\
                            (z:B) = (f:A->B->B) (x:A) (w:B))) [5]
      proof
        let s be A->bool;
        let z be B;
        !(x:A).
            (z:B) = (f:A->B->B) (x:A) (b:B)
            ==> (s:A->bool) = {(x:A)}
            ==> (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (?(w:B).
                              ((s:A->bool) DELETE (x:A) = {} /\
                               (w:B) = (b:B)) /\
                              (z:B) = (f:A->B->B) (x:A) (w:B))) [6]
        proof
          let x be A;
          assume (z:B) = (f:A->B->B) (x:A) (b:B) [7];
          assume (s:A->bool) = {(x:A)} [8];
          !(x':A).
              (x':A) IN (s:A->bool)
              ==> (?(w:B).
                       ((s:A->bool) DELETE (x':A) = {} /\
                        (w:B) = (b:B)) /\
                       (z:B) = (f:A->B->B) (x':A) (w:B)) [9]
          proof
            let x' be A;
            {(x:A)} DELETE (x:A) = {} [10]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),4,8,7;
            ({(x:A)} DELETE (x:A) = {} /\ (b:B) = (b:B)) /\
            (f:A->B->B) (x:A) (b:B) = (f:A->B->B) (x:A) (b:B) [11]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,8,7,10;
            ?(w:B).
                ({(x:A)} DELETE (x:A) = {} /\ (w:B) = (b:B)) /\
                (f:A->B->B) (x:A) (b:B) = (f:A->B->B) (x:A) (w:B) [12]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "b:B")),4,8,7,11;
            (x':A) = (x:A)
            ==> (?(w:B).
                     ({(x:A)} DELETE (x':A) = {} /\ (w:B) = (b:B)) /\
                     (f:A->B->B) (x:A) (b:B) = (f:A->B->B) (x':A) (w:B)) [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,8,7,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),4,8,7,13;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,8,7,9;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,6;
      !(s:A->bool) (z:B).
          (?(x:A).
               (s:A->bool) = {(x:A)} /\ (z:B) = (f:A->B->B) (x:A) (b:B))
          ==> (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (?(w:B).
                            (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                            (f:A->B->B)
                            (b:B)
                            ((s:A->bool) DELETE (x:A))
                            (w:B)
                            0 /\
                            (z:B) = (f:A->B->B) (x:A) (w:B))) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FINREC]),4,5;
      !(s:A->bool) (z:B).
          (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B)
          (b:B)
          (s:A->bool)
          (z:B)
          ((SUC:num->num) 0)
          ==> (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (?(w:B).
                            (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                            (f:A->B->B)
                            (b:B)
                            ((s:A->bool) DELETE (x:A))
                            (w:B)
                            0 /\
                            (z:B) = (f:A->B->B) (x:A) (w:B))) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FINREC_1_LEMMA]),4,14;
      !(n:num).
          (!(s:A->bool) (z:B).
               (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
               (f:A->B->B)
               (b:B)
               (s:A->bool)
               (z:B)
               ((SUC:num->num) (n:num))
               ==> (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (?(w:B).
                                 (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                                 (f:A->B->B)
                                 (b:B)
                                 ((s:A->bool) DELETE (x:A))
                                 (w:B)
                                 (n:num) /\
                                 (z:B) = (f:A->B->B) (x:A) (w:B))))
          ==> (!(s:A->bool) (z:B).
                   (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                   (f:A->B->B)
                   (b:B)
                   (s:A->bool)
                   (z:B)
                   ((SUC:num->num) ((SUC:num->num) (n:num)))
                   ==> (!(x:A).
                            (x:A) IN (s:A->bool)
                            ==> (?(w:B).
                                     (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                                     (f:A->B->B)
                                     (b:B)
                                     ((s:A->bool) DELETE (x:A))
                                     (w:B)
                                     ((SUC:num->num) (n:num)) /\
                                     (z:B) = (f:A->B->B) (x:A) (w:B)))) [16]
      proof
        let n be num;
        assume !(s:A->bool) (z:B).
                   (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                   (f:A->B->B)
                   (b:B)
                   (s:A->bool)
                   (z:B)
                   ((SUC:num->num) (n:num))
                   ==> (!(x:A).
                            (x:A) IN (s:A->bool)
                            ==> (?(w:B).
                                     (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                                     (f:A->B->B)
                                     (b:B)
                                     ((s:A->bool) DELETE (x:A))
                                     (w:B)
                                     (n:num) /\
                                     (z:B) = (f:A->B->B) (x:A) (w:B))) [17];
        !(s:A->bool) (z:B).
            (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B)
            (b:B)
            (s:A->bool)
            (z:B)
            ((SUC:num->num) ((SUC:num->num) (n:num)))
            ==> (!(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (?(w:B).
                              (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                              (f:A->B->B)
                              (b:B)
                              ((s:A->bool) DELETE (x:A))
                              (w:B)
                              ((SUC:num->num) (n:num)) /\
                              (z:B) = (f:A->B->B) (x:A) (w:B))) [18]
        proof
          let s be A->bool;
          let z be B;
          !(y:A).
              (?(c:B).
                   (y:A) IN (s:A->bool) /\
                   (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                   (f:A->B->B)
                   (b:B)
                   ((s:A->bool) DELETE (y:A))
                   (c:B)
                   ((SUC:num->num) (n:num)) /\
                   (z:B) = (f:A->B->B) (y:A) (c:B))
              ==> (!(x:A).
                       (x:A) IN (s:A->bool)
                       ==> (?(w:B).
                                (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                                (f:A->B->B)
                                (b:B)
                                ((s:A->bool) DELETE (x:A))
                                (w:B)
                                ((SUC:num->num) (n:num)) /\
                                (z:B) = (f:A->B->B) (x:A) (w:B))) [19]
          proof
            let y be A;
            !(c:B).
                (z:B) = (f:A->B->B) (y:A) (c:B)
                ==> (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                    (f:A->B->B)
                    (b:B)
                    ((s:A->bool) DELETE (y:A))
                    (c:B)
                    ((SUC:num->num) (n:num))
                ==> (y:A) IN (s:A->bool)
                ==> (!(x:A).
                         (x:A) IN (s:A->bool)
                         ==> (?(w:B).
                                  (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                                  (f:A->B->B)
                                  (b:B)
                                  ((s:A->bool) DELETE (x:A))
                                  (w:B)
                                  ((SUC:num->num) (n:num)) /\
                                  (z:B) = (f:A->B->B) (x:A) (w:B))) [20]
            proof
              let c be B;
              assume (z:B) = (f:A->B->B) (y:A) (c:B) [21];
              assume (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                     (f:A->B->B)
                     (b:B)
                     ((s:A->bool) DELETE (y:A))
                     (c:B)
                     ((SUC:num->num) (n:num)) [22];
              assume (y:A) IN (s:A->bool) [23];
              !(x:A).
                  (x:A) IN (s:A->bool)
                  ==> (?(w:B).
                           (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                           (f:A->B->B)
                           (b:B)
                           ((s:A->bool) DELETE (x:A))
                           (w:B)
                           ((SUC:num->num) (n:num)) /\
                           (z:B) = (f:A->B->B) (x:A) (w:B)) [24]
              proof
                let x be A;
                (x:A) IN (s:A->bool)
                ==> (?(w:B).
                         (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                         (f:A->B->B)
                         (b:B)
                         ((s:A->bool) DELETE (x:A))
                         (w:B)
                         ((SUC:num->num) (n:num)) /\
                         (z:B) = (f:A->B->B) (x:A) (w:B)) [25]
                proof
                  assume (x:A) IN (s:A->bool) [26];
                  (x:A) = (y:A)
                  ==> (?(w:B).
                           (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                           (f:A->B->B)
                           (b:B)
                           ((s:A->bool) DELETE (x:A))
                           (w:B)
                           ((SUC:num->num) (n:num)) /\
                           (z:B) = (f:A->B->B) (x:A) (w:B)) [27]
                  proof
                    assume (x:A) = (y:A) [28];
                    (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                    (f:A->B->B)
                    (b:B)
                    ((s:A->bool) DELETE (y:A))
                    (c:B)
                    ((SUC:num->num) (n:num)) /\
                    (f:A->B->B) (y:A) (c:B) = (f:A->B->B) (y:A) (c:B) [29]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,17,23,22,21,26,28;
                    ?(w:B).
                        (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                        (f:A->B->B)
                        (b:B)
                        ((s:A->bool) DELETE (y:A))
                        (w:B)
                        ((SUC:num->num) (n:num)) /\
                        (f:A->B->B) (y:A) (c:B) =
                        (f:A->B->B) (y:A) (w:B) [30]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c:B")),4,17,23,22,21,26,28,29;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,17,23,22,21,26,28,30;
                  ~((x:A) = (y:A))
                  ==> (?(w:B).
                           (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                           (f:A->B->B)
                           (b:B)
                           ((s:A->bool) DELETE (x:A))
                           (w:B)
                           ((SUC:num->num) (n:num)) /\
                           (z:B) = (f:A->B->B) (x:A) (w:B)) [31]
                  proof
                    assume ~((x:A) = (y:A)) [32];
                    !(v:B).
                        (c:B) = (f:A->B->B) (x:A) (v:B)
                        ==> (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                            (f:A->B->B)
                            (b:B)
                            ((s:A->bool) DELETE (y:A) DELETE (x:A))
                            (v:B)
                            (n:num)
                        ==> (?(w:B).
                                 (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                                 (f:A->B->B)
                                 (b:B)
                                 ((s:A->bool) DELETE (x:A))
                                 (w:B)
                                 ((SUC:num->num) (n:num)) /\
                                 (f:A->B->B) (y:A) (c:B) =
                                 (f:A->B->B) (x:A) (w:B)) [33]
                    proof
                      let v be B;
                      assume (c:B) = (f:A->B->B) (x:A) (v:B) [34];
                      assume (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                             (f:A->B->B)
                             (b:B)
                             ((s:A->bool) DELETE (y:A) DELETE (x:A))
                             (v:B)
                             (n:num) [35];
                      (y:A) IN (s:A->bool) DELETE (x:A) /\
                      (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                      (f:A->B->B)
                      (b:B)
                      ((s:A->bool) DELETE (y:A) DELETE (x:A))
                      (v:B)
                      (n:num) /\
                      (T:bool) [36]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_DELETE]),4,17,23,21,26,32,35,34;
                      (y:A) IN (s:A->bool) DELETE (x:A) /\
                      (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                      (f:A->B->B)
                      (b:B)
                      ((s:A->bool) DELETE (x:A) DELETE (y:A))
                      (v:B)
                      (n:num) /\
                      (f:A->B->B) (y:A) (v:B) = (f:A->B->B) (y:A) (v:B) [37]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lem =\n  prove\n    ((parse_term \"s DELETE (x:A) DELETE y = s DELETE y DELETE x\"),\n      (SET_TAC [])) in\nONCE_REWRITE_TAC [lem]"),4,17,23,21,26,32,35,34,36;
                      ?(x':A) (c:B).
                          (x':A) IN (s:A->bool) DELETE (x:A) /\
                          (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                          (f:A->B->B)
                          (b:B)
                          ((s:A->bool) DELETE (x:A) DELETE (x':A))
                          (c:B)
                          (n:num) /\
                          (f:A->B->B) (y:A) (v:B) =
                          (f:A->B->B) (x':A) (c:B) [38]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "y:A"; parse_term "v:B"]),4,17,23,21,26,32,35,34,37;
                      ~((y:A) = (x:A)) [39]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,17,23,21,26,32,35,34;
                      (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (v:B)) =
                      (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (v:B)) [40]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,17,23,21,26,32,35,34,39;
                      (?(x':A) (c:B).
                           (x':A) IN (s:A->bool) DELETE (x:A) /\
                           (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                           (f:A->B->B)
                           (b:B)
                           ((s:A->bool) DELETE (x:A) DELETE (x':A))
                           (c:B)
                           (n:num) /\
                           (f:A->B->B) (y:A) (v:B) =
                           (f:A->B->B) (x':A) (c:B)) /\
                      (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (v:B)) =
                      (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (v:B)) [41]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,17,23,21,26,32,35,34,38,40;
                      (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                      (f:A->B->B)
                      (b:B)
                      ((s:A->bool) DELETE (x:A))
                      ((f:A->B->B) (y:A) (v:B))
                      ((SUC:num->num) (n:num)) /\
                      (f:A->B->B) (y:A) (c:B) =
                      (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (v:B)) [42]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINREC]),4,17,23,21,26,32,35,34,41;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(f:A->B->B) y v")),4,17,23,21,26,32,35,34,42;
                    (?(w:B).
                         (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                         (f:A->B->B)
                         (b:B)
                         ((s:A->bool) DELETE (y:A) DELETE (x:A))
                         (w:B)
                         (n:num) /\
                         (c:B) = (f:A->B->B) (x:A) (w:B))
                    ==> (?(w:B).
                             (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                             (f:A->B->B)
                             (b:B)
                             ((s:A->bool) DELETE (x:A))
                             (w:B)
                             ((SUC:num->num) (n:num)) /\
                             (f:A->B->B) (y:A) (c:B) =
                             (f:A->B->B) (x:A) (w:B)) [43]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v:B") STRIP_ASSUME_TAC)),4,17,23,21,26,32,33;
                    ((x:A) IN (s:A->bool) DELETE (y:A)
                     ==> (?(w:B).
                              (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                              (f:A->B->B)
                              (b:B)
                              ((s:A->bool) DELETE (y:A) DELETE (x:A))
                              (w:B)
                              (n:num) /\
                              (c:B) = (f:A->B->B) (x:A) (w:B)))
                    ==> (?(w:B).
                             (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                             (f:A->B->B)
                             (b:B)
                             ((s:A->bool) DELETE (x:A))
                             (w:B)
                             ((SUC:num->num) (n:num)) /\
                             (f:A->B->B) (y:A) (c:B) =
                             (f:A->B->B) (x:A) (w:B)) [44]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_DELETE]),4,17,23,21,26,32,43;
                    (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                    (f:A->B->B)
                    (b:B)
                    ((s:A->bool) DELETE (y:A))
                    (c:B)
                    ((SUC:num->num) (n:num))
                    ==> (?(w:B).
                             (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                             (f:A->B->B)
                             (b:B)
                             ((s:A->bool) DELETE (x:A))
                             (w:B)
                             ((SUC:num->num) (n:num)) /\
                             (f:A->B->B) (y:A) (c:B) =
                             (f:A->B->B) (x:A) (w:B)) [45]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN ((o) MP_TAC (SPEC (parse_term "x:A"))))),4,17,23,21,26,32,44;
                    ?(w:B).
                        (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                        (f:A->B->B)
                        (b:B)
                        ((s:A->bool) DELETE (x:A))
                        (w:B)
                        ((SUC:num->num) (n:num)) /\
                        (f:A->B->B) (y:A) (c:B) =
                        (f:A->B->B) (x:A) (w:B) [46]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "FINREC (f:A->B->B) b (s DELETE y) c (SUC n)")),4,17,23,22,21,26,32,45;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,17,23,22,21,26,32,46;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:A = y")),4,17,23,22,21,26,27,31;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),4,17,23,22,21,25;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "x:A")),4,17,23,22,21,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:B") STRIP_ASSUME_TAC)),4,17,20;
          (?(x:A) (c:B).
               (x:A) IN (s:A->bool) /\
               (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
               (f:A->B->B)
               (b:B)
               ((s:A->bool) DELETE (x:A))
               (c:B)
               ((SUC:num->num) (n:num)) /\
               (z:B) = (f:A->B->B) (x:A) (c:B))
          ==> (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (?(w:B).
                            (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                            (f:A->B->B)
                            (b:B)
                            ((s:A->bool) DELETE (x:A))
                            (w:B)
                            ((SUC:num->num) (n:num)) /\
                            (z:B) = (f:A->B->B) (x:A) (w:B))) [47]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "y:A") MP_TAC)),4,17,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [FINREC]),4,17,47;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT GEN_TAC),4,17,18;
    qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,15,16;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FINREC_UNIQUE_LEMMA = Miz3_inline.prove
 (`!(f:A->B->B) b.
         (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s)))
         ==> !n1 n2 s a1 a2.
                FINREC f b s a1 n1 /\ FINREC f b s a2 n2
                ==> (a1 = a2) /\ (n1 = n2)`,
  ("@binding:sets.ml:1843:4:FINREC_UNIQUE_LEMMA:0", {miz|!(f:A->B->B) b. ((forall x y s. ~(x = y) ==> f x (f y s) = f y (f x s))
==> (forall n1 n2 s a1 a2.
         FINREC f b s a1 n1 /\ FINREC f b s a2 n2
         ==> a1 = a2 /\ n1 = n2))
proof
  let f be A->B->B;
  let b be B;
  assume forall x y s. ~(x = y) ==> f x (f y s) = f y (f x s) [hyp];
  forall n2 s a1 a2.
      FINREC f b s a1 0 /\ FINREC f b s a2 n2 ==> a1 = a2 /\ 0 = n2 [base]
  proof
    forall s a1 a2.
        FINREC f b s a1 0 /\ FINREC f b s a2 0 ==> a1 = a2 /\ 0 = 0 [base2] by (REWRITE_TAC [FINREC] THEN MESON_TAC [NOT_IN_EMPTY]), hyp;
    now [step]
      let n2 be num;
      assume forall s a1 a2.
          FINREC f b s a1 0 /\ FINREC f b s a2 n2 ==> a1 = a2 /\ 0 = n2 [hyp2];
      thus forall s a1 a2.
          FINREC f b s a1 0 /\ FINREC f b s a2 (SUC n2)
          ==> a1 = a2 /\ 0 = SUC n2 by (REWRITE_TAC [FINREC] THEN MESON_TAC [NOT_IN_EMPTY]), hyp, hyp2;
    end;
  qed by INDUCT_TAC, base2, step;
  now [step2]
    let n1 be num;
    assume forall n2 s a1 a2.
        FINREC f b s a1 n1 /\ FINREC f b s a2 n2 ==> a1 = a2 /\ n1 = n2 [hyp3];
    thus forall n2 s a1 a2.
        FINREC f b s a1 (SUC n1) /\ FINREC f b s a2 n2
        ==> a1 = a2 /\ SUC n1 = n2
    proof
      forall s a1 a2.
          FINREC f b s a1 (SUC n1) /\ FINREC f b s a2 0
          ==> a1 = a2 /\ SUC n1 = 0 [base3] by (REWRITE_TAC [FINREC] THEN MESON_TAC [NOT_IN_EMPTY]), hyp, hyp3;
      now [step3]
        let n2 be num;
        assume forall s a1 a2.
            FINREC f b s a1 (SUC n1) /\ FINREC f b s a2 n2
            ==> a1 = a2 /\ SUC n1 = n2 [hyp4];
        thus forall s a1 a2.
            FINREC f b s a1 (SUC n1) /\ FINREC f b s a2 (SUC n2)
            ==> a1 = a2 /\ SUC n1 = SUC n2
        proof
          now [sufficient]
            assume forall b n s z.
                FINREC f b s z (SUC n)
                ==> (forall x.
                         x IN s
                         ==> (exists w. FINREC f b (s DELETE x) w n /\ z = f x w)) [hyp5];
            thus forall s a1 a2.
                FINREC f b s a1 (SUC n1) /\ FINREC f b s a2 (SUC n2)
                ==> a1 = a2 /\ SUC n1 = SUC n2
            proof
              let s be A->bool;
              let a1 a2 be B;
              FINREC f b s a1 (SUC n1) /\ FINREC f b s a2 (SUC n2)
              ==> FINREC f b s a1 (SUC n1)
              ==> a1 = a2 /\ SUC n1 = SUC n2 [sufficient2]
              proof
                now [sufficient3]
                  assume forall x.
                      x IN s ==> (exists w. FINREC f b (s DELETE x) w n1 /\ a1 = f x w) [hyp6];
                  assume forall x.
                      x IN s ==> (exists w. FINREC f b (s DELETE x) w n2 /\ a2 = f x w) [hyp7];
                  thus FINREC f b s a1 (SUC n1) ==> a1 = a2 /\ SUC n1 = SUC n2
                  proof
                    (exists x c. x IN s /\ FINREC f b (s DELETE x) c n1 /\ a1 = f x c)
                    ==> a1 = a2 /\ SUC n1 = SUC n2 [sufficient4]
                    proof
                      now [sufficient5]
                        let c be B;
                        let x be A;
                        assume x IN s [hyp8];
                        assume FINREC f b (s DELETE x) c n1 [hyp9];
                        assume a1 = f x c [hyp10];
                        thus a1 = a2 /\ SUC n1 = SUC n2 by ASM_MESON_TAC [], hyp, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10;
                      end;
                    qed by STRIP_TAC, hyp, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient5;
                  qed by REWRITE_TAC [FINREC], sufficient4;
                end;
              qed by DISCH_THEN (CONJUNCTS_THEN (ANTE_RES_THEN ASSUME_TAC)), hyp, hyp3, hyp4, hyp5, sufficient3;
            qed by DISCH_THEN (fun th -> then_ (MP_TAC (CONJUNCT1 th)) (MP_TAC th)), hyp, hyp3, hyp4, hyp5, sufficient2;
          end;
        qed by IMP_RES_THEN ASSUME_TAC FINREC_SUC_LEMMA, hyp, hyp3, hyp4, sufficient;
      end;
    qed by INDUCT_TAC, base3, step3;
  end;
qed by INDUCT_TAC, base, step2;
|miz}));;

let FINREC_EXISTS_LEMMA = Miz3_inline.prove
 (`!(f:A->B->B) b s. FINITE s ==> ?a n. FINREC f b s a n`,
  ("@binding:sets.ml:1859:4:FINREC_EXISTS_LEMMA:0", {miz|!(f:A->B->B) (b:B) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (?(a:B) (n:num).
             (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B)
             (b:B)
             (s:A->bool)
             (a:B)
             (n:num)) [1]
proof
  let f be A->B->B;
  !(b:B) (s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (?(a:B) (n:num).
               (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
               (f:A->B->B)
               (b:B)
               (s:A->bool)
               (a:B)
               (n:num)) [2]
  proof
    let b be B;
    (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B) (b:B) {}
    (b:B)
    0 [3] by REWRITE_TAC [FINREC];
    ?(a:B) (n:num).
        (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B)
        (b:B)
        {}
        (a:B)
        (n:num) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY EXISTS_TAC [parse_term "b:B"; parse_term "0"]),3;
    !(a:B) (n:num) (x:A) (s:A->bool).
        (FINITE:(A->bool)->bool) (s:A->bool)
        ==> ~((x:A) IN (s:A->bool))
        ==> (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B)
            (b:B)
            (s:A->bool)
            (a:B)
            (n:num)
        ==> (?(a:B) (n:num).
                 (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                 (f:A->B->B)
                 (b:B)
                 ((x:A) INSERT (s:A->bool))
                 (a:B)
                 (n:num)) [5]
    proof
      let a be B;
      let n be num;
      let x be A;
      let s be A->bool;
      assume (FINITE:(A->bool)->bool) (s:A->bool) [6];
      assume ~((x:A) IN (s:A->bool)) [7];
      assume (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B)
             (b:B)
             (s:A->bool)
             (a:B)
             (n:num) [8];
      (x:A) IN (x:A) INSERT (s:A->bool) /\
      (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B) (b:B)
      (((x:A) INSERT (s:A->bool)) DELETE (x:A))
      (a:B)
      (n:num) /\
      (f:A->B->B) (x:A) (a:B) = (f:A->B->B) (x:A) (a:B) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (exec_tactic "let lem =\n  prove\n    ((parse_term \"~(x IN s ) ==> ((x:A INSERT s) DELETE x = s)\"),\n      (SET_TAC [])) in\nFIRST_ASSUM (fun th -> ASM_REWRITE_TAC [MATCH_MP lem th; IN_INSERT])"),8,7,6;
      ?(x':A) (c:B).
          (x':A) IN (x:A) INSERT (s:A->bool) /\
          (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B)
          (b:B)
          (((x:A) INSERT (s:A->bool)) DELETE (x':A))
          (c:B)
          (n:num) /\
          (f:A->B->B) (x:A) (a:B) = (f:A->B->B) (x':A) (c:B) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "x:A"; parse_term "a:B"]),8,7,6,9;
      (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B) (b:B)
      ((x:A) INSERT (s:A->bool))
      ((f:A->B->B) (x:A) (a:B))
      ((SUC:num->num) (n:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FINREC]),8,7,6,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "(f:A->B->B) x a"; parse_term "SUC n"]),8,7,6,11;
    (?(a:B) (n:num).
         (FINREC:(A->B->B)->B->(A->bool)->B->num->bool) (f:A->B->B)
         (b:B)
         {}
         (a:B)
         (n:num)) /\
    (!(x:A) (s:A->bool).
         (?(a:B) (n:num).
              (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
              (f:A->B->B)
              (b:B)
              (s:A->bool)
              (a:B)
              (n:num)) /\
         ~((x:A) IN (s:A->bool)) /\
         (FINITE:(A->bool)->bool) (s:A->bool)
         ==> (?(a:B) (n:num).
                  (FINREC:(A->B->B)->B->(A->bool)->B->num->bool)
                  (f:A->B->B)
                  (b:B)
                  ((x:A) INSERT (s:A->bool))
                  (a:B)
                  (n:num))) [12]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),12;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let FINREC_FUN_LEMMA = Miz3_inline.prove
 (`!P (R:A->B->C->bool).
       (!s. P s ==> ?a n. R s a n) /\
       (!n1 n2 s a1 a2. R s a1 n1 /\ R s a2 n2 ==> (a1 = a2) /\ (n1 = n2))
       ==> ?f. !s a. P s ==> ((?n. R s a n) <=> (f s = a))`,
  ("@binding:sets.ml:1869:4:FINREC_FUN_LEMMA:0", {miz|!P (R:A->B->C->bool). ((forall s. P s ==> (exists a n. R s a n)) /\
(forall n1 n2 s a1 a2. R s a1 n1 /\ R s a2 n2 ==> a1 = a2 /\ n1 = n2)
==> (exists f. forall s a. P s ==> ((exists n. R s a n) <=> f s = a)))
proof
  let P be A->bool;
  let R be A->B->C->bool;
  assume (forall s. P s ==> (exists a n. R s a n)) /\
  (forall n1 n2 s a1 a2. R s a1 n1 /\ R s a2 n2 ==> a1 = a2 /\ n1 = n2) [hyp];
  take \s. @a. exists n. R s a n;
  let s be A;
  let a be B;
  assume P s [hyp2];
  (exists n. R s a n) <=> (@a. exists n. R s a n) = a [sufficient]
  proof
    (exists n. R s a n) ==> (@a. exists n. R s a n) = a [forward]
    proof
      assume exists n. R s a n [given];
      consider n such that R s a n [given_fact] by MESON_TAC, given;
      forall y. (\a. exists n. R s a n) y <=> y = a [sufficient2] by ASM_MESON_TAC [], hyp, hyp2, given_fact;
    qed by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
    (@a. exists n. R s a n) = a ==> (exists n. R s a n) [backward]
    proof
      exists n. R s (@a. exists n. R s a n) n [sufficient3] by (CONV_TAC SELECT_CONV THEN ASM_MESON_TAC []), hyp, hyp2;
    qed by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, hyp2, sufficient3;
  qed by EQ_TAC, forward, backward;
qed by BETA_TAC, hyp, hyp2, sufficient;
|miz}));;

let FINREC_FUN = Miz3_inline.prove
 (`!(f:A->B->B) b.
        (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s)))
        ==> ?g. (g {} = b) /\
                !s x. FINITE s /\ x IN s
                      ==> (g s = f x (g (s DELETE x)))`,
  ("@binding:sets.ml:1880:4:FINREC_FUN:0", {miz|!(f:A->B->B) b. ((forall x y s. ~(x = y) ==> f x (f y s) = f y (f x s))
==> (exists g.
         g {} = b /\
         (forall s x.
              FINITE s /\ x IN s ==> g s = f x (g (s DELETE x)))))
proof
  let f be A->B->B;
  let b be B;
  assume forall x y s. ~(x = y) ==> f x (f y s) = f y (f x s) [hyp];
  (forall b n1 n2 s a1 a2.
       FINREC f b s a1 n1 /\ FINREC f b s a2 n2 ==> a1 = a2 /\ n1 = n2)
  ==> (exists g.
           g {} = b /\
           (forall s x.
                FINITE s /\ x IN s ==> g s = f x (g (s DELETE x)))) [sufficient]
  proof
    (forall n1 n2 s a1 a2.
         FINREC f b s a1 n1 /\ FINREC f b s a2 n2 ==> a1 = a2 /\ n1 = n2)
    ==> (exists g.
             g {} = b /\
             (forall s x.
                  FINITE s /\ x IN s ==> g s = f x (g (s DELETE x)))) [sufficient2]
    proof
      (forall s. FINITE s ==> (exists a n. FINREC f b s a n)) /\
      (forall n1 n2 s a1 a2.
           FINREC f b s a1 n1 /\ FINREC f b s a2 n2 ==> a1 = a2 /\ n1 = n2)
      ==> (exists g.
               g {} = b /\
               (forall s x.
                    FINITE s /\ x IN s ==> g s = f x (g (s DELETE x)))) [sufficient3]
      proof
        (exists f'.
             forall s a.
                 FINITE s ==> ((exists n. FINREC f b s a n) <=> f' s = a))
        ==> (exists g.
                 g {} = b /\
                 (forall s x.
                      FINITE s /\ x IN s ==> g s = f x (g (s DELETE x)))) [sufficient4]
        proof
          assume exists f'.
              forall s a.
                  FINITE s ==> ((exists n. FINREC f b s a n) <=> f' s = a) [given];
          consider g such that forall s a. FINITE s ==> ((exists n. FINREC f b s a n) <=> g s = a) [given_fact] by MESON_TAC, given;
          g {} = b /\
          (forall s x. FINITE s /\ x IN s ==> g s = f x (g (s DELETE x))) [sufficient5]
          proof
            thus g {} = b
            proof
              (FINITE :(A->bool)->bool) {} [first3] by REWRITE_TAC [FINITE_RULES];
              exists n. FINREC f b {} b n [second2]
              proof
                take 0;
              qed by REWRITE_TAC [FINREC];
            qed by SUBGOAL_THEN `FINITE(EMPTY:A->bool)`
              (ANTE_RES_THEN (fun th -> GEN_REWRITE_TAC I [GSYM th])), hyp, given_fact, first3, second2;
            thus forall s x. FINITE s /\ x IN s ==> g s = f x (g (s DELETE x))
            proof
              let s be A->bool;
              let x be A;
              assume FINITE s /\ x IN s [hyp2];
              FINITE s [part] by MESON_TAC, hyp2;
              x IN s [part2] by MESON_TAC, hyp2;
              (forall a. (exists n. FINREC f b s a n) <=> g s = a)
              ==> g s = f x (g (s DELETE x)) [sufficient6]
              proof
                now [sufficient7]
                  assume forall a. g s = a <=> (exists n. FINREC f b s a n) [hyp3];
                  thus g s = f x (g (s DELETE x))
                  proof
                    exists n. FINREC f b s (f x (g (s DELETE x))) n [sufficient8]
                    proof
                      g s = g s <=> (exists n. FINREC f b s (g s) n) [fact] by SPEC `(g:(A->bool)->B) s`, hyp3;
                      (g s = g s <=> (exists n. FINREC f b s (g s) n))
                      ==> (exists n. FINREC f b s (f x (g (s DELETE x))) n) [sufficient9]
                      proof
                        (exists n. FINREC f b s (g s) n)
                        ==> (exists n. FINREC f b s (f x (g (s DELETE x))) n) [sufficient10]
                        proof
                          forall n.
                              FINREC f b s (g s) n
                              ==> (exists n. FINREC f b s (f x (g (s DELETE x))) n) [sufficient11]
                          proof
                            FINREC f b s (g s) 0
                            ==> (exists n. FINREC f b s (f x (g (s DELETE x))) n) [base]
                            proof
                              s = {} /\ (exists n. FINREC f b s b n)
                              ==> (exists n. FINREC f b s (f x (g (s DELETE x))) n) [sufficient12]
                              proof
                                assume s = {} /\ (exists n. FINREC f b s b n) [hyp4];
                                x IN s ==> (exists n. FINREC f b s (f x (g (s DELETE x))) n) [sufficient13] by ASM_REWRITE_TAC [NOT_IN_EMPTY], hyp4;
                              qed by MATCH_MP_TAC, sufficient13, part2;
                            qed by ASM_REWRITE_TAC [FINREC], hyp, given_fact, part, part2, hyp3, sufficient12;
                            now [step]
                              let n be num;
                              assume FINREC f b s (g s) n
                              ==> (exists n. FINREC f b s (f x (g (s DELETE x))) n) [hyp5];
                              thus FINREC f b s (g s) (SUC n)
                              ==> (exists n. FINREC f b s (f x (g (s DELETE x))) n)
                              proof
                                now [sufficient14]
                                  assume forall b n s z.
                                      FINREC f b s z (SUC n)
                                      ==> (forall x.
                                               x IN s
                                               ==> (exists w. FINREC f b (s DELETE x) w n /\ z = f x w)) [hyp6];
                                  thus FINREC f b s (g s) (SUC n)
                                  ==> (exists n. FINREC f b s (f x (g (s DELETE x))) n)
                                  proof
                                    (x IN s ==> (exists w. FINREC f b (s DELETE x) w n /\ g s = f x w))
                                    ==> (exists n. FINREC f b s (f x (g (s DELETE x))) n) [sufficient15]
                                    proof
                                      (exists w.
                                           FINREC f b (s DELETE x) w n /\ (exists n. FINREC f b s (f x w) n))
                                      ==> (exists n. FINREC f b s (f x (g (s DELETE x))) n) [sufficient16]
                                      proof
                                        now [sufficient17]
                                          let w be B;
                                          assume FINREC f b (s DELETE x) w n [hyp7];
                                          assume exists n. FINREC f b s (f x w) n [hyp8];
                                          thus exists n. FINREC f b s (f x (g (s DELETE x))) n
                                          proof
                                            g (s DELETE x) = w [first]
                                            proof
                                              FINITE (s DELETE x) [first2]
                                              proof
                                                exists t. FINITE t /\ s DELETE x SUBSET t [sufficient18]
                                                proof
                                                  take s;
                                                qed by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp, given_fact, part, part2, hyp3, hyp5, hyp6, hyp7, hyp8;
                                              qed by MATCH_MP_TAC FINITE_SUBSET, sufficient18;
                                              FINITE (s DELETE x) ==> g (s DELETE x) = w [second]
                                              proof
                                                exists n. FINREC f b (s DELETE x) w n [sufficient20] by (EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC []), hyp, given_fact, part, part2, hyp3, hyp5, hyp6, hyp7, hyp8;
                                                (forall a.
                                                     g (s DELETE x) = a <=> (exists n. FINREC f b (s DELETE x) a n))
                                                ==> g (s DELETE x) = w [sufficient19] by DISCH_THEN (fun th -> REWRITE_TAC [th]), hyp, given_fact, part, part2, hyp3, hyp5, hyp6, hyp7, hyp8, sufficient20;
                                              qed by DISCH_THEN (ANTE_RES_THEN ((o) MP_TAC GSYM)), hyp, given_fact, part, part2, hyp3, hyp5, hyp6, hyp7, hyp8, sufficient19;
                                            qed by SUBGOAL_THEN `FINITE(s DELETE x:A)` MP_TAC, hyp, given_fact, part, part2, hyp3, hyp5, hyp6, hyp7, hyp8, first2, second;
                                          qed by SUBGOAL_THEN `(g (s DELETE x:A) = w:B)` SUBST1_TAC, hyp, given_fact, part, part2, hyp3, hyp5, hyp6, hyp7, hyp8, first, hyp8;
                                        end;
                                      qed by DISCH_THEN (X_CHOOSE_THEN `w:B` (CONJUNCTS_THEN ASSUME_TAC)), hyp, given_fact, part, part2, hyp3, hyp5, hyp6, sufficient17;
                                    qed by ASM_REWRITE_TAC [], hyp, given_fact, part, part2, hyp3, hyp5, hyp6, sufficient16;
                                  qed by DISCH_THEN (ANTE_RES_THEN ((o) MP_TAC (SPEC `x:A`))), hyp, given_fact, part, part2, hyp3, hyp5, hyp6, sufficient15;
                                end;
                              qed by IMP_RES_THEN ASSUME_TAC FINREC_SUC_LEMMA, hyp, given_fact, part, part2, hyp3, hyp5, sufficient14;
                            end;
                          qed by INDUCT_TAC, base, step;
                        qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient11;
                      qed by REWRITE_TAC [], sufficient10;
                    qed by MATCH_MP_TAC, sufficient9, fact;
                  qed by ASM_REWRITE_TAC [], hyp, given_fact, part, part2, hyp3, sufficient8;
                end;
              qed by DISCH_THEN ((o) ASSUME_TAC GSYM), hyp, given_fact, part, part2, sufficient7;
            qed by ANTE_RES_THEN MP_TAC (ASSUME `FINITE(s:A->bool)`), hyp, given_fact, part, part2, sufficient6;
          end;
        qed by EXISTS_TAC `g:(A->bool)->B`, hyp, given_fact, sufficient5;
      qed by DISCH_THEN ((o) MP_TAC (MATCH_MP FINREC_FUN_LEMMA)), hyp, sufficient4;
    qed by DISCH_THEN
      ((o) MP_TAC
         (CONJ
            (SPECL [`f:A->B->B`; `b:B`] FINREC_EXISTS_LEMMA))), hyp, sufficient3;
  qed by DISCH_THEN ((o) MP_TAC (SPEC `b:B`)), hyp, sufficient2;
qed by IMP_RES_THEN MP_TAC FINREC_UNIQUE_LEMMA, hyp, sufficient;
|miz}));;

let SET_RECURSION_LEMMA = Miz3_inline.prove
 (`!(f:A->B->B) b.
        (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s)))
        ==> ?g. (g {} = b) /\
                !x s. FINITE s
                      ==> (g (x INSERT s) =
                                if x IN s then g s else f x (g s))`,
  ("@binding:sets.ml:1917:4:SET_RECURSION_LEMMA:0", {miz|!(f:A->B->B) b. ((forall x y s. ~(x = y) ==> f x (f y s) = f y (f x s))
==> (exists g.
         g {} = b /\
         (forall x s.
              FINITE s
              ==> g (x INSERT s) = (if x IN s then g s else f x (g s)))))
proof
  let f be A->B->B;
  let b be B;
  (exists g.
       g {} = b /\
       (forall s x. FINITE s /\ x IN s ==> g s = f x (g (s DELETE x))))
  ==> (exists g.
           g {} = b /\
           (forall x s.
                FINITE s
                ==> g (x INSERT s) = (if x IN s then g s else f x (g s)))) [sufficient]
  proof
    now [sufficient2]
      let g be (A->bool)->B;
      assume g {} = b [hyp];
      assume forall s x. FINITE s /\ x IN s ==> g s = f x (g (s DELETE x)) [hyp2];
      thus exists g.
          g {} = b /\
          (forall x s.
               FINITE s
               ==> g (x INSERT s) = (if x IN s then g s else f x (g s)))
      proof
        g {} = b /\
        (forall x s.
             FINITE s ==> g (x INSERT s) = (if x IN s then g s else f x (g s))) [sufficient3]
        proof
          forall x s.
              FINITE s ==> g (x INSERT s) = (if x IN s then g s else f x (g s)) [sufficient4]
          proof
            let x be A;
            let s be A->bool;
            cases;
            suppose x IN s [case_hyp];
              FINITE s ==> g (x INSERT s) = g s [reduced]
              proof
                assume FINITE s [hyp3];
                x INSERT s = s [sufficient5] by (REWRITE_TAC [GSYM ABSORPTION] THEN ASM_REWRITE_TAC []), hyp, hyp2, case_hyp, hyp3;
              qed by AP_TERM_TAC, sufficient5;
            qed by REWRITE_TAC, case_hyp, reduced;
            suppose ~(x IN s) [case_hyp2];
              FINITE s ==> g (x INSERT s) = f x (g s) [reduced2]
              proof
                assume FINITE s [hyp4];
                FINITE (x INSERT s) /\ x IN x INSERT s [first] by (REWRITE_TAC [IN_INSERT] THEN ASM_MESON_TAC [FINITE_RULES]), hyp, hyp2, case_hyp2, hyp4;
                FINITE (x INSERT s) /\ x IN x INSERT s ==> g (x INSERT s) = f x (g s) [second]
                proof
                  (x INSERT s) DELETE x = s [sufficient7] by SET_TAC, case_hyp2;
                  f x (g ((x INSERT s) DELETE x)) = f x (g s) [sufficient6] by REPEAT AP_TERM_TAC, hyp, hyp2, case_hyp2, hyp4, sufficient7;
                qed by DISCH_THEN (ANTE_RES_THEN SUBST1_TAC), hyp, hyp2, case_hyp2, hyp4, sufficient6;
              qed by SUBGOAL_THEN `FINITE(x:A INSERT s) /\ x IN (x INSERT s)` MP_TAC, hyp, hyp2, case_hyp2, hyp4, first, second;
            qed by REWRITE_TAC, case_hyp2, reduced2;
          end;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
      qed by EXISTS_TAC `g:(A->bool)->B`, hyp, hyp2, sufficient3;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `g:(A->bool)->B` STRIP_ASSUME_TAC), sufficient2;
qed by DISCH_THEN ((o) ((o) MP_TAC (SPEC `b:B`)) (MATCH_MP FINREC_FUN)), sufficient;
|miz}));;

let ITSET = new_definition
  `ITSET (f:A->B->B) s b =
        (@g. (g {} = b) /\
             !x s. FINITE s
                   ==> (g (x INSERT s) = if x IN s then g s else f x (g s)))
        s`;;

let FINITE_RECURSION = Miz3_inline.prove
 (`!(f:A->B->B) b.
        (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s)))
        ==> (ITSET f {} b = b) /\
            !x s. FINITE s
                  ==> (ITSET f (x INSERT s) b =
                       if x IN s then ITSET f s b
                                 else f x (ITSET f s b))`,
  ("@binding:sets.ml:1943:4:FINITE_RECURSION:0", {miz|!(f:A->B->B) b. ((forall x y s. ~(x = y) ==> f x (f y s) = f y (f x s))
==> ITSET f {} b = b /\
    (forall x s.
         FINITE s
         ==> ITSET f (x INSERT s) b =
             (if x IN s then ITSET f s b else f x (ITSET f s b))))
proof
  let f be A->B->B;
  let b be B;
  assume forall x y s. ~(x = y) ==> f x (f y s) = f y (f x s) [hyp];
  exists g.
      g {} = b /\
      (forall x s.
           FINITE s
           ==> g (x INSERT s) = (if x IN s then g s else f x (g s))) [sufficient2] by MATCH_MP_TAC SET_RECURSION_LEMMA, hyp;
  (@g.
       g {} = b /\
       (forall x s.
            FINITE s
            ==> g (x INSERT s) = (if x IN s then g s else f x (g s))))
  {} =
  b /\
  (forall x s.
       FINITE s
       ==> (@g.
                g {} = b /\
                (forall x s.
                     FINITE s
                     ==> g (x INSERT s) =
                         (if x IN s then g s else f x (g s))))
           (x INSERT s) =
           (if x IN s
            then (@g.
                      g {} = b /\
                      (forall x s.
                           FINITE s
                           ==> g (x INSERT s) =
                               (if x IN s then g s else f x (g s))))
                 s
            else f x
                 ((@g.
                       g {} = b /\
                       (forall x s.
                            FINITE s
                            ==> g (x INSERT s) =
                                (if x IN s then g s else f x (g s))))
                 s))) [sufficient] by CONV_TAC SELECT_CONV, hyp, sufficient2;
qed by REWRITE_TAC [ITSET], sufficient;
|miz}));;

let FINITE_RECURSION_DELETE = Miz3_inline.prove
 (`!(f:A->B->B) b.
        (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s)))
        ==> (ITSET f {} b = b) /\
            !x s. FINITE s
                  ==> (ITSET f s b =
                       if x IN s then f x (ITSET f (s DELETE x) b)
                                 else ITSET f (s DELETE x) b)`,
  ("@binding:sets.ml:1955:4:FINITE_RECURSION_DELETE:0", {miz|!(f:A->B->B) b. ((forall x y s. ~(x = y) ==> f x (f y s) = f y (f x s))
==> ITSET f {} b = b /\
    (forall x s.
         FINITE s
         ==> ITSET f s b =
             (if x IN s
              then f x (ITSET f (s DELETE x) b)
              else ITSET f (s DELETE x) b)))
proof
  let f be A->B->B;
  let b be B;
  (forall b.
       ITSET f {} b = b /\
       (forall x s.
            FINITE s
            ==> ITSET f (x INSERT s) b =
                (if x IN s then ITSET f s b else f x (ITSET f s b))))
  ==> ITSET f {} b = b /\
      (forall x s.
           FINITE s
           ==> ITSET f s b =
               (if x IN s
                then f x (ITSET f (s DELETE x) b)
                else ITSET f (s DELETE x) b)) [sufficient]
  proof
    now [sufficient2]
      assume ITSET f {} b = b [hyp];
      assume forall x s.
          FINITE s
          ==> ITSET f (x INSERT s) b =
              (if x IN s then ITSET f s b else f x (ITSET f s b)) [hyp2];
      thus ITSET f {} b = b /\
      (forall x s.
           FINITE s
           ==> ITSET f s b =
               (if x IN s
                then f x (ITSET f (s DELETE x) b)
                else ITSET f (s DELETE x) b))
      proof
        forall x s.
            FINITE s
            ==> ITSET f s b =
                (if x IN s
                 then f x (ITSET f (s DELETE x) b)
                 else ITSET f (s DELETE x) b) [sufficient3]
        proof
          let x be A;
          let s be A->bool;
          cases;
          suppose x IN s [case_hyp];
            s = x INSERT (s DELETE x) [sufficient11] by SET_TAC, case_hyp;
            ITSET f s = ITSET f (x INSERT (s DELETE x)) [sufficient10] by AP_TERM_TAC, sufficient11;
            ITSET f s b = ITSET f (x INSERT (s DELETE x)) b [sufficient9] by AP_THM_TAC, hyp, hyp2, case_hyp, sufficient10;
            ITSET f (x INSERT (s DELETE x)) b = f x (ITSET f (s DELETE x) b)
            ==> ITSET f s b = f x (ITSET f (s DELETE x) b) [sufficient8] by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, hyp2, case_hyp, sufficient9;
            ITSET f (x INSERT (s DELETE x)) b =
            (if x IN s DELETE x
             then ITSET f (s DELETE x) b
             else f x (ITSET f (s DELETE x) b))
            ==> ITSET f s b = f x (ITSET f (s DELETE x) b) [sufficient7] by REWRITE_TAC [IN_DELETE], sufficient8;
            (forall x'.
                 ITSET f (x' INSERT (s DELETE x)) b =
                 (if x' IN s DELETE x
                  then ITSET f (s DELETE x) b
                  else f x' (ITSET f (s DELETE x) b)))
            ==> ITSET f s b = f x (ITSET f (s DELETE x) b) [sufficient6] by DISCH_THEN ((o) MP_TAC (SPEC `x:A`)), hyp, hyp2, case_hyp, sufficient7;
            (forall x. FINITE (s DELETE x))
            ==> ITSET f s b = f x (ITSET f (s DELETE x) b) [sufficient5] by DISCH_THEN ((o) (ANTE_RES_THEN MP_TAC) (SPEC `x:A`)), hyp, hyp2, case_hyp, sufficient6;
            FINITE s ==> ITSET f s b = f x (ITSET f (s DELETE x) b) [sufficient4] by DISCH_THEN ((o) MP_TAC (MATCH_MP FINITE_DELETE_IMP)), hyp, hyp2, case_hyp, sufficient5;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, case_hyp, sufficient4;
          suppose ~(x IN s) [case_hyp2];
            FINITE s ==> ITSET f s b = ITSET f (s DELETE x) b [sufficient12]
            proof
              assume FINITE s [hyp3];
              s = s DELETE x [sufficient14] by SET_TAC, case_hyp2;
              ITSET f s = ITSET f (s DELETE x) [sufficient13] by AP_TERM_TAC, sufficient14;
            qed by AP_THM_TAC, hyp, hyp2, case_hyp2, hyp3, sufficient13;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, case_hyp2, sufficient12;
        end;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
    end;
  qed by DISCH_THEN ((o) STRIP_ASSUME_TAC (SPEC `b:B`)), sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP FINITE_RECURSION)), sufficient;
|miz}));;

let ITSET_EQ = Miz3_inline.prove
 (`!s (f:A->B->B) g b.
        FINITE(s) /\ (!x. x IN s ==> (f x = g x)) /\
        (!x y s. ~(x = y) ==> (f x (f y s) = f y (f x s))) /\
        (!x y s. ~(x = y) ==> (g x (g y s) = g y (g x s)))
        ==> (ITSET f s b = ITSET g s b)`,
  ("@binding:sets.ml:1974:4:ITSET_EQ:0", {miz|!(s:A->bool) (f:A->B->B) (g:A->B->B) (b:B).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool) ==> (f:A->B->B) (x:A) = (g:A->B->B) (x:A)) /\
    (!(x:A) (y:A) (s:B).
         ~((x:A) = (y:A))
         ==> (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (s:B)) =
             (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (s:B))) /\
    (!(x:A) (y:A) (s:B).
         ~((x:A) = (y:A))
         ==> (g:A->B->B) (x:A) ((g:A->B->B) (y:A) (s:B)) =
             (g:A->B->B) (y:A) ((g:A->B->B) (x:A) (s:B)))
    ==> (ITSET:(A->B->B)->(A->bool)->B->B) (f:A->B->B) (s:A->bool)
        (b:B) =
        (ITSET:(A->B->B)->(A->bool)->B->B) (g:A->B->B) (s:A->bool)
        (b:B) [1]
proof
  !(f:A->B->B) (g:A->B->B) (x:A) (s:A->bool) (b:B).
      (!(x:A) (y:A).
           ~((x:A) = (y:A))
           ==> (!(s:B).
                    (g:A->B->B) (x:A) ((g:A->B->B) (y:A) (s:B)) =
                    (g:A->B->B) (y:A) ((g:A->B->B) (x:A) (s:B))))
      ==> (!(x:A) (y:A).
               ~((x:A) = (y:A))
               ==> (!(s:B).
                        (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (s:B)) =
                        (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (s:B))))
      ==> (!(x':A).
               (x':A) = (x:A) \/ (x':A) IN (s:A->bool)
               ==> (f:A->B->B) (x':A) = (g:A->B->B) (x':A))
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> ~((x:A) IN (s:A->bool))
      ==> (!(f:A->B->B) (g:A->B->B).
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (f:A->B->B) (x:A) = (g:A->B->B) (x:A)) /\
               (!(x:A) (y:A).
                    ~((x:A) = (y:A))
                    ==> (!(s:B).
                             (f:A->B->B) (x:A)
                             ((f:A->B->B) (y:A) (s:B)) =
                             (f:A->B->B) (y:A)
                             ((f:A->B->B) (x:A) (s:B)))) /\
               (!(x:A) (y:A).
                    ~((x:A) = (y:A))
                    ==> (!(s:B).
                             (g:A->B->B) (x:A)
                             ((g:A->B->B) (y:A) (s:B)) =
                             (g:A->B->B) (y:A)
                             ((g:A->B->B) (x:A) (s:B))))
               ==> (!(b:B).
                        (ITSET:(A->B->B)->(A->bool)->B->B) (f:A->B->B)
                        (s:A->bool)
                        (b:B) =
                        (ITSET:(A->B->B)->(A->bool)->B->B) (g:A->B->B)
                        (s:A->bool)
                        (b:B)))
      ==> (g:A->B->B) (x:A)
          ((ITSET:(A->B->B)->(A->bool)->B->B) (f:A->B->B) (s:A->bool)
          (b:B)) =
          (g:A->B->B) (x:A)
          ((ITSET:(A->B->B)->(A->bool)->B->B) (g:A->B->B) (s:A->bool)
          (b:B)) [2]
  proof
    let f g be A->B->B;
    let x be A;
    let s be A->bool;
    let b be B;
    assume !(x:A) (y:A).
               ~((x:A) = (y:A))
               ==> (!(s:B).
                        (g:A->B->B) (x:A) ((g:A->B->B) (y:A) (s:B)) =
                        (g:A->B->B) (y:A) ((g:A->B->B) (x:A) (s:B))) [3];
    assume !(x:A) (y:A).
               ~((x:A) = (y:A))
               ==> (!(s:B).
                        (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (s:B)) =
                        (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (s:B))) [4];
    assume !(x':A).
               (x':A) = (x:A) \/ (x':A) IN (s:A->bool)
               ==> (f:A->B->B) (x':A) = (g:A->B->B) (x':A) [5];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [6];
    assume ~((x:A) IN (s:A->bool)) [7];
    assume !(f:A->B->B) (g:A->B->B).
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (f:A->B->B) (x:A) = (g:A->B->B) (x:A)) /\
               (!(x:A) (y:A).
                    ~((x:A) = (y:A))
                    ==> (!(s:B).
                             (f:A->B->B) (x:A)
                             ((f:A->B->B) (y:A) (s:B)) =
                             (f:A->B->B) (y:A)
                             ((f:A->B->B) (x:A) (s:B)))) /\
               (!(x:A) (y:A).
                    ~((x:A) = (y:A))
                    ==> (!(s:B).
                             (g:A->B->B) (x:A)
                             ((g:A->B->B) (y:A) (s:B)) =
                             (g:A->B->B) (y:A)
                             ((g:A->B->B) (x:A) (s:B))))
               ==> (!(b:B).
                        (ITSET:(A->B->B)->(A->bool)->B->B) (f:A->B->B)
                        (s:A->bool)
                        (b:B) =
                        (ITSET:(A->B->B)->(A->bool)->B->B) (g:A->B->B)
                        (s:A->bool)
                        (b:B)) [8];
    (!(x:A).
         (x:A) IN (s:A->bool) ==> (f:A->B->B) (x:A) = (g:A->B->B) (x:A)) /\
    (!(x:A) (y:A) (s:B).
         ~((x:A) = (y:A))
         ==> (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (s:B)) =
             (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (s:B))) /\
    (!(x:A) (y:A) (s:B).
         ~((x:A) = (y:A))
         ==> (g:A->B->B) (x:A) ((g:A->B->B) (y:A) (s:B)) =
             (g:A->B->B) (y:A) ((g:A->B->B) (x:A) (s:B))) [9]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,5,4,3;
    (ITSET:(A->B->B)->(A->bool)->B->B) (f:A->B->B) (s:A->bool) (b:B) =
    (ITSET:(A->B->B)->(A->bool)->B->B) (g:A->B->B) (s:A->bool) (b:B) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM]))),8,7,6,5,4,3,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),8,7,6,5,4,3,10;
  !(x:A) (s:A->bool).
      (!(f:A->B->B) (g:A->B->B).
           (!(x:A).
                (x:A) IN (s:A->bool)
                ==> (f:A->B->B) (x:A) = (g:A->B->B) (x:A)) /\
           (!(x:A) (y:A).
                ~((x:A) = (y:A))
                ==> (!(s:B).
                         (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (s:B)) =
                         (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (s:B)))) /\
           (!(x:A) (y:A).
                ~((x:A) = (y:A))
                ==> (!(s:B).
                         (g:A->B->B) (x:A) ((g:A->B->B) (y:A) (s:B)) =
                         (g:A->B->B) (y:A) ((g:A->B->B) (x:A) (s:B))))
           ==> (!(b:B).
                    (ITSET:(A->B->B)->(A->bool)->B->B) (f:A->B->B)
                    (s:A->bool)
                    (b:B) =
                    (ITSET:(A->B->B)->(A->bool)->B->B) (g:A->B->B)
                    (s:A->bool)
                    (b:B))) /\
      ~((x:A) IN (s:A->bool)) /\
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(f:A->B->B) (g:A->B->B).
               (!(x':A).
                    (x':A) = (x:A) \/ (x':A) IN (s:A->bool)
                    ==> (f:A->B->B) (x':A) = (g:A->B->B) (x':A)) /\
               (!(x:A) (y:A).
                    ~((x:A) = (y:A))
                    ==> (!(s:B).
                             (f:A->B->B) (x:A)
                             ((f:A->B->B) (y:A) (s:B)) =
                             (f:A->B->B) (y:A)
                             ((f:A->B->B) (x:A) (s:B)))) /\
               (!(x:A) (y:A).
                    ~((x:A) = (y:A))
                    ==> (!(s:B).
                             (g:A->B->B) (x:A)
                             ((g:A->B->B) (y:A) (s:B)) =
                             (g:A->B->B) (y:A)
                             ((g:A->B->B) (x:A) (s:B))))
               ==> (!(b:B).
                        (g:A->B->B) (x:A)
                        ((ITSET:(A->B->B)->(A->bool)->B->B) (f:A->B->B)
                         (s:A->bool)
                        (b:B)) =
                        (g:A->B->B) (x:A)
                        ((ITSET:(A->B->B)->(A->bool)->B->B) (g:A->B->B)
                         (s:A->bool)
                        (b:B)))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (!(f:A->B->B) (g:A->B->B).
       (!(x:A). (x:A) IN {} ==> (f:A->B->B) (x:A) = (g:A->B->B) (x:A)) /\
       (!(x:A) (y:A).
            ~((x:A) = (y:A))
            ==> (!(s:B).
                     (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (s:B)) =
                     (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (s:B)))) /\
       (!(x:A) (y:A).
            ~((x:A) = (y:A))
            ==> (!(s:B).
                     (g:A->B->B) (x:A) ((g:A->B->B) (y:A) (s:B)) =
                     (g:A->B->B) (y:A) ((g:A->B->B) (x:A) (s:B))))
       ==> (!(b:B).
                (ITSET:(A->B->B)->(A->bool)->B->B) (f:A->B->B) {} (b:B) =
                (ITSET:(A->B->B)->(A->bool)->B->B) (g:A->B->B) {} (b:B))) /\
  (!(x:A) (s:A->bool).
       (!(f:A->B->B) (g:A->B->B).
            (!(x:A).
                 (x:A) IN (s:A->bool)
                 ==> (f:A->B->B) (x:A) = (g:A->B->B) (x:A)) /\
            (!(x:A) (y:A).
                 ~((x:A) = (y:A))
                 ==> (!(s:B).
                          (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (s:B)) =
                          (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (s:B)))) /\
            (!(x:A) (y:A).
                 ~((x:A) = (y:A))
                 ==> (!(s:B).
                          (g:A->B->B) (x:A) ((g:A->B->B) (y:A) (s:B)) =
                          (g:A->B->B) (y:A) ((g:A->B->B) (x:A) (s:B))))
            ==> (!(b:B).
                     (ITSET:(A->B->B)->(A->bool)->B->B) (f:A->B->B)
                     (s:A->bool)
                     (b:B) =
                     (ITSET:(A->B->B)->(A->bool)->B->B) (g:A->B->B)
                     (s:A->bool)
                     (b:B))) /\
       ~((x:A) IN (s:A->bool)) /\
       (FINITE:(A->bool)->bool) (s:A->bool)
       ==> (!(f:A->B->B) (g:A->B->B).
                (!(x':A).
                     (x':A) IN (x:A) INSERT (s:A->bool)
                     ==> (f:A->B->B) (x':A) = (g:A->B->B) (x':A)) /\
                (!(x:A) (y:A).
                     ~((x:A) = (y:A))
                     ==> (!(s:B).
                              (f:A->B->B) (x:A)
                              ((f:A->B->B) (y:A) (s:B)) =
                              (f:A->B->B) (y:A)
                              ((f:A->B->B) (x:A) (s:B)))) /\
                (!(x:A) (y:A).
                     ~((x:A) = (y:A))
                     ==> (!(s:B).
                              (g:A->B->B) (x:A)
                              ((g:A->B->B) (y:A) (s:B)) =
                              (g:A->B->B) (y:A)
                              ((g:A->B->B) (x:A) (s:B))))
                ==> (!(b:B).
                         (ITSET:(A->B->B)->(A->bool)->B->B) (f:A->B->B)
                         ((x:A) INSERT (s:A->bool))
                         (b:B) =
                         (ITSET:(A->B->B)->(A->bool)->B->B) (g:A->B->B)
                         ((x:A) INSERT (s:A->bool))
                         (b:B)))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FINITE_RECURSION; NOT_IN_EMPTY; IN_INSERT]),11;
  !(s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(f:A->B->B) (g:A->B->B).
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (f:A->B->B) (x:A) = (g:A->B->B) (x:A)) /\
               (!(x:A) (y:A).
                    ~((x:A) = (y:A))
                    ==> (!(s:B).
                             (f:A->B->B) (x:A)
                             ((f:A->B->B) (y:A) (s:B)) =
                             (f:A->B->B) (y:A)
                             ((f:A->B->B) (x:A) (s:B)))) /\
               (!(x:A) (y:A).
                    ~((x:A) = (y:A))
                    ==> (!(s:B).
                             (g:A->B->B) (x:A)
                             ((g:A->B->B) (y:A) (s:B)) =
                             (g:A->B->B) (y:A)
                             ((g:A->B->B) (x:A) (s:B))))
               ==> (!(b:B).
                        (ITSET:(A->B->B)->(A->bool)->B->B) (f:A->B->B)
                        (s:A->bool)
                        (b:B) =
                        (ITSET:(A->B->B)->(A->bool)->B->B) (g:A->B->B)
                        (s:A->bool)
                        (b:B))) [13]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),12;
  !(s:A->bool) (f:A->B->B) (g:A->B->B) (b:B).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (f:A->B->B) (x:A) = (g:A->B->B) (x:A)) /\
          (!(x:A) (y:A) (s:B).
               ~((x:A) = (y:A))
               ==> (f:A->B->B) (x:A) ((f:A->B->B) (y:A) (s:B)) =
                   (f:A->B->B) (y:A) ((f:A->B->B) (x:A) (s:B))) /\
          (!(x:A) (y:A) (s:B).
               ~((x:A) = (y:A))
               ==> (g:A->B->B) (x:A) ((g:A->B->B) (y:A) (s:B)) =
                   (g:A->B->B) (y:A) ((g:A->B->B) (x:A) (s:B)))
      ==> (ITSET:(A->B->B)->(A->bool)->B->B) (f:A->B->B) (s:A->bool)
          (b:B) =
          (ITSET:(A->B->B)->(A->bool)->B->B) (g:A->B->B) (s:A->bool)
          (b:B) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),13;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),14;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cardinality.                                                              *)
(* ------------------------------------------------------------------------- *)

let CARD = new_definition
 `CARD (s:A->bool) = ITSET (\x n. SUC n) s 0`;;

let CARD_CLAUSES = Miz3_inline.prove
 (`(CARD ({}:A->bool) = 0) /\
   (!(x:A) s. FINITE s ==>
                 (CARD (x INSERT s) =
                      if x IN s then CARD s else SUC(CARD s)))`,
  ("@binding:sets.ml:1995:4:CARD_CLAUSES:0", {miz|(CARD :(A->bool)->num) {} = 0 /\
(forall x s.
     FINITE s
     ==> (CARD :(A->bool)->num) (x INSERT s) =
         (if x IN s
          then (CARD :(A->bool)->num) s
          else SUC ((CARD :(A->bool)->num) s))) by (MP_TAC
  (ISPECL [`\(x:A) n. SUC n`; `0`] FINITE_RECURSION) THEN REWRITE_TAC [CARD]);
|miz}));;

let CARD_UNION = Miz3_inline.prove
 (`!(s:A->bool) t. FINITE(s) /\ FINITE(t) /\ (s INTER t = EMPTY)
         ==> (CARD (s UNION t) = CARD s + CARD t)`,
  ("@binding:sets.ml:2003:4:CARD_UNION:0", {miz|!(s:A->bool) t. (FINITE s /\ FINITE t /\ s INTER t = {}
==> CARD (s UNION t) = CARD s + CARD t)
proof
  forall (s :A->bool) t.
      FINITE (s :A->bool)
      ==> FINITE t /\ (s :A->bool) INTER t = {}
      ==> CARD ((s :A->bool) UNION t) = CARD (s :A->bool) + CARD t [sufficient]
  proof
    forall (s :A->bool).
        FINITE (s :A->bool)
        ==> (forall t.
                 FINITE t /\ (s :A->bool) INTER t = {}
                 ==> CARD ((s :A->bool) UNION t) =
                     CARD (s :A->bool) + CARD t) [sufficient2]
    proof
      ((((/\) :bool->bool->bool)
        (((!) :((A->bool)->bool)->bool)
         (\(t :A->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((FINITE :(A->bool)->bool) (t :A->bool)))
             ((((=) :(A->bool)->(A->bool)->bool)
               ((((INTER) :(A->bool)->(A->bool)->A->bool) (EMPTY :A->bool))
                (t :A->bool))) (EMPTY :A->bool))))
           ((((=) :num->num->bool)
             ((CARD :(A->bool)->num)
              ((((UNION) :(A->bool)->(A->bool)->A->bool) (EMPTY :A->bool))
               (t :A->bool))))
            ((((+) :num->num->num) ((CARD :(A->bool)->num) (EMPTY :A->bool)))
             ((CARD :(A->bool)->num) (t :A->bool))))))))
       (((!) :(A->bool)->bool)
        (\(x :A).
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :((A->bool)->bool)->bool)
                (\(t :A->bool).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((FINITE :(A->bool)->bool) (t :A->bool)))
                    ((((=) :(A->bool)->(A->bool)->bool)
                      ((((INTER) :(A->bool)->(A->bool)->A->bool)
                        (s :A->bool)) (t :A->bool))) (EMPTY :A->bool))))
                  ((((=) :num->num->bool)
                    ((CARD :(A->bool)->num)
                     ((((UNION) :(A->bool)->(A->bool)->A->bool) (s :A->bool))
                      (t :A->bool))))
                   ((((+) :num->num->num)
                     ((CARD :(A->bool)->num) (s :A->bool)))
                    ((CARD :(A->bool)->num) (t :A->bool))))))))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
               ((FINITE :(A->bool)->bool) (s :A->bool)))))
            (((!) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((FINITE :(A->bool)->bool) (t :A->bool)))
                 ((((=) :(A->bool)->(A->bool)->bool)
                   ((((INTER) :(A->bool)->(A->bool)->A->bool)
                     ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                      (s :A->bool))) (t :A->bool))) (EMPTY :A->bool))))
               ((((=) :num->num->bool)
                 ((CARD :(A->bool)->num)
                  ((((UNION) :(A->bool)->(A->bool)->A->bool)
                    ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool)))
                   (t :A->bool))))
                ((((+) :num->num->num)
                  ((CARD :(A->bool)->num)
                   ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))
                 ((CARD :(A->bool)->num) (t :A->bool))))))))))))) [sufficient3]
      proof
        forall x s.
            (forall (t :A->bool).
                 FINITE (t :A->bool) /\ s INTER (t :A->bool) = {}
                 ==> CARD (s UNION (t :A->bool)) = CARD s + CARD (t :A->bool)) /\
            ~(x IN s) /\
            FINITE s
            ==> (forall (t :A->bool).
                     FINITE (t :A->bool) /\ x INSERT s INTER (t :A->bool) = {}
                     ==> CARD (x INSERT s UNION (t :A->bool)) =
                         CARD (x INSERT s) + CARD (t :A->bool)) [sufficient4]
        proof
          let x be A;
          let s be A->bool;
          assume (forall t.
               FINITE t /\ s INTER t = {} ==> CARD (s UNION t) = CARD s + CARD t) /\
          ~(x IN s) /\
          FINITE s [hyp];
          forall t.
              FINITE t /\ s INTER t = {} ==> CARD (s UNION t) = CARD s + CARD t [part] by MESON_TAC, hyp;
          ~(x IN s) [part2] by MESON_TAC, hyp;
          FINITE s [part3] by MESON_TAC, hyp;
          let t be A->bool;
          assume FINITE t /\ x INSERT s INTER t = {} [hyp2];
          FINITE t [part4] by MESON_TAC, hyp2;
          x INSERT s INTER t = {} [part5] by MESON_TAC, hyp2;
          x INSERT s UNION t = x INSERT (s UNION t) [first] by SET_TAC [], part, part2, part3, part4, part5;
          CARD (x INSERT (s UNION t)) = CARD (x INSERT s) + CARD t [second]
          proof
            FINITE (s UNION t) /\ FINITE s [first2]
            proof
              FINITE s /\ FINITE t [sufficient6] by ASM_REWRITE_TAC [], part3, part4;
              FINITE (s UNION t) [sufficient5] by MATCH_MP_TAC FINITE_UNION_IMP, sufficient6;
            qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, sufficient5;
            now [second2]
              assume FINITE (s UNION t) [hyp3];
              thus CARD (x INSERT (s UNION t)) = CARD (x INSERT s) + CARD t
              proof
                (FINITE s
                 ==> CARD (x INSERT s) = (if x IN s then CARD s else SUC (CARD s)))
                ==> CARD (x INSERT (s UNION t)) = CARD (x INSERT s) + CARD t [sufficient7]
                proof
                  (FINITE (s UNION t)
                   ==> CARD (x INSERT (s UNION t)) =
                       (if x IN s UNION t
                        then CARD (s UNION t)
                        else SUC (CARD (s UNION t))))
                  ==> (FINITE s
                       ==> CARD (x INSERT s) = (if x IN s then CARD s else SUC (CARD s)))
                  ==> CARD (x INSERT (s UNION t)) = CARD (x INSERT s) + CARD t [sufficient8]
                  proof
                    CARD (x INSERT (s UNION t)) =
                    (if x IN s UNION t then CARD (s UNION t) else SUC (CARD (s UNION t)))
                    ==> CARD (x INSERT s) = SUC (CARD s)
                    ==> CARD (x INSERT (s UNION t)) = CARD (x INSERT s) + CARD t [sufficient9]
                    proof
                      assume CARD (x INSERT (s UNION t)) =
                      (if x IN s UNION t then CARD (s UNION t) else SUC (CARD (s UNION t))) [hyp4];
                      assume CARD (x INSERT s) = SUC (CARD s) [hyp5];
                      (if x IN s UNION t then CARD (s UNION t) else SUC (CARD (s UNION t))) =
                      SUC (CARD s) + CARD t [sufficient10]
                      proof
                        ~(x IN s UNION t) [fact]
                        proof
                          x INSERT s INTER t = {} ==> ~(x IN t) [sufficient15] by (REWRITE_TAC [EXTENSION; IN_INSERT; IN_INTER; NOT_IN_EMPTY] THEN MESON_TAC []), part, part2, part3, part4, hyp3, hyp4, hyp5;
                          ~(x IN t) [sufficient14] by MATCH_MP_TAC, sufficient15, part5;
                        qed by ASM_REWRITE_TAC [IN_UNION], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, sufficient14;
                        s INTER t = {} [sufficient13] by SET_TAC, part5;
                        FINITE t /\ s INTER t = {} [sufficient12] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, fact, sufficient13;
                        CARD (s UNION t) = CARD s + CARD t [sufficient11] by FIRST_ASSUM MATCH_MP_TAC, part, part2, part3, part4, part5, hyp3, hyp4, hyp5, fact, sufficient12;
                      qed by ASM_REWRITE_TAC [SUC_INJ; ADD_CLAUSES], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, fact, sufficient11;
                    qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, sufficient10;
                  qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, hyp3, sufficient9;
                qed by MP_TAC
                  (ISPECL [`x:A`; `s:A->bool UNION t`]
                     (CONJUNCT2 CARD_CLAUSES)), part, part2, part3, part4, part5, hyp3, sufficient8;
              qed by MP_TAC
                (ISPECL [`x:A`; `s:A->bool`] (CONJUNCT2 CARD_CLAUSES)), part, part2, part3, part4, part5, hyp3, sufficient7;
            end;
          qed by SUBGOAL_THEN `FINITE ((s:A->bool) UNION t) /\ FINITE s`
            STRIP_ASSUME_TAC, part, part2, part3, part4, part5, first2, second2;
        qed by SUBGOAL_THEN `(x:A INSERT s) UNION t = x INSERT (s UNION t)`
          SUBST1_TAC, part, part2, part3, part4, part5, first, second;
      qed by REWRITE_TAC [UNION_EMPTY; CARD_CLAUSES; INTER_EMPTY; ADD_CLAUSES], sufficient4;
    qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient3;
  qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient2;
qed by REWRITE_TAC [TAUT `a /\ b /\ c ==> d <=> a ==> b /\ c ==> d`], sufficient;
|miz}));;

let CARD_DELETE = Miz3_inline.prove
 (`!x:A s. FINITE(s)
           ==> (CARD(s DELETE x) = if x IN s then CARD(s) - 1 else CARD(s))`,
  ("@binding:sets.ml:2029:4:CARD_DELETE:0", {miz|!(x:A) s. (FINITE s
==> CARD (s DELETE x) = (if x IN s then CARD s - 1 else CARD s))
proof
  let x be A;
  let s be A->bool;
  assume FINITE s [hyp];
  cases;
  suppose x IN s [case_hyp];
    s = x INSERT (s DELETE x) [first] by SET_TAC, case_hyp;
    CARD (s DELETE x) = CARD (x INSERT (s DELETE x)) - 1 [second] by ASM_SIMP_TAC [CARD_CLAUSES; FINITE_DELETE; IN_DELETE; SUC_SUB1], hyp;
    CARD (s DELETE x) = CARD s - 1 [reduced] by SUBGOAL_THEN `s = x:A INSERT (s DELETE x)`
      (fun th -> GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [th]), hyp, case_hyp, first, second;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~(x IN s) [case_hyp2];
    s DELETE x = s [sufficient] by SET_TAC, case_hyp2;
    CARD (s DELETE x) = CARD s [reduced2] by AP_TERM_TAC, sufficient;
  qed by REWRITE_TAC, case_hyp2, reduced2;
end;
|miz}));;

let CARD_UNION_EQ = Miz3_inline.prove
 (`!s t u:A->bool.
        FINITE u /\ s INTER t = {} /\ s UNION t = u
        ==> (CARD s + CARD t = CARD u)`,
  ("@binding:sets.ml:2039:4:CARD_UNION_EQ:0", {miz|!(s:A->bool) t u. (FINITE u /\ s INTER t = {} /\ s UNION t = u
==> CARD s + CARD t = CARD u) by MESON_TAC [CARD_UNION; FINITE_SUBSET; SUBSET_UNION];
|miz}));;

let CARD_DIFF = Miz3_inline.prove
 (`!s t:A->bool. FINITE s /\ t SUBSET s ==> CARD(s DIFF t) = CARD s - CARD t`,
  ("@binding:sets.ml:2045:4:CARD_DIFF:0", {miz|!(s:A->bool) t. (FINITE s /\ t SUBSET s ==> CARD (s DIFF t) = CARD s - CARD t)
proof
  let s t be A->bool;
  assume FINITE s /\ t SUBSET s [hyp];
  FINITE s /\ (s DIFF t) INTER t = {} /\ s DIFF t UNION t = s [sufficient2] by (ASM_SIMP_TAC [] THEN ASM SET_TAC []), hyp;
  CARD (s DIFF t) + CARD t = CARD s [sufficient] by MATCH_MP_TAC CARD_UNION_EQ, sufficient2;
qed by MATCH_MP_TAC (ARITH_RULE `a + b:num = c ==> a = c - b`), sufficient;
|miz}));;

let CARD_EQ_0 = Miz3_inline.prove
 (`!s:A->bool. FINITE s ==> ((CARD s = 0) <=> (s = {}))`,
  ("@binding:sets.ml:2051:4:CARD_EQ_0:0", {miz|!(s:A->bool). (FINITE s ==> (CARD s = 0 <=> s = {}))
proof
  (CARD ({} :A->bool) = 0 <=> ({} :A->bool) = ({} :A->bool)) /\
  (forall x s.
       (CARD s = 0 <=> s = ({} :A->bool)) /\ ~(x IN s) /\ FINITE s
       ==> (CARD (x INSERT s) = 0 <=> x INSERT s = ({} :A->bool))) [sufficient] by SIMP_TAC [CARD_CLAUSES; NOT_INSERT_EMPTY; NOT_SUC];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let CARD_SING = Miz3_inline.prove
 (`!a:A. CARD {a} = 1`,
  ("@binding:sets.ml:2056:4:CARD_SING:0", {miz|!(a:A). (CARD {a} = 1) by SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; NOT_IN_EMPTY; ARITH];
|miz}));;

let CARD_LE_2 = Miz3_inline.prove
 (`!a (b:A). CARD{a,b} <= 2`,
  ("@binding:sets.ml:2060:4:CARD_LE_2:0", {miz|!(a:A) b. (CARD {a, b} <= 2)
proof
  forall (a :A) b. (if (a :A) = b then SUC 0 else SUC (SUC 0)) <= 2 [sufficient]
  proof
    now [first]
      let a b be A;
      assume a = b [hyp];
      thus SUC 0 <= 2 by ARITH_TAC, hyp;
    end;
    now [second]
      let a b be A;
      assume ~(a = b) [hyp2];
      thus SUC (SUC 0) <= 2 by ARITH_TAC, hyp2;
    end;
  qed by REPEAT (orelse_ GEN_TAC COND_CASES_TAC), first, second;
qed by SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY], sufficient;
|miz}));;

let CARD_LE_3 = Miz3_inline.prove
 (`!a b (c:A). CARD{a,b,c} <= 3`,
  ("@binding:sets.ml:2066:4:CARD_LE_3:0", {miz|!(a:A) b c. (CARD {a, b, c} <= 3)
proof
  forall (a :A) b c.
      (if (a :A) = b \/ (a :A) = c
       then if b = c then SUC 0 else SUC (SUC 0)
       else SUC (if b = c then SUC 0 else SUC (SUC 0))) <=
      3 [sufficient]
  proof
    now [branch]
      let b a c be A;
      assume a = b \/ a = c [hyp];
      assume b = c [hyp2];
      thus SUC 0 <= 3 by ARITH_TAC, hyp, hyp2;
    end;
    now [branch2]
      let b a c be A;
      assume a = b \/ a = c [hyp3];
      assume ~(b = c) [hyp4];
      thus SUC (SUC 0) <= 3 by ARITH_TAC, hyp3, hyp4;
    end;
    now [branch3]
      let b a c be A;
      assume ~(a = b \/ a = c) [hyp5];
      assume b = c [hyp6];
      thus SUC (SUC 0) <= 3 by ARITH_TAC, hyp5, hyp6;
    end;
    now [branch4]
      let b a c be A;
      assume ~(a = b \/ a = c) [hyp7];
      assume ~(b = c) [hyp8];
      thus SUC (SUC (SUC 0)) <= 3 by ARITH_TAC, hyp7, hyp8;
    end;
  qed by REPEAT (orelse_ GEN_TAC COND_CASES_TAC), branch, branch2, branch3, branch4;
qed by SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY], sufficient;
|miz}));;

let CARD_LE_4 = Miz3_inline.prove
 (`!a b c (d:A). CARD{a,b,c,d} <= 4`,
  ("@binding:sets.ml:2072:4:CARD_LE_4:0", {miz|!(a:A) b c d. (CARD {a, b, c, d} <= 4)
proof
  forall (a :A) b c d.
      (if (a :A) = b \/ (a :A) = c \/ (a :A) = d
       then if b = c \/ b = d
            then if c = d then SUC 0 else SUC (SUC 0)
            else SUC (if c = d then SUC 0 else SUC (SUC 0))
       else SUC
            (if b = c \/ b = d
             then if c = d then SUC 0 else SUC (SUC 0)
             else SUC (if c = d then SUC 0 else SUC (SUC 0)))) <=
      4 [sufficient]
  proof
    now [branch]
      let b c a d be A;
      assume a = b \/ a = c \/ a = d [hyp];
      assume b = c \/ b = d [hyp2];
      assume c = d [hyp3];
      thus SUC 0 <= 4 by ARITH_TAC, hyp, hyp2, hyp3;
    end;
    now [branch2]
      let b c a d be A;
      assume a = b \/ a = c \/ a = d [hyp4];
      assume b = c \/ b = d [hyp5];
      assume ~(c = d) [hyp6];
      thus SUC (SUC 0) <= 4 by ARITH_TAC, hyp4, hyp5, hyp6;
    end;
    now [branch3]
      let b c a d be A;
      assume a = b \/ a = c \/ a = d [hyp7];
      assume ~(b = c \/ b = d) [hyp8];
      assume c = d [hyp9];
      thus SUC (SUC 0) <= 4 by ARITH_TAC, hyp7, hyp8, hyp9;
    end;
    now [branch4]
      let b c a d be A;
      assume a = b \/ a = c \/ a = d [hyp10];
      assume ~(b = c \/ b = d) [hyp11];
      assume ~(c = d) [hyp12];
      thus SUC (SUC (SUC 0)) <= 4 by ARITH_TAC, hyp10, hyp11, hyp12;
    end;
    now [branch5]
      let b c a d be A;
      assume ~(a = b \/ a = c \/ a = d) [hyp13];
      assume b = c \/ b = d [hyp14];
      assume c = d [hyp15];
      thus SUC (SUC 0) <= 4 by ARITH_TAC, hyp13, hyp14, hyp15;
    end;
    now [branch6]
      let b c a d be A;
      assume ~(a = b \/ a = c \/ a = d) [hyp16];
      assume b = c \/ b = d [hyp17];
      assume ~(c = d) [hyp18];
      thus SUC (SUC (SUC 0)) <= 4 by ARITH_TAC, hyp16, hyp17, hyp18;
    end;
    now [branch7]
      let b c a d be A;
      assume ~(a = b \/ a = c \/ a = d) [hyp19];
      assume ~(b = c \/ b = d) [hyp20];
      assume c = d [hyp21];
      thus SUC (SUC (SUC 0)) <= 4 by ARITH_TAC, hyp19, hyp20, hyp21;
    end;
    now [branch8]
      let b c a d be A;
      assume ~(a = b \/ a = c \/ a = d) [hyp22];
      assume ~(b = c \/ b = d) [hyp23];
      assume ~(c = d) [hyp24];
      thus SUC (SUC (SUC (SUC 0))) <= 4 by ARITH_TAC, hyp22, hyp23, hyp24;
    end;
  qed by REPEAT (orelse_ GEN_TAC COND_CASES_TAC), branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8;
qed by SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A stronger still form of induction where we get to choose the element.    *)
(* ------------------------------------------------------------------------- *)

let FINITE_INDUCT_DELETE = Miz3_inline.prove
 (`!P. P {} /\
       (!s. FINITE s /\ ~(s = {}) ==> ?x. x IN s /\ (P(s DELETE x) ==> P s))
       ==> !s:A->bool. FINITE s ==> P s`,
  ("@binding:sets.ml:2082:4:FINITE_INDUCT_DELETE:0", {miz|!(P:(A->bool)->bool).
    (P:(A->bool)->bool) {} /\
    (!(s:A->bool).
         (FINITE:(A->bool)->bool) (s:A->bool) /\ ~((s:A->bool) = {})
         ==> (?(x:A).
                  (x:A) IN (s:A->bool) /\
                  ((P:(A->bool)->bool) ((s:A->bool) DELETE (x:A))
                   ==> (P:(A->bool)->bool) (s:A->bool))))
    ==> (!(s:A->bool).
             (FINITE:(A->bool)->bool) (s:A->bool)
             ==> (P:(A->bool)->bool) (s:A->bool)) [1]
proof
  let P be (A->bool)->bool;
  (!(s:A->bool).
       (FINITE:(A->bool)->bool) (s:A->bool) /\ ~((s:A->bool) = {})
       ==> (?(x:A).
                (x:A) IN (s:A->bool) /\
                ((P:(A->bool)->bool) ((s:A->bool) DELETE (x:A))
                 ==> (P:(A->bool)->bool) (s:A->bool))))
  ==> (P:(A->bool)->bool) {}
  ==> (!(s:A->bool).
           (FINITE:(A->bool)->bool) (s:A->bool)
           ==> (P:(A->bool)->bool) (s:A->bool)) [2]
  proof
    assume !(s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool) /\
               ~((s:A->bool) = {})
               ==> (?(x:A).
                        (x:A) IN (s:A->bool) /\
                        ((P:(A->bool)->bool) ((s:A->bool) DELETE (x:A))
                         ==> (P:(A->bool)->bool) (s:A->bool))) [3];
    assume (P:(A->bool)->bool) {} [4];
    !(s:A->bool).
        (FINITE:(A->bool)->bool) (s:A->bool)
        ==> (P:(A->bool)->bool) (s:A->bool) [5]
    proof
      let s be A->bool;
      (!(s':A->bool).
           (CARD:(A->bool)->num) (s':A->bool) <
           (CARD:(A->bool)->num) (s:A->bool)
           ==> (FINITE:(A->bool)->bool) (s':A->bool)
           ==> (P:(A->bool)->bool) (s':A->bool))
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (P:(A->bool)->bool) (s:A->bool) [6]
      proof
        assume !(s':A->bool).
               (CARD:(A->bool)->num) (s':A->bool) <
               (CARD:(A->bool)->num) (s:A->bool)
               ==> (FINITE:(A->bool)->bool) (s':A->bool)
               ==> (P:(A->bool)->bool) (s':A->bool) [7];
        (s:A->bool) = {}
        ==> (FINITE:(A->bool)->bool) (s:A->bool)
        ==> (P:(A->bool)->bool) (s:A->bool) [8]
        proof
          assume (s:A->bool) = {} [9];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,7,9;
        ~((s:A->bool) = {})
        ==> (FINITE:(A->bool)->bool) (s:A->bool)
        ==> (P:(A->bool)->bool) (s:A->bool) [10]
        proof
          assume ~((s:A->bool) = {}) [11];
          (FINITE:(A->bool)->bool) (s:A->bool)
          ==> (P:(A->bool)->bool) (s:A->bool) [12]
          proof
            assume (FINITE:(A->bool)->bool) (s:A->bool) [13];
            !(x:A).
                (x:A) IN (s:A->bool)
                ==> (P:(A->bool)->bool) ((s:A->bool) DELETE (x:A)) [14]
            proof
              let x be A;
              assume (x:A) IN (s:A->bool) [15];
              ((CARD:(A->bool)->num) ((s:A->bool) DELETE (x:A)) <
               (CARD:(A->bool)->num) (s:A->bool)
               ==> (FINITE:(A->bool)->bool) ((s:A->bool) DELETE (x:A))
               ==> (P:(A->bool)->bool) ((s:A->bool) DELETE (x:A)))
              ==> (P:(A->bool)->bool) ((s:A->bool) DELETE (x:A)) [16] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [FINITE_DELETE;
  CARD_DELETE;
  CARD_EQ_0;
  ARITH_RULE (parse_term "n - 1 < n <=> ~(n = 0)")]),4,11,13,15;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "s DELETE (x:A)")))),4,7,11,13,15,16;
            (?(x:A).
                 (x:A) IN (s:A->bool) /\
                 ((P:(A->bool)->bool) ((s:A->bool) DELETE (x:A))
                  ==> (P:(A->bool)->bool) (s:A->bool)))
            ==> (P:(A->bool)->bool) (s:A->bool) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "x:A") (CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC))),4,7,11,13,14;
            ((FINITE:(A->bool)->bool) (s:A->bool) /\
             ~((s:A->bool) = {})
             ==> (?(x:A).
                      (x:A) IN (s:A->bool) /\
                      ((P:(A->bool)->bool) ((s:A->bool) DELETE (x:A))
                       ==> (P:(A->bool)->bool) (s:A->bool))))
            ==> (P:(A->bool)->bool) (s:A->bool) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,11,13,17;
            (!(s:A->bool).
                 (FINITE:(A->bool)->bool) (s:A->bool) /\
                 ~((s:A->bool) = {})
                 ==> (?(x:A).
                          (x:A) IN (s:A->bool) /\
                          ((P:(A->bool)->bool)
                           ((s:A->bool) DELETE (x:A))
                           ==> (P:(A->bool)->bool) (s:A->bool))))
            ==> (P:(A->bool)->bool) (s:A->bool) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "s:A->bool")))),4,7,11,13,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!s. FINITE s /\\ ~(s = {}) ==> ?x:A. x IN s /\\ (P(s DELETE x) ==> P s)")),4,3,7,11,13,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,11,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),4,3,7,8,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (WF_INDUCT_TAC (parse_term "CARD(s:A->bool)")),4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Relational form is often more useful.                                     *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE = new_definition
  `(s:A->bool) HAS_SIZE n <=> FINITE s /\ CARD s = n`;;

let HAS_SIZE_CARD = Miz3_inline.prove
 (`!(s:A->bool) n. s HAS_SIZE n ==> CARD s = n`,
  ("@binding:sets.ml:2103:4:HAS_SIZE_CARD:0", {miz|!(s:A->bool) n. (s HAS_SIZE n ==> CARD s = n) by SIMP_TAC [HAS_SIZE];
|miz}));;

let HAS_SIZE_0 = Miz3_inline.prove
 (`!(s:A->bool). s HAS_SIZE 0 <=> (s = {})`,
  ("@binding:sets.ml:2107:4:HAS_SIZE_0:0", {miz|!(s:A->bool). (s HAS_SIZE 0 <=> s = {})
proof
  let s be A->bool;
  FINITE s /\ CARD s = 0 <=> s = {} [sufficient]
  proof
    now [forward]
      assume FINITE s /\ CARD s = 0 [hyp];
      thus s = {}
      proof
        CARD s = 0 ==> s = {} [sufficient2]
        proof
          FINITE s ==> CARD s = 0 ==> s = {} [sufficient3]
          proof
            forall (s :A->bool).
                FINITE (s :A->bool) ==> CARD (s :A->bool) = 0 ==> (s :A->bool) = {} [sufficient4]
            proof
              (CARD ({} :A->bool) = 0 ==> ({} :A->bool) = ({} :A->bool)) /\
              (forall x s.
                   (CARD s = 0 ==> s = ({} :A->bool)) /\ ~(x IN s) /\ FINITE s
                   ==> CARD (x INSERT s) = 0
                   ==> x INSERT s = ({} :A->bool)) [sufficient5]
              proof
                forall x (s :A->bool).
                    (CARD (s :A->bool) = 0 ==> (s :A->bool) = {}) /\
                    ~(x IN (s :A->bool)) /\
                    FINITE (s :A->bool)
                    ==> ~(CARD (x INSERT (s :A->bool)) = 0) [sufficient6]
                proof
                  now [sufficient7]
                    let x be A;
                    let s' be A->bool;
                    thus (CARD s' = 0 ==> s' = {}) /\ ~(x IN s') /\ FINITE s'
                    ==> ~(CARD (x INSERT s') = 0)
                    proof
                      assume (CARD s' = 0 ==> s' = {}) /\ ~(x IN s') /\ FINITE s' [hyp2];
                      CARD s' = 0 ==> s' = {} [part] by MESON_TAC, hyp2;
                      ~(x IN s') [part2] by MESON_TAC, hyp2;
                      FINITE s' [part3] by MESON_TAC, hyp2;
                    qed by (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP (CONJUNCT2 CARD_CLAUSES) th]) THEN ASM_REWRITE_TAC [NOT_SUC]), hyp, part, part2, part3;
                  end;
                qed by REPEAT GEN_TAC, hyp, sufficient7;
              qed by REWRITE_TAC [NOT_INSERT_EMPTY], sufficient6;
            qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient5;
          qed by SPEC_TAC (`s:A->bool`, `s:A->bool`), hyp, sufficient4;
        qed by FIRST_ASSUM ((o) MP_TAC CONJUNCT1), hyp, sufficient3;
      qed by FIRST_ASSUM ((o) MP_TAC CONJUNCT2), hyp, sufficient2;
    end;
    now [backward]
      assume s = {} [hyp3];
      thus FINITE s /\ CARD s = 0 by ASM_REWRITE_TAC [FINITE_RULES; CARD_CLAUSES], hyp3;
    end;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [HAS_SIZE], sufficient;
|miz}));;

let HAS_SIZE_SUC = Miz3_inline.prove
 (`!(s:A->bool) n. s HAS_SIZE (SUC n) <=>
                   ~(s = {}) /\ !a. a IN s ==> (s DELETE a) HAS_SIZE n`,
  ("@binding:sets.ml:2121:4:HAS_SIZE_SUC:0", {miz|!(s:A->bool) n. (s HAS_SIZE SUC n <=>
~(s = {}) /\ (forall a. a IN s ==> s DELETE a HAS_SIZE n))
proof
  let s be A->bool;
  let n be num;
  FINITE s /\ CARD s = SUC n <=>
  ~(s = {}) /\
  (forall a. a IN s ==> FINITE (s DELETE a) /\ CARD (s DELETE a) = n) [sufficient]
  proof
    cases;
    suppose s = {} [case_hyp];
    qed by ASM_REWRITE_TAC [CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; NOT_SUC], case_hyp;
    suppose ~(s = {}) [case_hyp2];
      FINITE s /\ CARD s = SUC n <=>
      (forall a. a IN s ==> FINITE (s DELETE a) /\ CARD (s DELETE a) = n) [sufficient2]
      proof
        FINITE s /\ CARD s = SUC n <=>
        (forall a. a IN s ==> FINITE s /\ CARD (s DELETE a) = n) [sufficient3]
        proof
          cases;
          suppose FINITE s [case_hyp3];
            CARD s = SUC n <=> (forall a. a IN s ==> CARD (s DELETE a) = n) [sufficient4]
            proof
              now [forward]
                assume CARD s = SUC n [hyp];
                let a be A;
                assume a IN s [hyp2];
                thus CARD (s DELETE a) = n
                proof
                  a INSERT (s DELETE a) = s [first] by SET_TAC, hyp2;
                  CARD s = SUC (CARD (s DELETE a)) ==> CARD (s DELETE a) = n [second] by (ASM_REWRITE_TAC [SUC_INJ] THEN MESON_TAC []), case_hyp2, case_hyp3, hyp, hyp2;
                  CARD (a INSERT (s DELETE a)) = SUC (CARD (s DELETE a))
                  ==> CARD (s DELETE a) = n [sufficient6] by SUBGOAL_THEN `a INSERT (s DELETE a:A) = s` SUBST1_TAC, case_hyp2, case_hyp3, hyp, hyp2, first, second;
                  (FINITE (s DELETE a)
                   ==> CARD (a INSERT (s DELETE a)) =
                       (if a IN s DELETE a
                        then CARD (s DELETE a)
                        else SUC (CARD (s DELETE a))))
                  ==> CARD (s DELETE a) = n [sufficient5] by ASM_REWRITE_TAC [FINITE_DELETE; IN_DELETE], case_hyp2, case_hyp3, hyp, hyp2, sufficient6;
                qed by MP_TAC
                  (ISPECL [`a:A`; `s DELETE a:A`]
                     (CONJUNCT2 CARD_CLAUSES)), case_hyp2, case_hyp3, hyp, hyp2, sufficient5;
              end;
              now [backward]
                assume forall a. a IN s ==> CARD (s DELETE a) = n [hyp3];
                thus CARD s = SUC n
                proof
                  (exists x. x IN s) ==> CARD s = SUC n [sufficient7]
                  proof
                    assume exists x. x IN s [given];
                    consider a such that a IN s [given_fact] by MESON_TAC, given;
                    a INSERT (s DELETE a) = s [first2] by SET_TAC, given_fact;
                    CARD s = SUC (CARD (s DELETE a)) ==> CARD s = SUC n [second2] by ASM_MESON_TAC [], case_hyp2, case_hyp3, hyp3, given_fact;
                    CARD (a INSERT (s DELETE a)) = SUC (CARD (s DELETE a))
                    ==> CARD s = SUC n [sufficient9] by SUBGOAL_THEN `a INSERT (s DELETE a:A) = s` SUBST1_TAC, case_hyp2, case_hyp3, hyp3, given_fact, first2, second2;
                    (FINITE (s DELETE a)
                     ==> CARD (a INSERT (s DELETE a)) =
                         (if a IN s DELETE a
                          then CARD (s DELETE a)
                          else SUC (CARD (s DELETE a))))
                    ==> CARD s = SUC n [sufficient8] by ASM_REWRITE_TAC [FINITE_DELETE; IN_DELETE], case_hyp2, case_hyp3, hyp3, given_fact, sufficient9;
                  qed by MP_TAC
                    (ISPECL [`a:A`; `s DELETE a:A`]
                       (CONJUNCT2 CARD_CLAUSES)), case_hyp2, case_hyp3, hyp3, given_fact, sufficient8;
                qed by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])), case_hyp2, case_hyp3, hyp3, sufficient7;
              end;
            qed by EQ_TAC, forward, backward;
          qed by ASM_REWRITE_TAC [NOT_FORALL_THM; MEMBER_NOT_EMPTY], case_hyp2, case_hyp3, sufficient4;
          suppose ~FINITE s [case_hyp4];
          qed by ASM_REWRITE_TAC [NOT_FORALL_THM; MEMBER_NOT_EMPTY], case_hyp2, case_hyp4;
        end;
      qed by REWRITE_TAC [FINITE_DELETE], sufficient3;
    qed by ASM_REWRITE_TAC [CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; NOT_SUC], case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [HAS_SIZE], sufficient;
|miz}));;

let HAS_SIZE_UNION = Miz3_inline.prove
 (`!(s:A->bool) t m n.
        s HAS_SIZE m /\ t HAS_SIZE n /\ DISJOINT s t
        ==> (s UNION t) HAS_SIZE (m + n)`,
  ("@binding:sets.ml:2144:4:HAS_SIZE_UNION:0", {miz|!(s:A->bool) t m n. (s HAS_SIZE m /\ t HAS_SIZE n /\ DISJOINT s t
==> s UNION t HAS_SIZE m + n) by SIMP_TAC [HAS_SIZE; FINITE_UNION; DISJOINT; CARD_UNION];
|miz}));;

let HAS_SIZE_DIFF = Miz3_inline.prove
 (`!(s:A->bool) t m n.
        s HAS_SIZE m /\ t HAS_SIZE n /\ t SUBSET s
        ==> (s DIFF t) HAS_SIZE (m - n)`,
  ("@binding:sets.ml:2150:4:HAS_SIZE_DIFF:0", {miz|!(s:A->bool) t m n. (s HAS_SIZE m /\ t HAS_SIZE n /\ t SUBSET s ==> s DIFF t HAS_SIZE m - n) by SIMP_TAC [HAS_SIZE; FINITE_DIFF; CARD_DIFF];
|miz}));;

let HAS_SIZE_UNIONS = Miz3_inline.prove
 (`!s t:A->B->bool m n.
        s HAS_SIZE m /\
        (!x. x IN s ==> t(x) HAS_SIZE n) /\
        (!x y. x IN s /\ y IN s /\ ~(x = y) ==> DISJOINT (t x) (t y))
        ==> UNIONS {t(x) | x IN s} HAS_SIZE (m * n)`,
  ("@binding:sets.ml:2156:4:HAS_SIZE_UNIONS:0", {miz|!s (t:A->B->bool) m n. (s HAS_SIZE m /\
(forall x. x IN s ==> t x HAS_SIZE n) /\
(forall x y. x IN s /\ y IN s /\ ~(x = y) ==> DISJOINT (t x) (t y))
==> UNIONS {t x | x IN s} HAS_SIZE m * n)
proof
  forall s (t :A->B->bool) m n.
      (FINITE s /\ CARD s = m) /\
      (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n) /\
      (forall x y.
           x IN s /\ y IN s /\ ~(x = y)
           ==> DISJOINT ((t :A->B->bool) x) ((t :A->B->bool) y))
      ==> UNIONS {(t :A->B->bool) x | x IN s} HAS_SIZE m * n [sufficient]
  proof
    forall s (t :A->B->bool) m n.
        FINITE s /\
        CARD s = m /\
        (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n) /\
        (forall x y.
             x IN s /\ y IN s /\ ~(x = y)
             ==> DISJOINT ((t :A->B->bool) x) ((t :A->B->bool) y))
        ==> UNIONS {(t :A->B->bool) x | x IN s} HAS_SIZE m * n [sufficient2]
    proof
      forall s (t :A->B->bool) m n.
          FINITE s
          ==> CARD s = m /\
              (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n) /\
              (forall x y.
                   x IN s /\ y IN s /\ ~(x = y)
                   ==> DISJOINT ((t :A->B->bool) x) ((t :A->B->bool) y))
          ==> UNIONS {(t :A->B->bool) x | x IN s} HAS_SIZE m * n [sufficient3]
      proof
        forall s.
            FINITE s
            ==> (forall (t :A->B->bool) m n.
                     CARD s = m /\
                     (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n) /\
                     (forall x y.
                          x IN s /\ y IN s /\ ~(x = y)
                          ==> DISJOINT ((t :A->B->bool) x) ((t :A->B->bool) y))
                     ==> UNIONS {(t :A->B->bool) x | x IN s} HAS_SIZE m * n) [sufficient4]
        proof
          ((((/\) :bool->bool->bool)
            (((!) :((A->B->bool)->bool)->bool)
             (\(t :A->B->bool).
              (((!) :(num->bool)->bool)
               (\(m :num).
                (((!) :(num->bool)->bool)
                 (\(n :num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((CARD :(A->bool)->num) (EMPTY :A->bool))) (m :num)))
                     ((((/\) :bool->bool->bool)
                       (((!) :(A->bool)->bool)
                        (\(x :A).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
                          ((((HAS_SIZE) :(B->bool)->num->bool)
                            ((t :A->B->bool) (x :A))) (n :num))))))
                      (((!) :(A->bool)->bool)
                       (\(x :A).
                        (((!) :(A->bool)->bool)
                         (\(y :A).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (x :A))
                               (EMPTY :A->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (y :A))
                                (EMPTY :A->bool)))
                              (((~) :bool->bool)
                               ((((=) :A->A->bool) (x :A)) (y :A))))))
                           (((DISJOINT :(B->bool)->(B->bool)->bool)
                             ((t :A->B->bool) (x :A))) ((t :A->B->bool) (y :A)))))))))))
                   ((((HAS_SIZE) :(B->bool)->num->bool)
                     ((UNIONS :((B->bool)->bool)->B->bool)
                      ((GSPEC :((B->bool)->bool)->(B->bool)->bool)
                       (\(v :B->bool).
                        (((?) :(A->bool)->bool)
                         (\(x :A).
                          ((((SETSPEC :(B->bool)->bool->(B->bool)->bool)
                             (v :B->bool))
                            ((((IN) :A->(A->bool)->bool) (x :A))
                             (EMPTY :A->bool))) ((t :A->B->bool) (x :A)))))))))
                    ((((*) :num->num->num) (m :num)) (n :num)))))))))))
           (((!) :(A->bool)->bool)
            (\(x :A).
             (((!) :((A->bool)->bool)->bool)
              (\(s :A->bool).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :((A->B->bool)->bool)->bool)
                    (\(t :A->B->bool).
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       (((!) :(num->bool)->bool)
                        (\(n :num).
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((=) :num->num->bool)
                               ((CARD :(A->bool)->num) (s :A->bool))) (m :num)))
                            ((((/\) :bool->bool->bool)
                              (((!) :(A->bool)->bool)
                               (\(x :A).
                                ((((==>) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (x :A))
                                   (s :A->bool)))
                                 ((((HAS_SIZE) :(B->bool)->num->bool)
                                   ((t :A->B->bool) (x :A))) (n :num))))))
                             (((!) :(A->bool)->bool)
                              (\(x :A).
                               (((!) :(A->bool)->bool)
                                (\(y :A).
                                 ((((==>) :bool->bool->bool)
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :A->(A->bool)->bool) (x :A))
                                      (s :A->bool)))
                                    ((((/\) :bool->bool->bool)
                                      ((((IN) :A->(A->bool)->bool) (y :A))
                                       (s :A->bool)))
                                     (((~) :bool->bool)
                                      ((((=) :A->A->bool) (x :A)) (y :A))))))
                                  (((DISJOINT :(B->bool)->(B->bool)->bool)
                                    ((t :A->B->bool) (x :A)))
                                   ((t :A->B->bool) (y :A)))))))))))
                          ((((HAS_SIZE) :(B->bool)->num->bool)
                            ((UNIONS :((B->bool)->bool)->B->bool)
                             ((GSPEC :((B->bool)->bool)->(B->bool)->bool)
                              (\(v :B->bool).
                               (((?) :(A->bool)->bool)
                                (\(x :A).
                                 ((((SETSPEC :(B->bool)->bool->(B->bool)->bool)
                                    (v :B->bool))
                                   ((((IN) :A->(A->bool)->bool) (x :A))
                                    (s :A->bool))) ((t :A->B->bool) (x :A)))))))))
                           ((((*) :num->num->num) (m :num)) (n :num)))))))))))
                  ((((/\) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
                   ((FINITE :(A->bool)->bool) (s :A->bool)))))
                (((!) :((A->B->bool)->bool)->bool)
                 (\(t :A->B->bool).
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    (((!) :(num->bool)->bool)
                     (\(n :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((CARD :(A->bool)->num)
                             ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                              (s :A->bool)))) (m :num)))
                         ((((/\) :bool->bool->bool)
                           (((!) :(A->bool)->bool)
                            (\(x' :A).
                             ((((==>) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (x' :A))
                                ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                                 (s :A->bool))))
                              ((((HAS_SIZE) :(B->bool)->num->bool)
                                ((t :A->B->bool) (x' :A))) (n :num))))))
                          (((!) :(A->bool)->bool)
                           (\(x' :A).
                            (((!) :(A->bool)->bool)
                             (\(y :A).
                              ((((==>) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (x' :A))
                                   ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                                    (s :A->bool))))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :A->(A->bool)->bool) (y :A))
                                    ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                                     (s :A->bool))))
                                  (((~) :bool->bool)
                                   ((((=) :A->A->bool) (x' :A)) (y :A))))))
                               (((DISJOINT :(B->bool)->(B->bool)->bool)
                                 ((t :A->B->bool) (x' :A)))
                                ((t :A->B->bool) (y :A)))))))))))
                       ((((HAS_SIZE) :(B->bool)->num->bool)
                         ((UNIONS :((B->bool)->bool)->B->bool)
                          ((GSPEC :((B->bool)->bool)->(B->bool)->bool)
                           (\(v :B->bool).
                            (((?) :(A->bool)->bool)
                             (\(x' :A).
                              ((((SETSPEC :(B->bool)->bool->(B->bool)->bool)
                                 (v :B->bool))
                                ((((IN) :A->(A->bool)->bool) (x' :A))
                                 ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                                  (s :A->bool)))) ((t :A->B->bool) (x' :A)))))))))
                        ((((*) :num->num->num) (m :num)) (n :num)))))))))))))))) [sufficient5]
          proof
            thus (((!) :((A->B->bool)->bool)->bool)
             (\(t :A->B->bool).
              (((!) :(num->bool)->bool)
               (\(m :num).
                (((!) :(num->bool)->bool)
                 (\(n :num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((CARD :(A->bool)->num) (EMPTY :A->bool))) (m :num)))
                     ((((/\) :bool->bool->bool)
                       (((!) :(A->bool)->bool)
                        (\(x :A).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
                          ((((HAS_SIZE) :(B->bool)->num->bool)
                            ((t :A->B->bool) (x :A))) (n :num))))))
                      (((!) :(A->bool)->bool)
                       (\(x :A).
                        (((!) :(A->bool)->bool)
                         (\(y :A).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (x :A))
                               (EMPTY :A->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (y :A))
                                (EMPTY :A->bool)))
                              (((~) :bool->bool)
                               ((((=) :A->A->bool) (x :A)) (y :A))))))
                           (((DISJOINT :(B->bool)->(B->bool)->bool)
                             ((t :A->B->bool) (x :A))) ((t :A->B->bool) (y :A)))))))))))
                   ((((HAS_SIZE) :(B->bool)->num->bool)
                     ((UNIONS :((B->bool)->bool)->B->bool)
                      ((GSPEC :((B->bool)->bool)->(B->bool)->bool)
                       (\(v :B->bool).
                        (((?) :(A->bool)->bool)
                         (\(x :A).
                          ((((SETSPEC :(B->bool)->bool->(B->bool)->bool)
                             (v :B->bool))
                            ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
                           ((t :A->B->bool) (x :A)))))))))
                    ((((*) :num->num->num) (m :num)) (n :num))))))))))
            proof
              let t be A->B->bool;
              let m n be num;
              forall t'. t' IN {t x | x IN {}} ==> t' = {} [sufficient15] by REWRITE_TAC [IN_ELIM_THM; NOT_IN_EMPTY];
              UNIONS {t x | x IN {}} HAS_SIZE 0 * n [sufficient14] by REWRITE_TAC [MULT_CLAUSES; HAS_SIZE_0; EMPTY_UNIONS], sufficient15;
              0 = m /\
              (forall x. x IN {} ==> t x HAS_SIZE n) /\
              (forall x y. x IN {} /\ y IN {} /\ ~(x = y) ==> DISJOINT (t x) (t y))
              ==> UNIONS {t x | x IN {}} HAS_SIZE m * n [sufficient13] by DISCH_THEN (CONJUNCTS_THEN2 ((o) SUBST1_TAC SYM) (K ALL_TAC)), sufficient14;
            qed by REWRITE_TAC [CARD_CLAUSES], sufficient13;
            thus forall x s.
                (forall (t :A->B->bool) m n.
                     CARD s = m /\
                     (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n) /\
                     (forall x y.
                          x IN s /\ y IN s /\ ~(x = y)
                          ==> DISJOINT ((t :A->B->bool) x) ((t :A->B->bool) y))
                     ==> UNIONS {(t :A->B->bool) x | x IN s} HAS_SIZE m * n) /\
                ~(x IN s) /\
                FINITE s
                ==> (forall (t :A->B->bool) m n.
                         CARD (x INSERT s) = m /\
                         (forall x'.
                              x' IN x INSERT s ==> (t :A->B->bool) x' HAS_SIZE n) /\
                         (forall x' y.
                              x' IN x INSERT s /\ y IN x INSERT s /\ ~(x' = y)
                              ==> DISJOINT ((t :A->B->bool) x') ((t :A->B->bool) y))
                         ==> UNIONS {(t :A->B->bool) x' | x' IN x INSERT s} HAS_SIZE
                             m * n)
            proof
              let x be A;
              let s be A->bool;
              assume (forall (t :A->B->bool) m n.
                   CARD s = m /\
                   (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n) /\
                   (forall x y.
                        x IN s /\ y IN s /\ ~(x = y)
                        ==> DISJOINT ((t :A->B->bool) x) ((t :A->B->bool) y))
                   ==> UNIONS {(t :A->B->bool) x | x IN s} HAS_SIZE m * n) /\
              ~(x IN s) /\
              FINITE s [hyp];
              let t be A->B->bool;
              let m n be num;
              SUC (CARD s) = m /\
              (forall x'. x' IN x INSERT s ==> t x' HAS_SIZE n) /\
              (forall x' y.
                   x' IN x INSERT s /\ y IN x INSERT s /\ ~(x' = y)
                   ==> DISJOINT (t x') (t y))
              ==> UNIONS {t x' | x' IN x INSERT s} HAS_SIZE m * n [sufficient6]
              proof
                now [sufficient7]
                  assume forall x'. x' IN x INSERT s ==> t x' HAS_SIZE n [hyp2];
                  assume forall x' y.
                      x' IN x INSERT s /\ y IN x INSERT s /\ ~(x' = y)
                      ==> DISJOINT (t x') (t y) [hyp3];
                  thus UNIONS {t x' | x' IN x INSERT s} HAS_SIZE SUC (CARD s) * n
                  proof
                    forall x'. x' IN {t x' | x' IN s} ==> DISJOINT (t x) x' [sufficient12] by (ASM_SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN ASM_MESON_TAC [IN_INSERT]), hyp, hyp2, hyp3;
                    DISJOINT (t x) (UNIONS {t x' | x' IN s}) [sufficient11] by REWRITE_TAC
                      [SET_RULE
                         `DISJOINT a (UNIONS s) <=> !x. x IN s ==> DISJOINT a x`], sufficient12;
                    t x HAS_SIZE n /\
                    UNIONS {t x' | x' IN s} HAS_SIZE CARD s * n /\
                    DISJOINT (t x) (UNIONS {t x' | x' IN s}) [sufficient10] by ASM_SIMP_TAC [IN_INSERT], hyp, hyp2, hyp3, sufficient11;
                    t x UNION UNIONS {t x' | x' IN s} HAS_SIZE n + CARD s * n [sufficient9] by MATCH_MP_TAC HAS_SIZE_UNION, sufficient10;
                    t x UNION UNIONS {t x' | x' IN s} HAS_SIZE SUC (CARD s) * n [sufficient8] by REWRITE_TAC [ARITH_RULE `SUC a * b = b + a * b`], sufficient9;
                  qed by REWRITE_TAC
                    [SET_RULE
                       `UNIONS {t y | y IN x INSERT s} = t x UNION UNIONS {t y | y IN s}`], sufficient8;
                end;
              qed by DISCH_THEN (CONJUNCTS_THEN2 ((o) SUBST1_TAC SYM) STRIP_ASSUME_TAC), hyp, sufficient7;
            qed by ASM_SIMP_TAC [CARD_CLAUSES], hyp, sufficient6;
          end;
        qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient5;
      qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient4;
    qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient3;
  qed by REWRITE_TAC [GSYM CONJ_ASSOC], sufficient2;
qed by GEN_REWRITE_TAC ((o) (funpow 4 BINDER_CONV) (funpow 2 LAND_CONV)) [HAS_SIZE], sufficient;
|miz}));;

let FINITE_HAS_SIZE = Miz3_inline.prove
 (`!s:A->bool. FINITE s <=> s HAS_SIZE CARD s`,
  ("@binding:sets.ml:2184:4:FINITE_HAS_SIZE:0", {miz|!(s:A->bool). (FINITE s <=> s HAS_SIZE CARD s) by REWRITE_TAC [HAS_SIZE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* This is often more useful as a rewrite.                                   *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_CLAUSES = Miz3_inline.prove
 (`(s HAS_SIZE 0 <=> s = {}) /\
   (s HAS_SIZE (SUC n) <=>
        ?(a:A) t. t HAS_SIZE n /\ ~(a IN t) /\ (s = a INSERT t))`,
  ("@binding:sets.ml:2192:4:HAS_SIZE_CLAUSES:0", {miz|parameter n be num;
parameter s be A->bool;
((s:A->bool) HAS_SIZE 0) = (s:A->bool) = {} /\
((s:A->bool) HAS_SIZE (SUC:num->num) (n:num)) =
(?(a:A) (t:A->bool).
     (t:A->bool) HAS_SIZE (n:num) /\
     ~((a:A) IN (t:A->bool)) /\
     (s:A->bool) = (a:A) INSERT (t:A->bool)) [1]
proof
  (?(x:A). (x:A) IN (s:A->bool)) /\
  (!(a:A).
       (a:A) IN (s:A->bool)
       ==> (s:A->bool) DELETE (a:A) HAS_SIZE (n:num))
  ==> (?(a:A) (t:A->bool).
           (t:A->bool) HAS_SIZE (n:num) /\
           ~((a:A) IN (t:A->bool)) /\
           (s:A->bool) = (a:A) INSERT (t:A->bool)) [2]
    by exec_tactic "let lemma = SET_RULE (parse_term \"a IN s ==> (s = a INSERT (s DELETE a))\") in\nMESON_TAC [lemma; IN_DELETE]";
  (s:A->bool) HAS_SIZE (SUC:num->num) (n:num)
  ==> (?(a:A) (t:A->bool).
           (t:A->bool) HAS_SIZE (n:num) /\
           ~((a:A) IN (t:A->bool)) /\
           (s:A->bool) = (a:A) INSERT (t:A->bool)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE_SUC; GSYM MEMBER_NOT_EMPTY]),2;
  (?(a:A) (t:A->bool).
       (t:A->bool) HAS_SIZE (n:num) /\
       ~((a:A) IN (t:A->bool)) /\
       (s:A->bool) = (a:A) INSERT (t:A->bool))
  ==> (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) [4]
    from SIMP_TAC [LEFT_IMP_EXISTS_THM; HAS_SIZE; CARD_CLAUSES; FINITE_INSERT];
  ((s:A->bool) HAS_SIZE (SUC:num->num) (n:num)) =
  (?(a:A) (t:A->bool).
       (t:A->bool) HAS_SIZE (n:num) /\
       ~((a:A) IN (t:A->bool)) /\
       (s:A->bool) = (a:A) INSERT (t:A->bool)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE_0]),5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Produce an explicit expansion for "s HAS_SIZE n" for numeral n.           *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_CONV =
  let pth = Miz3_inline.prove
   (`(~((a:A) IN {}) /\ P <=> P) /\
     (~(a IN {b}) /\ P <=> ~(a = b) /\ P) /\
     (~(a IN (b INSERT cs)) /\ P <=> ~(a = b) /\ ~(a IN cs) /\ P)`,
    ("@binding:sets.ml:2207:12:__miz3_local_82739:0", {miz|parameter b a be A;
parameter cs be A->bool;
parameter P be bool;
(~(a IN {}) /\ P <=> P) /\
(~(a IN {b}) /\ P <=> ~(a = b) /\ P) /\
(~(a IN b INSERT cs) /\ P <=> ~(a = b) /\ ~(a IN cs) /\ P) by SET_TAC [];
|miz}))
  and qth = Miz3_inline.prove
   (`((?s. s HAS_SIZE 0 /\ P s) <=> P {}) /\
     ((?s. s HAS_SIZE (SUC n) /\ P s) <=>
      (?(a:A) s. s HAS_SIZE n /\ ~(a IN s) /\ P(a INSERT s)))`,
    ("@binding:sets.ml:2212:12:__miz3_local_82921:0", {miz|parameter n be num;
parameter P be (A->bool)->bool;
((exists s. s HAS_SIZE 0 /\ P s) <=> P {}) /\
((exists s. s HAS_SIZE SUC n /\ P s) <=>
 (exists a s. s HAS_SIZE n /\ ~(a IN s) /\ P (a INSERT s))) by (REWRITE_TAC [HAS_SIZE_CLAUSES] THEN MESON_TAC []);
|miz})) in
  let qconv_0 = GEN_REWRITE_CONV I [CONJUNCT1 qth]
  and qconv_1 = GEN_REWRITE_CONV I [CONJUNCT2 qth]
  and rconv_0 = GEN_REWRITE_CONV I [CONJUNCT1 pth]
  and rconv_1 = GEN_REWRITE_CONV I [CONJUNCT2 pth] in
  let rec EXISTS_HAS_SIZE_AND_CONV tm =
   (qconv_0 ORELSEC
    (BINDER_CONV(LAND_CONV(RAND_CONV num_CONV)) THENC
     qconv_1 THENC
     BINDER_CONV EXISTS_HAS_SIZE_AND_CONV)) tm in
  let rec NOT_IN_INSERT_CONV tm =
   ((rconv_0 THENC NOT_IN_INSERT_CONV) ORELSEC
    (rconv_1 THENC RAND_CONV NOT_IN_INSERT_CONV) ORELSEC
    ALL_CONV) tm in
  let HAS_SIZE_CONV =
    GEN_REWRITE_CONV I [CONJUNCT1 HAS_SIZE_CLAUSES] ORELSEC
    (RAND_CONV num_CONV THENC
     GEN_REWRITE_CONV I [CONJUNCT2 HAS_SIZE_CLAUSES] THENC
     BINDER_CONV EXISTS_HAS_SIZE_AND_CONV) in
  fun tm ->
    let th = HAS_SIZE_CONV tm in
    let tm' = rand(concl th) in
    let evs,bod = strip_exists tm' in
    if evs = [] then th else
    let th' = funpow (length evs) BINDER_CONV NOT_IN_INSERT_CONV tm' in
    TRANS th th';;

(* ------------------------------------------------------------------------- *)
(* Various useful lemmas about cardinalities of unions etc.                  *)
(* ------------------------------------------------------------------------- *)

let CARD_SUBSET_EQ = Miz3_inline.prove
 (`!(a:A->bool) b. FINITE b /\ a SUBSET b /\ (CARD a = CARD b) ==> (a = b)`,
  ("@binding:sets.ml:2247:4:CARD_SUBSET_EQ:0", {miz|!(a:A->bool) b. (FINITE b /\ a SUBSET b /\ CARD a = CARD b ==> a = b)
proof
  let a b be A->bool;
  assume FINITE b /\ a SUBSET b /\ CARD a = CARD b [hyp];
  (FINITE a /\ FINITE (b DIFF a) /\ a INTER (b DIFF a) = {}
   ==> CARD (a UNION b DIFF a) = CARD a + CARD (b DIFF a))
  ==> a = b [sufficient]
  proof
    FINITE a [fact] by ASM_MESON_TAC [FINITE_SUBSET], hyp;
    FINITE (b DIFF a) [fact2]
    proof
      exists t. FINITE t /\ b DIFF a SUBSET t [sufficient5]
      proof
        take b;
      qed by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp, fact;
    qed by MATCH_MP_TAC FINITE_SUBSET, sufficient5;
    a INTER (b DIFF a) = {} [fact3] by SET_TAC [], hyp, fact, fact2;
    CARD (a UNION b DIFF a) = CARD b + CARD (b DIFF a) ==> a = b [sufficient2]
    proof
      a UNION b DIFF a = b [fact4] by SET_TAC, hyp;
      CARD b = CARD b + CARD (b DIFF a) ==> a = b [sufficient3]
      proof
        CARD (b DIFF a) = 0 ==> a = b [sufficient4]
        proof
          assume CARD (b DIFF a) = 0 [hyp2];
          b DIFF a = {} [first] by (REWRITE_TAC [GSYM HAS_SIZE_0] THEN ASM_REWRITE_TAC [HAS_SIZE]), hyp, fact, fact2, fact3, fact4, hyp2;
          b DIFF a = {} ==> a = b [second] by SET_TAC, hyp;
        qed by SUBGOAL_THEN `b:A->bool DIFF a = EMPTY` MP_TAC, hyp, fact, fact2, fact3, fact4, hyp2, first, second;
      qed by REWRITE_TAC [ARITH_RULE `(a = a + b) <=> (b = 0)`], sufficient4;
    qed by ASM_REWRITE_TAC [], hyp, fact, fact2, fact3, fact4, sufficient3;
  qed by ASM_REWRITE_TAC [], hyp, fact, fact2, fact3, sufficient2;
qed by MP_TAC
  (SPECL [`a:A->bool`; `b DIFF (a:A->bool)`] CARD_UNION), hyp, sufficient;
|miz}));;

let CARD_SUBSET = Miz3_inline.prove
 (`!(a:A->bool) b. a SUBSET b /\ FINITE(b) ==> CARD(a) <= CARD(b)`,
  ("@binding:sets.ml:2268:4:CARD_SUBSET:0", {miz|!(a:A->bool) b. (a SUBSET b /\ FINITE b ==> CARD a <= CARD b)
proof
  let a b be A->bool;
  assume a SUBSET b /\ FINITE b [hyp];
  b = a UNION b DIFF a [first] by SET_TAC, hyp;
  CARD a <= CARD (a UNION b DIFF a) [second]
  proof
    CARD (a UNION b DIFF a) = CARD a + CARD (b DIFF a) [first2]
    proof
      FINITE a /\ FINITE (b DIFF a) /\ a INTER (b DIFF a) = {} [sufficient]
      proof
        FINITE a [branch]
        proof
          exists t. FINITE t /\ a SUBSET t [sufficient2]
          proof
            take b;
          qed by ASM_REWRITE_TAC [], hyp;
        qed by MATCH_MP_TAC FINITE_SUBSET, sufficient2;
        FINITE (b DIFF a) [branch2]
        proof
          exists t. FINITE t /\ b DIFF a SUBSET t [sufficient3]
          proof
            take b;
          qed by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp;
        qed by MATCH_MP_TAC FINITE_SUBSET, sufficient3;
        a INTER (b DIFF a) = {} [branch3] by SET_TAC [], hyp;
      qed by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
    qed by MATCH_MP_TAC CARD_UNION, sufficient;
    CARD a <= CARD a + CARD (b DIFF a) [second2] by ARITH_TAC, hyp;
  qed by SUBGOAL_THEN
    `CARD (a UNION b DIFF a) = CARD(a:A->bool) + CARD(b DIFF a)`
    SUBST1_TAC, hyp, first2, second2;
qed by SUBGOAL_THEN `b:A->bool = a UNION (b DIFF a)` SUBST1_TAC, hyp, first, second;
|miz}));;

let CARD_SUBSET_LE = Miz3_inline.prove
 (`!(a:A->bool) b. FINITE b /\ a SUBSET b /\ CARD b <= CARD a ==> a = b`,
  ("@binding:sets.ml:2284:4:CARD_SUBSET_LE:0", {miz|!(a:A->bool) b. (FINITE b /\ a SUBSET b /\ CARD b <= CARD a ==> a = b) by MESON_TAC [CARD_SUBSET; CARD_SUBSET_EQ; LE_ANTISYM];
|miz}));;

let SUBSET_CARD_EQ = Miz3_inline.prove
 (`!s t:A->bool. FINITE t /\ s SUBSET t ==> (CARD s = CARD t <=> s = t)`,
  ("@binding:sets.ml:2288:4:SUBSET_CARD_EQ:0", {miz|!(s:A->bool) t. (FINITE t /\ s SUBSET t ==> (CARD s = CARD t <=> s = t)) by MESON_TAC [CARD_SUBSET_EQ; LE_ANTISYM; CARD_SUBSET];
|miz}));;

let FINITE_CARD_LE_SUBSET = Miz3_inline.prove
 (`!s (t:A->bool) n.
        s SUBSET t /\ FINITE t /\ CARD t <= n
        ==> FINITE s /\ CARD s <= n`,
  ("@binding:sets.ml:2292:4:FINITE_CARD_LE_SUBSET:0", {miz|!(s:A->bool) t n. (s SUBSET t /\ FINITE t /\ CARD t <= n ==> FINITE s /\ CARD s <= n) by MESON_TAC [FINITE_SUBSET; CARD_SUBSET; LE_TRANS];
|miz}));;

let CARD_PSUBSET = Miz3_inline.prove
 (`!(a:A->bool) b. a PSUBSET b /\ FINITE(b) ==> CARD(a) < CARD(b)`,
  ("@binding:sets.ml:2298:4:CARD_PSUBSET:0", {miz|!(a:A->bool) b. (a PSUBSET b /\ FINITE b ==> CARD a < CARD b)
proof
  let a b be A->bool;
  (exists x. x IN b /\ ~(x IN a) /\ a SUBSET b DELETE x) /\ FINITE b
  ==> CARD a < CARD b [sufficient]
  proof
    now [sufficient2]
      assume FINITE b [hyp];
      thus (exists x. x IN b /\ ~(x IN a) /\ a SUBSET b DELETE x)
      ==> CARD a < CARD b
      proof
        now [sufficient3]
          let x be A;
          assume x IN b [hyp2];
          assume ~(x IN a) [hyp3];
          assume a SUBSET b DELETE x [hyp4];
          thus CARD a < CARD b
          proof
            exists n. CARD a <= n /\ n < CARD b [sufficient4]
            proof
              take CARD (b DELETE x);
              CARD (b DELETE x) < CARD b [sufficient5] by (ASM_SIMP_TAC [CARD_DELETE; ARITH_RULE `n - 1 < n <=> ~(n = 0)`] THEN ASM_MESON_TAC [CARD_EQ_0; MEMBER_NOT_EMPTY]), hyp, hyp2, hyp3, hyp4;
            qed by ASM_SIMP_TAC [CARD_SUBSET; FINITE_DELETE], hyp, hyp2, hyp3, hyp4, sufficient5;
          qed by MATCH_MP_TAC LET_TRANS, sufficient4;
        end;
      qed by DISCH_THEN (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC), hyp, sufficient3;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), sufficient2;
qed by REWRITE_TAC
  [SET_RULE
     `a PSUBSET b <=> ?x. x IN b /\ ~(x IN a) /\ a SUBSET (b DELETE x)`], sufficient;
|miz}));;

let CARD_PSUBSET_IMP = Miz3_inline.prove
 (`!a b:A->bool. a SUBSET b /\ ~(CARD a = CARD b) ==> a PSUBSET b`,
  ("@binding:sets.ml:2309:4:CARD_PSUBSET_IMP:0", {miz|!(a:A->bool) b. (a SUBSET b /\ ~(CARD a = CARD b) ==> a PSUBSET b) by (REWRITE_TAC [PSUBSET] THEN MESON_TAC []);
|miz}));;

let CARD_PSUBSET_EQ = Miz3_inline.prove
 (`!a b:A->bool. FINITE b /\ a SUBSET b ==> (a PSUBSET b <=> CARD a < CARD b)`,
  ("@binding:sets.ml:2313:4:CARD_PSUBSET_EQ:0", {miz|!(a:A->bool) b. (FINITE b /\ a SUBSET b ==> (a PSUBSET b <=> CARD a < CARD b)) by MESON_TAC [CARD_PSUBSET_IMP; CARD_PSUBSET; LT_REFL];
|miz}));;

let CARD_UNION_LE = Miz3_inline.prove
 (`!s t:A->bool.
        FINITE s /\ FINITE t ==> CARD(s UNION t) <= CARD(s) + CARD(t)`,
  ("@binding:sets.ml:2317:4:CARD_UNION_LE:0", {miz|!(s:A->bool) t. (FINITE s /\ FINITE t ==> CARD (s UNION t) <= CARD s + CARD t)
proof
  let s t be A->bool;
  assume FINITE s /\ FINITE t [hyp];
  exists n. CARD (s UNION t) <= n /\ n <= CARD s + CARD t [sufficient]
  proof
    take CARD s + CARD (t DIFF s);
    FINITE s /\ FINITE (t DIFF s) /\ s INTER (t DIFF s) = {} [sufficient5] by (ASM_SIMP_TAC [FINITE_DIFF] THEN SET_TAC []), hyp;
    CARD (s UNION t DIFF s) = CARD s + CARD (t DIFF s) [sufficient4] by MATCH_MP_TAC CARD_UNION, sufficient5;
    CARD (s UNION t) = CARD s + CARD (t DIFF s) [sufficient3] by ONCE_REWRITE_TAC [SET_RULE `s UNION t = s UNION (t DIFF s)`], sufficient4;
    CARD (s UNION t) <= CARD s + CARD (t DIFF s) [sufficient2] by MATCH_MP_TAC EQ_IMP_LE, sufficient3;
  qed by ASM_SIMP_TAC [LE_ADD_LCANCEL; CARD_SUBSET; SUBSET_DIFF; FINITE_DIFF], hyp, sufficient2;
qed by MATCH_MP_TAC LE_TRANS, sufficient;
|miz}));;

let FINITE_CARD_LE_UNION = Miz3_inline.prove
 (`!s (t:A->bool) m n.
        (FINITE s /\ CARD s <= m) /\
        (FINITE t /\ CARD t <= n)
        ==> FINITE(s UNION t) /\ CARD(s UNION t) <= m + n`,
  ("@binding:sets.ml:2327:4:FINITE_CARD_LE_UNION:0", {miz|!(s:A->bool) t m n. ((FINITE s /\ CARD s <= m) /\ FINITE t /\ CARD t <= n
==> FINITE (s UNION t) /\ CARD (s UNION t) <= m + n) by MESON_TAC [FINITE_UNION; CARD_UNION_LE; LE_ADD2; LE_TRANS];
|miz}));;

let CARD_UNIONS_LE = Miz3_inline.prove
 (`!s t:A->B->bool m n.
        s HAS_SIZE m /\ (!x. x IN s ==> FINITE(t x) /\ CARD(t x) <= n)
        ==> CARD(UNIONS {t(x) | x IN s}) <= m * n`,
  ("@binding:sets.ml:2334:4:CARD_UNIONS_LE:0", {miz|!s (t:A->B->bool) m n. (s HAS_SIZE m /\ (forall x. x IN s ==> FINITE (t x) /\ CARD (t x) <= n)
==> CARD (UNIONS {t x | x IN s}) <= m * n)
proof
  forall s (t :A->B->bool) m n.
      (FINITE s /\ CARD s = m) /\
      (forall x.
           x IN s
           ==> FINITE ((t :A->B->bool) x) /\
               CARD ((t :A->B->bool) x) <= n)
      ==> CARD (UNIONS {(t :A->B->bool) x | x IN s}) <= m * n [sufficient]
  proof
    forall s (t :A->B->bool) m n.
        FINITE s /\
        CARD s = m /\
        (forall x.
             x IN s
             ==> FINITE ((t :A->B->bool) x) /\
                 CARD ((t :A->B->bool) x) <= n)
        ==> CARD (UNIONS {(t :A->B->bool) x | x IN s}) <= m * n [sufficient2]
    proof
      forall s (t :A->B->bool) m n.
          FINITE s
          ==> CARD s = m /\
              (forall x.
                   x IN s
                   ==> FINITE ((t :A->B->bool) x) /\
                       CARD ((t :A->B->bool) x) <= n)
          ==> CARD (UNIONS {(t :A->B->bool) x | x IN s}) <= m * n [sufficient3]
      proof
        forall s.
            FINITE s
            ==> (forall (t :A->B->bool) m n.
                     CARD s = m /\
                     (forall x.
                          x IN s
                          ==> FINITE ((t :A->B->bool) x) /\
                              CARD ((t :A->B->bool) x) <= n)
                     ==> CARD (UNIONS {(t :A->B->bool) x | x IN s}) <= m * n) [sufficient4]
        proof
          ((((/\) :bool->bool->bool)
            (((!) :((A->B->bool)->bool)->bool)
             (\(t :A->B->bool).
              (((!) :(num->bool)->bool)
               (\(m :num).
                (((!) :(num->bool)->bool)
                 (\(n :num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((CARD :(A->bool)->num) (EMPTY :A->bool))) (m :num)))
                     (((!) :(A->bool)->bool)
                      (\(x :A).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
                        ((((/\) :bool->bool->bool)
                          ((FINITE :(B->bool)->bool) ((t :A->B->bool) (x :A))))
                         ((((<=) :num->num->bool)
                           ((CARD :(B->bool)->num) ((t :A->B->bool) (x :A))))
                          (n :num))))))))
                   ((((<=) :num->num->bool)
                     ((CARD :(B->bool)->num)
                      ((UNIONS :((B->bool)->bool)->B->bool)
                       ((GSPEC :((B->bool)->bool)->(B->bool)->bool)
                        (\(v :B->bool).
                         (((?) :(A->bool)->bool)
                          (\(x :A).
                           ((((SETSPEC :(B->bool)->bool->(B->bool)->bool)
                              (v :B->bool))
                             ((((IN) :A->(A->bool)->bool) (x :A))
                              (EMPTY :A->bool))) ((t :A->B->bool) (x :A))))))))))
                    ((((*) :num->num->num) (m :num)) (n :num)))))))))))
           (((!) :(A->bool)->bool)
            (\(x :A).
             (((!) :((A->bool)->bool)->bool)
              (\(s :A->bool).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :((A->B->bool)->bool)->bool)
                    (\(t :A->B->bool).
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       (((!) :(num->bool)->bool)
                        (\(n :num).
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((=) :num->num->bool)
                               ((CARD :(A->bool)->num) (s :A->bool))) (m :num)))
                            (((!) :(A->bool)->bool)
                             (\(x :A).
                              ((((==>) :bool->bool->bool)
                                ((((IN) :A->(A->bool)->bool) (x :A))
                                 (s :A->bool)))
                               ((((/\) :bool->bool->bool)
                                 ((FINITE :(B->bool)->bool)
                                  ((t :A->B->bool) (x :A))))
                                ((((<=) :num->num->bool)
                                  ((CARD :(B->bool)->num)
                                   ((t :A->B->bool) (x :A)))) (n :num))))))))
                          ((((<=) :num->num->bool)
                            ((CARD :(B->bool)->num)
                             ((UNIONS :((B->bool)->bool)->B->bool)
                              ((GSPEC :((B->bool)->bool)->(B->bool)->bool)
                               (\(v :B->bool).
                                (((?) :(A->bool)->bool)
                                 (\(x :A).
                                  ((((SETSPEC :(B->bool)->bool->(B->bool)->bool)
                                     (v :B->bool))
                                    ((((IN) :A->(A->bool)->bool) (x :A))
                                     (s :A->bool))) ((t :A->B->bool) (x :A))))))))))
                           ((((*) :num->num->num) (m :num)) (n :num)))))))))))
                  ((((/\) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
                   ((FINITE :(A->bool)->bool) (s :A->bool)))))
                (((!) :((A->B->bool)->bool)->bool)
                 (\(t :A->B->bool).
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    (((!) :(num->bool)->bool)
                     (\(n :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((CARD :(A->bool)->num)
                             ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                              (s :A->bool)))) (m :num)))
                         (((!) :(A->bool)->bool)
                          (\(x' :A).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (x' :A))
                              ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                               (s :A->bool))))
                            ((((/\) :bool->bool->bool)
                              ((FINITE :(B->bool)->bool)
                               ((t :A->B->bool) (x' :A))))
                             ((((<=) :num->num->bool)
                               ((CARD :(B->bool)->num) ((t :A->B->bool) (x' :A))))
                              (n :num))))))))
                       ((((<=) :num->num->bool)
                         ((CARD :(B->bool)->num)
                          ((UNIONS :((B->bool)->bool)->B->bool)
                           ((GSPEC :((B->bool)->bool)->(B->bool)->bool)
                            (\(v :B->bool).
                             (((?) :(A->bool)->bool)
                              (\(x' :A).
                               ((((SETSPEC :(B->bool)->bool->(B->bool)->bool)
                                  (v :B->bool))
                                 ((((IN) :A->(A->bool)->bool) (x' :A))
                                  ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                                   (s :A->bool)))) ((t :A->B->bool) (x' :A))))))))))
                        ((((*) :num->num->num) (m :num)) (n :num)))))))))))))))) [sufficient5]
          proof
            thus (((!) :((A->B->bool)->bool)->bool)
             (\(t :A->B->bool).
              (((!) :(num->bool)->bool)
               (\(m :num).
                (((!) :(num->bool)->bool)
                 (\(n :num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((CARD :(A->bool)->num) (EMPTY :A->bool))) (m :num)))
                     (((!) :(A->bool)->bool)
                      (\(x :A).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
                        ((((/\) :bool->bool->bool)
                          ((FINITE :(B->bool)->bool) ((t :A->B->bool) (x :A))))
                         ((((<=) :num->num->bool)
                           ((CARD :(B->bool)->num) ((t :A->B->bool) (x :A))))
                          (n :num))))))))
                   ((((<=) :num->num->bool)
                     ((CARD :(B->bool)->num)
                      ((UNIONS :((B->bool)->bool)->B->bool)
                       ((GSPEC :((B->bool)->bool)->(B->bool)->bool)
                        (\(v :B->bool).
                         (((?) :(A->bool)->bool)
                          (\(x :A).
                           ((((SETSPEC :(B->bool)->bool->(B->bool)->bool)
                              (v :B->bool))
                             ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
                            ((t :A->B->bool) (x :A))))))))))
                    ((((*) :num->num->num) (m :num)) (n :num)))))))))) by REWRITE_TAC
              [SET_RULE `UNIONS {t x | x IN {}} = {}`; CARD_CLAUSES; LE_0];
            thus forall x s.
                (forall (t :A->B->bool) m n.
                     CARD s = m /\
                     (forall x.
                          x IN s
                          ==> FINITE ((t :A->B->bool) x) /\
                              CARD ((t :A->B->bool) x) <= n)
                     ==> CARD (UNIONS {(t :A->B->bool) x | x IN s}) <= m * n) /\
                ~(x IN s) /\
                FINITE s
                ==> (forall (t :A->B->bool) m n.
                         CARD (x INSERT s) = m /\
                         (forall x'.
                              x' IN x INSERT s
                              ==> FINITE ((t :A->B->bool) x') /\
                                  CARD ((t :A->B->bool) x') <= n)
                         ==> CARD (UNIONS {(t :A->B->bool) x' | x' IN x INSERT s}) <=
                             m * n)
            proof
              let x be A;
              let s be A->bool;
              assume (forall (t :A->B->bool) m n.
                   CARD s = m /\
                   (forall x.
                        x IN s
                        ==> FINITE ((t :A->B->bool) x) /\
                            CARD ((t :A->B->bool) x) <= n)
                   ==> CARD (UNIONS {(t :A->B->bool) x | x IN s}) <= m * n) /\
              ~(x IN s) /\
              FINITE s [hyp];
              let t be A->B->bool;
              let m n be num;
              SUC (CARD s) = m /\
              (forall x'. x' IN x INSERT s ==> FINITE (t x') /\ CARD (t x') <= n)
              ==> CARD (UNIONS {t x' | x' IN x INSERT s}) <= m * n [sufficient6]
              proof
                now [sufficient7]
                  assume forall x'. x' IN x INSERT s ==> FINITE (t x') /\ CARD (t x') <= n [hyp2];
                  thus CARD (UNIONS {t x' | x' IN x INSERT s}) <= SUC (CARD s) * n
                  proof
                    CARD (t x UNION UNIONS {t x' | x' IN s}) <= SUC (CARD s) * n [sufficient8]
                    proof
                      exists n'.
                          CARD (t x UNION UNIONS {t x' | x' IN s}) <= n' /\
                          n' <= SUC (CARD s) * n [sufficient9]
                      proof
                        take CARD (t x) + CARD (UNIONS {t y | y IN s});
                        thus CARD (t x UNION UNIONS {t x' | x' IN s}) <=
                        CARD (t x) + CARD (UNIONS {t y | y IN s})
                        proof
                          FINITE (UNIONS (IMAGE t s)) [sufficient13] by ASM_SIMP_TAC [FINITE_FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE; IN_INSERT], hyp, hyp2;
                          FINITE (UNIONS {t x' | x' IN s}) [sufficient12] by REWRITE_TAC [SET_RULE `{t x | x IN s} = IMAGE t s`], sufficient13;
                          FINITE (t x) /\ FINITE (UNIONS {t x' | x' IN s}) [sufficient11] by ASM_SIMP_TAC [IN_INSERT], hyp, hyp2, sufficient12;
                        qed by MATCH_MP_TAC CARD_UNION_LE, sufficient11;
                        thus CARD (t x) + CARD (UNIONS {t y | y IN s}) <= SUC (CARD s) * n
                        proof
                          CARD (t x) <= n /\ CARD (UNIONS {t y | y IN s}) <= CARD s * n [sufficient10] by ASM_SIMP_TAC [IN_INSERT], hyp, hyp2;
                        qed by MATCH_MP_TAC
                          (ARITH_RULE `a <= n /\ b <= x * n ==> a + b <= SUC x * n`), sufficient10;
                      end;
                    qed by MATCH_MP_TAC LE_TRANS, sufficient9;
                  qed by REWRITE_TAC
                    [SET_RULE
                       `UNIONS {t x | x IN a INSERT s} = t(a) UNION UNIONS {t x | x IN s}`], sufficient8;
                end;
              qed by DISCH_THEN (CONJUNCTS_THEN2 ((o) SUBST_ALL_TAC SYM) ASSUME_TAC), hyp, sufficient7;
            qed by ASM_SIMP_TAC [CARD_CLAUSES; FINITE_RULES], hyp, sufficient6;
          end;
        qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient5;
      qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient4;
    qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient3;
  qed by REWRITE_TAC [GSYM CONJ_ASSOC], sufficient2;
qed by GEN_REWRITE_TAC ((o) (funpow 4 BINDER_CONV) (funpow 2 LAND_CONV)) [HAS_SIZE], sufficient;
|miz}));;

let CARD_UNION_GEN = Miz3_inline.prove
 (`!s t:A->bool.
        FINITE s /\ FINITE t
        ==> CARD(s UNION t) = (CARD(s) + CARD(t)) - CARD(s INTER t)`,
  ("@binding:sets.ml:2358:4:CARD_UNION_GEN:0", {miz|!(s:A->bool) t. (FINITE s /\ FINITE t
==> CARD (s UNION t) = (CARD s + CARD t) - CARD (s INTER t))
proof
  let s t be A->bool;
  assume FINITE s /\ FINITE t [hyp];
  FINITE s /\ FINITE (t DIFF s) /\ s INTER (t DIFF s) = {} [sufficient4] by (ASM_SIMP_TAC [FINITE_DIFF] THEN SET_TAC []), hyp;
  CARD (s UNION t DIFF s) = CARD s + CARD (t DIFF s) [sufficient3] by MATCH_MP_TAC CARD_UNION, sufficient4;
  CARD (s UNION t DIFF s) = CARD s + CARD (t DIFF s INTER t) [sufficient2] by REWRITE_TAC [SET_RULE `t DIFF (s INTER t) = t DIFF s`], sufficient3;
  CARD (s UNION t DIFF s) = (CARD s + CARD t) - CARD (s INTER t) [sufficient] by ASM_SIMP_TAC
    [ARITH_RULE `x:num <= y ==> (a + y) - x = a + (y - x)`;
    CARD_SUBSET;
    INTER_SUBSET;
    GSYM CARD_DIFF], hyp, sufficient2;
qed by ONCE_REWRITE_TAC [SET_RULE `s UNION t = s UNION (t DIFF s)`], sufficient;
|miz}));;

let CARD_UNION_OVERLAP_EQ = Miz3_inline.prove
 (`!s t:A->bool.
        FINITE s /\ FINITE t
        ==> (CARD(s UNION t) = CARD s + CARD t <=> s INTER t = {})`,
  ("@binding:sets.ml:2369:4:CARD_UNION_OVERLAP_EQ:0", {miz|!(s:A->bool) t. (FINITE s /\ FINITE t
==> (CARD (s UNION t) = CARD s + CARD t <=> s INTER t = {}))
proof
  let s t be A->bool;
  assume FINITE s /\ FINITE t [hyp];
  CARD (s INTER t) = 0 \/ CARD s + CARD t = 0 <=> s INTER t = {} [sufficient2] by (ASM_SIMP_TAC [ADD_EQ_0; CARD_EQ_0; FINITE_INTER] THEN SET_TAC []), hyp;
  (CARD s + CARD t) - CARD (s INTER t) = CARD s + CARD t <=>
  s INTER t = {} [sufficient] by REWRITE_TAC [ARITH_RULE `a - b = a <=> b = 0 \/ a = 0`], sufficient2;
qed by ASM_SIMP_TAC [CARD_UNION_GEN], hyp, sufficient;
|miz}));;

let CARD_UNION_OVERLAP = Miz3_inline.prove
 (`!s t:A->bool.
        FINITE s /\ FINITE t /\ CARD(s UNION t) < CARD(s) + CARD(t)
        ==> ~(s INTER t = {})`,
  ("@binding:sets.ml:2378:4:CARD_UNION_OVERLAP:0", {miz|!(s:A->bool) t. (FINITE s /\ FINITE t /\ CARD (s UNION t) < CARD s + CARD t
==> ~(s INTER t = {})) by (SIMP_TAC [GSYM CARD_UNION_OVERLAP_EQ] THEN ARITH_TAC);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cardinality of image under maps, injective or general.                    *)
(* ------------------------------------------------------------------------- *)

let CARD_IMAGE_INJ = Miz3_inline.prove
 (`!(f:A->B) s. (!x y. x IN s /\ y IN s /\ (f(x) = f(y)) ==> (x = y)) /\
                FINITE s ==> (CARD (IMAGE f s) = CARD s)`,
  ("@binding:sets.ml:2388:4:CARD_IMAGE_INJ:0", {miz|!(f:A->B) s. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ FINITE s
==> CARD (IMAGE f s) = CARD s)
proof
  let f be A->B;
  forall s.
      FINITE s
      ==> (forall x y. f x = f y ==> y IN s ==> x IN s ==> x = y)
      ==> CARD (IMAGE f s) = CARD s [sufficient]
  proof
    ((((/\) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((!) :(A->bool)->bool)
         (\(x :A).
          (((!) :(A->bool)->bool)
           (\(y :A).
            ((((==>) :bool->bool->bool)
              ((((=) :B->B->bool) ((f :A->B) (x :A))) ((f :A->B) (y :A))))
             ((((==>) :bool->bool->bool)
               ((((IN) :A->(A->bool)->bool) (y :A)) (EMPTY :A->bool)))
              ((((==>) :bool->bool->bool)
                ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
               ((((=) :A->A->bool) (x :A)) (y :A))))))))))
       ((((=) :num->num->bool)
         ((CARD :(B->bool)->num)
          (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
           (EMPTY :A->bool)))) ((CARD :(A->bool)->num) (EMPTY :A->bool)))))
     (((!) :(A->bool)->bool)
      (\(x :A).
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((==>) :bool->bool->bool)
               (((!) :(A->bool)->bool)
                (\(x :A).
                 (((!) :(A->bool)->bool)
                  (\(y :A).
                   ((((==>) :bool->bool->bool)
                     ((((=) :B->B->bool) ((f :A->B) (x :A)))
                      ((f :A->B) (y :A))))
                    ((((==>) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (y :A)) (s :A->bool)))
                     ((((==>) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                      ((((=) :A->A->bool) (x :A)) (y :A))))))))))
              ((((=) :num->num->bool)
                ((CARD :(B->bool)->num)
                 (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
                  (s :A->bool)))) ((CARD :(A->bool)->num) (s :A->bool)))))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
             ((FINITE :(A->bool)->bool) (s :A->bool)))))
          ((((==>) :bool->bool->bool)
            (((!) :(A->bool)->bool)
             (\(x' :A).
              (((!) :(A->bool)->bool)
               (\(y :A).
                ((((==>) :bool->bool->bool)
                  ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                   ((f :A->B) (y :A))))
                 ((((==>) :bool->bool->bool)
                   ((((IN) :A->(A->bool)->bool) (y :A))
                    ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                     (s :A->bool))))
                  ((((==>) :bool->bool->bool)
                    ((((IN) :A->(A->bool)->bool) (x' :A))
                     ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                      (s :A->bool)))) ((((=) :A->A->bool) (x' :A)) (y :A))))))))))
           ((((=) :num->num->bool)
             ((CARD :(B->bool)->num)
              (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
               ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool)))))
            ((CARD :(A->bool)->num)
             ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))))))))) [sufficient2]
    proof
      ((((/\) :bool->bool->bool)
        ((((=) :num->num->bool) ((CARD :(B->bool)->num) (EMPTY :B->bool)))
         ((CARD :(A->bool)->num) (EMPTY :A->bool))))
       (((!) :(A->bool)->bool)
        (\(x :A).
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((==>) :bool->bool->bool)
                 (((!) :(A->bool)->bool)
                  (\(x :A).
                   (((!) :(A->bool)->bool)
                    (\(y :A).
                     ((((==>) :bool->bool->bool)
                       ((((=) :B->B->bool) ((f :A->B) (x :A)))
                        ((f :A->B) (y :A))))
                      ((((==>) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (y :A)) (s :A->bool)))
                       ((((==>) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                        ((((=) :A->A->bool) (x :A)) (y :A))))))))))
                ((((=) :num->num->bool)
                  ((CARD :(B->bool)->num)
                   (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
                    (s :A->bool)))) ((CARD :(A->bool)->num) (s :A->bool)))))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
               ((FINITE :(A->bool)->bool) (s :A->bool)))))
            ((((==>) :bool->bool->bool)
              (((!) :(A->bool)->bool)
               (\(x' :A).
                (((!) :(A->bool)->bool)
                 (\(y :A).
                  ((((==>) :bool->bool->bool)
                    ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                     ((f :A->B) (y :A))))
                   ((((==>) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (y :A))
                      ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                       (s :A->bool))))
                    ((((==>) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x' :A))
                       ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                        (s :A->bool)))) ((((=) :A->A->bool) (x' :A)) (y :A))))))))))
             ((((=) :num->num->bool)
               ((CARD :(B->bool)->num)
                ((((INSERT) :B->(B->bool)->B->bool) ((f :A->B) (x :A)))
                 (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
                  (s :A->bool)))))
              ((CARD :(A->bool)->num)
               ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))))))))) [sufficient3]
      proof
        (CARD :(B->bool)->num) {} = (CARD :(A->bool)->num) {} [first] by ASM_SIMP_TAC [CARD_CLAUSES; FINITE_IMAGE; IN_IMAGE];
        now [second]
          let x be A;
          let s be A->bool;
          assume (forall x y. f x = f y ==> y IN s ==> x IN s ==> x = y)
          ==> CARD (IMAGE f s) = CARD s [hyp];
          assume ~(x IN s) [hyp2];
          assume FINITE s [hyp3];
          assume forall x' y.
              f x' = f y ==> y IN x INSERT s ==> x' IN x INSERT s ==> x' = y [hyp4];
          thus CARD (f x INSERT IMAGE f s) = CARD (x INSERT s)
          proof
            (if exists x'. f x = f x' /\ x' IN s
             then CARD (IMAGE f s)
             else SUC (CARD (IMAGE f s))) =
            SUC (CARD s) [sufficient4]
            proof
              cases;
              suppose exists x'. f x = f x' /\ x' IN s [case_hyp];
                CARD (IMAGE f s) = SUC (CARD s) [reduced] by ASM_MESON_TAC [IN_INSERT], hyp, hyp2, hyp3, hyp4, case_hyp;
              qed by REWRITE_TAC, case_hyp, reduced;
              suppose ~(exists x'. f x = f x' /\ x' IN s) [case_hyp2];
                SUC (CARD (IMAGE f s)) = SUC (CARD s) [reduced2] by ASM_MESON_TAC [IN_INSERT], hyp, hyp2, hyp3, hyp4, case_hyp2;
              qed by REWRITE_TAC, case_hyp2, reduced2;
            end;
          qed by ASM_SIMP_TAC [CARD_CLAUSES; FINITE_IMAGE; IN_IMAGE], hyp, hyp2, hyp3, hyp4, sufficient4;
        end;
      qed by REPEAT STRIP_TAC, first, second;
    qed by REWRITE_TAC [NOT_IN_EMPTY; IMAGE_CLAUSES], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [TAUT `a /\ b ==> c <=> b ==> a ==> c`], sufficient;
|miz}));;

let HAS_SIZE_IMAGE_INJ = Miz3_inline.prove
 (`!(f:A->B) s n.
        (!x y. x IN s /\ y IN s /\ (f(x) = f(y)) ==> (x = y)) /\ s HAS_SIZE n
        ==> (IMAGE f s) HAS_SIZE n`,
  ("@binding:sets.ml:2399:4:HAS_SIZE_IMAGE_INJ:0", {miz|!(f:A->B) s n. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ s HAS_SIZE n
==> IMAGE f s HAS_SIZE n) by (SIMP_TAC [HAS_SIZE; FINITE_IMAGE] THEN MESON_TAC [CARD_IMAGE_INJ]);
|miz}));;

let CARD_IMAGE_LE = Miz3_inline.prove
 (`!(f:A->B) s. FINITE s ==> CARD(IMAGE f s) <= CARD s`,
  ("@binding:sets.ml:2405:4:CARD_IMAGE_LE:0", {miz|!(f:A->B) s. (FINITE s ==> CARD (IMAGE f s) <= CARD s)
proof
  let f be A->B;
  CARD (IMAGE f ({} :A->bool)) <= CARD ({} :A->bool) /\
  (forall x s.
       CARD (IMAGE f s) <= CARD s /\ ~(x IN s) /\ FINITE s
       ==> CARD (IMAGE f (x INSERT s)) <= CARD (x INSERT s)) [sufficient]
  proof
    forall x s.
        CARD (IMAGE f s) <= CARD s /\ ~(x IN s) /\ FINITE s
        ==> (if f x IN IMAGE f s
             then CARD (IMAGE f s)
             else SUC (CARD (IMAGE f s))) <=
            SUC (CARD s) [sufficient2]
    proof
      let x be A;
      let s be A->bool;
      cases;
      suppose f x IN IMAGE f s [case_hyp];
        CARD (IMAGE f s) <= CARD s /\ ~(x IN s) /\ FINITE s
        ==> CARD (IMAGE f s) <= SUC (CARD s) [reduced] by (DISCH_THEN ((o) MP_TAC CONJUNCT1) THEN ARITH_TAC), case_hyp;
      qed by REWRITE_TAC, case_hyp, reduced;
      suppose ~(f x IN IMAGE f s) [case_hyp2];
        CARD (IMAGE f s) <= CARD s /\ ~(x IN s) /\ FINITE s
        ==> SUC (CARD (IMAGE f s)) <= SUC (CARD s) [reduced2] by (DISCH_THEN ((o) MP_TAC CONJUNCT1) THEN ARITH_TAC), case_hyp2;
      qed by REWRITE_TAC, case_hyp2, reduced2;
    end;
  qed by SIMP_TAC [IMAGE_CLAUSES; CARD_CLAUSES; FINITE_IMAGE; LE_REFL], sufficient2;
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let FINITE_CARD_LE_IMAGE = Miz3_inline.prove
 (`!(f:A->B) s n.
        FINITE s /\ CARD s <= n ==> FINITE(IMAGE f s) /\ CARD(IMAGE f s) <= n`,
  ("@binding:sets.ml:2412:4:FINITE_CARD_LE_IMAGE:0", {miz|!(f:A->B) s n. (FINITE s /\ CARD s <= n ==> FINITE (IMAGE f s) /\ CARD (IMAGE f s) <= n) by MESON_TAC [CARD_IMAGE_LE; LE_TRANS; FINITE_IMAGE];
|miz}));;

let CARD_IMAGE_INJ_EQ = Miz3_inline.prove
 (`!f:A->B s t.
        FINITE s /\
        (!x. x IN s ==> f(x) IN t) /\
        (!y. y IN t ==> ?!x. x IN s /\ f(x) = y)
        ==> CARD t = CARD s`,
  ("@binding:sets.ml:2417:4:CARD_IMAGE_INJ_EQ:0", {miz|!(f:A->B) s t. (FINITE s /\
(forall x. x IN s ==> f x IN t) /\
(forall y. y IN t ==> (existsunique x. x IN s /\ f x = y))
==> CARD t = CARD s)
proof
  let f be A->B;
  let s be A->bool;
  let t be B->bool;
  assume FINITE s /\
  (forall x. x IN s ==> f x IN t) /\
  (forall y. y IN t ==> (existsunique x. x IN s /\ f x = y)) [hyp];
  t = IMAGE f s [first] by (REWRITE_TAC [EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC []), hyp;
  CARD (IMAGE f s) = CARD s [second]
  proof
    (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ FINITE s [sufficient] by ASM_MESON_TAC [], hyp;
  qed by MATCH_MP_TAC CARD_IMAGE_INJ, sufficient;
qed by SUBGOAL_THEN `t = IMAGE (f:A->B) s` SUBST1_TAC, hyp, first, second;
|miz}));;

let CARD_SUBSET_IMAGE = Miz3_inline.prove
 (`!(f:A->B) s t. FINITE t /\ s SUBSET IMAGE f t ==> CARD s <= CARD t`,
  ("@binding:sets.ml:2428:4:CARD_SUBSET_IMAGE:0", {miz|!(f:A->B) s t. (FINITE t /\ s SUBSET IMAGE f t ==> CARD s <= CARD t) by MESON_TAC [LE_TRANS; FINITE_IMAGE; CARD_IMAGE_LE; CARD_SUBSET];
|miz}));;

let HAS_SIZE_IMAGE_INJ_EQ = Miz3_inline.prove
 (`!(f:A->B) s n.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> ((IMAGE f s) HAS_SIZE n <=> s HAS_SIZE n)`,
  ("@binding:sets.ml:2432:4:HAS_SIZE_IMAGE_INJ_EQ:0", {miz|!(f:A->B) s n. ((forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
==> (IMAGE f s HAS_SIZE n <=> s HAS_SIZE n))
proof
  let f be A->B;
  let s be A->bool;
  let n be num;
  assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp];
  FINITE (IMAGE f s) /\ CARD (IMAGE f s) = n <=> FINITE s /\ CARD s = n [sufficient]
  proof
    (FINITE (IMAGE f s) <=> FINITE s) /\
    (FINITE s ==> (CARD (IMAGE f s) = n <=> CARD s = n)) [sufficient2]
    proof
      thus FINITE (IMAGE f s) <=> FINITE s by MATCH_MP_TAC FINITE_IMAGE_INJ_EQ, hyp;
      thus FINITE s ==> (CARD (IMAGE f s) = n <=> CARD s = n)
      proof
        assume FINITE s [hyp2];
        (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ FINITE s [sufficient5] by ASM_REWRITE_TAC [], hyp, hyp2;
        CARD (IMAGE f s) = CARD s [sufficient4] by MATCH_MP_TAC CARD_IMAGE_INJ, sufficient5;
        (=) (CARD (IMAGE f s)) = (=) (CARD s) [sufficient3] by AP_TERM_TAC, sufficient4;
      qed by AP_THM_TAC, hyp, hyp2, sufficient3;
    end;
  qed by MATCH_MP_TAC
    (TAUT
       `(a' <=> a) /\ (a ==> (b' <=> b)) ==> (a' /\ b' <=> a /\ b)`), sufficient2;
qed by REWRITE_TAC [HAS_SIZE], sufficient;
|miz}));;

let CARD_IMAGE_EQ_INJ = Miz3_inline.prove
 (`!f:A->B s.
        FINITE s
        ==> (CARD(IMAGE f s) = CARD s <=>
             !x y. x IN s /\ y IN s /\ f x = f y ==> x = y)`,
  ("@binding:sets.ml:2445:4:CARD_IMAGE_EQ_INJ:0", {miz|!(f:A->B) s. (FINITE s
==> (CARD (IMAGE f s) = CARD s <=>
     (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)))
proof
  let f be A->B;
  let s be A->bool;
  assume FINITE s [hyp];
  now [forward]
    assume CARD (IMAGE f s) = CARD s [hyp2];
    thus forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y
    proof
      let x y be A;
      assume x IN s /\ y IN s /\ f x = f y [hyp3];
      cases;
      suppose x = y [case_hyp];
      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp;
      suppose ~(x = y) [case_hyp2];
        false [sufficient]
        proof
          CARD (IMAGE f s) = CARD s ==> false [sufficient2]
          proof
            IMAGE f s = IMAGE f (s DELETE y) [first] by ASM SET_TAC [], hyp, hyp3, case_hyp2;
            CARD (IMAGE f (s DELETE y)) = CARD s ==> false [second]
            proof
              ~(CARD (IMAGE f (s DELETE y)) = CARD s) [sufficient3]
              proof
                exists n. CARD (IMAGE f (s DELETE y)) <= n /\ n < CARD s [sufficient4]
                proof
                  take CARD (s DELETE y);
                  CARD (s DELETE y) < CARD s [sufficient5] by (ASM_SIMP_TAC
                    [CARD_DELETE; CARD_EQ_0; ARITH_RULE `n - 1 < n <=> ~(n = 0)`] THEN ASM SET_TAC []), hyp, hyp3, case_hyp2;
                qed by ASM_SIMP_TAC [CARD_IMAGE_LE; FINITE_DELETE], hyp, hyp3, case_hyp2, sufficient5;
              qed by MATCH_MP_TAC
                (ARITH_RULE `!n. m <= n /\ n < p ==> ~(m:num = p)`), sufficient4;
            qed by REWRITE_TAC [], sufficient3;
          qed by SUBGOAL_THEN `IMAGE  (f:A->B) s = IMAGE f (s DELETE y)`
            SUBST1_TAC, hyp, hyp3, case_hyp2, first, second;
        qed by MATCH_MP_TAC, sufficient2, hyp2;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp2, sufficient;
    end;
  end;
  (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
  ==> CARD (IMAGE f s) = CARD s [backward] by ASM_MESON_TAC [CARD_IMAGE_INJ], hyp;
qed by EQ_TAC, forward, backward;
|miz}));;

let EXISTS_SMALL_SUBSET_IMAGE_INJ = Miz3_inline.prove
 (`!P (f:A->B) s n.
    (?t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s /\ P t) <=>
    (?t. FINITE t /\ CARD t < n /\ t SUBSET s /\
         (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         P (IMAGE f t))`,
  ("@binding:sets.ml:2464:4:EXISTS_SMALL_SUBSET_IMAGE_INJ:0", {miz|!P (f:A->B) s n. ((exists t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s /\ P t) <=>
(exists t.
     FINITE t /\
     CARD t < n /\
     t SUBSET s /\
     (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
     P (IMAGE f t)))
proof
  forall P (f :A->B) s n.
      (exists t.
           t SUBSET IMAGE (f :A->B) s /\ P t /\ FINITE t /\ CARD t < n) <=>
      (exists t.
           t SUBSET s /\
           ((forall x y.
                 x IN t /\ y IN t
                 ==> ((f :A->B) x = (f :A->B) y <=> x = y)) /\
            P (IMAGE (f :A->B) t)) /\
           FINITE t /\
           CARD t < n) [sufficient]
  proof
    let P be (B->bool)->bool;
    let f be A->B;
    let s be A->bool;
    let n be num;
    (exists t.
         t SUBSET s /\
         (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
         P (IMAGE f t) /\
         FINITE (IMAGE f t) /\
         CARD (IMAGE f t) < n) <=>
    (exists t.
         t SUBSET s /\
         ((forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y)) /\
          P (IMAGE f t)) /\
         FINITE t /\
         CARD t < n) [sufficient2]
    proof
      (exists t.
           (((t SUBSET s /\
              (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))) /\
             P (IMAGE f t)) /\
            FINITE (IMAGE f t)) /\
           CARD (IMAGE f t) < n) <=>
      (exists t.
           (((t SUBSET s /\
              (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))) /\
             P (IMAGE f t)) /\
            FINITE t) /\
           CARD t < n) [sufficient3]
      proof
        (\t.
             (((t SUBSET s /\
                (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))) /\
               P (IMAGE f t)) /\
              FINITE (IMAGE f t)) /\
             CARD (IMAGE f t) < n) =
        (\t.
             (((t SUBSET s /\
                (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))) /\
               P (IMAGE f t)) /\
              FINITE t) /\
             CARD t < n) [sufficient4]
        proof
          now [sufficient5]
            let t be A->bool;
            thus (((t SUBSET s /\
               (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))) /\
              P (IMAGE f t)) /\
             FINITE (IMAGE f t)) /\
            CARD (IMAGE f t) < n <=>
            (((t SUBSET s /\
               (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))) /\
              P (IMAGE f t)) /\
             FINITE t) /\
            CARD t < n
            proof
              ((t SUBSET s /\
                (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))) /\
               P (IMAGE f t)
               ==> (FINITE (IMAGE f t) <=> FINITE t)) /\
              (((t SUBSET s /\
                 (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))) /\
                P (IMAGE f t)) /\
               FINITE t
               ==> (CARD (IMAGE f t) < n <=> CARD t < n)) [sufficient6] by MESON_TAC [CARD_IMAGE_INJ; FINITE_IMAGE_INJ_EQ];
            qed by MATCH_MP_TAC
              (TAUT
                 (parse_term
                    "(p ==> (q <=> s)) /\\ (p /\\ s ==> (r <=> t))\n    ==> ((p /\\ q) /\\ r <=> (p /\\ s) /\\ t)")), sufficient6;
          end;
        qed by ABS_TAC, sufficient5;
      qed by AP_TERM_TAC, sufficient4;
    qed by REWRITE_TAC [CONJ_ASSOC], sufficient3;
  qed by REWRITE_TAC [EXISTS_SUBSET_IMAGE_INJ], sufficient2;
qed by ONCE_REWRITE_TAC
  [TAUT (parse_term "p /\\ q /\\ r /\\ s <=> r /\\ s /\\ p /\\ q")], sufficient;
|miz}));;

let FORALL_SMALL_SUBSET_IMAGE_INJ = Miz3_inline.prove
 (`!P (f:A->B) s n.
    (!t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s ==> P t) <=>
    (!t. FINITE t /\ CARD t < n /\ t SUBSET s /\
         (!x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
         ==> P (IMAGE f t))`,
  ("@binding:sets.ml:2478:4:FORALL_SMALL_SUBSET_IMAGE_INJ:0", {miz|!P (f:A->B) s n. ((forall t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s ==> P t) <=>
(forall t.
     FINITE t /\
     CARD t < n /\
     t SUBSET s /\
     (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
     ==> P (IMAGE f t)))
proof
  let P be (B->bool)->bool;
  let f be A->B;
  let s be A->bool;
  let n be num;
  ~(exists t. ~(FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s ==> P t)) <=>
  ~(exists t.
        ~(FINITE t /\
          CARD t < n /\
          t SUBSET s /\
          (forall x y. x IN t /\ y IN t ==> (f x = f y <=> x = y))
          ==> P (IMAGE f t))) [sufficient] by REWRITE_TAC [NOT_IMP; EXISTS_SMALL_SUBSET_IMAGE_INJ; GSYM CONJ_ASSOC];
qed by ONCE_REWRITE_TAC [MESON [] `(!t. p t) <=> ~(?t. ~p t)`], sufficient;
|miz}));;

let EXISTS_SMALL_SUBSET_IMAGE = Miz3_inline.prove
 (`!P (f:A->B) s n.
    (?t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s /\ P t) <=>
    (?t. FINITE t /\ CARD t < n /\ t SUBSET s /\
         P (IMAGE f t))`,
  ("@binding:sets.ml:2488:4:EXISTS_SMALL_SUBSET_IMAGE:0", {miz|!P (f:A->B) s n. ((exists t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s /\ P t) <=>
(exists t. FINITE t /\ CARD t < n /\ t SUBSET s /\ P (IMAGE f t)))
proof
  let P be (B->bool)->bool;
  let f be A->B;
  let s be A->bool;
  let n be num;
  (exists t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s /\ P t)
  ==> (exists t. FINITE t /\ CARD t < n /\ t SUBSET s /\ P (IMAGE f t)) [forward] by (REWRITE_TAC [EXISTS_SMALL_SUBSET_IMAGE_INJ] THEN MESON_TAC []);
  (exists t. FINITE t /\ CARD t < n /\ t SUBSET s /\ P (IMAGE f t))
  ==> (exists t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s /\ P t) [backward] by MESON_TAC [FINITE_IMAGE; CARD_IMAGE_LE; LET_TRANS; IMAGE_SUBSET];
qed by EQ_TAC, forward, backward;
|miz}));;

let FORALL_SMALL_SUBSET_IMAGE = Miz3_inline.prove
 (`!P (f:A->B) s n.
    (!t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s ==> P t) <=>
    (!t. FINITE t /\ CARD t < n /\ t SUBSET s ==> P (IMAGE f t))`,
  ("@binding:sets.ml:2497:4:FORALL_SMALL_SUBSET_IMAGE:0", {miz|!P (f:A->B) s n. ((forall t. FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s ==> P t) <=>
(forall t. FINITE t /\ CARD t < n /\ t SUBSET s ==> P (IMAGE f t)))
proof
  let P be (B->bool)->bool;
  let f be A->B;
  let s be A->bool;
  let n be num;
  ~(exists t. ~(FINITE t /\ CARD t < n /\ t SUBSET IMAGE f s ==> P t)) <=>
  ~(exists t. ~(FINITE t /\ CARD t < n /\ t SUBSET s ==> P (IMAGE f t))) [sufficient] by REWRITE_TAC [NOT_IMP; EXISTS_SMALL_SUBSET_IMAGE; GSYM CONJ_ASSOC];
qed by ONCE_REWRITE_TAC [MESON [] `(!t. p t) <=> ~(?t. ~p t)`], sufficient;
|miz}));;

let CARD_IMAGE_LE2 = Miz3_inline.prove
 (`!(f:A->B) (g:A->C) s.
        FINITE s /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y)
        ==> CARD(IMAGE f s) <= CARD(IMAGE g s)`,
  ("@binding:sets.ml:2505:4:CARD_IMAGE_LE2:0", {miz|!(f:A->B) (g:A->C) s. (FINITE s /\ (forall x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y)
==> CARD (IMAGE f s) <= CARD (IMAGE g s))
proof
  let f be A->B;
  let g be A->C;
  let s be A->bool;
  assume FINITE s /\ (forall x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y) [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  forall x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y [part2] by MESON_TAC, hyp;
  now [sufficient]
    let h be C->B;
    assume forall x. x IN s ==> f x = h (g x) [hyp2];
    thus CARD (IMAGE f s) <= CARD (IMAGE g s)
    proof
      CARD (IMAGE f s) = CARD (IMAGE h (IMAGE g s)) [sufficient4] by (AP_TERM_TAC THEN ASM SET_TAC []), part, hyp2;
      CARD (IMAGE f s) <= CARD (IMAGE h (IMAGE g s)) [sufficient3] by MATCH_MP_TAC EQ_IMP_LE, sufficient4;
      CARD (IMAGE f s) <= CARD (IMAGE (h o g) s) /\
      CARD (IMAGE (h o g) s) <= CARD (IMAGE g s) [sufficient2] by ASM_SIMP_TAC [IMAGE_o; CARD_IMAGE_LE; FINITE_IMAGE], part, hyp2, sufficient3;
    qed by TRANS_TAC LE_TRANS `CARD(IMAGE ((h:C->B) o (g:A->C)) s)`, part, hyp2, sufficient2;
  end;
qed by FIRST_X_ASSUM
  ((o) (X_CHOOSE_TAC `h:C->B`)
     (GEN_REWRITE_RULE I [FUNCTION_FACTORS_LEFT_GEN])), part, part2, sufficient;
|miz}));;

let CARD_IMAGE_LT2 = Miz3_inline.prove
 (`!(f:A->B) (g:A->C) s.
        FINITE s /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y) /\
        ~(!x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y)
        ==> CARD(IMAGE f s) < CARD(IMAGE g s)`,
  ("@binding:sets.ml:2516:4:CARD_IMAGE_LT2:0", {miz|!(f:A->B) (g:A->C) s. (FINITE s /\
(forall x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y) /\
~(forall x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y)
==> CARD (IMAGE f s) < CARD (IMAGE g s))
proof
  let f be A->B;
  let g be A->C;
  let s be A->bool;
  assume FINITE s /\
  (forall x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y) /\
  ~(forall x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y) [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  forall x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y [part2] by MESON_TAC, hyp;
  ~(forall x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y) [part3] by MESON_TAC, hyp;
  now [sufficient]
    let h be C->B;
    assume forall x. x IN s ==> f x = h (g x) [hyp2];
    thus CARD (IMAGE f s) < CARD (IMAGE g s)
    proof
      IMAGE f s = IMAGE h (IMAGE g s) [first] by ASM SET_TAC [], part, part3, hyp2;
      CARD (IMAGE h (IMAGE g s)) < CARD (IMAGE g s) [second] by (ASM_SIMP_TAC [LT_LE; CARD_IMAGE_LE; FINITE_IMAGE; CARD_IMAGE_EQ_INJ] THEN ASM SET_TAC []), part, part3, hyp2;
    qed by SUBGOAL_THEN `IMAGE f s = IMAGE (h:C->B) (IMAGE (g:A->C) s)`
      SUBST1_TAC, part, part3, hyp2, first, second;
  end;
qed by FIRST_X_ASSUM
  ((o) (X_CHOOSE_TAC `h:C->B`)
     (GEN_REWRITE_RULE I [FUNCTION_FACTORS_LEFT_GEN])), part, part2, part3, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Choosing a smaller subset of a given size.                                *)
(* ------------------------------------------------------------------------- *)

let CHOOSE_SUBSET_STRONG = Miz3_inline.prove
 (`!n s:A->bool.
        (FINITE s ==> n <= CARD s) ==> ?t. t SUBSET s /\ t HAS_SIZE n`,
  ("@binding:sets.ml:2533:4:CHOOSE_SUBSET_STRONG:0", {miz|!(n:num) (s:A->bool).
    ((FINITE:(A->bool)->bool) (s:A->bool)
     ==> (n:num) <= (CARD:(A->bool)->num) (s:A->bool))
    ==> (?(t:A->bool).
             (t:A->bool) SUBSET (s:A->bool) /\
             (t:A->bool) HAS_SIZE (n:num)) [1]
proof
  !(s:A->bool).
      ((FINITE:(A->bool)->bool) (s:A->bool)
       ==> 0 <= (CARD:(A->bool)->num) (s:A->bool))
      ==> (?(t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\ (t:A->bool) = {}) [2]
    by MESON_TAC [EMPTY_SUBSET];
  !(s:A->bool).
      ((FINITE:(A->bool)->bool) (s:A->bool)
       ==> 0 <= (CARD:(A->bool)->num) (s:A->bool))
      ==> (?(t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\ (t:A->bool) HAS_SIZE 0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE_0; HAS_SIZE_SUC]),2;
  !(n:num).
      (!(s:A->bool).
           ((FINITE:(A->bool)->bool) (s:A->bool)
            ==> (n:num) <= (CARD:(A->bool)->num) (s:A->bool))
           ==> (?(t:A->bool).
                    (t:A->bool) SUBSET (s:A->bool) /\
                    (t:A->bool) HAS_SIZE (n:num)))
      ==> (!(s:A->bool).
               ((FINITE:(A->bool)->bool) (s:A->bool)
                ==> (SUC:num->num) (n:num) <=
                    (CARD:(A->bool)->num) (s:A->bool))
               ==> (?(t:A->bool).
                        (t:A->bool) SUBSET (s:A->bool) /\
                        (t:A->bool) HAS_SIZE (SUC:num->num) (n:num))) [4]
  proof
    let n be num;
    assume !(s:A->bool).
               ((FINITE:(A->bool)->bool) (s:A->bool)
                ==> (n:num) <= (CARD:(A->bool)->num) (s:A->bool))
               ==> (?(t:A->bool).
                        (t:A->bool) SUBSET (s:A->bool) /\
                        (t:A->bool) HAS_SIZE (n:num)) [5];
    !(a:A) (s:A->bool).
        ~((a:A) IN (s:A->bool))
        ==> ((FINITE:(A->bool)->bool) ((a:A) INSERT (s:A->bool))
             ==> (SUC:num->num) (n:num) <=
                 (CARD:(A->bool)->num) ((a:A) INSERT (s:A->bool)))
        ==> (?(t:A->bool).
                 (t:A->bool) SUBSET (a:A) INSERT (s:A->bool) /\
                 ~((t:A->bool) = {}) /\
                 (!(a:A).
                      (a:A) IN (t:A->bool)
                      ==> (t:A->bool) DELETE (a:A) HAS_SIZE (n:num))) [6]
    proof
      let a be A;
      let s be A->bool;
      ~((a:A) IN (s:A->bool))
      ==> ((FINITE:(A->bool)->bool) ((a:A) INSERT (s:A->bool))
           ==> (SUC:num->num) (n:num) <=
               (CARD:(A->bool)->num) ((a:A) INSERT (s:A->bool)))
      ==> (?(t:A->bool).
               (t:A->bool) SUBSET (a:A) INSERT (s:A->bool) /\
               ~((t:A->bool) = {}) /\
               (!(a:A).
                    (a:A) IN (t:A->bool)
                    ==> (t:A->bool) DELETE (a:A) HAS_SIZE (n:num))) [7]
      proof
        assume ~((a:A) IN (s:A->bool)) [8];
        ((FINITE:(A->bool)->bool) (s:A->bool)
         ==> (n:num) <= (CARD:(A->bool)->num) (s:A->bool))
        ==> (?(t:A->bool).
                 (t:A->bool) SUBSET (a:A) INSERT (s:A->bool) /\
                 ~((t:A->bool) = {}) /\
                 (!(a:A).
                      (a:A) IN (t:A->bool)
                      ==> (t:A->bool) DELETE (a:A) HAS_SIZE (n:num))) [9]
        proof
          assume (FINITE:(A->bool)->bool) (s:A->bool)
                 ==> (n:num) <= (CARD:(A->bool)->num) (s:A->bool) [10];
          !(t:A->bool).
              (t:A->bool) HAS_SIZE (n:num)
              ==> (t:A->bool) SUBSET (s:A->bool)
              ==> (?(t:A->bool).
                       (t:A->bool) SUBSET (a:A) INSERT (s:A->bool) /\
                       ~((t:A->bool) = {}) /\
                       (!(a:A).
                            (a:A) IN (t:A->bool)
                            ==> (t:A->bool) DELETE (a:A) HAS_SIZE
                                (n:num))) [11]
          proof
            let t be A->bool;
            assume (t:A->bool) HAS_SIZE (n:num) [12];
            assume (t:A->bool) SUBSET (s:A->bool) [13];
            (FINITE:(A->bool)->bool) (t:A->bool) /\
            (CARD:(A->bool)->num) (t:A->bool) = (n:num)
            ==> (!(a':A).
                     (a':A) IN (a:A) INSERT (t:A->bool)
                     ==> ((a:A) INSERT (t:A->bool)) DELETE (a':A) HAS_SIZE
                         (n:num)) [14]
            proof
              assume (FINITE:(A->bool)->bool) (t:A->bool) /\
                     (CARD:(A->bool)->num) (t:A->bool) = (n:num) [15];
              !(a':A).
                  (a':A) IN (a:A) INSERT (t:A->bool)
                  ==> (if (a:A) IN (t:A->bool)
                       then (n:num)
                       else (SUC:num->num) (n:num)) -
                      1 =
                      (n:num) [16]
              proof
                let a' be A;
                (a:A) IN (t:A->bool)
                ==> (a':A) IN (a:A) INSERT (t:A->bool)
                ==> (n:num) - 1 = (n:num) [17]
                proof
                  assume (a:A) IN (t:A->bool) [18];
                  (a':A) IN (a:A) INSERT (t:A->bool)
                  ==> (n:num) - 1 = (n:num) [19]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),8,10,13,15,18;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUC_SUB1]),8,10,13,15,18,19;
                ~((a:A) IN (t:A->bool))
                ==> (a':A) IN (a:A) INSERT (t:A->bool)
                ==> (SUC:num->num) (n:num) - 1 = (n:num) [20]
                proof
                  assume ~((a:A) IN (t:A->bool)) [21];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [SUC_SUB1]),8,10,13,15,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),8,10,13,15,17,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [HAS_SIZE; CARD_DELETE; FINITE_INSERT; FINITE_DELETE; CARD_CLAUSES]),8,10,13,15,16;
            !(a':A).
                (a':A) IN (a:A) INSERT (t:A->bool)
                ==> ((a:A) INSERT (t:A->bool)) DELETE (a':A) HAS_SIZE
                    (n:num) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [HAS_SIZE])),8,10,13,12,14;
            (a:A) INSERT (t:A->bool) SUBSET (a:A) INSERT (s:A->bool) /\
            ~((a:A) INSERT (t:A->bool) = {}) /\
            (!(a':A).
                 (a':A) IN (a:A) INSERT (t:A->bool)
                 ==> ((a:A) INSERT (t:A->bool)) DELETE (a':A) HAS_SIZE
                     (n:num)) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC])),8,10,13,12,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(a:A) INSERT t")),8,10,13,12,23;
          (?(t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (t:A->bool) HAS_SIZE (n:num))
          ==> (?(t:A->bool).
                   (t:A->bool) SUBSET (a:A) INSERT (s:A->bool) /\
                   ~((t:A->bool) = {}) /\
                   (!(a:A).
                        (a:A) IN (t:A->bool)
                        ==> (t:A->bool) DELETE (a:A) HAS_SIZE (n:num))) [24]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:A->bool") STRIP_ASSUME_TAC)),8,10,11;
          (((FINITE:(A->bool)->bool) (s:A->bool)
            ==> (n:num) <= (CARD:(A->bool)->num) (s:A->bool))
           ==> (?(t:A->bool).
                    (t:A->bool) SUBSET (s:A->bool) /\
                    (t:A->bool) HAS_SIZE (n:num)))
          ==> (?(t:A->bool).
                   (t:A->bool) SUBSET (a:A) INSERT (s:A->bool) /\
                   ~((t:A->bool) = {}) /\
                   (!(a:A).
                        (a:A) IN (t:A->bool)
                        ==> (t:A->bool) DELETE (a:A) HAS_SIZE (n:num))) [25]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),8,10,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "s:A->bool")))),5,8,10,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; LE_SUC]),5,8,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),5,7;
    (((FINITE:(A->bool)->bool) {}
      ==> (SUC:num->num) (n:num) <= (CARD:(A->bool)->num) {})
     ==> (?(t:A->bool).
              (t:A->bool) SUBSET {} /\
              ~((t:A->bool) = {}) /\
              (!(a:A).
                   (a:A) IN (t:A->bool)
                   ==> (t:A->bool) DELETE (a:A) HAS_SIZE (n:num)))) /\
    (!(a:A) (s:A->bool).
         ~((a:A) IN (s:A->bool))
         ==> ((FINITE:(A->bool)->bool) ((a:A) INSERT (s:A->bool))
              ==> (SUC:num->num) (n:num) <=
                  (CARD:(A->bool)->num) ((a:A) INSERT (s:A->bool)))
         ==> (?(t:A->bool).
                  (t:A->bool) SUBSET (a:A) INSERT (s:A->bool) /\
                  ~((t:A->bool) = {}) /\
                  (!(a:A).
                       (a:A) IN (t:A->bool)
                       ==> (t:A->bool) DELETE (a:A) HAS_SIZE (n:num)))) [26]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [FINITE_EMPTY; CARD_CLAUSES; ARITH_RULE (parse_term "~(SUC n <= 0)")]),5,6;
    !(s:A->bool).
        ((FINITE:(A->bool)->bool) (s:A->bool)
         ==> (SUC:num->num) (n:num) <=
             (CARD:(A->bool)->num) (s:A->bool))
        ==> (?(t:A->bool).
                 (t:A->bool) SUBSET (s:A->bool) /\
                 ~((t:A->bool) = {}) /\
                 (!(a:A).
                      (a:A) IN (t:A->bool)
                      ==> (t:A->bool) DELETE (a:A) HAS_SIZE (n:num))) [27]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SET_PROVE_CASES),5,26;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [HAS_SIZE_0; HAS_SIZE_SUC]),5,27;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let CHOOSE_SUBSET_EQ = Miz3_inline.prove
 (`!n s:A->bool.
     (FINITE s ==> n <= CARD s) <=> (?t. t SUBSET s /\ t HAS_SIZE n)`,
  ("@binding:sets.ml:2552:4:CHOOSE_SUBSET_EQ:0", {miz|!n (s:A->bool). (FINITE s ==> n <= CARD s <=> (exists t. t SUBSET s /\ t HAS_SIZE n))
proof
  let n be num;
  let s be A->bool;
  (FINITE s ==> n <= CARD s) ==> (exists t. t SUBSET s /\ t HAS_SIZE n) [forward] by REWRITE_TAC [CHOOSE_SUBSET_STRONG];
  (exists t. t SUBSET s /\ t HAS_SIZE n) ==> FINITE s ==> n <= CARD s [backward]
  proof
    now [sufficient]
      let t be A->bool;
      assume t SUBSET s [hyp];
      assume t HAS_SIZE n [hyp2];
      thus FINITE s ==> n <= CARD s
      proof
        assume FINITE s [hyp3];
      qed by (TRANS_TAC LE_TRANS `CARD(t:A->bool)` THEN ASM_MESON_TAC [CARD_SUBSET; HAS_SIZE; LE_REFL]), hyp, hyp2, hyp3;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC), sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let CHOOSE_SUBSET = Miz3_inline.prove
 (`!s:A->bool. FINITE s ==> !n. n <= CARD s ==> ?t. t SUBSET s /\ t HAS_SIZE n`,
  ("@binding:sets.ml:2560:4:CHOOSE_SUBSET:0", {miz|!(s:A->bool). (FINITE s
==> (forall n. n <= CARD s ==> (exists t. t SUBSET s /\ t HAS_SIZE n))) by MESON_TAC [CHOOSE_SUBSET_STRONG];
|miz}));;

let CHOOSE_SUBSET_BETWEEN = Miz3_inline.prove
 (`!n s u:A->bool.
        s SUBSET u /\ FINITE s /\ CARD s <= n /\ (FINITE u ==> n <= CARD u)
        ==> ?t. s SUBSET t /\ t SUBSET u /\ t HAS_SIZE n`,
  ("@binding:sets.ml:2564:4:CHOOSE_SUBSET_BETWEEN:0", {miz|!n (s:A->bool) u. (s SUBSET u /\ FINITE s /\ CARD s <= n /\ (FINITE u ==> n <= CARD u)
==> (exists t. s SUBSET t /\ t SUBSET u /\ t HAS_SIZE n))
proof
  let n be num;
  let s u be A->bool;
  assume s SUBSET u /\ FINITE s /\ CARD s <= n /\ (FINITE u ==> n <= CARD u) [hyp];
  ((FINITE (u DIFF s) ==> n - CARD s <= CARD (u DIFF s))
   ==> (exists t. t SUBSET u DIFF s /\ t HAS_SIZE n - CARD s))
  ==> (exists t. s SUBSET t /\ t SUBSET u /\ t HAS_SIZE n) [sufficient]
  proof
    FINITE (u DIFF s) ==> n - CARD s <= CARD (u DIFF s) [first]
    proof
      cases;
      suppose FINITE u [case_hyp];
      qed by ASM_SIMP_TAC
        [CARD_DIFF; ARITH_RULE `n:num <= m ==> n - x <= m - x`], hyp, case_hyp;
      suppose ~FINITE u [case_hyp2];
        ~FINITE (u DIFF s) [sufficient2] by ASM_MESON_TAC
          [FINITE_UNION;
          FINITE_SUBSET;
          SET_RULE `u SUBSET (u DIFF s) UNION s`], hyp, case_hyp2;
      qed by MATCH_MP_TAC (TAUT `~p ==> p ==> q`), sufficient2;
    end;
    (exists t. t SUBSET u DIFF s /\ t HAS_SIZE n - CARD s)
    ==> (exists t. s SUBSET t /\ t SUBSET u /\ t HAS_SIZE n) [second]
    proof
      now [sufficient3]
        let t be A->bool;
        assume t SUBSET u DIFF s [hyp2];
        assume t HAS_SIZE n - CARD s [hyp3];
        thus exists t. s SUBSET t /\ t SUBSET u /\ t HAS_SIZE n
        proof
          take s UNION t;
          s UNION t HAS_SIZE n [sufficient4]
          proof
            n = CARD s + n - CARD s [first2] by ASM_ARITH_TAC, hyp, hyp2, hyp3;
            s UNION t HAS_SIZE CARD s + n - CARD s [second2]
            proof
              s HAS_SIZE CARD s /\ DISJOINT s t [sufficient6] by (ASM_REWRITE_TAC [HAS_SIZE] THEN ASM SET_TAC []), hyp, hyp2, hyp3;
              s HAS_SIZE CARD s /\ t HAS_SIZE n - CARD s /\ DISJOINT s t [sufficient5] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient6;
            qed by MATCH_MP_TAC HAS_SIZE_UNION, sufficient5;
          qed by SUBGOAL_THEN `n:num = CARD(s) + (n - CARD(s:A->bool))`
            SUBST1_TAC, hyp, hyp2, hyp3, first2, second2;
        qed by REPEAT (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC]), hyp, hyp2, hyp3, sufficient4;
      end;
    qed by DISCH_THEN (X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC), hyp, sufficient3;
  qed by ANTS_TAC, hyp, first, second;
qed by MP_TAC
  (ISPECL [`n - CARD(s:A->bool)`; `u DIFF s:A->bool`]
     CHOOSE_SUBSET_STRONG), hyp, sufficient;
|miz}));;

let CARD_LE_UNIONS_CHAIN = Miz3_inline.prove
 (`!(f:(A->bool)->bool) n.
        (!t u. t IN f /\ u IN f ==> t SUBSET u \/ u SUBSET t) /\
        (!t. t IN f ==> FINITE t /\ CARD t <= n)
        ==> FINITE(UNIONS f) /\ CARD(UNIONS f) <= n`,
  ("@binding:sets.ml:2585:4:CARD_LE_UNIONS_CHAIN:0", {miz|!(f:(A->bool)->bool) n. ((forall t u. t IN f /\ u IN f ==> t SUBSET u \/ u SUBSET t) /\
(forall t. t IN f ==> FINITE t /\ CARD t <= n)
==> FINITE (UNIONS f) /\ CARD (UNIONS f) <= n)
proof
  let f be (A->bool)->bool;
  let n be num;
  cases;
  suppose f = {} [case_hyp];
  qed by ASM_REWRITE_TAC [UNIONS_0; FINITE_EMPTY; CARD_CLAUSES; LE_0], case_hyp;
  suppose ~(f = {}) [case_hyp2];
    now [sufficient]
      assume forall t u. t IN f /\ u IN f ==> t SUBSET u \/ u SUBSET t [hyp];
      thus (forall t. t IN f ==> FINITE t /\ CARD t <= n)
      ==> FINITE (UNIONS f) /\ CARD (UNIONS f) <= n
      proof
        ~(FINITE (UNIONS f) /\ CARD (UNIONS f) <= n)
        ==> ~(forall t. t IN f ==> FINITE t /\ CARD t <= n) [sufficient2]
        proof
          (FINITE (UNIONS f) ==> ~(CARD (UNIONS f) <= n))
          ==> (exists t. t IN f /\ (FINITE t ==> ~(CARD t <= n))) [sufficient3]
          proof
            (FINITE (UNIONS f) ==> SUC n <= CARD (UNIONS f))
            ==> (exists t. t IN f /\ (FINITE t ==> SUC n <= CARD t)) [sufficient4]
            proof
              (exists t. t SUBSET UNIONS f /\ t HAS_SIZE SUC n)
              ==> (exists t. t IN f /\ (exists t'. t' SUBSET t /\ t' HAS_SIZE SUC n)) [sufficient5]
              proof
                (exists t. t SUBSET UNIONS f /\ t HAS_SIZE SUC n)
                ==> (exists t t'. t IN f /\ t' SUBSET t /\ t' HAS_SIZE SUC n) [sufficient6]
                proof
                  (exists t. t SUBSET UNIONS f /\ t HAS_SIZE SUC n)
                  ==> (exists t' t. t IN f /\ t' SUBSET t /\ t' HAS_SIZE SUC n) [sufficient7]
                  proof
                    forall t.
                        t SUBSET UNIONS f /\ t HAS_SIZE SUC n
                        ==> (exists t'. t' IN f /\ t SUBSET t' /\ t HAS_SIZE SUC n) [sufficient8]
                    proof
                      now [sufficient9]
                        let s be A->bool;
                        thus s SUBSET UNIONS f /\ s HAS_SIZE SUC n
                        ==> (exists t'. t' IN f /\ s SUBSET t' /\ s HAS_SIZE SUC n)
                        proof
                          s SUBSET UNIONS f /\ FINITE s /\ CARD s = SUC n
                          ==> (exists t'. t' IN f /\ s SUBSET t' /\ FINITE s /\ CARD s = SUC n) [sufficient10]
                          proof
                            assume s SUBSET UNIONS f /\ FINITE s /\ CARD s = SUC n [hyp2];
                            FINITE s /\
                            s SUBSET UNIONS f /\
                            ~(f = {}) /\
                            (forall t' u. t' IN f /\ u IN f ==> t' SUBSET u \/ u SUBSET t') [sufficient12] by ASM_REWRITE_TAC [], case_hyp2, hyp, hyp2;
                            exists t'. t' IN f /\ s SUBSET t' [sufficient11] by MATCH_MP_TAC FINITE_SUBSET_UNIONS_CHAIN, sufficient12;
                          qed by ASM_REWRITE_TAC [], case_hyp2, hyp, hyp2, sufficient11;
                        qed by REWRITE_TAC [HAS_SIZE], sufficient10;
                      end;
                    qed by X_GEN_TAC `s:A->bool`, case_hyp2, hyp, sufficient9;
                  qed by MATCH_MP_TAC MONO_EXISTS, sufficient8;
                qed by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient7;
              qed by REWRITE_TAC [RIGHT_AND_EXISTS_THM], sufficient6;
            qed by REWRITE_TAC [CHOOSE_SUBSET_EQ], sufficient5;
          qed by REWRITE_TAC [ARITH_RULE `~(x <= n) <=> SUC n <= x`], sufficient4;
        qed by REWRITE_TAC
          [NOT_FORALL_THM; NOT_IMP; TAUT `~(p /\ q) <=> p ==> ~q`], sufficient3;
      qed by GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM], case_hyp2, hyp, sufficient2;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), case_hyp2, sufficient;
end;
|miz}));;

let CARD_LE_1 = Miz3_inline.prove
 (`!s:A->bool. FINITE s /\ CARD s <= 1 <=> ?a. s SUBSET {a}`,
  ("@binding:sets.ml:2603:4:CARD_LE_1:0", {miz|!(s:A->bool). (FINITE s /\ CARD s <= 1 <=> (exists a. s SUBSET {a}))
proof
  let s be A->bool;
  s HAS_SIZE 0 \/ s HAS_SIZE 1 <=> (exists a. s SUBSET {a}) [sufficient2] by (CONV_TAC (ONCE_DEPTH_CONV HAS_SIZE_CONV) THEN SET_TAC []);
  FINITE s /\ (CARD s = 0 \/ CARD s = 1) <=> (exists a. s SUBSET {a}) [sufficient] by REWRITE_TAC [LEFT_OR_DISTRIB; GSYM HAS_SIZE], sufficient2;
qed by REWRITE_TAC [ARITH_RULE `c <= 1 <=> c = 0 \/ c = 1`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas about the parity of the set of fixed points of an involution.      *)
(* ------------------------------------------------------------------------- *)

let INVOLUTION_EVEN_NOFIXPOINTS = Miz3_inline.prove
 (`!f (s:A->bool).
        FINITE s /\ (!x. x IN s ==> f x IN s /\ ~(f x = x) /\ f(f x) = x)
        ==> EVEN(CARD s)`,
  ("@binding:sets.ml:2613:4:INVOLUTION_EVEN_NOFIXPOINTS:0", {miz|!(f:A->A) s. (FINITE s /\
(forall x. x IN s ==> f x IN s /\ ~(f x = x) /\ f (f x) = x)
==> EVEN (CARD s))
proof
  let f be A->A;
  let s be A->bool;
  now [sufficient]
    let n be num;
    assume CARD s = n [hyp];
    thus FINITE s /\
    (forall x. x IN s ==> f x IN s /\ ~(f x = x) /\ f (f x) = x)
    ==> EVEN n
    proof
      CARD s = n
      ==> FINITE s /\
          (forall x. x IN s ==> f x IN s /\ ~(f x = x) /\ f (f x) = x)
      ==> EVEN n [sufficient2]
      proof
        (FINITE s /\ CARD s = n) /\
        (forall x. x IN s ==> f x IN s /\ ~(f x = x) /\ f (f x) = x)
        ==> EVEN n [sufficient3]
        proof
          forall n s.
              (FINITE s /\ CARD s = n) /\
              (forall x. x IN s ==> f x IN s /\ ~(f x = x) /\ f (f x) = x)
              ==> EVEN n [sufficient4]
          proof
            forall n.
                (forall m.
                     m < n
                     ==> (forall s.
                              (FINITE s /\ CARD s = m) /\
                              (forall x.
                                   x IN s ==> f x IN s /\ ~(f x = x) /\ f (f x) = x)
                              ==> EVEN m))
                ==> (forall s.
                         (FINITE s /\ CARD s = n) /\
                         (forall x.
                              x IN s ==> f x IN s /\ ~(f x = x) /\ f (f x) = x)
                         ==> EVEN n) [sufficient5]
            proof
              let n be num;
              assume forall m.
                  m < n
                  ==> (forall s.
                           (FINITE s /\ CARD s = m) /\
                           (forall x.
                                x IN s ==> f x IN s /\ ~(f x = x) /\ f (f x) = x)
                           ==> EVEN m) [hyp2];
              cases;
              suppose n = 0 [case_hyp];
              qed by ASM_REWRITE_TAC [ARITH], case_hyp;
              suppose ~(n = 0) [case_hyp2];
                ((((/\) :bool->bool->bool)
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((FINITE :(A->bool)->bool) (EMPTY :A->bool)))
                       ((((=) :num->num->bool)
                         ((CARD :(A->bool)->num) (EMPTY :A->bool))) (n :num))))
                     (((!) :(A->bool)->bool)
                      (\(x :A).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) ((f :A->A) (x :A)))
                           (EMPTY :A->bool)))
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :A->A->bool) ((f :A->A) (x :A))) (x :A))))
                          ((((=) :A->A->bool) ((f :A->A) ((f :A->A) (x :A)))) (x :A)))))))))
                   ((EVEN :num->bool) (n :num))))
                 (((!) :(A->bool)->bool)
                  (\(a :A).
                   (((!) :((A->bool)->bool)->bool)
                    (\(s :A->bool).
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((IN) :A->(A->bool)->bool) (a :A)) (s :A->bool))))
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(A->bool)->bool)
                             ((((INSERT) :A->(A->bool)->A->bool) (a :A)) (s :A->bool))))
                           ((((=) :num->num->bool)
                             ((CARD :(A->bool)->num)
                              ((((INSERT) :A->(A->bool)->A->bool) (a :A)) (s :A->bool))))
                            (n :num))))
                         (((!) :(A->bool)->bool)
                          (\(x :A).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (x :A))
                              ((((INSERT) :A->(A->bool)->A->bool) (a :A)) (s :A->bool))))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) ((f :A->A) (x :A)))
                               ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                                (s :A->bool))))
                             ((((/\) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :A->A->bool) ((f :A->A) (x :A))) (x :A))))
                              ((((=) :A->A->bool) ((f :A->A) ((f :A->A) (x :A))))
                               (x :A))))))))) ((EVEN :num->bool) (n :num))))))))) [sufficient6]
                proof
                  forall a s.
                      ~(a IN s)
                      ==> (FINITE (a INSERT s) /\ CARD (a INSERT s) = n) /\
                          (forall x.
                               x IN a INSERT s
                               ==> f x IN a INSERT s /\ ~(f x = x) /\ f (f x) = x)
                      ==> EVEN n [sufficient7]
                  proof
                    let a be A;
                    let s be A->bool;
                    ~(a IN s)
                    ==> FINITE s
                    ==> SUC (CARD s) = n
                    ==> f a IN a INSERT s
                    ==> ~(f a = a)
                    ==> f (f a) = a
                    ==> (forall x.
                             x IN s ==> f x IN a INSERT s /\ ~(f x = x) /\ f (f x) = x)
                    ==> EVEN n [sufficient8]
                    proof
                      ~(a IN s)
                      ==> FINITE s
                      ==> SUC (CARD s) = n
                      ==> f a = a \/ f a IN s
                      ==> ~(f a = a)
                      ==> f (f a) = a
                      ==> (forall x.
                               x IN s ==> (f x = a \/ f x IN s) /\ ~(f x = x) /\ f (f x) = x)
                      ==> EVEN n [sufficient9]
                      proof
                        cases;
                        suppose f a = a [case_hyp3];
                        qed by ASM_REWRITE_TAC [], case_hyp3;
                        suppose ~(f a = a) [case_hyp4];
                          ~(a IN s)
                          ==> FINITE s
                          ==> SUC (CARD s) = n
                          ==> f a IN s
                          ==> f (f a) = a
                          ==> (forall x.
                                   x IN s ==> (f x = a \/ f x IN s) /\ ~(f x = x) /\ f (f x) = x)
                          ==> EVEN n [sufficient10]
                          proof
                            cases;
                            suppose n = 1 [case_hyp5];
                            qed by ASM_SIMP_TAC
                              [ARITH_RULE `SUC n = 1 <=> n = 0`; CARD_EQ_0; NOT_IN_EMPTY], case_hyp5;
                            suppose ~(n = 1) [case_hyp6];
                              assume ~(a IN s) [hyp3];
                              assume FINITE s [hyp4];
                              assume SUC (CARD s) = n [hyp5];
                              assume f a IN s [hyp6];
                              assume f (f a) = a [hyp7];
                              assume forall x. x IN s ==> (f x = a \/ f x IN s) /\ ~(f x = x) /\ f (f x) = x [hyp8];
                              n - 2 < n
                              ==> (forall s.
                                       (FINITE s /\ CARD s = n - 2) /\
                                       (forall x. x IN s ==> f x IN s /\ ~(f x = x) /\ f (f x) = x)
                                       ==> EVEN (n - 2)) [fact] by SPEC `n - 2`, hyp2;
                              (n - 2 < n
                               ==> (forall s.
                                        (FINITE s /\ CARD s = n - 2) /\
                                        (forall x. x IN s ==> f x IN s /\ ~(f x = x) /\ f (f x) = x)
                                        ==> EVEN (n - 2)))
                              ==> EVEN n [sufficient11]
                              proof
                                n - 2 < n [first] by ASM_ARITH_TAC, case_hyp2, case_hyp4, case_hyp6, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
                                (forall s.
                                     (FINITE s /\ CARD s = n - 2) /\
                                     (forall x. x IN s ==> f x IN s /\ ~(f x = x) /\ f (f x) = x)
                                     ==> EVEN (n - 2))
                                ==> EVEN n [second]
                                proof
                                  ((FINITE (s DELETE f a) /\ CARD (s DELETE f a) = n - 2) /\
                                   (forall x.
                                        x IN s DELETE f a
                                        ==> f x IN s DELETE f a /\ ~(f x = x) /\ f (f x) = x)
                                   ==> EVEN (n - 2))
                                  ==> EVEN n [sufficient12]
                                  proof
                                    (CARD s - 1 = n - 2 /\
                                     (forall x.
                                          x IN s DELETE f a
                                          ==> f x IN s DELETE f a /\ ~(f x = x) /\ f (f x) = x)
                                     ==> n <= 2 \/ EVEN n)
                                    ==> EVEN n [sufficient13]
                                    proof
                                      (CARD s - 1 = n - 2 /\
                                       (forall x.
                                            x IN s DELETE f a
                                            ==> f x IN s DELETE f a /\ ~(f x = x) /\ f (f x) = x)
                                       ==> n = 2 \/ EVEN n)
                                      ==> EVEN n [sufficient14]
                                      proof
                                        cases;
                                        suppose n = 2 [case_hyp7];
                                        qed by ASM_REWRITE_TAC [ARITH], case_hyp2, case_hyp4, case_hyp6, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, case_hyp7;
                                        suppose ~(n = 2) [case_hyp8];
                                          (CARD s - 1 = n - 2 /\
                                           (forall x.
                                                x IN s DELETE f a
                                                ==> f x IN s DELETE f a /\ ~(f x = x) /\ f (f x) = x)
                                           ==> EVEN n)
                                          ==> EVEN n [sufficient15]
                                          proof
                                            CARD s - 1 = n - 2 /\
                                            (forall x.
                                                 x IN s DELETE f a
                                                 ==> f x IN s DELETE f a /\ ~(f x = x) /\ f (f x) = x) [sufficient16]
                                            proof
                                              thus CARD s - 1 = n - 2 by ASM_ARITH_TAC, case_hyp2, case_hyp4, case_hyp6, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, case_hyp8;
                                              thus forall x.
                                                  x IN s DELETE f a
                                                  ==> f x IN s DELETE f a /\ ~(f x = x) /\ f (f x) = x by ASM SET_TAC [], case_hyp2, case_hyp4, case_hyp6, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, case_hyp8;
                                            end;
                                          qed by DISCH_THEN MATCH_MP_TAC, case_hyp2, case_hyp4, case_hyp6, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, case_hyp8, sufficient16;
                                        qed by ASM_REWRITE_TAC [ARITH], case_hyp2, case_hyp4, case_hyp6, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, case_hyp8, sufficient15;
                                      end;
                                    qed by ASM_REWRITE_TAC
                                      [ARITH_RULE `n <= 2 <=> n = 0 \/ n = 1 \/ n = 2`], case_hyp2, case_hyp4, case_hyp6, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient14;
                                  qed by ASM_SIMP_TAC [FINITE_DELETE; CARD_DELETE; EVEN_SUB; ARITH], case_hyp2, case_hyp4, case_hyp6, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient13;
                                qed by DISCH_THEN ((o) MP_TAC (SPEC `s DELETE (f:A->A) a`)), case_hyp2, case_hyp4, case_hyp6, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient12;
                              qed by ANTS_TAC, case_hyp2, case_hyp4, case_hyp6, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, first, second;
                            qed by MATCH_MP_TAC, sufficient11, fact;
                          end;
                        qed by ASM_REWRITE_TAC [], hyp2, case_hyp2, case_hyp4, sufficient10;
                      end;
                    qed by REWRITE_TAC [IN_INSERT], sufficient9;
                  qed by SIMP_TAC [FINITE_INSERT; IMP_CONJ; CARD_CLAUSES; FORALL_IN_INSERT], hyp2, case_hyp2, sufficient8;
                qed by ASM_REWRITE_TAC [CARD_CLAUSES], hyp2, case_hyp2, sufficient7;
              qed by MATCH_MP_TAC SET_PROVE_CASES, sufficient6;
            end;
          qed by MATCH_MP_TAC num_WF, sufficient5;
        qed by MAP_EVERY (fun t -> SPEC_TAC (t, t))
          [`s:A->bool`; `n:num`], sufficient4;
      qed by REWRITE_TAC
        [TAUT `p ==> q /\ r ==> s <=> (q /\ p) /\ r ==> s`], sufficient3;
    qed by MATCH_MP_TAC, sufficient2, hyp;
  end;
qed by ABBREV_TAC `n = CARD(s:A->bool)`, sufficient;
|miz}));;

let INVOLUTION_EVEN_FIXPOINTS = Miz3_inline.prove
 (`!f (s:A->bool).
        FINITE s /\ (!x. x IN s ==> f x IN s /\ f(f x) = x)
        ==> (EVEN(CARD {x | x IN s /\ f x = x}) <=> EVEN(CARD s))`,
  ("@binding:sets.ml:2638:4:INVOLUTION_EVEN_FIXPOINTS:0", {miz|!(f:A->A) s. (FINITE s /\ (forall x. x IN s ==> f x IN s /\ f (f x) = x)
==> (EVEN (CARD {x | x IN s /\ f x = x}) <=> EVEN (CARD s)))
proof
  let f be A->A;
  let s be A->bool;
  assume FINITE s /\ (forall x. x IN s ==> f x IN s /\ f (f x) = x) [hyp];
  (EVEN (CARD {x | x IN s /\ f x = x}) <=>
   EVEN (CARD ({x | x IN s /\ f x = x} UNION {x | x IN s /\ ~(f x = x)}))) /\
  (EVEN (CARD ({x | x IN s /\ f x = x} UNION {x | x IN s /\ ~(f x = x)})) <=>
   EVEN (CARD s)) [sufficient]
  proof
    thus EVEN (CARD {x | x IN s /\ f x = x}) <=>
    EVEN (CARD ({x | x IN s /\ f x = x} UNION {x | x IN s /\ ~(f x = x)}))
    proof
      EVEN (CARD {x | x IN s /\ f x = x}) <=>
      EVEN (CARD {x | x IN s /\ f x = x}) <=>
      EVEN (CARD {x | x IN s /\ ~(f x = x)}) [sufficient3]
      proof
        EVEN (CARD {x | x IN s /\ ~(f x = x)}) [sufficient4]
        proof
          exists f'.
              FINITE {x | x IN s /\ ~(f x = x)} /\
              (forall x.
                   x IN {x | x IN s /\ ~(f x = x)}
                   ==> f' x IN {x | x IN s /\ ~(f x = x)} /\
                       ~(f' x = x) /\
                       f' (f' x) = x) [sufficient5]
          proof
            take f;
          qed by (ASM_SIMP_TAC [FINITE_RESTRICT] THEN ASM SET_TAC []), hyp;
        qed by MATCH_MP_TAC INVOLUTION_EVEN_NOFIXPOINTS, sufficient5;
      qed by REWRITE_TAC [TAUT `(p <=> (p <=> q)) <=> q`], sufficient4;
    qed by ASM_SIMP_TAC
      [EVEN_ADD;
      CARD_UNION;
      FINITE_RESTRICT;
      SET_RULE
        `{x | x IN s /\ P x} INTER {x | x IN s /\ ~P x} = {}`], hyp, sufficient3;
    thus EVEN (CARD ({x | x IN s /\ f x = x} UNION {x | x IN s /\ ~(f x = x)})) <=>
    EVEN (CARD s)
    proof
      CARD ({x | x IN s /\ f x = x} UNION {x | x IN s /\ ~(f x = x)}) =
      CARD s [sufficient2] by (AP_TERM_TAC THEN SET_TAC []), hyp;
    qed by AP_TERM_TAC, sufficient2;
  end;
qed by TRANS_TAC EQ_TRANS
  `EVEN(CARD({x:A | x IN s /\ f x = x} UNION {x | x IN s /\ ~(f x = x)}))`, hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cardinality of product.                                                   *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_PRODUCT_DEPENDENT = Miz3_inline.prove
 (`!s m t n.
         s HAS_SIZE m /\ (!x. x IN s ==> t(x) HAS_SIZE n)
         ==> {(x:A,y:B) | x IN s /\ y IN t(x)} HAS_SIZE (m * n)`,
  ("@binding:sets.ml:2656:4:HAS_SIZE_PRODUCT_DEPENDENT:0", {miz|!s m (t:A->B->bool) n. (s HAS_SIZE m /\ (forall x. x IN s ==> t x HAS_SIZE n)
==> {x,y | x IN s /\ y IN t x} HAS_SIZE m * n)
proof
  forall s m (t :A->B->bool) n.
      (FINITE s /\ CARD s = m) /\
      (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n)
      ==> {x,y | x IN s /\ y IN (t :A->B->bool) x} HAS_SIZE m * n [sufficient]
  proof
    forall s.
        FINITE s
        ==> (forall m.
                 CARD s = m
                 ==> (forall (t :A->B->bool) n.
                          (forall x.
                               x IN s ==> (t :A->B->bool) x HAS_SIZE n)
                          ==> {x,y | x IN s /\ y IN (t :A->B->bool) x} HAS_SIZE
                              m * n)) [sufficient2]
    proof
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(m :num).
          ((((==>) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((CARD :(A->bool)->num) (EMPTY :A->bool))) (m :num)))
           (((!) :((A->B->bool)->bool)->bool)
            (\(t :A->B->bool).
             (((!) :(num->bool)->bool)
              (\(n :num).
               ((((==>) :bool->bool->bool)
                 (((!) :(A->bool)->bool)
                  (\(x :A).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
                    ((((HAS_SIZE) :(B->bool)->num->bool)
                      ((t :A->B->bool) (x :A))) (n :num))))))
                ((((HAS_SIZE) :(A#B->bool)->num->bool)
                  ((GSPEC :(A#B->bool)->A#B->bool)
                   (\(v :A#B).
                    (((?) :(A->bool)->bool)
                     (\(x :A).
                      (((?) :(B->bool)->bool)
                       (\(y :B).
                        ((((SETSPEC :A#B->bool->A#B->bool) (v :A#B))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (x :A))
                             (EMPTY :A->bool)))
                           ((((IN) :B->(B->bool)->bool) (y :B))
                            ((t :A->B->bool) (x :A)))))
                         ((((,) :A->B->A#B) (x :A)) (y :B))))))))))
                 ((((*) :num->num->num) (m :num)) (n :num))))))))))))
       (((!) :(A->bool)->bool)
        (\(x :A).
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(m :num).
                 ((((==>) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(A->bool)->num) (s :A->bool))) (m :num)))
                  (((!) :((A->B->bool)->bool)->bool)
                   (\(t :A->B->bool).
                    (((!) :(num->bool)->bool)
                     (\(n :num).
                      ((((==>) :bool->bool->bool)
                        (((!) :(A->bool)->bool)
                         (\(x :A).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (x :A))
                             (s :A->bool)))
                           ((((HAS_SIZE) :(B->bool)->num->bool)
                             ((t :A->B->bool) (x :A))) (n :num))))))
                       ((((HAS_SIZE) :(A#B->bool)->num->bool)
                         ((GSPEC :(A#B->bool)->A#B->bool)
                          (\(v :A#B).
                           (((?) :(A->bool)->bool)
                            (\(x :A).
                             (((?) :(B->bool)->bool)
                              (\(y :B).
                               ((((SETSPEC :A#B->bool->A#B->bool) (v :A#B))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :A->(A->bool)->bool) (x :A))
                                    (s :A->bool)))
                                  ((((IN) :B->(B->bool)->bool) (y :B))
                                   ((t :A->B->bool) (x :A)))))
                                ((((,) :A->B->A#B) (x :A)) (y :B))))))))))
                        ((((*) :num->num->num) (m :num)) (n :num))))))))))))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
               ((FINITE :(A->bool)->bool) (s :A->bool)))))
            (((!) :(num->bool)->bool)
             (\(m :num).
              ((((==>) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((CARD :(A->bool)->num)
                   ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))
                 (m :num)))
               (((!) :((A->B->bool)->bool)->bool)
                (\(t :A->B->bool).
                 (((!) :(num->bool)->bool)
                  (\(n :num).
                   ((((==>) :bool->bool->bool)
                     (((!) :(A->bool)->bool)
                      (\(x' :A).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x' :A))
                          ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                           (s :A->bool))))
                        ((((HAS_SIZE) :(B->bool)->num->bool)
                          ((t :A->B->bool) (x' :A))) (n :num))))))
                    ((((HAS_SIZE) :(A#B->bool)->num->bool)
                      ((GSPEC :(A#B->bool)->A#B->bool)
                       (\(v :A#B).
                        (((?) :(A->bool)->bool)
                         (\(x' :A).
                          (((?) :(B->bool)->bool)
                           (\(y :B).
                            ((((SETSPEC :A#B->bool->A#B->bool) (v :A#B))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :A->(A->bool)->bool) (x' :A))
                                 ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                                  (s :A->bool))))
                               ((((IN) :B->(B->bool)->bool) (y :B))
                                ((t :A->B->bool) (x' :A)))))
                             ((((,) :A->B->A#B) (x' :A)) (y :B))))))))))
                     ((((*) :num->num->num) (m :num)) (n :num))))))))))))))))) [sufficient3]
      proof
        (forall m.
             0 = m ==> (forall n. {(x :A),(y :B) | false} HAS_SIZE m * n)) /\
        (forall (x :A) s.
             (forall m.
                  CARD s = m
                  ==> (forall t n.
                           (forall (x :A). (x :A) IN s ==> t (x :A) HAS_SIZE n)
                           ==> {(x :A),(y :B) | (x :A) IN s /\
                                                (y :B) IN t (x :A)} HAS_SIZE
                               m * n)) /\
             ~((x :A) IN s) /\
             FINITE s
             ==> (forall m.
                      SUC (CARD s) = m
                      ==> (forall t n.
                               (forall x'.
                                    x' = (x :A) \/ x' IN s ==> t x' HAS_SIZE n)
                               ==> {x',(y :B) | (x' = (x :A) \/ x' IN s) /\
                                                (y :B) IN t x'} HAS_SIZE
                                   m * n))) [sufficient4]
        proof
          thus forall m. 0 = m ==> (forall n. {(x :A),(y :B) | false} HAS_SIZE m * n)
          proof
            let m be num;
            forall n. {(x :A),(y :B) | false} HAS_SIZE 0 * n [sufficient15] by (REWRITE_TAC [MULT_CLAUSES; HAS_SIZE_0] THEN SET_TAC []);
          qed by DISCH_THEN ((o) SUBST1_TAC SYM), sufficient15;
          thus forall x s.
              (forall m.
                   CARD s = m
                   ==> (forall (t :A->B->bool) n.
                            (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n)
                            ==> {x,y | x IN s /\ y IN (t :A->B->bool) x} HAS_SIZE
                                m * n)) /\
              ~(x IN s) /\
              FINITE s
              ==> (forall m.
                       SUC (CARD s) = m
                       ==> (forall (t :A->B->bool) n.
                                (forall x'.
                                     x' = x \/ x' IN s
                                     ==> (t :A->B->bool) x' HAS_SIZE n)
                                ==> {x',y | (x' = x \/ x' IN s) /\
                                            y IN (t :A->B->bool) x'} HAS_SIZE
                                    m * n))
          proof
            let x be A;
            let s be A->bool;
            assume (forall m.
                 CARD s = m
                 ==> (forall (t :A->B->bool) n.
                          (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n)
                          ==> {x,y | x IN s /\ y IN (t :A->B->bool) x} HAS_SIZE
                              m * n)) /\
            ~(x IN s) /\
            FINITE s [hyp];
            forall m.
                CARD s = m
                ==> (forall (t :A->B->bool) n.
                         (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n)
                         ==> {x,y | x IN s /\ y IN (t :A->B->bool) x} HAS_SIZE
                             m * n) [part] by MESON_TAC, hyp;
            ~(x IN s) [part2] by MESON_TAC, hyp;
            FINITE s [part3] by MESON_TAC, hyp;
            let m be num;
            now [sufficient5]
              assume m = SUC (CARD s) [hyp2];
              thus forall (t :A->B->bool) n.
                  (forall x'. x' = x \/ x' IN s ==> (t :A->B->bool) x' HAS_SIZE n)
                  ==> {x',y | (x' = x \/ x' IN s) /\ y IN (t :A->B->bool) x'} HAS_SIZE
                      m * n
              proof
                let t be A->B->bool;
                let n be num;
                (forall x'.
                     (x' = x ==> t x' HAS_SIZE n) /\ (x' IN s ==> t x' HAS_SIZE n))
                ==> {x',y | (x' = x \/ x' IN s) /\ y IN t x'} HAS_SIZE m * n [sufficient6]
                proof
                  t x HAS_SIZE n /\ (forall x'. x' IN s ==> t x' HAS_SIZE n)
                  ==> {x',y | (x' = x \/ x' IN s) /\ y IN t x'} HAS_SIZE m * n [sufficient7]
                  proof
                    assume t x HAS_SIZE n /\ (forall x'. x' IN s ==> t x' HAS_SIZE n) [hyp3];
                    t x HAS_SIZE n [part4] by MESON_TAC, hyp3;
                    forall x'. x' IN s ==> t x' HAS_SIZE n [part5] by MESON_TAC, hyp3;
                    CARD s = CARD s
                    ==> (forall (t :A->B->bool) n.
                             (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n)
                             ==> {x,y | x IN s /\ y IN (t :A->B->bool) x} HAS_SIZE
                                 CARD s * n) [fact] by SPEC `CARD(s:A->bool)`, part;
                    (CARD s = CARD s
                     ==> (forall (t :A->B->bool) n.
                              (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n)
                              ==> {x,y | x IN s /\ y IN (t :A->B->bool) x} HAS_SIZE
                                  CARD s * n))
                    ==> {x',y | (x' = x \/ x' IN s) /\ y IN (t :A->B->bool) x'} HAS_SIZE
                        m * n [sufficient8]
                    proof
                      (forall (t :A->B->bool) n.
                           (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n)
                           ==> {x,y | x IN s /\ y IN (t :A->B->bool) x} HAS_SIZE CARD s * n)
                      ==> {x',y | (x' = x \/ x' IN s) /\ y IN (t :A->B->bool) x'} HAS_SIZE
                          CARD s * n + n [sufficient9]
                      proof
                        assume forall (t :A->B->bool) n.
                            (forall x. x IN s ==> (t :A->B->bool) x HAS_SIZE n)
                            ==> {x,y | x IN s /\ y IN (t :A->B->bool) x} HAS_SIZE CARD s * n [hyp4];
                        {x',y | x' IN s /\ y IN t x'} UNION IMAGE (\y. x,y) (t x) HAS_SIZE
                        CARD s * n + n [sufficient10]
                        proof
                          {x',y | x' IN s /\ y IN t x'} HAS_SIZE CARD s * n /\
                          IMAGE (\y. x,y) (t x) HAS_SIZE n /\
                          DISJOINT {x',y | x' IN s /\ y IN t x'} (IMAGE (\y. x,y) (t x)) [sufficient11]
                          proof
                            DISJOINT {x',y | x' IN s /\ y IN t x'} (IMAGE (\y. x,y) (t x)) [sufficient12]
                            proof
                              forall x'.
                                  ~((exists x'' y. (x'' IN s /\ y IN t x'') /\ x' = x'',y) /\
                                    (exists x''. x' = x,x'' /\ x'' IN t x)) [sufficient13]
                              proof
                                now [sufficient14]
                                  let x''' y be B;
                                  let x' be A#B;
                                  let x'' be A;
                                  assume x'' IN s [hyp5];
                                  assume y IN t x'' [hyp6];
                                  assume x' = x'',y [hyp7];
                                  assume x' = x,x''' [hyp8];
                                  assume x''' IN t x [hyp9];
                                  thus false by ASM_MESON_TAC [PAIR_EQ], part2, part3, hyp2, part4, part5, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                                end;
                              qed by REPEAT STRIP_TAC, part2, part3, hyp2, part4, part5, hyp4, sufficient14;
                            qed by REWRITE_TAC
                              [DISJOINT;
                              IN_IMAGE;
                              IN_ELIM_THM;
                              IN_INTER;
                              EXTENSION;
                              NOT_IN_EMPTY;
                              EXISTS_PAIR_THM;
                              PAIR_EQ], sufficient13;
                          qed by ASM_SIMP_TAC [HAS_SIZE_IMAGE_INJ; PAIR_EQ], part2, part3, hyp2, part4, part5, hyp4, sufficient12;
                        qed by MATCH_MP_TAC HAS_SIZE_UNION, sufficient11;
                      qed by REWRITE_TAC
                        [SET_RULE
                           `{(x,y) | (x = a \/ x IN s) /\ y IN t(x)} =
                           {(x,y) | x IN s /\ y IN t(x)} UNION
                           IMAGE (\y. (a,y)) (t a)`], sufficient10;
                    qed by ASM_REWRITE_TAC [MULT_CLAUSES], part2, part3, hyp2, part4, part5, sufficient9;
                  qed by MATCH_MP_TAC, sufficient8, fact;
                qed by SIMP_TAC [FORALL_AND_THM; LEFT_FORALL_IMP_THM; EXISTS_REFL], part, part2, part3, hyp2, sufficient7;
              qed by REWRITE_TAC [TAUT `a \/ b ==> c <=> (a ==> c) /\ (b ==> c)`], sufficient6;
            end;
          qed by DISCH_THEN ((o) ASSUME_TAC SYM), part, part2, part3, sufficient5;
        end;
      qed by SIMP_TAC [CARD_CLAUSES; NOT_IN_EMPTY; IN_INSERT], sufficient4;
    qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient3;
  qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient2;
qed by GEN_REWRITE_TAC ((o) (funpow 4 BINDER_CONV) (funpow 2 LAND_CONV)) [HAS_SIZE], sufficient;
|miz}));;

let FINITE_PRODUCT_DEPENDENT = Miz3_inline.prove
 (`!f:A->B->C s t.
        FINITE s /\ (!x. x IN s ==> FINITE(t x))
        ==> FINITE {f x y | x IN s /\ y IN (t x)}`,
  ("@binding:sets.ml:2684:4:FINITE_PRODUCT_DEPENDENT:0", {miz|!(f:A->B->C) s t. (FINITE s /\ (forall x. x IN s ==> FINITE (t x))
==> FINITE {f x y | x IN s /\ y IN t x})
proof
  let f be A->B->C;
  let s be A->bool;
  let t be A->B->bool;
  assume FINITE s /\ (forall x. x IN s ==> FINITE (t x)) [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  forall x. x IN s ==> FINITE (t x) [part2] by MESON_TAC, hyp;
  exists t'. FINITE t' /\ {f x y | x IN s /\ y IN t x} SUBSET t' [sufficient]
  proof
    take IMAGE (\(x,y). f x y) {x,y | x IN s /\ y IN t x};
    FINITE (IMAGE (\(x,y). f x y) {x,y | x IN s /\ y IN t x}) /\
    (forall x.
         x IN {f x y | x IN s /\ y IN t x}
         ==> (exists p1 p2. x = f p1 p2 /\ p1 IN s /\ p2 IN t p1)) [sufficient2]
    proof
      FINITE (IMAGE (\(x,y). f x y) {x,y | x IN s /\ y IN t x}) /\
      (forall x y.
           x IN s /\ y IN t x
           ==> (exists p1 p2. f x y = f p1 p2 /\ p1 IN s /\ p2 IN t p1)) [sufficient3]
      proof
        thus FINITE (IMAGE (\(x,y). f x y) {x,y | x IN s /\ y IN t x})
        proof
          FINITE {x,y | x IN s /\ y IN t x} [sufficient4]
          proof
            FINITE s
            ==> (forall x. x IN s ==> FINITE (t x))
            ==> FINITE {x,y | x IN s /\ y IN t x} [sufficient5]
            proof
              forall s (t :A->B->bool).
                  FINITE s
                  ==> (forall x. x IN s ==> FINITE ((t :A->B->bool) x))
                  ==> FINITE {x,y | x IN s /\ y IN (t :A->B->bool) x} [sufficient6]
              proof
                forall s.
                    FINITE s
                    ==> (forall (t :A->B->bool).
                             (forall x. x IN s ==> FINITE ((t :A->B->bool) x))
                             ==> FINITE {x,y | x IN s /\ y IN (t :A->B->bool) x}) [sufficient7]
                proof
                  (forall (t :A->B->bool).
                       (forall x. x IN {} ==> FINITE ((t :A->B->bool) x))
                       ==> FINITE {x,y | x IN {} /\ y IN (t :A->B->bool) x}) /\
                  (forall x s.
                       (forall (t :A->B->bool).
                            (forall x. x IN s ==> FINITE ((t :A->B->bool) x))
                            ==> FINITE {x,y | x IN s /\ y IN (t :A->B->bool) x}) /\
                       ~(x IN s) /\
                       FINITE s
                       ==> (forall (t :A->B->bool).
                                (forall x'.
                                     x' IN x INSERT s ==> FINITE ((t :A->B->bool) x'))
                                ==> FINITE
                                    {x',y | x' IN x INSERT s /\ y IN (t :A->B->bool) x'})) [sufficient8]
                  proof
                    thus forall (t :A->B->bool).
                        (forall x. x IN {} ==> FINITE ((t :A->B->bool) x))
                        ==> FINITE {x,y | x IN {} /\ y IN (t :A->B->bool) x}
                    proof
                      let t be A->B->bool;
                      {x,y | x IN {} /\ y IN t x} = {} [sufficient11] by REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY];
                    qed by SUBGOAL_THEN `{(x:A,y:B) | x IN {} /\ y IN (t x)} = {}`
                      (fun th -> REWRITE_TAC [th; FINITE_RULES]), sufficient11;
                    thus forall x s.
                        (forall (t :A->B->bool).
                             (forall x. x IN s ==> FINITE ((t :A->B->bool) x))
                             ==> FINITE {x,y | x IN s /\ y IN (t :A->B->bool) x}) /\
                        ~(x IN s) /\
                        FINITE s
                        ==> (forall (t :A->B->bool).
                                 (forall x'.
                                      x' IN x INSERT s ==> FINITE ((t :A->B->bool) x'))
                                 ==> FINITE
                                     {x',y | x' IN x INSERT s /\ y IN (t :A->B->bool) x'})
                    proof
                      now [sufficient9]
                        let a be A;
                        let s be A->bool;
                        thus (forall (t :A->B->bool).
                             (forall x. x IN s ==> FINITE ((t :A->B->bool) x))
                             ==> FINITE {x,y | x IN s /\ y IN (t :A->B->bool) x}) /\
                        ~(a IN s) /\
                        FINITE s
                        ==> (forall (t :A->B->bool).
                                 (forall x'. x' IN a INSERT s ==> FINITE ((t :A->B->bool) x'))
                                 ==> FINITE
                                     {x',y | x' IN a INSERT s /\ y IN (t :A->B->bool) x'})
                        proof
                          assume (forall (t :A->B->bool).
                               (forall x. x IN s ==> FINITE ((t :A->B->bool) x))
                               ==> FINITE {x,y | x IN s /\ y IN (t :A->B->bool) x}) /\
                          ~(a IN s) /\
                          FINITE s [hyp2];
                          forall (t :A->B->bool).
                              (forall x. x IN s ==> FINITE ((t :A->B->bool) x))
                              ==> FINITE {x,y | x IN s /\ y IN (t :A->B->bool) x} [part3] by MESON_TAC, hyp2;
                          ~(a IN s) [part4] by MESON_TAC, hyp2;
                          FINITE s [part5] by MESON_TAC, hyp2;
                          let t be A->B->bool;
                          {x,y | x IN a INSERT s /\ y IN t x} =
                          IMAGE (\y. a,y) (t a) UNION {x,y | x IN s /\ y IN t x} [sufficient10] by (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_INSERT; IN_UNION] THEN MESON_TAC []), part3, part4, part5;
                        qed by SUBGOAL_THEN
                          `{(x:A,y:B) | x IN (a INSERT s) /\ y IN (t x)} =
                            IMAGE (\y. a,y) (t a) UNION {(x,y) | x IN s /\ y IN (t x)}`
                          (fun th -> ASM_SIMP_TAC [IN_INSERT; FINITE_IMAGE; FINITE_UNION; th]), part3, part4, part5, sufficient10;
                      end;
                    qed by MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`], sufficient9;
                  end;
                qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient8;
              qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient7;
            qed by MAP_EVERY (fun t -> SPEC_TAC (t, t))
              [`t:A->B->bool`; `s:A->bool`], sufficient6;
          qed by MAP_EVERY UNDISCH_TAC
            [`!x:A. x IN s ==> FINITE(t x :B->bool)`;
            `FINITE(s:A->bool)`], part, part2, sufficient5;
        qed by MATCH_MP_TAC FINITE_IMAGE, sufficient4;
        thus forall x y.
            x IN s /\ y IN t x
            ==> (exists p1 p2. f x y = f p1 p2 /\ p1 IN s /\ p2 IN t p1) by MESON_TAC [], part, part2;
      end;
    qed by REWRITE_TAC [FORALL_IN_GSPEC], sufficient3;
  qed by REWRITE_TAC [SUBSET; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM], sufficient2;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let FINITE_PRODUCT = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t ==> FINITE {(x:A,y:B) | x IN s /\ y IN t}`,
  ("@binding:sets.ml:2711:4:FINITE_PRODUCT:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ FINITE t ==> FINITE {x,y | x IN s /\ y IN t}) by SIMP_TAC [FINITE_PRODUCT_DEPENDENT];
|miz}));;

let CARD_PRODUCT = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t
         ==> (CARD {(x:A,y:B) | x IN s /\ y IN t} = CARD s * CARD t)`,
  ("@binding:sets.ml:2715:4:CARD_PRODUCT:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ FINITE t
==> CARD {x,y | x IN s /\ y IN t} = CARD s * CARD t)
proof
  let s be A->bool;
  let t be B->bool;
  assume FINITE s /\ FINITE t [hyp];
  (s HAS_SIZE CARD s /\ (forall x. x IN s ==> (\x. t) x HAS_SIZE CARD t)
   ==> {x,y | x IN s /\ y IN (\x. t) x} HAS_SIZE CARD s * CARD t)
  ==> CARD {x,y | x IN s /\ y IN t} = CARD s * CARD t [sufficient] by ASM_SIMP_TAC [HAS_SIZE], hyp;
qed by MP_TAC
  (SPECL
     [`s:A->bool`;
     `CARD(s:A->bool)`;
     `\x:A. t:B->bool`;
     `CARD(t:B->bool)`] HAS_SIZE_PRODUCT_DEPENDENT), hyp, sufficient;
|miz}));;

let HAS_SIZE_PRODUCT = Miz3_inline.prove
 (`!s m t n. s HAS_SIZE m /\ t HAS_SIZE n
             ==> {(x:A,y:B) | x IN s /\ y IN t} HAS_SIZE (m * n)`,
  ("@binding:sets.ml:2723:4:HAS_SIZE_PRODUCT:0", {miz|!(s:A->bool) m (t:B->bool) n. (s HAS_SIZE m /\ t HAS_SIZE n
==> {x,y | x IN s /\ y IN t} HAS_SIZE m * n) by SIMP_TAC [HAS_SIZE; CARD_PRODUCT; FINITE_PRODUCT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Actually introduce a Cartesian product operation.                         *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("CROSS",(22,"right"));;

let CROSS = new_definition
 `(s:A->bool) CROSS (t:B->bool) = {x,y | x IN s /\ y IN t}`;;

let IN_CROSS = Miz3_inline.prove
 (`!(x:A) (y:B) s t. (x,y) IN (s CROSS t) <=> x IN s /\ y IN t`,
  ("@binding:sets.ml:2737:4:IN_CROSS:0", {miz|!(x:A) (y:B) s t. (x,y IN s CROSS t <=> x IN s /\ y IN t) by REWRITE_TAC [CROSS; IN_ELIM_PAIR_THM];
|miz}));;

let HAS_SIZE_CROSS = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) m n.
        s HAS_SIZE m /\ t HAS_SIZE n ==> (s CROSS t) HAS_SIZE (m * n)`,
  ("@binding:sets.ml:2741:4:HAS_SIZE_CROSS:0", {miz|!(s:A->bool) (t:B->bool) m n. (s HAS_SIZE m /\ t HAS_SIZE n ==> s CROSS t HAS_SIZE m * n) by REWRITE_TAC [CROSS; HAS_SIZE_PRODUCT];
|miz}));;

let FINITE_CROSS = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool). FINITE s /\ FINITE t ==> FINITE(s CROSS t)`,
  ("@binding:sets.ml:2746:4:FINITE_CROSS:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ FINITE t ==> FINITE (s CROSS t)) by SIMP_TAC [CROSS; FINITE_PRODUCT];
|miz}));;

let CARD_CROSS = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool). FINITE s /\ FINITE t ==> CARD(s CROSS t) = CARD s * CARD t`,
  ("@binding:sets.ml:2750:4:CARD_CROSS:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ FINITE t ==> CARD (s CROSS t) = CARD s * CARD t) by SIMP_TAC [CROSS; CARD_PRODUCT];
|miz}));;

let CROSS_EQ_EMPTY = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool). s CROSS t = {} <=> s = {} \/ t = {}`,
  ("@binding:sets.ml:2754:4:CROSS_EQ_EMPTY:0", {miz|!(s:A->bool) (t:B->bool). (s CROSS t = {} <=> s = {} \/ t = {}) by (REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_CROSS; NOT_IN_EMPTY] THEN MESON_TAC []);
|miz}));;

let CROSS_EMPTY = Miz3_inline.prove
 (`(!s:A->bool. s CROSS {} = {}) /\ (!t:B->bool. {} CROSS t = {})`,
  ("@binding:sets.ml:2759:4:CROSS_EMPTY:0", {miz|(forall (s :A->bool). (s :A->bool) CROSS ({} :?98960->bool) = {}) /\
(forall (t :B->bool). ({} :?98973->bool) CROSS (t :B->bool) = {}) by REWRITE_TAC [CROSS_EQ_EMPTY];
|miz}));;

let CROSS_SING = Miz3_inline.prove
 (`!x:A y:B. {x} CROSS {y} = {(x,y)}`,
  ("@binding:sets.ml:2763:4:CROSS_SING:0", {miz|!(x:A) (y:B). ({x} CROSS {y} = {(x,y)}) by REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_SING; IN_CROSS; PAIR_EQ];
|miz}));;

let CROSS_UNIV = Miz3_inline.prove
 (`(:A) CROSS (:B) = (:A#B)`,
  ("@binding:sets.ml:2767:4:CROSS_UNIV:0", {miz|(:A) CROSS (:B) = (:A#B) by REWRITE_TAC [CROSS; EXTENSION; IN_ELIM_PAIR_THM; FORALL_PAIR_THM; IN_UNIV];
|miz}));;

let FINITE_CROSS_EQ = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        FINITE(s CROSS t) <=> s = {} \/ t = {} \/ FINITE s /\ FINITE t`,
  ("@binding:sets.ml:2771:4:FINITE_CROSS_EQ:0", {miz|!(s:A->bool) (t:B->bool). (FINITE (s CROSS t) <=> s = {} \/ t = {} \/ FINITE s /\ FINITE t)
proof
  let s be A->bool;
  let t be B->bool;
  cases;
  suppose s = {} [case_hyp];
  qed by ASM_REWRITE_TAC [CROSS_EMPTY; FINITE_EMPTY], case_hyp;
  suppose ~(s = {}) [case_hyp2];
    FINITE (s CROSS t) <=> t = {} \/ FINITE s /\ FINITE t [sufficient]
    proof
      cases;
      suppose t = {} [case_hyp3];
      qed by ASM_REWRITE_TAC [CROSS_EMPTY; FINITE_EMPTY], case_hyp3;
      suppose ~(t = {}) [case_hyp4];
        FINITE (s CROSS t) <=> FINITE s /\ FINITE t [sufficient2]
        proof
          FINITE (s CROSS t) ==> FINITE s /\ FINITE t [forward]
          proof
            now [first]
              assume FINITE (s CROSS t) [hyp];
              thus FINITE s
              proof
                FINITE (IMAGE FST (s CROSS t)) [fact] by MATCH_MP (ISPEC `FST:A#B->A` FINITE_IMAGE), hyp;
                s SUBSET IMAGE FST (s CROSS t) [sufficient4] by (REWRITE_TAC [SUBSET; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN ASM SET_TAC []), case_hyp2, case_hyp4, hyp;
                FINITE (IMAGE FST (s CROSS t)) ==> FINITE s [sufficient3] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient4;
              qed by MATCH_MP_TAC, sufficient3, fact;
            end;
            now [second]
              assume FINITE (s CROSS t) [hyp2];
              thus FINITE t
              proof
                FINITE (IMAGE SND (s CROSS t)) [fact2] by MATCH_MP (ISPEC `SND:A#B->B` FINITE_IMAGE), hyp2;
                t SUBSET IMAGE SND (s CROSS t) [sufficient6] by (REWRITE_TAC [SUBSET; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN ASM SET_TAC []), case_hyp2, case_hyp4, hyp2;
                FINITE (IMAGE SND (s CROSS t)) ==> FINITE t [sufficient5] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient6;
              qed by MATCH_MP_TAC, sufficient5, fact2;
            end;
          qed by REPEAT STRIP_TAC, case_hyp2, case_hyp4, first, second;
          FINITE s /\ FINITE t ==> FINITE (s CROSS t) [backward] by REWRITE_TAC [FINITE_CROSS];
        qed by EQ_TAC, forward, backward;
      qed by ASM_REWRITE_TAC [CROSS_EMPTY; FINITE_EMPTY], case_hyp2, case_hyp4, sufficient2;
    end;
  qed by ASM_REWRITE_TAC [CROSS_EMPTY; FINITE_EMPTY], case_hyp2, sufficient;
end;
|miz}));;

let INFINITE_CROSS_EQ = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool).
        INFINITE(s CROSS t) <=>
        ~(s = {}) /\ INFINITE t \/ INFINITE s /\ ~(t = {})`,
  ("@binding:sets.ml:2786:4:INFINITE_CROSS_EQ:0", {miz|!(s:A->bool) (t:B->bool). (INFINITE (s CROSS t) <=>
~(s = {}) /\ INFINITE t \/ INFINITE s /\ ~(t = {})) by (REWRITE_TAC [INFINITE; FINITE_CROSS_EQ] THEN MESON_TAC [FINITE_EMPTY]);
|miz}));;

let FINITE_CROSS_UNIV = Miz3_inline.prove
 (`FINITE(:A#B) <=> FINITE(:A) /\ FINITE(:B)`,
  ("@binding:sets.ml:2792:4:FINITE_CROSS_UNIV:0", {miz|FINITE (:A#B) <=> FINITE (:A) /\ FINITE (:B) by REWRITE_TAC [GSYM CROSS_UNIV; FINITE_CROSS_EQ; UNIV_NOT_EMPTY];
|miz}));;

let INFINITE_CROSS_UNIV = Miz3_inline.prove
 (`INFINITE(:A#B) <=> INFINITE(:A) \/ INFINITE(:B)`,
  ("@binding:sets.ml:2796:4:INFINITE_CROSS_UNIV:0", {miz|INFINITE (:A#B) <=> INFINITE (:A) \/ INFINITE (:B) by (REWRITE_TAC [GSYM CROSS_UNIV; INFINITE_CROSS_EQ; UNIV_NOT_EMPTY] THEN MESON_TAC []);
|miz}));;

let FINITE_UNIV_PAIR = Miz3_inline.prove
 (`FINITE(:A#A) <=> FINITE(:A)`,
  ("@binding:sets.ml:2801:4:FINITE_UNIV_PAIR:0", {miz|FINITE (:A#A) <=> FINITE (:A) by REWRITE_TAC [FINITE_CROSS_UNIV];
|miz}));;

let INFINITE_UNIV_PAIR = Miz3_inline.prove
 (`INFINITE(:A#A) <=> INFINITE(:A)`,
  ("@binding:sets.ml:2805:4:INFINITE_UNIV_PAIR:0", {miz|INFINITE (:A#A) <=> INFINITE (:A) by REWRITE_TAC [INFINITE_CROSS_UNIV];
|miz}));;

let FORALL_IN_CROSS = Miz3_inline.prove
 (`!P s t. (!z:A#B. z IN s CROSS t ==> P z) <=>
           (!x y. x IN s /\ y IN t ==> P(x,y))`,
  ("@binding:sets.ml:2809:4:FORALL_IN_CROSS:0", {miz|!(P:A#B->bool) s t. ((forall z. z IN s CROSS t ==> P z) <=>
(forall x y. x IN s /\ y IN t ==> P (x,y))) by REWRITE_TAC [FORALL_PAIR_THM; IN_CROSS];
|miz}));;

let EXISTS_IN_CROSS = Miz3_inline.prove
 (`!P s t. (?z:A#B. z IN s CROSS t /\ P z) <=>
           (?x y. x IN s /\ y IN t /\ P(x,y))`,
  ("@binding:sets.ml:2814:4:EXISTS_IN_CROSS:0", {miz|!(P:A#B->bool) s t. ((exists z. z IN s CROSS t /\ P z) <=>
(exists x y. x IN s /\ y IN t /\ P (x,y))) by REWRITE_TAC [EXISTS_PAIR_THM; GSYM CONJ_ASSOC; IN_CROSS];
|miz}));;

let SUBSET_CROSS = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) s' t'.
        s CROSS t SUBSET s' CROSS t' <=>
        s = {} \/ t = {} \/ s SUBSET s' /\ t SUBSET t'`,
  ("@binding:sets.ml:2819:4:SUBSET_CROSS:0", {miz|!(s:A->bool) (t:B->bool) s' t'. (s CROSS t SUBSET s' CROSS t' <=>
s = {} \/ t = {} \/ s SUBSET s' /\ t SUBSET t') by (SIMP_TAC
  [CROSS;
  EXTENSION;
  IN_ELIM_PAIR_THM;
  SUBSET;
  FORALL_PAIR_THM;
  IN_CROSS;
  NOT_IN_EMPTY] THEN MESON_TAC []);
|miz}));;

let CROSS_MONO = Miz3_inline.prove
 (`!(s:A->bool) (t:B->bool) s' t'. s SUBSET s' /\ t SUBSET t' ==> s CROSS t SUBSET s' CROSS t'`,
  ("@binding:sets.ml:2826:4:CROSS_MONO:0", {miz|!(s:A->bool) (t:B->bool) s' t'. (s SUBSET s' /\ t SUBSET t' ==> s CROSS t SUBSET s' CROSS t') by SIMP_TAC [SUBSET_CROSS];
|miz}));;

let CROSS_EQ = Miz3_inline.prove
 (`!s s':A->bool t t':B->bool.
        s CROSS t = s' CROSS t' <=>
        (s = {} \/ t = {}) /\ (s' = {} \/ t' = {}) \/ s = s' /\ t = t'`,
  ("@binding:sets.ml:2830:4:CROSS_EQ:0", {miz|!(s:A->bool) s' (t:B->bool) t'. (s CROSS t = s' CROSS t' <=>
(s = {} \/ t = {}) /\ (s' = {} \/ t' = {}) \/ s = s' /\ t = t') by (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ; SUBSET_CROSS] THEN SET_TAC []);
|miz}));;

let IMAGE_FST_CROSS = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        IMAGE FST (s CROSS t) = if t = {} then {} else s`,
  ("@binding:sets.ml:2836:4:IMAGE_FST_CROSS:0", {miz|!(s:A->bool) (t:B->bool). (IMAGE FST (s CROSS t) = (if t = {} then {} else s))
proof
  let s be A->bool;
  let t be B->bool;
  cases;
  suppose t = {} [case_hyp];
  qed by ASM_REWRITE_TAC [CROSS_EMPTY; IMAGE_CLAUSES], case_hyp;
  suppose ~(t = {}) [case_hyp2];
    forall x. (exists x'. x' IN s CROSS t /\ x = FST x') <=> x IN s [sufficient2] by (REWRITE_TAC [EXISTS_IN_CROSS; FST] THEN ASM SET_TAC []), case_hyp2;
    forall x. (exists x'. x = FST x' /\ x' IN s CROSS t) <=> x IN s [sufficient] by ONCE_REWRITE_TAC [CONJ_SYM], sufficient2;
    IMAGE FST (s CROSS t) = s [reduced] by REWRITE_TAC [EXTENSION; IN_IMAGE], sufficient;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
|miz}));;

let IMAGE_SND_CROSS = Miz3_inline.prove
 (`!s:A->bool t:B->bool.
        IMAGE SND (s CROSS t) = if s = {} then {} else t`,
  ("@binding:sets.ml:2844:4:IMAGE_SND_CROSS:0", {miz|!(s:A->bool) (t:B->bool). (IMAGE SND (s CROSS t) = (if s = {} then {} else t))
proof
  let s be A->bool;
  let t be B->bool;
  cases;
  suppose s = {} [case_hyp];
  qed by ASM_REWRITE_TAC [CROSS_EMPTY; IMAGE_CLAUSES], case_hyp;
  suppose ~(s = {}) [case_hyp2];
    forall x. (exists x'. x' IN s CROSS t /\ x = SND x') <=> x IN t [sufficient2] by (REWRITE_TAC [EXISTS_IN_CROSS; SND] THEN ASM SET_TAC []), case_hyp2;
    forall x. (exists x'. x = SND x' /\ x' IN s CROSS t) <=> x IN t [sufficient] by ONCE_REWRITE_TAC [CONJ_SYM], sufficient2;
    IMAGE SND (s CROSS t) = t [reduced] by REWRITE_TAC [EXTENSION; IN_IMAGE], sufficient;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
|miz}));;

let IMAGE_PAIRED_CROSS = Miz3_inline.prove
 (`!(f:A->B) (g:C->D) s t.
         IMAGE (\(x,y). f x,g y) (s CROSS t) = (IMAGE f s) CROSS (IMAGE g t)`,
  ("@binding:sets.ml:2852:4:IMAGE_PAIRED_CROSS:0", {miz|!(f:A->B) (g:C->D) s t. (IMAGE (\(x,y). f x,g y) (s CROSS t) = IMAGE f s CROSS IMAGE g t) by (REWRITE_TAC
  [EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC []);
|miz}));;

let CROSS_INTER = Miz3_inline.prove
 (`(!(s:A->bool) (t:B->bool) u.
        s CROSS (t INTER u) = (s CROSS t) INTER (s CROSS u)) /\
   (!(s:A->bool) t (u:B->bool).
        (s INTER t) CROSS u = (s CROSS u) INTER (t CROSS u))`,
  ("@binding:sets.ml:2859:4:CROSS_INTER:0", {miz|(forall (s :A->bool) t (u :B->bool).
     (s :A->bool) CROSS (t INTER (u :B->bool)) =
     (s :A->bool) CROSS t INTER (s :A->bool) CROSS (u :B->bool)) /\
(forall (s :A->bool) t (u :B->bool).
     ((s :A->bool) INTER t) CROSS (u :B->bool) =
     (s :A->bool) CROSS (u :B->bool) INTER t CROSS (u :B->bool))
proof
  (forall s t u (p1 :A) (p2 :B).
       (p1 :A) IN s /\ (p2 :B) IN t /\ (p2 :B) IN u <=>
       ((p1 :A) IN s /\ (p2 :B) IN t) /\ (p1 :A) IN s /\ (p2 :B) IN u) /\
  (forall s t u (p1 :A) (p2 :B).
       ((p1 :A) IN s /\ (p1 :A) IN t) /\ (p2 :B) IN u <=>
       ((p1 :A) IN s /\ (p2 :B) IN u) /\ (p1 :A) IN t /\ (p2 :B) IN u) [sufficient]
  proof
    now [first]
      let t u be B->bool;
      let p1 be A;
      let s be A->bool;
      let p2 be B;
      thus p1 IN s /\ p2 IN t /\ p2 IN u <=>
      (p1 IN s /\ p2 IN t) /\ p1 IN s /\ p2 IN u by CONV_TAC TAUT;
    end;
    now [second]
      let s t be A->bool;
      let p1 be A;
      let p2 be B;
      let u be B->bool;
      thus (p1 IN s /\ p1 IN t) /\ p2 IN u <=>
      (p1 IN s /\ p2 IN u) /\ p1 IN t /\ p2 IN u by CONV_TAC TAUT;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_INTER; IN_CROSS], sufficient;
|miz}));;

let CROSS_UNION = Miz3_inline.prove
 (`(!(s:A->bool) (t:B->bool) u.
        s CROSS (t UNION u) = (s CROSS t) UNION (s CROSS u)) /\
   (!(s:A->bool) t (u:B->bool).
        (s UNION t) CROSS u = (s CROSS u) UNION (t CROSS u))`,
  ("@binding:sets.ml:2867:4:CROSS_UNION:0", {miz|(forall (s :A->bool) t (u :B->bool).
     (s :A->bool) CROSS (t UNION (u :B->bool)) =
     (s :A->bool) CROSS t UNION (s :A->bool) CROSS (u :B->bool)) /\
(forall (s :A->bool) t (u :B->bool).
     ((s :A->bool) UNION t) CROSS (u :B->bool) =
     (s :A->bool) CROSS (u :B->bool) UNION t CROSS (u :B->bool))
proof
  (forall s t u (p1 :A) (p2 :B).
       (p1 :A) IN s /\ ((p2 :B) IN t \/ (p2 :B) IN u) <=>
       (p1 :A) IN s /\ (p2 :B) IN t \/ (p1 :A) IN s /\ (p2 :B) IN u) /\
  (forall s t u (p1 :A) (p2 :B).
       ((p1 :A) IN s \/ (p1 :A) IN t) /\ (p2 :B) IN u <=>
       (p1 :A) IN s /\ (p2 :B) IN u \/ (p1 :A) IN t /\ (p2 :B) IN u) [sufficient]
  proof
    now [first]
      let t u be B->bool;
      let p1 be A;
      let s be A->bool;
      let p2 be B;
      thus p1 IN s /\ (p2 IN t \/ p2 IN u) <=>
      p1 IN s /\ p2 IN t \/ p1 IN s /\ p2 IN u by CONV_TAC TAUT;
    end;
    now [second]
      let s t be A->bool;
      let p1 be A;
      let p2 be B;
      let u be B->bool;
      thus (p1 IN s \/ p1 IN t) /\ p2 IN u <=>
      p1 IN s /\ p2 IN u \/ p1 IN t /\ p2 IN u by CONV_TAC TAUT;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_UNION; IN_CROSS], sufficient;
|miz}));;

let CROSS_DIFF = Miz3_inline.prove
 (`(!(s:A->bool) (t:B->bool) u.
        s CROSS (t DIFF u) = (s CROSS t) DIFF (s CROSS u)) /\
   (!(s:A->bool) t (u:B->bool).
        (s DIFF t) CROSS u = (s CROSS u) DIFF (t CROSS u))`,
  ("@binding:sets.ml:2875:4:CROSS_DIFF:0", {miz|(forall (s :A->bool) t (u :B->bool).
     (s :A->bool) CROSS (t DIFF (u :B->bool)) =
     (s :A->bool) CROSS t DIFF (s :A->bool) CROSS (u :B->bool)) /\
(forall (s :A->bool) t (u :B->bool).
     ((s :A->bool) DIFF t) CROSS (u :B->bool) =
     (s :A->bool) CROSS (u :B->bool) DIFF t CROSS (u :B->bool))
proof
  (forall s t u (p1 :A) (p2 :B).
       (p1 :A) IN s /\ (p2 :B) IN t /\ ~((p2 :B) IN u) <=>
       ((p1 :A) IN s /\ (p2 :B) IN t) /\ ~((p1 :A) IN s /\ (p2 :B) IN u)) /\
  (forall s t u (p1 :A) (p2 :B).
       ((p1 :A) IN s /\ ~((p1 :A) IN t)) /\ (p2 :B) IN u <=>
       ((p1 :A) IN s /\ (p2 :B) IN u) /\ ~((p1 :A) IN t /\ (p2 :B) IN u)) [sufficient]
  proof
    now [first]
      let t u be B->bool;
      let p1 be A;
      let s be A->bool;
      let p2 be B;
      thus p1 IN s /\ p2 IN t /\ ~(p2 IN u) <=>
      (p1 IN s /\ p2 IN t) /\ ~(p1 IN s /\ p2 IN u) by CONV_TAC TAUT;
    end;
    now [second]
      let s t be A->bool;
      let p1 be A;
      let p2 be B;
      let u be B->bool;
      thus (p1 IN s /\ ~(p1 IN t)) /\ p2 IN u <=>
      (p1 IN s /\ p2 IN u) /\ ~(p1 IN t /\ p2 IN u) by CONV_TAC TAUT;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; IN_DIFF; IN_CROSS], sufficient;
|miz}));;

let INTER_CROSS = Miz3_inline.prove
 (`!(s:A->bool) s' (t:B->bool) t'.
      (s CROSS t) INTER (s' CROSS t') = (s INTER s') CROSS (t INTER t')`,
  ("@binding:sets.ml:2883:4:INTER_CROSS:0", {miz|!(s:A->bool) s' (t:B->bool) t'. (s CROSS t INTER s' CROSS t' = (s INTER s') CROSS (t INTER t')) by (REWRITE_TAC [EXTENSION; IN_INTER; FORALL_PAIR_THM; IN_CROSS] THEN CONV_TAC TAUT);
|miz}));;

let CROSS_UNIONS_UNIONS,CROSS_UNIONS = ((Miz3_inline.theorem "@binding:sets.ml:2889:4:CROSS_UNIONS_UNIONS:0" {miz|!(f:(A->bool)->bool) (g:(B->bool)->bool).
    (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
    (UNIONS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
    (UNIONS:((A#B->bool)->bool)->A#B->bool)
    {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN (f:(A->bool)->bool) /\
                                     (t:B->bool) IN (g:(B->bool)->bool)} [1]
proof
  (!(f:(A->bool)->bool) (g:(B->bool)->bool) (p1:A) (p2:B).
       ((p1:A) IN
        (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) /\
        (p2:B) IN
        (UNIONS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool)) =
       (?(s:A->bool) (t:B->bool).
            ((s:A->bool) IN (f:(A->bool)->bool) /\
             (t:B->bool) IN (g:(B->bool)->bool)) /\
            (p1:A) IN (s:A->bool) /\
            (p2:B) IN (t:B->bool))) /\
  (!(s:A->bool) (f:(A->bool)->bool) (p1:A) (p2:A).
       ((p1:A) IN (s:A->bool) /\
        (p2:A) IN
        (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) =
       (?(t:A->bool).
            (t:A->bool) IN (f:(A->bool)->bool) /\
            (p1:A) IN (s:A->bool) /\
            (p2:A) IN (t:A->bool))) /\
  (!(f:(A->bool)->bool) (t:B->bool) (p1:A) (p2:B).
       ((p1:A) IN
        (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) /\
        (p2:B) IN (t:B->bool)) =
       (?(s:A->bool).
            (s:A->bool) IN (f:(A->bool)->bool) /\
            (p1:A) IN (s:A->bool) /\
            (p2:B) IN (t:B->bool))) [2] by SET_TAC [];
  (!(f:(A->bool)->bool) (g:(B->bool)->bool).
       (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
       (UNIONS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
       (UNIONS:((A#B->bool)->bool)->A#B->bool)
       {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                        (f:(A->bool)->bool) /\
                                        (t:B->bool) IN
                                        (g:(B->bool)->bool)}) /\
  (!(s:A->bool) (f:(A->bool)->bool).
       (s:A->bool) CROSS
       (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
       (UNIONS:((A#A->bool)->bool)->A#A->bool)
       {(s:A->bool) CROSS (t:A->bool) | (t:A->bool) IN
                                        (f:(A->bool)->bool)}) /\
  (!(f:(A->bool)->bool) (t:B->bool).
       (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
       (t:B->bool) =
       (UNIONS:((A#B->bool)->bool)->A#B->bool)
       {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                        (f:(A->bool)->bool)}) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNIONS_GSPEC; EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!(f:(A->bool)->bool) (g:(B->bool)->bool).\n        (UNIONS f) CROSS (UNIONS g) =\n        UNIONS {s CROSS t | s IN f /\\ t IN g}) /\\\n   (!(s:A->bool) (f:(A->bool)->bool).\n        s CROSS (UNIONS f) = UNIONS {s CROSS t | t IN f}) /\\\n   (!(f:(A->bool)->bool) (t:B->bool).\n        (UNIONS f) CROSS t = UNIONS {s CROSS t | s IN f})") (ACCEPT_TAC o CONJUNCT1)),3;
|miz}),(Miz3_inline.theorem "@binding:sets.ml:2889:24:CROSS_UNIONS:0" {miz|(!(s:A->bool) (f:(A->bool)->bool).
     (s:A->bool) CROSS
     (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
     (UNIONS:((A#A->bool)->bool)->A#A->bool)
     {(s:A->bool) CROSS (t:A->bool) | (t:A->bool) IN
                                      (f:(A->bool)->bool)}) /\
(!(f:(A->bool)->bool) (t:B->bool).
     (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
     (t:B->bool) =
     (UNIONS:((A#B->bool)->bool)->A#B->bool)
     {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                      (f:(A->bool)->bool)}) [1]
proof
  (!(f:(A->bool)->bool) (g:(B->bool)->bool) (p1:A) (p2:B).
       ((p1:A) IN
        (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) /\
        (p2:B) IN
        (UNIONS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool)) =
       (?(s:A->bool) (t:B->bool).
            ((s:A->bool) IN (f:(A->bool)->bool) /\
             (t:B->bool) IN (g:(B->bool)->bool)) /\
            (p1:A) IN (s:A->bool) /\
            (p2:B) IN (t:B->bool))) /\
  (!(s:A->bool) (f:(A->bool)->bool) (p1:A) (p2:A).
       ((p1:A) IN (s:A->bool) /\
        (p2:A) IN
        (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) =
       (?(t:A->bool).
            (t:A->bool) IN (f:(A->bool)->bool) /\
            (p1:A) IN (s:A->bool) /\
            (p2:A) IN (t:A->bool))) /\
  (!(f:(A->bool)->bool) (t:B->bool) (p1:A) (p2:B).
       ((p1:A) IN
        (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) /\
        (p2:B) IN (t:B->bool)) =
       (?(s:A->bool).
            (s:A->bool) IN (f:(A->bool)->bool) /\
            (p1:A) IN (s:A->bool) /\
            (p2:B) IN (t:B->bool))) [2] by SET_TAC [];
  (!(f:(A->bool)->bool) (g:(B->bool)->bool).
       (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
       (UNIONS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
       (UNIONS:((A#B->bool)->bool)->A#B->bool)
       {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                        (f:(A->bool)->bool) /\
                                        (t:B->bool) IN
                                        (g:(B->bool)->bool)}) /\
  (!(s:A->bool) (f:(A->bool)->bool).
       (s:A->bool) CROSS
       (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
       (UNIONS:((A#A->bool)->bool)->A#A->bool)
       {(s:A->bool) CROSS (t:A->bool) | (t:A->bool) IN
                                        (f:(A->bool)->bool)}) /\
  (!(f:(A->bool)->bool) (t:B->bool).
       (UNIONS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
       (t:B->bool) =
       (UNIONS:((A#B->bool)->bool)->A#B->bool)
       {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                        (f:(A->bool)->bool)}) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNIONS_GSPEC; EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!(f:(A->bool)->bool) (g:(B->bool)->bool).\n        (UNIONS f) CROSS (UNIONS g) =\n        UNIONS {s CROSS t | s IN f /\\ t IN g}) /\\\n   (!(s:A->bool) (f:(A->bool)->bool).\n        s CROSS (UNIONS f) = UNIONS {s CROSS t | t IN f}) /\\\n   (!(f:(A->bool)->bool) (t:B->bool).\n        (UNIONS f) CROSS t = UNIONS {s CROSS t | s IN f})") (ACCEPT_TAC o CONJUNCT2)),3;
|miz}));;

let CROSS_INTERS_INTERS,CROSS_INTERS = ((Miz3_inline.theorem "@binding:sets.ml:2901:4:CROSS_INTERS_INTERS:0" {miz|!(f:(A->bool)->bool) (g:(B->bool)->bool).
    (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
    (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
    (if (f:(A->bool)->bool) = {}
     then (INTERS:((A#B->bool)->bool)->A#B->bool)
          {(:A) CROSS (t:B->bool) | (t:B->bool) IN (g:(B->bool)->bool)}
     else if (g:(B->bool)->bool) = {}
          then (INTERS:((A#B->bool)->bool)->A#B->bool)
               {(s:A->bool) CROSS (:B) | (s:A->bool) IN
                                         (f:(A->bool)->bool)}
          else (INTERS:((A#B->bool)->bool)->A#B->bool)
               {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                                (f:(A->bool)->bool) /\
                                                (t:B->bool) IN
                                                (g:(B->bool)->bool)}) [1]
proof
  !(f:(A->bool)->bool) (g:(B->bool)->bool).
      (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
      (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
      (if (f:(A->bool)->bool) = {}
       then (INTERS:((A#B->bool)->bool)->A#B->bool)
            {(:A) CROSS (t:B->bool) | (t:B->bool) IN
                                      (g:(B->bool)->bool)}
       else if (g:(B->bool)->bool) = {}
            then (INTERS:((A#B->bool)->bool)->A#B->bool)
                 {(s:A->bool) CROSS (:B) | (s:A->bool) IN
                                           (f:(A->bool)->bool)}
            else (INTERS:((A#B->bool)->bool)->A#B->bool)
                 {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                                  (f:(A->bool)->bool) /\
                                                  (t:B->bool) IN
                                                  (g:(B->bool)->bool)}) [2]
  proof
    let f be (A->bool)->bool;
    let g be (B->bool)->bool;
    (f:(A->bool)->bool) = {}
    ==> (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
        (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
        (INTERS:((A#B->bool)->bool)->A#B->bool)
        {(:A) CROSS (t:B->bool) | (t:B->bool) IN (g:(B->bool)->bool)} [3]
    proof
      assume (f:(A->bool)->bool) = {} [4];
      !(p1:A) (p2:B).
          ((p1:A) IN (INTERS:((A->bool)->bool)->A->bool) {} /\
           (p2:B) IN
           (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool)) =
          (!(t:B->bool).
               (t:B->bool) IN (g:(B->bool)->bool)
               ==> (p1:A) IN (:A) /\ (p2:B) IN (t:B->bool)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),4,5;
    (g:(B->bool)->bool) = {}
    ==> ~((f:(A->bool)->bool) = {})
    ==> (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
        (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
        (INTERS:((A#B->bool)->bool)->A#B->bool)
        {(s:A->bool) CROSS (:B) | (s:A->bool) IN (f:(A->bool)->bool)} [6]
    proof
      assume (g:(B->bool)->bool) = {} [7];
      assume ~((f:(A->bool)->bool) = {}) [8];
      !(p1:A) (p2:B).
          ((p1:A) IN
           (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) /\
           (p2:B) IN (INTERS:((B->bool)->bool)->B->bool) {}) =
          (!(s:A->bool).
               (s:A->bool) IN (f:(A->bool)->bool)
               ==> (p1:A) IN (s:A->bool) /\ (p2:B) IN (:B)) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),8,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),8,7,9;
    ~((g:(B->bool)->bool) = {})
    ==> ~((f:(A->bool)->bool) = {})
    ==> (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
        (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
        (INTERS:((A#B->bool)->bool)->A#B->bool)
        {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                         (f:(A->bool)->bool) /\
                                         (t:B->bool) IN
                                         (g:(B->bool)->bool)} [10]
    proof
      assume ~((g:(B->bool)->bool) = {}) [11];
      assume ~((f:(A->bool)->bool) = {}) [12];
      !(p1:A) (p2:B).
          ((p1:A) IN
           (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) /\
           (p2:B) IN
           (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool)) =
          (!(s:A->bool) (t:B->bool).
               (s:A->bool) IN (f:(A->bool)->bool) /\
               (t:B->bool) IN (g:(B->bool)->bool)
               ==> (p1:A) IN (s:A->bool) /\ (p2:B) IN (t:B->bool)) [13]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),12,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),12,11,13;
  qed
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC []))),3,6,10;
  !(f:(A->bool)->bool) (s:A->bool).
      (s:A->bool) CROSS
      (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
      (if (f:(A->bool)->bool) = {}
       then (s:A->bool) CROSS (:A)
       else (INTERS:((A#A->bool)->bool)->A#A->bool)
            {(s:A->bool) CROSS (t:A->bool) | (t:A->bool) IN
                                             (f:(A->bool)->bool)}) [14]
  proof
    let f be (A->bool)->bool;
    let s be A->bool;
    (f:(A->bool)->bool) = {}
    ==> (s:A->bool) CROSS
        (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
        (s:A->bool) CROSS (:A) [15]
    proof
      assume (f:(A->bool)->bool) = {} [16];
      !(p1:A) (p2:A).
          ((p1:A) IN (s:A->bool) /\
           (p2:A) IN (INTERS:((A->bool)->bool)->A->bool) {}) =
          ((p1:A) IN (s:A->bool) /\ (p2:A) IN (:A)) [17]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),16,17;
    ~((f:(A->bool)->bool) = {})
    ==> (s:A->bool) CROSS
        (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
        (INTERS:((A#A->bool)->bool)->A#A->bool)
        {(s:A->bool) CROSS (t:A->bool) | (t:A->bool) IN
                                         (f:(A->bool)->bool)} [18]
    proof
      assume ~((f:(A->bool)->bool) = {}) [19];
      !(p1:A) (p2:A).
          ((p1:A) IN (s:A->bool) /\
           (p2:A) IN
           (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) =
          (!(t:A->bool).
               (t:A->bool) IN (f:(A->bool)->bool)
               ==> (p1:A) IN (s:A->bool) /\ (p2:A) IN (t:A->bool)) [20]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),19;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),19,20;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC []))),15,18;
  !(f:(A->bool)->bool) (t:B->bool).
      (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
      (t:B->bool) =
      (if (f:(A->bool)->bool) = {}
       then (:A) CROSS (t:B->bool)
       else (INTERS:((A#B->bool)->bool)->A#B->bool)
            {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                             (f:(A->bool)->bool)}) [21]
  proof
    let f be (A->bool)->bool;
    let t be B->bool;
    (f:(A->bool)->bool) = {}
    ==> (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
        (t:B->bool) =
        (:A) CROSS (t:B->bool) [22]
    proof
      assume (f:(A->bool)->bool) = {} [23];
      !(p1:A) (p2:B).
          ((p1:A) IN (INTERS:((A->bool)->bool)->A->bool) {} /\
           (p2:B) IN (t:B->bool)) =
          ((p1:A) IN (:A) /\ (p2:B) IN (t:B->bool)) [24]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),23;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),23,24;
    ~((f:(A->bool)->bool) = {})
    ==> (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
        (t:B->bool) =
        (INTERS:((A#B->bool)->bool)->A#B->bool)
        {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                         (f:(A->bool)->bool)} [25]
    proof
      assume ~((f:(A->bool)->bool) = {}) [26];
      !(p1:A) (p2:B).
          ((p1:A) IN
           (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) /\
           (p2:B) IN (t:B->bool)) =
          (!(s:A->bool).
               (s:A->bool) IN (f:(A->bool)->bool)
               ==> (p1:A) IN (s:A->bool) /\ (p2:B) IN (t:B->bool)) [27]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),26;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),26,27;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC []))),22,25;
  (!(f:(A->bool)->bool) (g:(B->bool)->bool).
       (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
       (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
       (if (f:(A->bool)->bool) = {}
        then (INTERS:((A#B->bool)->bool)->A#B->bool)
             {(:A) CROSS (t:B->bool) | (t:B->bool) IN
                                       (g:(B->bool)->bool)}
        else if (g:(B->bool)->bool) = {}
             then (INTERS:((A#B->bool)->bool)->A#B->bool)
                  {(s:A->bool) CROSS (:B) | (s:A->bool) IN
                                            (f:(A->bool)->bool)}
             else (INTERS:((A#B->bool)->bool)->A#B->bool)
                  {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                                   (f:(A->bool)->bool) /\
                                                   (t:B->bool) IN
                                                   (g:(B->bool)->bool)})) /\
  (!(s:A->bool) (f:(A->bool)->bool).
       (s:A->bool) CROSS
       (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
       (if (f:(A->bool)->bool) = {}
        then (s:A->bool) CROSS (:A)
        else (INTERS:((A#A->bool)->bool)->A#A->bool)
             {(s:A->bool) CROSS (t:A->bool) | (t:A->bool) IN
                                              (f:(A->bool)->bool)})) /\
  (!(f:(A->bool)->bool) (t:B->bool).
       (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
       (t:B->bool) =
       (if (f:(A->bool)->bool) = {}
        then (:A) CROSS (t:B->bool)
        else (INTERS:((A#B->bool)->bool)->A#B->bool)
             {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                              (f:(A->bool)->bool)})) [28]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,14,21;
qed by ACCEPT_TAC,2;
|miz}),(Miz3_inline.theorem "@binding:sets.ml:2901:24:CROSS_INTERS:0" {miz|(!(s:A->bool) (f:(A->bool)->bool).
     (s:A->bool) CROSS
     (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
     (if (f:(A->bool)->bool) = {}
      then (s:A->bool) CROSS (:A)
      else (INTERS:((A#A->bool)->bool)->A#A->bool)
           {(s:A->bool) CROSS (t:A->bool) | (t:A->bool) IN
                                            (f:(A->bool)->bool)})) /\
(!(f:(A->bool)->bool) (t:B->bool).
     (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
     (t:B->bool) =
     (if (f:(A->bool)->bool) = {}
      then (:A) CROSS (t:B->bool)
      else (INTERS:((A#B->bool)->bool)->A#B->bool)
           {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                            (f:(A->bool)->bool)})) [1]
proof
  !(f:(A->bool)->bool) (g:(B->bool)->bool).
      (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
      (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
      (if (f:(A->bool)->bool) = {}
       then (INTERS:((A#B->bool)->bool)->A#B->bool)
            {(:A) CROSS (t:B->bool) | (t:B->bool) IN
                                      (g:(B->bool)->bool)}
       else if (g:(B->bool)->bool) = {}
            then (INTERS:((A#B->bool)->bool)->A#B->bool)
                 {(s:A->bool) CROSS (:B) | (s:A->bool) IN
                                           (f:(A->bool)->bool)}
            else (INTERS:((A#B->bool)->bool)->A#B->bool)
                 {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                                  (f:(A->bool)->bool) /\
                                                  (t:B->bool) IN
                                                  (g:(B->bool)->bool)}) [2]
  proof
    let f be (A->bool)->bool;
    let g be (B->bool)->bool;
    (f:(A->bool)->bool) = {}
    ==> (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
        (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
        (INTERS:((A#B->bool)->bool)->A#B->bool)
        {(:A) CROSS (t:B->bool) | (t:B->bool) IN (g:(B->bool)->bool)} [3]
    proof
      assume (f:(A->bool)->bool) = {} [4];
      !(p1:A) (p2:B).
          ((p1:A) IN (INTERS:((A->bool)->bool)->A->bool) {} /\
           (p2:B) IN
           (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool)) =
          (!(t:B->bool).
               (t:B->bool) IN (g:(B->bool)->bool)
               ==> (p1:A) IN (:A) /\ (p2:B) IN (t:B->bool)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),4,5;
    (g:(B->bool)->bool) = {}
    ==> ~((f:(A->bool)->bool) = {})
    ==> (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
        (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
        (INTERS:((A#B->bool)->bool)->A#B->bool)
        {(s:A->bool) CROSS (:B) | (s:A->bool) IN (f:(A->bool)->bool)} [6]
    proof
      assume (g:(B->bool)->bool) = {} [7];
      assume ~((f:(A->bool)->bool) = {}) [8];
      !(p1:A) (p2:B).
          ((p1:A) IN
           (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) /\
           (p2:B) IN (INTERS:((B->bool)->bool)->B->bool) {}) =
          (!(s:A->bool).
               (s:A->bool) IN (f:(A->bool)->bool)
               ==> (p1:A) IN (s:A->bool) /\ (p2:B) IN (:B)) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),8,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),8,7,9;
    ~((g:(B->bool)->bool) = {})
    ==> ~((f:(A->bool)->bool) = {})
    ==> (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
        (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
        (INTERS:((A#B->bool)->bool)->A#B->bool)
        {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                         (f:(A->bool)->bool) /\
                                         (t:B->bool) IN
                                         (g:(B->bool)->bool)} [10]
    proof
      assume ~((g:(B->bool)->bool) = {}) [11];
      assume ~((f:(A->bool)->bool) = {}) [12];
      !(p1:A) (p2:B).
          ((p1:A) IN
           (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) /\
           (p2:B) IN
           (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool)) =
          (!(s:A->bool) (t:B->bool).
               (s:A->bool) IN (f:(A->bool)->bool) /\
               (t:B->bool) IN (g:(B->bool)->bool)
               ==> (p1:A) IN (s:A->bool) /\ (p2:B) IN (t:B->bool)) [13]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),12,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),12,11,13;
  qed
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC []))),3,6,10;
  !(f:(A->bool)->bool) (s:A->bool).
      (s:A->bool) CROSS
      (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
      (if (f:(A->bool)->bool) = {}
       then (s:A->bool) CROSS (:A)
       else (INTERS:((A#A->bool)->bool)->A#A->bool)
            {(s:A->bool) CROSS (t:A->bool) | (t:A->bool) IN
                                             (f:(A->bool)->bool)}) [14]
  proof
    let f be (A->bool)->bool;
    let s be A->bool;
    (f:(A->bool)->bool) = {}
    ==> (s:A->bool) CROSS
        (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
        (s:A->bool) CROSS (:A) [15]
    proof
      assume (f:(A->bool)->bool) = {} [16];
      !(p1:A) (p2:A).
          ((p1:A) IN (s:A->bool) /\
           (p2:A) IN (INTERS:((A->bool)->bool)->A->bool) {}) =
          ((p1:A) IN (s:A->bool) /\ (p2:A) IN (:A)) [17]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),16,17;
    ~((f:(A->bool)->bool) = {})
    ==> (s:A->bool) CROSS
        (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
        (INTERS:((A#A->bool)->bool)->A#A->bool)
        {(s:A->bool) CROSS (t:A->bool) | (t:A->bool) IN
                                         (f:(A->bool)->bool)} [18]
    proof
      assume ~((f:(A->bool)->bool) = {}) [19];
      !(p1:A) (p2:A).
          ((p1:A) IN (s:A->bool) /\
           (p2:A) IN
           (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool)) =
          (!(t:A->bool).
               (t:A->bool) IN (f:(A->bool)->bool)
               ==> (p1:A) IN (s:A->bool) /\ (p2:A) IN (t:A->bool)) [20]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),19;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),19,20;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC []))),15,18;
  !(f:(A->bool)->bool) (t:B->bool).
      (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
      (t:B->bool) =
      (if (f:(A->bool)->bool) = {}
       then (:A) CROSS (t:B->bool)
       else (INTERS:((A#B->bool)->bool)->A#B->bool)
            {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                             (f:(A->bool)->bool)}) [21]
  proof
    let f be (A->bool)->bool;
    let t be B->bool;
    (f:(A->bool)->bool) = {}
    ==> (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
        (t:B->bool) =
        (:A) CROSS (t:B->bool) [22]
    proof
      assume (f:(A->bool)->bool) = {} [23];
      !(p1:A) (p2:B).
          ((p1:A) IN (INTERS:((A->bool)->bool)->A->bool) {} /\
           (p2:B) IN (t:B->bool)) =
          ((p1:A) IN (:A) /\ (p2:B) IN (t:B->bool)) [24]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),23;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),23,24;
    ~((f:(A->bool)->bool) = {})
    ==> (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
        (t:B->bool) =
        (INTERS:((A#B->bool)->bool)->A#B->bool)
        {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                         (f:(A->bool)->bool)} [25]
    proof
      assume ~((f:(A->bool)->bool) = {}) [26];
      !(p1:A) (p2:B).
          ((p1:A) IN
           (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) /\
           (p2:B) IN (t:B->bool)) =
          (!(s:A->bool).
               (s:A->bool) IN (f:(A->bool)->bool)
               ==> (p1:A) IN (s:A->bool) /\ (p2:B) IN (t:B->bool)) [27]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),26;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [INTERS_GSPEC;
  EXTENSION;
  FORALL_PAIR_THM;
  IN_ELIM_THM;
  IN_CROSS;
  NOT_IN_EMPTY]),26,27;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC []))),22,25;
  (!(f:(A->bool)->bool) (g:(B->bool)->bool).
       (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
       (INTERS:((B->bool)->bool)->B->bool) (g:(B->bool)->bool) =
       (if (f:(A->bool)->bool) = {}
        then (INTERS:((A#B->bool)->bool)->A#B->bool)
             {(:A) CROSS (t:B->bool) | (t:B->bool) IN
                                       (g:(B->bool)->bool)}
        else if (g:(B->bool)->bool) = {}
             then (INTERS:((A#B->bool)->bool)->A#B->bool)
                  {(s:A->bool) CROSS (:B) | (s:A->bool) IN
                                            (f:(A->bool)->bool)}
             else (INTERS:((A#B->bool)->bool)->A#B->bool)
                  {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                                   (f:(A->bool)->bool) /\
                                                   (t:B->bool) IN
                                                   (g:(B->bool)->bool)})) /\
  (!(s:A->bool) (f:(A->bool)->bool).
       (s:A->bool) CROSS
       (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
       (if (f:(A->bool)->bool) = {}
        then (s:A->bool) CROSS (:A)
        else (INTERS:((A#A->bool)->bool)->A#A->bool)
             {(s:A->bool) CROSS (t:A->bool) | (t:A->bool) IN
                                              (f:(A->bool)->bool)})) /\
  (!(f:(A->bool)->bool) (t:B->bool).
       (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) CROSS
       (t:B->bool) =
       (if (f:(A->bool)->bool) = {}
        then (:A) CROSS (t:B->bool)
        else (INTERS:((A#B->bool)->bool)->A#B->bool)
             {(s:A->bool) CROSS (t:B->bool) | (s:A->bool) IN
                                              (f:(A->bool)->bool)})) [28]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,14,21;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!(f:(A->bool)->bool) (g:(B->bool)->bool).\n        (INTERS f) CROSS (INTERS g) =\n        if f = {} then INTERS {UNIV CROSS t | t IN g}\n        else if g = {} then INTERS {s CROSS UNIV | s IN f}\n        else INTERS {s CROSS t | s IN f /\\ t IN g}) /\\\n   (!(s:A->bool) (f:(A->bool)->bool).\n        s CROSS (INTERS f) =\n        if f = {} then s CROSS UNIV else INTERS {s CROSS t | t IN f}) /\\\n   (!(f:(A->bool)->bool) (t:B->bool).\n        (INTERS f) CROSS t =\n        if f = {} then UNIV CROSS t else INTERS {s CROSS t | s IN f})") (ACCEPT_TAC o CONJUNCT2)),28;
|miz}));;

let DISJOINT_CROSS = Miz3_inline.prove
 (`!s:A->bool t:B->bool s' t'.
        DISJOINT (s CROSS t) (s' CROSS t') <=>
        DISJOINT s s' \/ DISJOINT t t'`,
  ("@binding:sets.ml:2918:4:DISJOINT_CROSS:0", {miz|!(s:A->bool) (t:B->bool) s' t'. (DISJOINT (s CROSS t) (s' CROSS t') <=> DISJOINT s s' \/ DISJOINT t t') by REWRITE_TAC [DISJOINT; INTER_CROSS; CROSS_EQ_EMPTY];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* "Extensional" functions, mapping to a fixed value ARB outside the domain. *)
(* Even though these are still total, they're a conveniently better model    *)
(* of the partial function space (e.g. the space has the right cardinality). *)
(* ------------------------------------------------------------------------- *)

let ARB = new_definition
  `ARB = (@x:A. F)`;;

let EXTENSIONAL = new_definition
  `EXTENSIONAL s = {f:A->B | !x. ~(x IN s) ==> f x = ARB}`;;

let IN_EXTENSIONAL = Miz3_inline.prove
 (`!s f:A->B. f IN EXTENSIONAL s <=> (!x. ~(x IN s) ==> f x = ARB)`,
  ("@binding:sets.ml:2936:4:IN_EXTENSIONAL:0", {miz|!s (f:A->B). (f IN EXTENSIONAL s <=> (forall x. ~(x IN s) ==> f x = ARB)) by REWRITE_TAC [EXTENSIONAL; IN_ELIM_THM];
|miz}));;

let IN_EXTENSIONAL_UNDEFINED = Miz3_inline.prove
 (`!s f:A->B x. f IN EXTENSIONAL s /\ ~(x IN s) ==> f x = ARB`,
  ("@binding:sets.ml:2940:4:IN_EXTENSIONAL_UNDEFINED:0", {miz|!s (f:A->B) x. (f IN EXTENSIONAL s /\ ~(x IN s) ==> f x = ARB) by SIMP_TAC [IN_EXTENSIONAL];
|miz}));;

let EXTENSIONAL_EMPTY = Miz3_inline.prove
 (`EXTENSIONAL {} = {\x:A. ARB:B}`,
  ("@binding:sets.ml:2944:4:EXTENSIONAL_EMPTY:0", {miz|(EXTENSIONAL :(A->bool)->(A->B)->bool) {} = {(\x. ARB)} by (REWRITE_TAC [EXTENSION; IN_EXTENSIONAL; IN_SING; NOT_IN_EMPTY] THEN REWRITE_TAC [FUN_EQ_THM]);
|miz}));;

let EXTENSIONAL_UNIV = Miz3_inline.prove
 (`!f:A->B. EXTENSIONAL (:A) f`,
  ("@binding:sets.ml:2949:4:EXTENSIONAL_UNIV:0", {miz|!(f:A->B). (EXTENSIONAL (:A) f) by REWRITE_TAC [EXTENSIONAL; IN_UNIV; IN_ELIM_THM];
|miz}));;

let EXTENSIONAL_EQ = Miz3_inline.prove
 (`!s f g:A->B.
     f IN EXTENSIONAL s /\ g IN EXTENSIONAL s /\ (!x. x IN s ==> f x = g x)
     ==> f = g`,
  ("@binding:sets.ml:2953:4:EXTENSIONAL_EQ:0", {miz|!s (f:A->B) g. (f IN EXTENSIONAL s /\
g IN EXTENSIONAL s /\
(forall x. x IN s ==> f x = g x)
==> f = g)
proof
  let s be A->bool;
  let f g be A->B;
  assume f IN EXTENSIONAL s /\
  g IN EXTENSIONAL s /\
  (forall x. x IN s ==> f x = g x) [hyp];
  forall x. f x = g x [sufficient]
  proof
    let x be A;
    cases;
    suppose x IN s [case_hyp];
    qed by ASM_SIMP_TAC [], hyp, case_hyp;
    suppose ~(x IN s) [case_hyp2];
    qed by ASM_MESON_TAC [IN_EXTENSIONAL_UNDEFINED], hyp, case_hyp2;
  end;
qed by REWRITE_TAC [FUN_EQ_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Restriction of a function to an EXTENSIONAL one on a subset.              *)
(* ------------------------------------------------------------------------- *)

let RESTRICTION = new_definition
  `RESTRICTION s (f:A->B) x = if x IN s then f x else ARB`;;

let RESTRICTION_THM = Miz3_inline.prove
 (`!s (f:A->B). RESTRICTION s f = \x. if x IN s then f x else ARB`,
  ("@binding:sets.ml:2968:4:RESTRICTION_THM:0", {miz|!s (f:A->B). (RESTRICTION s f = (\x. if x IN s then f x else ARB)) by REWRITE_TAC [FUN_EQ_THM; RESTRICTION];
|miz}));;

let RESTRICTION_DEFINED = Miz3_inline.prove
 (`!s f:A->B x. x IN s ==> RESTRICTION s f x = f x`,
  ("@binding:sets.ml:2972:4:RESTRICTION_DEFINED:0", {miz|!s (f:A->B) x. (x IN s ==> RESTRICTION s f x = f x) by SIMP_TAC [RESTRICTION];
|miz}));;

let RESTRICTION_UNDEFINED = Miz3_inline.prove
 (`!s f:A->B x. ~(x IN s) ==> RESTRICTION s f x = ARB`,
  ("@binding:sets.ml:2976:4:RESTRICTION_UNDEFINED:0", {miz|!s (f:A->B) x. (~(x IN s) ==> RESTRICTION s f x = ARB) by SIMP_TAC [RESTRICTION];
|miz}));;

let RESTRICTION_EQ = Miz3_inline.prove
 (`!s f:A->B x y. x IN s /\ f x = y ==> RESTRICTION s f x = y`,
  ("@binding:sets.ml:2980:4:RESTRICTION_EQ:0", {miz|!s (f:A->B) x y. (x IN s /\ f x = y ==> RESTRICTION s f x = y) by SIMP_TAC [RESTRICTION_DEFINED];
|miz}));;

let RESTRICTION_IN_EXTENSIONAL = Miz3_inline.prove
 (`!s f:A->B. RESTRICTION s f IN EXTENSIONAL s`,
  ("@binding:sets.ml:2984:4:RESTRICTION_IN_EXTENSIONAL:0", {miz|!s (f:A->B). (RESTRICTION s f IN EXTENSIONAL s) by SIMP_TAC [IN_EXTENSIONAL; RESTRICTION];
|miz}));;

let RESTRICTION_EXTENSION = Miz3_inline.prove
 (`!s f g:A->B. RESTRICTION s f = RESTRICTION s g <=>
                (!x. x IN s ==> f x = g x)`,
  ("@binding:sets.ml:2988:4:RESTRICTION_EXTENSION:0", {miz|!s (f:A->B) g. (RESTRICTION s f = RESTRICTION s g <=> (forall x. x IN s ==> f x = g x))
proof
  let s be A->bool;
  let f g be A->B;
qed by (REWRITE_TAC [RESTRICTION; FUN_EQ_THM] THEN MESON_TAC []);
|miz}));;

let RESTRICTION_FIXPOINT = Miz3_inline.prove
 (`!s f:A->B. RESTRICTION s f = f <=> f IN EXTENSIONAL s`,
  ("@binding:sets.ml:2993:4:RESTRICTION_FIXPOINT:0", {miz|!s (f:A->B). (RESTRICTION s f = f <=> f IN EXTENSIONAL s) by (REWRITE_TAC [IN_EXTENSIONAL; FUN_EQ_THM; RESTRICTION] THEN MESON_TAC []);
|miz}));;

let RESTRICTION_UNIV = Miz3_inline.prove
 (`!f:A->B. RESTRICTION UNIV f = f`,
  ("@binding:sets.ml:2997:4:RESTRICTION_UNIV:0", {miz|!(f:A->B). (RESTRICTION (:A) f = f) by REWRITE_TAC [FUN_EQ_THM; RESTRICTION; IN_UNIV];
|miz}));;

let RESTRICTION_RESTRICTION = Miz3_inline.prove
 (`!s t f:A->B.
        s SUBSET t ==> RESTRICTION s (RESTRICTION t f) = RESTRICTION s f`,
  ("@binding:sets.ml:3001:4:RESTRICTION_RESTRICTION:0", {miz|!s t (f:A->B). (s SUBSET t ==> RESTRICTION s (RESTRICTION t f) = RESTRICTION s f) by (REWRITE_TAC [FUN_EQ_THM; RESTRICTION] THEN SET_TAC []);
|miz}));;

let RESTRICTION_IDEMP = Miz3_inline.prove
 (`!s f:A->B. RESTRICTION s (RESTRICTION s f) = RESTRICTION s f`,
  ("@binding:sets.ml:3006:4:RESTRICTION_IDEMP:0", {miz|!s (f:A->B). (RESTRICTION s (RESTRICTION s f) = RESTRICTION s f) by REWRITE_TAC [RESTRICTION_FIXPOINT; RESTRICTION_IN_EXTENSIONAL];
|miz}));;

let IMAGE_RESTRICTION = Miz3_inline.prove
 (`!f:A->B s t. s SUBSET t ==> IMAGE (RESTRICTION t f) s = IMAGE f s`,
  ("@binding:sets.ml:3010:4:IMAGE_RESTRICTION:0", {miz|!(f:A->B) s t. (s SUBSET t ==> IMAGE (RESTRICTION t f) s = IMAGE f s) by (REWRITE_TAC [EXTENSION; IN_IMAGE; RESTRICTION] THEN SET_TAC []);
|miz}));;

let RESTRICTION_COMPOSE_RIGHT = Miz3_inline.prove
 (`!f:A->B g:B->C s.
        RESTRICTION s (g o RESTRICTION s f) =
        RESTRICTION s (g o f)`,
  ("@binding:sets.ml:3014:4:RESTRICTION_COMPOSE_RIGHT:0", {miz|!(f:A->B) (g:B->C) s. (RESTRICTION s (g o RESTRICTION s f) = RESTRICTION s (g o f)) by (REWRITE_TAC [FUN_EQ_THM; o_DEF; RESTRICTION] THEN SIMP_TAC [SUBSET; FORALL_IN_IMAGE]);
|miz}));;

let RESTRICTION_COMPOSE_LEFT = Miz3_inline.prove
 (`!f:A->B g:B->C s t.
        IMAGE f s SUBSET t
        ==> RESTRICTION s (RESTRICTION t g o f) =
            RESTRICTION s (g o f)`,
  ("@binding:sets.ml:3021:4:RESTRICTION_COMPOSE_LEFT:0", {miz|!(f:A->B) (g:B->C) s t. (IMAGE f s SUBSET t
==> RESTRICTION s (RESTRICTION t g o f) = RESTRICTION s (g o f)) by (REWRITE_TAC [FUN_EQ_THM; o_DEF; RESTRICTION] THEN SIMP_TAC [SUBSET; FORALL_IN_IMAGE]);
|miz}));;

let RESTRICTION_COMPOSE = Miz3_inline.prove
 (`!f:A->B g:B->C s t.
        IMAGE f s SUBSET t
        ==> RESTRICTION s (RESTRICTION t g o RESTRICTION s f) =
            RESTRICTION s (g o f)`,
  ("@binding:sets.ml:3029:4:RESTRICTION_COMPOSE:0", {miz|!(f:A->B) (g:B->C) s t. (IMAGE f s SUBSET t
==> RESTRICTION s (RESTRICTION t g o RESTRICTION s f) =
    RESTRICTION s (g o f)) by SIMP_TAC [RESTRICTION_COMPOSE_LEFT; RESTRICTION_COMPOSE_RIGHT];
|miz}));;

let RESTRICTION_UNIQUE = Miz3_inline.prove
 (`!s (f:A->B) g.
        RESTRICTION s f = g <=> EXTENSIONAL s g /\ !x. x IN s ==> f x = g x`,
  ("@binding:sets.ml:3036:4:RESTRICTION_UNIQUE:0", {miz|!s (f:A->B) g. (RESTRICTION s f = g <=>
EXTENSIONAL s g /\ (forall x. x IN s ==> f x = g x)) by (REWRITE_TAC [FUN_EQ_THM; RESTRICTION; EXTENSIONAL; IN_ELIM_THM] THEN MESON_TAC []);
|miz}));;

let RESTRICTION_UNIQUE_ALT = Miz3_inline.prove
 (`!s (f:A->B) g.
        f = RESTRICTION s g <=> EXTENSIONAL s f /\ !x. x IN s ==> f x = g x`,
  ("@binding:sets.ml:3042:4:RESTRICTION_UNIQUE_ALT:0", {miz|!s (f:A->B) g. (f = RESTRICTION s g <=>
EXTENSIONAL s f /\ (forall x. x IN s ==> f x = g x)) by (REWRITE_TAC [FUN_EQ_THM; RESTRICTION; EXTENSIONAL; IN_ELIM_THM] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General Cartesian product / dependent function space.                     *)
(* ------------------------------------------------------------------------- *)

let cartesian_product = new_definition
 `cartesian_product k s =
        {f:K->A | EXTENSIONAL k f /\ !i. i IN k ==> f i IN s i}`;;

let IN_CARTESIAN_PRODUCT = Miz3_inline.prove
 (`!k s (x:K->A).
        x IN cartesian_product k s <=>
        EXTENSIONAL k x /\ (!i. i IN k ==> x i IN s i)`,
  ("@binding:sets.ml:3056:4:IN_CARTESIAN_PRODUCT:0", {miz|!k (s:K->A->bool) x. (x IN cartesian_product k s <=>
EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i)) by REWRITE_TAC [cartesian_product; IN_ELIM_THM];
|miz}));;

let CARTESIAN_PRODUCT = Miz3_inline.prove
 (`!k s. cartesian_product k s =
         {f:K->A | !i. f i IN (if i IN k then s i else {ARB})}`,
  ("@binding:sets.ml:3062:4:CARTESIAN_PRODUCT:0", {miz|!k (s:K->A->bool). (cartesian_product k s =
{f | forall i. f i IN (if i IN k then s i else {ARB})})
proof
  let k be K->bool;
  let s be K->A->bool;
  forall x.
      x IN cartesian_product k s <=>
      x IN {f | forall i. f i IN (if i IN k then s i else {ARB})} [sufficient] by (REWRITE_TAC [cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN MESON_TAC [IN_SING]);
qed by GEN_REWRITE_TAC I [EXTENSION], sufficient;
|miz}));;

let RESTRICTION_IN_CARTESIAN_PRODUCT = Miz3_inline.prove
 (`!k s (f:K->A).
        RESTRICTION k f IN cartesian_product k s <=>
        !i. i IN k ==> (f i) IN (s i)`,
  ("@binding:sets.ml:3069:4:RESTRICTION_IN_CARTESIAN_PRODUCT:0", {miz|!k (s:K->A->bool) f. (RESTRICTION k f IN cartesian_product k s <=>
(forall i. i IN k ==> f i IN s i)) by (REWRITE_TAC [RESTRICTION; cartesian_product; EXTENSIONAL; IN_ELIM_THM] THEN SET_TAC []);
|miz}));;

let CARTESIAN_PRODUCT_AS_RESTRICTIONS = Miz3_inline.prove
 (`!k (s:K->A->bool).
      cartesian_product k s =
      {RESTRICTION k f |f| !i. i IN k ==> f i IN s i}`,
  ("@binding:sets.ml:3076:4:CARTESIAN_PRODUCT_AS_RESTRICTIONS:0", {miz|!k (s:K->A->bool). (cartesian_product k s =
{RESTRICTION k f | f | forall i. i IN k ==> f i IN s i})
proof
  let k be K->bool;
  let s be K->A->bool;
  (forall x.
       x IN cartesian_product k s
       ==> x IN {RESTRICTION k f | f | forall i. i IN k ==> f i IN s i}) /\
  (forall f.
       (forall i. i IN k ==> f i IN s i)
       ==> RESTRICTION k f IN cartesian_product k s) [sufficient]
  proof
    forall x.
        x IN cartesian_product k s
        ==> x IN {RESTRICTION k f | f | forall i. i IN k ==> f i IN s i} [sufficient2]
    proof
      let x be K->A;
      (forall x'. ~(x' IN k) ==> x x' = ARB) /\
      (forall i. i IN k ==> x i IN s i)
      ==> (exists f.
               (forall i. i IN k ==> f i IN s i) /\ x = RESTRICTION k f) [sufficient3]
      proof
        assume (forall x'. ~(x' IN k) ==> x x' = ARB) /\
        (forall i. i IN k ==> x i IN s i) [hyp];
        take x;
      qed by (ASM_REWRITE_TAC [FUN_EQ_THM; RESTRICTION] THEN ASM_MESON_TAC []), hyp;
    qed by REWRITE_TAC [cartesian_product; IN_ELIM_THM; EXTENSIONAL], sufficient3;
  qed by REWRITE_TAC [RESTRICTION_IN_CARTESIAN_PRODUCT], sufficient2;
qed by REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_GSPEC], sufficient;
|miz}));;

let CARTESIAN_PRODUCT_EQ_EMPTY = Miz3_inline.prove
 (`!k s:K->A->bool.
        cartesian_product k s = {} <=> ?i. i IN k /\ s i = {}`,
  ("@binding:sets.ml:3088:4:CARTESIAN_PRODUCT_EQ_EMPTY:0", {miz|!k (s:K->A->bool). (cartesian_product k s = {} <=> (exists i. i IN k /\ s i = {}))
proof
  let k be K->bool;
  let s be K->A->bool;
  (forall x. x IN cartesian_product k s <=> x IN {}) <=>
  (exists i. i IN k /\ s i = {}) [sufficient]
  proof
    (forall x. x IN cartesian_product k s <=> x IN {}) <=>
    ~(forall i. exists a. i IN k ==> a IN s i) [sufficient2]
    proof
      (forall x.
           x IN {f | EXTENSIONAL k f /\ (forall i. i IN k ==> f i IN s i)} <=>
           x IN {}) <=>
      (forall a. ~(forall i. i IN k ==> a i IN s i)) [sufficient3]
      proof
        (forall x. ~(EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i))) <=>
        (forall a. ~(forall i. i IN k ==> a i IN s i)) [sufficient4]
        proof
          now [forward]
            assume forall x. ~(EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i)) [hyp];
            thus forall a. ~(forall i. i IN k ==> a i IN s i)
            proof
              now [sufficient5]
                let f be K->A;
                thus ~(forall i. i IN k ==> f i IN s i)
                proof
                  ~(EXTENSIONAL k (\i. if i IN k then f i else ARB) /\
                    (forall i. i IN k ==> (\i. if i IN k then f i else ARB) i IN s i)) [fact] by SPEC `\i. if i IN k then (f:K->A) i else ARB`, hyp;
                  ~(EXTENSIONAL k (\i. if i IN k then f i else ARB) /\
                    (forall i. i IN k ==> (\i. if i IN k then f i else ARB) i IN s i))
                  ==> ~(forall i. i IN k ==> f i IN s i) [sufficient6] by (REWRITE_TAC [EXTENSIONAL; IN_ELIM_THM] THEN SIMP_TAC []);
                qed by MATCH_MP_TAC, sufficient6, fact;
              end;
            qed by X_GEN_TAC `f:K->A`, hyp, sufficient5;
          end;
          now [backward]
            assume forall a. ~(forall i. i IN k ==> a i IN s i) [hyp2];
            thus forall x. ~(EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i))
            proof
              now [sufficient7]
                let f be K->A;
                thus ~(EXTENSIONAL k f /\ (forall i. i IN k ==> f i IN s i))
                proof
                  ~(forall i. i IN k ==> (\i. if i IN k then f i else ARB) i IN s i) [fact2] by SPEC `\i. if i IN k then (f:K->A) i else ARB`, hyp2;
                  ~(forall i. i IN k ==> (\i. if i IN k then f i else ARB) i IN s i)
                  ==> ~(EXTENSIONAL k f /\ (forall i. i IN k ==> f i IN s i)) [sufficient8] by (REWRITE_TAC [EXTENSIONAL; IN_ELIM_THM] THEN SIMP_TAC []);
                qed by MATCH_MP_TAC, sufficient8, fact2;
              end;
            qed by X_GEN_TAC `f:K->A`, hyp2, sufficient7;
          end;
        qed by EQ_TAC, forward, backward;
      qed by REWRITE_TAC [IN_ELIM_THM; NOT_IN_EMPTY], sufficient4;
    qed by REWRITE_TAC [SKOLEM_THM; NOT_EXISTS_THM; cartesian_product], sufficient3;
  qed by REWRITE_TAC
    [SET_RULE
       `(?i. i IN k /\ s i = {}) <=> ~(!i. ?a. i IN k ==> a IN s i)`], sufficient2;
qed by GEN_REWRITE_TAC LAND_CONV [EXTENSION], sufficient;
|miz}));;

let CARTESIAN_PRODUCT_EMPTY = Miz3_inline.prove
 (`!(s:K->A->bool). cartesian_product {} s = {(\i. ARB)}`,
  ("@binding:sets.ml:3100:4:CARTESIAN_PRODUCT_EMPTY:0", {miz|!(s:K->A->bool). (cartesian_product {} s = {(\i. ARB)})
proof
  forall (x :K->A).
      (x :K->A) IN {f | forall i. f i IN {ARB}} <=>
      (x :K->A) IN {(\i. ARB)} [sufficient] by REWRITE_TAC [IN_ELIM_THM; IN_SING; FUN_EQ_THM];
qed by REWRITE_TAC [CARTESIAN_PRODUCT; NOT_IN_EMPTY; EXTENSION], sufficient;
|miz}));;

let CARTESIAN_PRODUCT_EQ_MEMBERS = Miz3_inline.prove
 (`!k s x y:K->A.
        x IN cartesian_product k s /\ y IN cartesian_product k s /\
        (!i. i IN k ==> x i = y i)
        ==> x = y`,
  ("@binding:sets.ml:3105:4:CARTESIAN_PRODUCT_EQ_MEMBERS:0", {miz|!k (s:K->A->bool) x y. (x IN cartesian_product k s /\
y IN cartesian_product k s /\
(forall i. i IN k ==> x i = y i)
==> x = y)
proof
  forall k s (x :K->A) y.
      (EXTENSIONAL k (x :K->A) /\
       (forall i. i IN k ==> (x :K->A) i IN s i)) /\
      (EXTENSIONAL k y /\ (forall i. i IN k ==> y i IN s i)) /\
      (forall i. i IN k ==> (x :K->A) i = y i)
      ==> (x :K->A) = y [sufficient]
  proof
    let k be K->bool;
    let s be K->A->bool;
    let x y be K->A;
    assume (EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i)) /\
    (EXTENSIONAL k y /\ (forall i. i IN k ==> y i IN s i)) /\
    (forall i. i IN k ==> x i = y i) [hyp];
    exists s.
        x IN EXTENSIONAL s /\
        y IN EXTENSIONAL s /\
        (forall x'. x' IN s ==> x x' = y x') [sufficient2]
    proof
      take k;
    qed by ASM_REWRITE_TAC [IN], hyp;
  qed by MATCH_MP_TAC EXTENSIONAL_EQ, sufficient2;
qed by REWRITE_TAC [cartesian_product; IN_ELIM_THM], sufficient;
|miz}));;

let CARTESIAN_PRODUCT_EQ_MEMBERS_EQ = Miz3_inline.prove
 (`!k s x y:K->A.
        x IN cartesian_product k s /\
        y IN cartesian_product k s
        ==> (x = y <=> !i. i IN k ==> x i = y i)`,
  ("@binding:sets.ml:3114:4:CARTESIAN_PRODUCT_EQ_MEMBERS_EQ:0", {miz|!k (s:K->A->bool) x y. (x IN cartesian_product k s /\ y IN cartesian_product k s
==> (x = y <=> (forall i. i IN k ==> x i = y i))) by MESON_TAC [CARTESIAN_PRODUCT_EQ_MEMBERS];
|miz}));;

let SUBSET_CARTESIAN_PRODUCT = Miz3_inline.prove
 (`!k s t:K->A->bool.
        cartesian_product k s SUBSET cartesian_product k t <=>
        cartesian_product k s = {} \/ !i. i IN k ==> s i SUBSET t i`,
  ("@binding:sets.ml:3121:4:SUBSET_CARTESIAN_PRODUCT:0", {miz|!k (s:K->A->bool) t. (cartesian_product k s SUBSET cartesian_product k t <=>
cartesian_product k s = {} \/ (forall i. i IN k ==> s i SUBSET t i))
proof
  let k be K->bool;
  let s t be K->A->bool;
  cases;
  suppose cartesian_product k s = {} [case_hyp];
  qed by ASM_REWRITE_TAC [EMPTY_SUBSET], case_hyp;
  suppose ~(cartesian_product k s = {}) [case_hyp2];
    cartesian_product k s SUBSET cartesian_product k t <=>
    (forall i. i IN k ==> s i SUBSET t i) [sufficient]
    proof
      (forall x.
           EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i)
           ==> EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN t i)) <=>
      (forall i. i IN k ==> (forall x. x IN s i ==> x IN t i)) [sufficient2]
      proof
        (forall x.
             EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i)
             ==> EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN t i))
        ==> (forall i. i IN k ==> (forall x. x IN s i ==> x IN t i)) [forward]
        proof
          ~(exists i. i IN k /\ s i = {})
          ==> (forall x.
                   EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i)
                   ==> EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN t i))
          ==> (forall i. i IN k ==> (forall x. x IN s i ==> x IN t i)) [sufficient3]
          proof
            (forall i. exists a. i IN k ==> a IN s i)
            ==> (forall x.
                     EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i)
                     ==> EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN t i))
            ==> (forall i. i IN k ==> (forall x. x IN s i ==> x IN t i)) [sufficient4]
            proof
              forall a.
                  (forall i. i IN k ==> a i IN s i)
                  ==> (forall x.
                           EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i)
                           ==> EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN t i))
                  ==> (forall i. i IN k ==> (forall x. x IN s i ==> x IN t i)) [sufficient5]
              proof
                now [sufficient6]
                  let z be K->A;
                  thus (forall i. i IN k ==> z i IN s i)
                  ==> (forall x.
                           EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i)
                           ==> EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN t i))
                  ==> (forall i. i IN k ==> (forall x. x IN s i ==> x IN t i))
                  proof
                    assume forall i. i IN k ==> z i IN s i [hyp];
                    assume forall x.
                        EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i)
                        ==> EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN t i) [hyp2];
                    let i be K;
                    assume i IN k [hyp3];
                    let x be A;
                    assume x IN s i [hyp4];
                    EXTENSIONAL k (\j. if j IN k then if j = i then x else z j else ARB) /\
                    (forall i'.
                         i' IN k
                         ==> (\j. if j IN k then if j = i then x else z j else ARB) i' IN
                             s i')
                    ==> EXTENSIONAL k
                        (\j. if j IN k then if j = i then x else z j else ARB) /\
                        (forall i'.
                             i' IN k
                             ==> (\j. if j IN k then if j = i then x else z j else ARB) i' IN
                                 t i') [fact] by SPEC
                      `(\j. if j IN k then if j = i then x else z j else ARB):K->A`, hyp2;
                    ((forall x'.
                          ~(x' IN k)
                          ==> (if x' IN k then if x' = i then x else z x' else ARB) = ARB) /\
                     (forall i'.
                          i' IN k
                          ==> (if i' IN k then if i' = i then x else z i' else ARB) IN s i')
                     ==> (forall x'.
                              ~(x' IN k)
                              ==> (if x' IN k then if x' = i then x else z x' else ARB) =
                                  ARB) /\
                         (forall i'.
                              i' IN k
                              ==> (if i' IN k then if i' = i then x else z i' else ARB) IN
                                  t i'))
                    ==> x IN t i [sufficient8] by (SIMP_TAC [] THEN ASM_MESON_TAC []), hyp, hyp3, hyp4;
                    (EXTENSIONAL k (\j. if j IN k then if j = i then x else z j else ARB) /\
                     (forall i'.
                          i' IN k
                          ==> (\j. if j IN k then if j = i then x else z j else ARB) i' IN
                              s i')
                     ==> EXTENSIONAL k
                         (\j. if j IN k then if j = i then x else z j else ARB) /\
                         (forall i'.
                              i' IN k
                              ==> (\j. if j IN k then if j = i then x else z j else ARB) i' IN
                                  t i'))
                    ==> x IN t i [sufficient7] by REWRITE_TAC [EXTENSIONAL; IN_ELIM_THM], sufficient8;
                  qed by MATCH_MP_TAC, sufficient7, fact;
                end;
              qed by X_GEN_TAC `z:K->A`, sufficient6;
            qed by REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM], sufficient5;
          qed by REWRITE_TAC
            [SET_RULE
               `~(?i. i IN k /\ s i = {}) <=> (!i. ?a. i IN k ==> a IN s i)`], sufficient4;
        qed by FIRST_X_ASSUM
          ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [CARTESIAN_PRODUCT_EQ_EMPTY])), case_hyp2, sufficient3;
        (forall i. i IN k ==> (forall x. x IN s i ==> x IN t i))
        ==> (forall x.
                 EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN s i)
                 ==> EXTENSIONAL k x /\ (forall i. i IN k ==> x i IN t i)) [backward] by MESON_TAC [], case_hyp2;
      qed by EQ_TAC, forward, backward;
    qed by REWRITE_TAC [SUBSET; cartesian_product; IN_ELIM_THM], sufficient2;
  qed by ASM_REWRITE_TAC [EMPTY_SUBSET], case_hyp2, sufficient;
end;
|miz}));;

let CARTESIAN_PRODUCT_EQ = Miz3_inline.prove
 (`!k s t:K->A->bool.
        cartesian_product k s = cartesian_product k t <=>
        cartesian_product k s = {} /\ cartesian_product k t = {} \/
        !i. i IN k ==> s i = t i`,
  ("@binding:sets.ml:3141:4:CARTESIAN_PRODUCT_EQ:0", {miz|!k (s:K->A->bool) t. (cartesian_product k s = cartesian_product k t <=>
cartesian_product k s = {} /\ cartesian_product k t = {} \/
(forall i. i IN k ==> s i = t i))
proof
  let k be K->bool;
  let s t be K->A->bool;
  cases;
  suppose forall i. i IN k ==> s i = t i [case_hyp];
  qed by (ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [cartesian_product; EXTENSION; IN_ELIM_THM]), case_hyp;
  suppose ~(forall i. i IN k ==> s i = t i) [case_hyp2];
    cartesian_product k s = cartesian_product k t <=>
    cartesian_product k s = {} /\ cartesian_product k t = {} [sufficient]
    proof
      cases;
      suppose cartesian_product k t = {} [case_hyp3];
      qed by ASM_REWRITE_TAC [], case_hyp3;
      suppose ~(cartesian_product k t = {}) [case_hyp4];
        ~(cartesian_product k s = cartesian_product k t) [sufficient2]
        proof
          cases;
          suppose cartesian_product k s = {} [case_hyp5];
          qed by ASM_REWRITE_TAC [], case_hyp4, case_hyp5;
          suppose ~(cartesian_product k s = {}) [case_hyp6];
          qed by (ASM_REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ; SUBSET_CARTESIAN_PRODUCT] THEN ASM SET_TAC []), case_hyp2, case_hyp4, case_hyp6;
        end;
      qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, sufficient2;
    end;
  qed by ASM_REWRITE_TAC [], case_hyp2, sufficient;
end;
|miz}));;

let INTER_CARTESIAN_PRODUCT = Miz3_inline.prove
 (`!k s t:K->A->bool.
        (cartesian_product k s) INTER (cartesian_product k t) =
        cartesian_product k (\i. s i INTER t i)`,
  ("@binding:sets.ml:3157:4:INTER_CARTESIAN_PRODUCT:0", {miz|!k (s:K->A->bool) t. (cartesian_product k s INTER cartesian_product k t =
cartesian_product k (\i. s i INTER t i)) by (REWRITE_TAC [EXTENSION; cartesian_product; IN_INTER; IN_ELIM_THM] THEN SET_TAC []);
|miz}));;

let CARTESIAN_PRODUCT_UNIV = Miz3_inline.prove
 (`cartesian_product (:K) (\i. (:A)) = (:K->A)`,
  ("@binding:sets.ml:3164:4:CARTESIAN_PRODUCT_UNIV:0", {miz|cartesian_product (:K) (\i. (:A)) = (:K->A) by REWRITE_TAC [EXTENSION; IN_UNIV; cartesian_product; IN_ELIM_THM; EXTENSIONAL_UNIV];
|miz}));;

let CARTESIAN_PRODUCT_SINGS = Miz3_inline.prove
 (`!k x:K->A. EXTENSIONAL k x ==> cartesian_product k (\i. {x i}) = {x}`,
  ("@binding:sets.ml:3169:4:CARTESIAN_PRODUCT_SINGS:0", {miz|!k (x:K->A). (EXTENSIONAL k x ==> cartesian_product k (\i. {x i}) = {x})
proof
  forall k (x :K->A).
      (forall x'. ~(x' IN k) ==> (x :K->A) x' = ARB)
      ==> (forall x'.
               (forall x. ~(x IN k) ==> x' x = ARB) /\
               (forall i. i IN k ==> x' i = (x :K->A) i) <=>
               x' = (x :K->A)) [sufficient2] by (REWRITE_TAC [FUN_EQ_THM] THEN MESON_TAC []);
  forall k (x :K->A).
      EXTENSIONAL k (x :K->A)
      ==> {f | EXTENSIONAL k f /\
               (forall i. i IN k ==> f i = (x :K->A) i)} =
          {(x :K->A)} [sufficient] by REWRITE_TAC [EXTENSION; EXTENSIONAL; IN_ELIM_THM; IN_SING], sufficient2;
qed by REWRITE_TAC [cartesian_product; IN_SING], sufficient;
|miz}));;

let CARTESIAN_PRODUCT_SINGS_GEN = Miz3_inline.prove
 (`!k (x:K->A). cartesian_product k (\i. {x i}) = {RESTRICTION k x}`,
  ("@binding:sets.ml:3175:4:CARTESIAN_PRODUCT_SINGS_GEN:0", {miz|!k (x:K->A). (cartesian_product k (\i. {x i}) = {RESTRICTION k x})
proof
  forall k x (x' :K->A).
      (forall x. ~(x IN k) ==> (x' :K->A) x = ARB) /\
      (forall i. i IN k ==> (x' :K->A) i = x i) <=>
      (x' :K->A) = RESTRICTION k x [sufficient2] by (REWRITE_TAC [FUN_EQ_THM; RESTRICTION] THEN MESON_TAC []);
  forall k x.
      {(f :K->A) | EXTENSIONAL k (f :K->A) /\
                   (forall i. i IN k ==> (f :K->A) i = x i)} =
      {RESTRICTION k x} [sufficient] by REWRITE_TAC [EXTENSION; EXTENSIONAL; IN_ELIM_THM; IN_SING], sufficient2;
qed by REWRITE_TAC [cartesian_product; IN_SING], sufficient;
|miz}));;

let IMAGE_PROJECTION_CARTESIAN_PRODUCT = Miz3_inline.prove
 (`!k s:K->A->bool i.
        IMAGE (\x. x i) (cartesian_product k s) =
        if cartesian_product k s = {} then {}
        else if i IN k then s i else {ARB}`,
  ("@binding:sets.ml:3181:4:IMAGE_PROJECTION_CARTESIAN_PRODUCT:0", {miz|!k (s:K->A->bool) i. (IMAGE (\x. x i) (cartesian_product k s) =
(if cartesian_product k s = {}
 then {}
 else if i IN k then s i else {ARB}))
proof
  let k be K->bool;
  let s be K->A->bool;
  let i be K;
  cases;
  suppose cartesian_product k s = {} [case_hyp];
  qed by ASM_REWRITE_TAC [IMAGE_CLAUSES], case_hyp;
  suppose ~(cartesian_product k s = {}) [case_hyp2];
    IMAGE (\x. x i) (cartesian_product k s) =
    (if i IN k then s i else {ARB}) [sufficient]
    proof
      (forall x.
           x IN cartesian_product k s
           ==> x i IN (if i IN k then s i else {ARB})) /\
      (forall x.
           x IN (if i IN k then s i else {ARB})
           ==> x IN IMAGE (\x. x i) (cartesian_product k s)) [sufficient2]
      proof
        forall x.
            x IN (if i IN k then s i else {ARB})
            ==> x IN
                IMAGE (\x. x i)
                {f | forall i. f i IN (if i IN k then s i else {ARB})} [sufficient3]
        proof
          let x be A;
          assume x IN (if i IN k then s i else {ARB}) [hyp];
          ~(exists i. i IN k /\ s i = {})
          ==> x IN
              IMAGE (\x. x i)
              {f | forall i. f i IN (if i IN k then s i else {ARB})} [sufficient4]
          proof
            (forall i. exists a. i IN k ==> a IN s i)
            ==> x IN
                IMAGE (\x. x i)
                {f | forall i. f i IN (if i IN k then s i else {ARB})} [sufficient5]
            proof
              forall a.
                  (forall i. i IN k ==> a i IN s i)
                  ==> x IN
                      IMAGE (\x. x i)
                      {f | forall i. f i IN (if i IN k then s i else {ARB})} [sufficient6]
              proof
                now [sufficient7]
                  let z be K->A;
                  thus (forall i. i IN k ==> z i IN s i)
                  ==> x IN
                      IMAGE (\x. x i)
                      {f | forall i. f i IN (if i IN k then s i else {ARB})}
                  proof
                    assume forall i. i IN k ==> z i IN s i [hyp2];
                    exists x'.
                        x = x' i /\ (forall i. x' i IN (if i IN k then s i else {ARB})) [sufficient8]
                    proof
                      take \j. if j = i then x else if j IN k then z j else ARB;
                    qed by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [IN_SING]), hyp, hyp2;
                  qed by REWRITE_TAC [IN_IMAGE; IN_ELIM_THM], sufficient8;
                end;
              qed by X_GEN_TAC `z:K->A`, hyp, sufficient7;
            qed by REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM], sufficient6;
          qed by REWRITE_TAC
            [SET_RULE
               `~(?i. i IN k /\ s i = {}) <=> (!i. ?a. i IN k ==> a IN s i)`], sufficient5;
        qed by FIRST_X_ASSUM
          ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [CARTESIAN_PRODUCT_EQ_EMPTY])), case_hyp2, hyp, sufficient4;
      qed by SIMP_TAC [CARTESIAN_PRODUCT; IN_ELIM_THM], case_hyp2, sufficient3;
    qed by REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE], sufficient2;
  qed by ASM_REWRITE_TAC [IMAGE_CLAUSES], case_hyp2, sufficient;
end;
|miz}));;

let FORALL_CARTESIAN_PRODUCT_ELEMENTS = Miz3_inline.prove
 (`!P k s:K->A->bool.
        (!z i. z IN cartesian_product k s /\ i IN k ==> P i (z i)) <=>
        cartesian_product k s = {} \/
        (!i x. i IN k /\ x IN s i ==> P i x)`,
  ("@binding:sets.ml:3202:4:FORALL_CARTESIAN_PRODUCT_ELEMENTS:0", {miz|!(P:K->A->bool) (k:K->bool) (s:K->A->bool).
    (!(z:K->A) (i:K).
         (z:K->A) IN
         (cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
         (k:K->bool)
         (s:K->A->bool) /\
         (i:K) IN (k:K->bool)
         ==> (P:K->A->bool) (i:K) ((z:K->A) (i:K))) =
    ((cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
     (k:K->bool)
     (s:K->A->bool) =
     {} \/
     (!(i:K) (x:A).
          (i:K) IN (k:K->bool) /\ (x:A) IN (s:K->A->bool) (i:K)
          ==> (P:K->A->bool) (i:K) (x:A))) [1]
proof
  !(k:K->bool) (s:K->A->bool) (P:K->A->bool).
      (!(z:K->A) (i:K).
           (z:K->A) IN
           (cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
           (k:K->bool)
           (s:K->A->bool) /\
           (i:K) IN (k:K->bool)
           ==> (P:K->A->bool) (i:K) ((z:K->A) (i:K))) =
      ((cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
       (k:K->bool)
       (s:K->A->bool) =
       {} \/
       (!(i:K) (x:A).
            (i:K) IN (k:K->bool) /\ (x:A) IN (s:K->A->bool) (i:K)
            ==> (P:K->A->bool) (i:K) (x:A))) [2]
  proof
    let k be K->bool;
    let s P be K->A->bool;
    (cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
    (k:K->bool)
    (s:K->A->bool) =
    {}
    ==> (!(z:K->A) (i:K).
             (z:K->A) IN
             (cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
             (k:K->bool)
             (s:K->A->bool) /\
             (i:K) IN (k:K->bool)
             ==> (P:K->A->bool) (i:K) ((z:K->A) (i:K))) =
        ((cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
         (k:K->bool)
         (s:K->A->bool) =
         {} \/
         (!(i:K) (x:A).
              (i:K) IN (k:K->bool) /\ (x:A) IN (s:K->A->bool) (i:K)
              ==> (P:K->A->bool) (i:K) (x:A))) [3]
    proof
      assume (cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
             (k:K->bool)
             (s:K->A->bool) =
             {} [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NOT_IN_EMPTY]),4;
    ~((cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
      (k:K->bool)
      (s:K->A->bool) =
      {})
    ==> (!(z:K->A) (i:K).
             (z:K->A) IN
             (cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
             (k:K->bool)
             (s:K->A->bool) /\
             (i:K) IN (k:K->bool)
             ==> (P:K->A->bool) (i:K) ((z:K->A) (i:K))) =
        ((cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
         (k:K->bool)
         (s:K->A->bool) =
         {} \/
         (!(i:K) (x:A).
              (i:K) IN (k:K->bool) /\ (x:A) IN (s:K->A->bool) (i:K)
              ==> (P:K->A->bool) (i:K) (x:A))) [5]
    proof
      assume ~((cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
               (k:K->bool)
               (s:K->A->bool) =
               {}) [6];
      (!(z:K->A) (i:K).
           ((EXTENSIONAL:(K->bool)->(K->A)->bool) (k:K->bool) (z:K->A) /\
            (!(i':K).
                 (i':K) IN (k:K->bool)
                 ==> (z:K->A) (i':K) IN (s:K->A->bool) (i':K))) /\
           (i:K) IN (k:K->bool)
           ==> (P:K->A->bool) (i:K) ((z:K->A) (i:K)))
      ==> (!(i:K) (x:A).
               (i:K) IN (k:K->bool) /\ (x:A) IN (s:K->A->bool) (i:K)
               ==> (P:K->A->bool) (i:K) (x:A)) [7]
      proof
        assume !(z:K->A) (i:K).
                   ((EXTENSIONAL:(K->bool)->(K->A)->bool) (k:K->bool)
                    (z:K->A) /\
                    (!(i':K).
                         (i':K) IN (k:K->bool)
                         ==> (z:K->A) (i':K) IN (s:K->A->bool) (i':K))) /\
                   (i:K) IN (k:K->bool)
                   ==> (P:K->A->bool) (i:K) ((z:K->A) (i:K)) [8];
        !(z:K->A).
            (!(i:K).
                 (i:K) IN (k:K->bool)
                 ==> (z:K->A) (i:K) IN (s:K->A->bool) (i:K))
            ==> (!(i:K) (x:A).
                     (i:K) IN (k:K->bool) /\
                     (x:A) IN (s:K->A->bool) (i:K)
                     ==> (P:K->A->bool) (i:K) (x:A)) [9]
        proof
          let z be K->A;
          assume !(i:K).
                     (i:K) IN (k:K->bool)
                     ==> (z:K->A) (i:K) IN (s:K->A->bool) (i:K) [10];
          let i be K;
          let x be A;
          (x:A) IN (s:K->A->bool) (i:K)
          ==> (i:K) IN (k:K->bool)
          ==> (P:K->A->bool) (i:K) (x:A) [11]
          proof
            assume (x:A) IN (s:K->A->bool) (i:K) [12];
            assume (i:K) IN (k:K->bool) [13];
            ((!(x':K).
                  ~((x':K) IN (k:K->bool))
                  ==> (if (x':K) = (i:K)
                       then (x:A)
                       else if (x':K) IN (k:K->bool)
                            then (z:K->A) (x':K)
                            else (ARB:A)) =
                      (ARB:A)) /\
             (!(i':K).
                  (i':K) IN (k:K->bool)
                  ==> (if (i':K) = (i:K)
                       then (x:A)
                       else if (i':K) IN (k:K->bool)
                            then (z:K->A) (i':K)
                            else (ARB:A)) IN
                      (s:K->A->bool) (i':K))
             ==> (P:K->A->bool) (i:K) (x:A))
            ==> (P:K->A->bool) (i:K) (x:A) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),6,10,13,12;
            (((EXTENSIONAL:(K->bool)->(K->A)->bool) (k:K->bool)
              (\(j:K).
                   if (j:K) = (i:K)
                   then (x:A)
                   else if (j:K) IN (k:K->bool)
                        then (z:K->A) (j:K)
                        else (ARB:A)) /\
              (!(i':K).
                   (i':K) IN (k:K->bool)
                   ==> (\(j:K).
                            if (j:K) = (i:K)
                            then (x:A)
                            else if (j:K) IN (k:K->bool)
                                 then (z:K->A) (j:K)
                                 else (ARB:A))
                       (i':K) IN
                       (s:K->A->bool) (i':K))) /\
             (i:K) IN (k:K->bool)
             ==> (P:K->A->bool) (i:K)
                 ((\(j:K).
                       if (j:K) = (i:K)
                       then (x:A)
                       else if (j:K) IN (k:K->bool)
                            then (z:K->A) (j:K)
                            else (ARB:A))
                 (i:K)))
            ==> (P:K->A->bool) (i:K) (x:A) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXTENSIONAL; IN_ELIM_THM]),6,10,13,12,14;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term
           "\\j. if j = i then x else if j IN k then (z:K->A) j else ARB";
        parse_term "i:K"]))),6,8,10,13,12,15;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),6,8,10,11;
        !(x:K->A).
            (!(i:K).
                 (i:K) IN (k:K->bool)
                 ==> (x:K->A) (i:K) IN (s:K->A->bool) (i:K))
            ==> (!(i:K) (x':A).
                     (i:K) IN (k:K->bool) /\
                     (x':A) IN (s:K->A->bool) (i:K)
                     ==> (P:K->A->bool) (i:K) (x':A)) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "z:K->A")),6,8,9;
        ~(?(i:K). (i:K) IN (k:K->bool) /\ (s:K->A->bool) (i:K) = {})
        ==> (!(i:K) (x:A).
                 (i:K) IN (k:K->bool) /\ (x:A) IN (s:K->A->bool) (i:K)
                 ==> (P:K->A->bool) (i:K) (x:A)) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [SKOLEM_THM;
  LEFT_IMP_EXISTS_THM;
  SET_RULE
    (parse_term
       "~(?i. i IN k /\\ s i = {}) <=> (!i. ?x. i IN k ==> x IN s i)")]),6,8,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [CARTESIAN_PRODUCT_EQ_EMPTY]))),6,8,19;
      (!(i:K) (x:A).
           (i:K) IN (k:K->bool) /\ (x:A) IN (s:K->A->bool) (i:K)
           ==> (P:K->A->bool) (i:K) (x:A))
      ==> (!(z:K->A) (i:K).
               ((EXTENSIONAL:(K->bool)->(K->A)->bool) (k:K->bool)
                (z:K->A) /\
                (!(i':K).
                     (i':K) IN (k:K->bool)
                     ==> (z:K->A) (i':K) IN (s:K->A->bool) (i':K))) /\
               (i:K) IN (k:K->bool)
               ==> (P:K->A->bool) (i:K) ((z:K->A) (i:K))) [20]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),6;
      (!(z:K->A) (i:K).
           ((EXTENSIONAL:(K->bool)->(K->A)->bool) (k:K->bool) (z:K->A) /\
            (!(i':K).
                 (i':K) IN (k:K->bool)
                 ==> (z:K->A) (i':K) IN (s:K->A->bool) (i':K))) /\
           (i:K) IN (k:K->bool)
           ==> (P:K->A->bool) (i:K) ((z:K->A) (i:K))) =
      (!(i:K) (x:A).
           (i:K) IN (k:K->bool) /\ (x:A) IN (s:K->A->bool) (i:K)
           ==> (P:K->A->bool) (i:K) (x:A)) [21]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,7,20;
      (!(z:K->A) (i:K).
           (z:K->A) IN
           (cartesian_product:(K->bool)->(K->A->bool)->(K->A)->bool)
           (k:K->bool)
           (s:K->A->bool) /\
           (i:K) IN (k:K->bool)
           ==> (P:K->A->bool) (i:K) ((z:K->A) (i:K))) =
      (!(i:K) (x:A).
           (i:K) IN (k:K->bool) /\ (x:A) IN (s:K->A->bool) (i:K)
           ==> (P:K->A->bool) (i:K) (x:A)) [22]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [cartesian_product; IN_ELIM_THM]),6,21;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NOT_IN_EMPTY]),6,22;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "cartesian_product k (s:K->A->bool) = {}")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FORALL_CARTESIAN_PRODUCT_ELEMENTS_EQ = Miz3_inline.prove
 (`!P k (s:K->A->bool).
        ~(cartesian_product k s = {})
        ==> ((!i x. i IN k /\ x IN s i ==> P i x) <=>
             !z i. z IN cartesian_product k s /\ i IN k ==> P i (z i))`,
  ("@binding:sets.ml:3222:4:FORALL_CARTESIAN_PRODUCT_ELEMENTS_EQ:0", {miz|!(P:K->A->bool) k s. (~(cartesian_product k s = {})
==> ((forall i x. i IN k /\ x IN s i ==> P i x) <=>
     (forall z i. z IN cartesian_product k s /\ i IN k ==> P i (z i)))) by SIMP_TAC [FORALL_CARTESIAN_PRODUCT_ELEMENTS];
|miz}));;

let EXISTS_CARTESIAN_PRODUCT_ELEMENT = Miz3_inline.prove
 (`!P k s:K->A->bool.
        (?z. z IN cartesian_product k s /\ (!i. i IN k ==> P i (z i))) <=>
        (!i. i IN k ==> ?x. x IN (s i) /\ P i x)`,
  ("@binding:sets.ml:3229:4:EXISTS_CARTESIAN_PRODUCT_ELEMENT:0", {miz|!(P:K->A->bool) k s. ((exists z.
     z IN cartesian_product k s /\ (forall i. i IN k ==> P i (z i))) <=>
(forall i. i IN k ==> (exists x. x IN s i /\ P i x)))
proof
  let P be K->A->bool;
  let k be K->bool;
  let s be K->A->bool;
  (exists f.
       (forall i. i IN k ==> f i IN s i) /\
       (forall i. i IN k ==> P i (RESTRICTION k f i))) <=>
  (forall i. i IN k ==> (exists x. x IN s i /\ P i x)) [sufficient] by (SIMP_TAC [RESTRICTION] THEN MESON_TAC []);
qed by REWRITE_TAC [CARTESIAN_PRODUCT_AS_RESTRICTIONS; EXISTS_IN_GSPEC], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Product of a family of maps.                                              *)
(* ------------------------------------------------------------------------- *)

let product_map = new_definition
 `product_map k (f:K->A->B) = \x. RESTRICTION k (\i. f i (x i))`;;

let PRODUCT_MAP_RESTRICTION = Miz3_inline.prove
 (`!(f:K->A->B) k x.
        product_map k f (RESTRICTION k x) = RESTRICTION k (\i. f i (x i))`,
  ("@binding:sets.ml:3244:4:PRODUCT_MAP_RESTRICTION:0", {miz|!(f:K->A->B) k x. (product_map k f (RESTRICTION k x) = RESTRICTION k (\i. f i (x i))) by SIMP_TAC [product_map; RESTRICTION; o_THM; FUN_EQ_THM];
|miz}));;

let IMAGE_PRODUCT_MAP = Miz3_inline.prove
 (`!(f:K->A->B) k s.
        IMAGE (product_map k f) (cartesian_product k s) =
        cartesian_product k (\i. IMAGE (f i) (s i))`,
  ("@binding:sets.ml:3249:4:IMAGE_PRODUCT_MAP:0", {miz|!(f:K->A->B) k s. (IMAGE (product_map k f) (cartesian_product k s) =
cartesian_product k (\i. IMAGE (f i) (s i)))
proof
  let f be K->A->B;
  let k be K->bool;
  let s be K->A->bool;
  IMAGE (product_map k f)
  {RESTRICTION k f | f | forall i. i IN k ==> f i IN s i} =
  {RESTRICTION k f' | f' | forall i. i IN k ==> f' i IN IMAGE (f i) (s i)} [sufficient]
  proof
    IMAGE (product_map k f)
    (IMAGE (\f. RESTRICTION k f) {f | forall i. i IN k ==> f i IN s i}) =
    IMAGE (\f. RESTRICTION k f)
    {f' | forall i. i IN k ==> f' i IN IMAGE (f i) (s i)} [sufficient2]
    proof
      IMAGE (\x. RESTRICTION k (\i. f i (RESTRICTION k x i)))
      {f | forall i. i IN k ==> f i IN s i} =
      IMAGE (\f. RESTRICTION k f)
      {f' | forall i. i IN k ==> f' i IN IMAGE (f i) (s i)} [sufficient3]
      proof
        forall x.
            x IN
            IMAGE (\x. RESTRICTION k (\i. f i (RESTRICTION k x i)))
            {f | forall i. i IN k ==> f i IN s i} <=>
            x IN
            IMAGE (\f. RESTRICTION k f)
            {f' | forall i. i IN k ==> f' i IN IMAGE (f i) (s i)} [sufficient4]
        proof
          now [sufficient5]
            let g be K->B;
            thus g IN
            IMAGE (\x. RESTRICTION k (\i. f i (RESTRICTION k x i)))
            {f | forall i. i IN k ==> f i IN s i} <=>
            g IN
            IMAGE (\f. RESTRICTION k f)
            {f' | forall i. i IN k ==> f' i IN IMAGE (f i) (s i)}
            proof
              (exists x.
                   g = RESTRICTION k (\i. f i (if i IN k then x i else ARB)) /\
                   (forall i. i IN k ==> x i IN s i)) <=>
              (exists x.
                   g = RESTRICTION k x /\
                   (forall i. i IN k ==> (exists x'. x i = f i x' /\ x' IN s i))) [sufficient6]
              proof
                (exists x.
                     g = RESTRICTION k (\i. f i (if i IN k then x i else ARB)) /\
                     (forall i. i IN k ==> x i IN s i))
                ==> (exists x.
                         g = RESTRICTION k x /\
                         (forall i. i IN k ==> (exists x'. x i = f i x' /\ x' IN s i))) [forward]
                proof
                  now [sufficient7]
                    let x be K->A;
                    assume g = RESTRICTION k (\i. f i (if i IN k then x i else ARB)) [hyp];
                    assume forall i. i IN k ==> x i IN s i [hyp2];
                    thus exists x.
                        g = RESTRICTION k x /\
                        (forall i. i IN k ==> (exists x'. x i = f i x' /\ x' IN s i)) by (ASM_REWRITE_TAC [RESTRICTION_EXTENSION] THEN ASM SET_TAC []), hyp, hyp2;
                  end;
                qed by STRIP_TAC, sufficient7;
                (exists x.
                     g = RESTRICTION k x /\
                     (forall i. i IN k ==> (exists x'. x i = f i x' /\ x' IN s i)))
                ==> (exists x.
                         g = RESTRICTION k (\i. f i (if i IN k then x i else ARB)) /\
                         (forall i. i IN k ==> x i IN s i)) [backward]
                proof
                  now [sufficient8]
                    let x be K->B;
                    assume g = RESTRICTION k x [hyp3];
                    assume forall i. i IN k ==> (exists x'. x i = f i x' /\ x' IN s i) [hyp4];
                    thus exists x.
                        g = RESTRICTION k (\i. f i (if i IN k then x i else ARB)) /\
                        (forall i. i IN k ==> x i IN s i) by (ASM_REWRITE_TAC [RESTRICTION_EXTENSION] THEN ASM SET_TAC []), hyp3, hyp4;
                  end;
                qed by STRIP_TAC, sufficient8;
              qed by EQ_TAC, forward, backward;
            qed by REWRITE_TAC [IN_IMAGE; RESTRICTION; IN_ELIM_THM], sufficient6;
          end;
        qed by X_GEN_TAC `g:K->B`, sufficient5;
      qed by GEN_REWRITE_TAC I [EXTENSION], sufficient4;
    qed by REWRITE_TAC [product_map; GSYM IMAGE_o; o_DEF], sufficient3;
  qed by ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN], sufficient2;
qed by REWRITE_TAC [CARTESIAN_PRODUCT_AS_RESTRICTIONS], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Disjoint union construction for a family of sets.                         *)
(* ------------------------------------------------------------------------- *)

let disjoint_union = new_definition
 `disjoint_union (k:K->bool) (s:K->A->bool) = { (i,x) | i IN k /\ x IN s i}`;;

let SUBSET_DISJOINT_UNION = Miz3_inline.prove
 (`!k (s:K->A->bool) t.
        disjoint_union k s SUBSET disjoint_union k t <=>
        !i. i IN k ==> s i SUBSET t i`,
  ("@binding:sets.ml:3269:4:SUBSET_DISJOINT_UNION:0", {miz|!k (s:K->A->bool) t. (disjoint_union k s SUBSET disjoint_union k t <=>
(forall i. i IN k ==> s i SUBSET t i))
proof
  forall k s t.
      (forall (i :K) (x :A).
           (i :K) IN k /\ (x :A) IN s (i :K)
           ==> (i :K),(x :A) IN
               {(i :K),(x :A) | (i :K) IN k /\ (x :A) IN t (i :K)}) <=>
      (forall (i :K).
           (i :K) IN k
           ==> (forall (x :A). (x :A) IN s (i :K) ==> (x :A) IN t (i :K))) [sufficient] by (REWRITE_TAC [IN_ELIM_PAIR_THM] THEN SET_TAC []);
qed by REWRITE_TAC [SUBSET; disjoint_union; FORALL_IN_GSPEC], sufficient;
|miz}));;

let DISJOINT_UNION_EQ = Miz3_inline.prove
 (`!k (s:K->A->bool) t.
        disjoint_union k s = disjoint_union k t <=>
        !i. i IN k ==> s i = t i`,
  ("@binding:sets.ml:3276:4:DISJOINT_UNION_EQ:0", {miz|!k (s:K->A->bool) t. (disjoint_union k s = disjoint_union k t <=>
(forall i. i IN k ==> s i = t i)) by (REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ; SUBSET_DISJOINT_UNION] THEN SET_TAC []);
|miz}));;

let SUBSET_DISJOINT_UNION_EXISTS = Miz3_inline.prove
 (`!k (s:K->A->bool) u.
        u SUBSET disjoint_union k s <=>
        ?t. u = disjoint_union k t /\ !i. i IN k ==> t i SUBSET s i`,
  ("@binding:sets.ml:3283:4:SUBSET_DISJOINT_UNION_EXISTS:0", {miz|!k (s:K->A->bool) u. (u SUBSET disjoint_union k s <=>
(exists t.
     u = disjoint_union k t /\ (forall i. i IN k ==> t i SUBSET s i)))
proof
  let k be K->bool;
  let s be K->A->bool;
  let u be K#A->bool;
  now [forward]
    assume u SUBSET disjoint_union k s [hyp];
    thus exists t.
        u = disjoint_union k t /\ (forall i. i IN k ==> t i SUBSET s i)
    proof
      take \i. {x | i,x IN u};
      (forall x. x IN u ==> x IN disjoint_union k s)
      ==> (forall x. x IN u <=> x IN disjoint_union k (\i. {x | i,x IN u})) /\
          (forall i. i IN k ==> (forall x. x IN {x | i,x IN u} ==> x IN s i)) [sufficient2] by (REWRITE_TAC [disjoint_union; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN SET_TAC []);
      u SUBSET disjoint_union k s
      ==> u = disjoint_union k (\i. {x | i,x IN u}) /\
          (forall i. i IN k ==> (\i. {x | i,x IN u}) i SUBSET s i) [sufficient] by REWRITE_TAC [SUBSET; EXTENSION], sufficient2;
    qed by MATCH_MP_TAC, sufficient, hyp;
  end;
  (exists t.
       u = disjoint_union k t /\ (forall i. i IN k ==> t i SUBSET s i))
  ==> u SUBSET disjoint_union k s [backward] by MESON_TAC [SUBSET_DISJOINT_UNION];
qed by EQ_TAC, forward, backward;
|miz}));;

let INTER_DISJOINT_UNION = Miz3_inline.prove
 (`!k s t:K->A->bool.
        (disjoint_union k s) INTER (disjoint_union k t) =
        disjoint_union k (\i. s i INTER t i)`,
  ("@binding:sets.ml:3294:4:INTER_DISJOINT_UNION:0", {miz|!k (s:K->A->bool) t. (disjoint_union k s INTER disjoint_union k t =
disjoint_union k (\i. s i INTER t i))
proof
  let k be K->bool;
  let s t be K->A->bool;
qed by (REWRITE_TAC [EXTENSION; disjoint_union; IN_INTER; IN_ELIM_THM] THEN MESON_TAC [PAIR_EQ]);
|miz}));;

let UNION_DISJOINT_UNION = Miz3_inline.prove
 (`!k s t:K->A->bool.
        (disjoint_union k s) UNION (disjoint_union k t) =
        disjoint_union k (\i. s i UNION t i)`,
  ("@binding:sets.ml:3302:4:UNION_DISJOINT_UNION:0", {miz|!k (s:K->A->bool) t. (disjoint_union k s UNION disjoint_union k t =
disjoint_union k (\i. s i UNION t i))
proof
  let k be K->bool;
  let s t be K->A->bool;
qed by (REWRITE_TAC [EXTENSION; disjoint_union; IN_UNION; IN_ELIM_THM] THEN MESON_TAC [PAIR_EQ]);
|miz}));;

let DISJOINT_UNION_EQ_EMPTY = Miz3_inline.prove
 (`!k s:K->A->bool.
        disjoint_union k s = {} <=> !i. i IN k ==> s i = {}`,
  ("@binding:sets.ml:3310:4:DISJOINT_UNION_EQ_EMPTY:0", {miz|!k (s:K->A->bool). (disjoint_union k s = {} <=> (forall i. i IN k ==> s i = {})) by (REWRITE_TAC
  [EXTENSION;
  FORALL_PAIR_THM;
  disjoint_union;
  IN_ELIM_PAIR_THM;
  NOT_IN_EMPTY] THEN SET_TAC []);
|miz}));;

let DISJOINT_DISJOINT_UNION = Miz3_inline.prove
 (`!k s t:K->A->bool.
        DISJOINT (disjoint_union k s) (disjoint_union k t) =
        !i. i IN k ==> DISJOINT (s i) (t i)`,
  ("@binding:sets.ml:3317:4:DISJOINT_DISJOINT_UNION:0", {miz|!k (s:K->A->bool) t. (DISJOINT (disjoint_union k s) (disjoint_union k t) <=>
(forall i. i IN k ==> DISJOINT (s i) (t i)))
proof
  let k be K->bool;
  let s t be K->A->bool;
qed by REWRITE_TAC [DISJOINT; INTER_DISJOINT_UNION; DISJOINT_UNION_EQ_EMPTY];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cardinality of functions with bounded domain (support) and range.         *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_FUNSPACE = Miz3_inline.prove
 (`!d n t:B->bool m s:A->bool.
        s HAS_SIZE m /\ t HAS_SIZE n
        ==> {f | (!x. x IN s ==> f(x) IN t) /\ (!x. ~(x IN s) ==> (f x = d))}
            HAS_SIZE (n EXP m)`,
  ("@binding:sets.ml:3328:4:HAS_SIZE_FUNSPACE:0", {miz|!(d:B) (n:num) (t:B->bool) (m:num) (s:A->bool).
    (s:A->bool) HAS_SIZE (m:num) /\ (t:B->bool) HAS_SIZE (n:num)
    ==> {(f:A->B) | (!(x:A).
                         (x:A) IN (s:A->bool)
                         ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                    (!(x:A).
                         ~((x:A) IN (s:A->bool))
                         ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
        (n:num) EXP (m:num) [1]
proof
  let d be B;
  !(n:num) (t:B->bool) (m:num) (s:A->bool).
      (s:A->bool) HAS_SIZE (m:num) /\ (t:B->bool) HAS_SIZE (n:num)
      ==> {(f:A->B) | (!(x:A).
                           (x:A) IN (s:A->bool)
                           ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                      (!(x:A).
                           ~((x:A) IN (s:A->bool))
                           ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
          (n:num) EXP (m:num) [2]
  proof
    let n be num;
    !(t:B->bool) (m:num) (s:A->bool).
        (s:A->bool) HAS_SIZE (m:num) /\ (t:B->bool) HAS_SIZE (n:num)
        ==> {(f:A->B) | (!(x:A).
                             (x:A) IN (s:A->bool)
                             ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                        (!(x:A).
                             ~((x:A) IN (s:A->bool))
                             ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
            (n:num) EXP (m:num) [3]
    proof
      let t be B->bool;
      !(s:A->bool).
          (t:B->bool) HAS_SIZE (n:num)
          ==> (s:A->bool) = {}
          ==> {(f:A->B) | (!(x:A).
                               (x:A) IN (s:A->bool)
                               ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                          (!(x:A).
                               ~((x:A) IN (s:A->bool))
                               ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
              (n:num) EXP 0 [4]
      proof
        let s be A->bool;
        assume (t:B->bool) HAS_SIZE (n:num) [5];
        assume (s:A->bool) = {} [6];
        !(x:A->B).
            (!(x':A). (x:A->B) (x':A) = (d:B)) =
            (x:A->B) =
            (\(x:A). (d:B)) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [FUN_EQ_THM]),6,5;
        {(f:A->B) | !(x:A). (f:A->B) (x:A) = (d:B)} = {(\(x:A). (d:B))} [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_SING]),6,5,7;
        ?(a:A->B).
            {(f:A->B) | !(x:A). (f:A->B) (x:A) = (d:B)} = {(a:A->B)} [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(\\x. d):A->B")),6,5,8;
        {(f:A->B) | !(x:A). (f:A->B) (x:A) = (d:B)} HAS_SIZE 1 [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC HAS_SIZE_CONV),6,5,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [NOT_IN_EMPTY; EXP]),6,5,10;
      !(s:A->bool).
          (s:A->bool) = {} /\ (t:B->bool) HAS_SIZE (n:num)
          ==> {(f:A->B) | (!(x:A).
                               (x:A) IN (s:A->bool)
                               ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                          (!(x:A).
                               ~((x:A) IN (s:A->bool))
                               ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
              (n:num) EXP 0 [11]
        by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),4;
      !(s:A->bool).
          (s:A->bool) HAS_SIZE 0 /\ (t:B->bool) HAS_SIZE (n:num)
          ==> {(f:A->B) | (!(x:A).
                               (x:A) IN (s:A->bool)
                               ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                          (!(x:A).
                               ~((x:A) IN (s:A->bool))
                               ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
              (n:num) EXP 0 [12]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE_CLAUSES]),11;
      !(m:num).
          (!(s:A->bool).
               (s:A->bool) HAS_SIZE (m:num) /\
               (t:B->bool) HAS_SIZE (n:num)
               ==> {(f:A->B) | (!(x:A).
                                    (x:A) IN (s:A->bool)
                                    ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                               (!(x:A).
                                    ~((x:A) IN (s:A->bool))
                                    ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
                   (n:num) EXP (m:num))
          ==> (!(s:A->bool).
                   (s:A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                   (t:B->bool) HAS_SIZE (n:num)
                   ==> {(f:A->B) | (!(x:A).
                                        (x:A) IN (s:A->bool)
                                        ==> (f:A->B) (x:A) IN
                                            (t:B->bool)) /\
                                   (!(x:A).
                                        ~((x:A) IN (s:A->bool))
                                        ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
                       (n:num) EXP (SUC:num->num) (m:num)) [13]
      proof
        let m be num;
        assume !(s:A->bool).
                   (s:A->bool) HAS_SIZE (m:num) /\
                   (t:B->bool) HAS_SIZE (n:num)
                   ==> {(f:A->B) | (!(x:A).
                                        (x:A) IN (s:A->bool)
                                        ==> (f:A->B) (x:A) IN
                                            (t:B->bool)) /\
                                   (!(x:A).
                                        ~((x:A) IN (s:A->bool))
                                        ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
                       (n:num) EXP (m:num) [14];
        !(a:A) (s:A->bool) (s0:A->bool).
            ((s:A->bool) HAS_SIZE (m:num) /\
             ~((a:A) IN (s:A->bool)) /\
             (s0:A->bool) = (a:A) INSERT (s:A->bool)) /\
            (t:B->bool) HAS_SIZE (n:num)
            ==> {(f:A->B) | (!(x:A).
                                 (x:A) IN (s0:A->bool)
                                 ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                            (!(x:A).
                                 ~((x:A) IN (s0:A->bool))
                                 ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
                (n:num) EXP (SUC:num->num) (m:num) [15]
        proof
          let a be A;
          let s s0 be A->bool;
          (t:B->bool) HAS_SIZE (n:num)
          ==> (s0:A->bool) = (a:A) INSERT (s:A->bool)
          ==> ~((a:A) IN (s:A->bool))
          ==> (s:A->bool) HAS_SIZE (m:num)
          ==> {(f:A->B) | (!(x:A).
                               (x:A) IN (s0:A->bool)
                               ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                          (!(x:A).
                               ~((x:A) IN (s0:A->bool))
                               ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
              (n:num) EXP (SUC:num->num) (m:num) [16]
          proof
            assume (t:B->bool) HAS_SIZE (n:num) [17];
            assume (s0:A->bool) = (a:A) INSERT (s:A->bool) [18];
            assume ~((a:A) IN (s:A->bool)) [19];
            assume (s:A->bool) HAS_SIZE (m:num) [20];
            {(f:A->B) | (!(x:A).
                             (x:A) IN (s:A->bool)
                             ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                        (!(x:A).
                             ~((x:A) IN (s:A->bool))
                             ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
            (n:num) EXP (m:num)
            ==> {(f:A->B) | (!(x:A).
                                 (x:A) IN (a:A) INSERT (s:A->bool)
                                 ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                            (!(x:A).
                                 ~((x:A) IN (a:A) INSERT (s:A->bool))
                                 ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
                (n:num) EXP (SUC:num->num) (m:num) [21]
            proof
              assume {(f:A->B) | (!(x:A).
                                      (x:A) IN (s:A->bool)
                                      ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                                 (!(x:A).
                                      ~((x:A) IN (s:A->bool))
                                      ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
                     (n:num) EXP (m:num) [22];
              !(f:A->B).
                  ((!(x:A).
                        (x:A) IN (a:A) INSERT (s:A->bool)
                        ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                   (!(x:A).
                        ~((x:A) IN (a:A) INSERT (s:A->bool))
                        ==> (f:A->B) (x:A) = (d:B))) =
                  (?(p1:B) (p2:A->B).
                       (((f:A->B) =
                         (\(x:A).
                              if (x:A) = (a:A)
                              then (p1:B)
                              else (p2:A->B) (x:A)) /\
                         (p1:B) IN (t:B->bool)) /\
                        (!(x:A).
                             (x:A) IN (s:A->bool)
                             ==> (p2:A->B) (x:A) IN (t:B->bool))) /\
                       (!(x:A).
                            ~((x:A) IN (s:A->bool))
                            ==> (p2:A->B) (x:A) = (d:B))) [23]
              proof
                let f be A->B;
                (!(x:A).
                     ~((x:A) = (a:A) \/ (x:A) IN (s:A->bool))
                     ==> (f:A->B) (x:A) = (d:B))
                ==> (!(x:A).
                         (x:A) = (a:A) \/ (x:A) IN (s:A->bool)
                         ==> (f:A->B) (x:A) IN (t:B->bool))
                ==> (?(p1:B) (p2:A->B).
                         (((f:A->B) =
                           (\(x:A).
                                if (x:A) = (a:A)
                                then (p1:B)
                                else (p2:A->B) (x:A)) /\
                           (p1:B) IN (t:B->bool)) /\
                          (!(x:A).
                               (x:A) IN (s:A->bool)
                               ==> (p2:A->B) (x:A) IN (t:B->bool))) /\
                         (!(x:A).
                              ~((x:A) IN (s:A->bool))
                              ==> (p2:A->B) (x:A) = (d:B))) [24]
                proof
                  assume !(x:A).
                             ~((x:A) = (a:A) \/ (x:A) IN (s:A->bool))
                             ==> (f:A->B) (x:A) = (d:B) [25];
                  assume !(x:A).
                         (x:A) = (a:A) \/ (x:A) IN (s:A->bool)
                         ==> (f:A->B) (x:A) IN (t:B->bool) [26];
                  (((!(x:A).
                         (f:A->B) (x:A) =
                         (if (x:A) = (a:A)
                          then (f:A->B) (a:A)
                          else if (x:A) IN (s:A->bool)
                               then (f:A->B) (x:A)
                               else (d:B))) /\
                    (f:A->B) (a:A) IN (t:B->bool)) /\
                   (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (if (x:A) IN (s:A->bool)
                             then (f:A->B) (x:A)
                             else (d:B)) IN
                            (t:B->bool))) /\
                  (!(x:A).
                       ~((x:A) IN (s:A->bool))
                       ==> (if (x:A) IN (s:A->bool)
                            then (f:A->B) (x:A)
                            else (d:B)) =
                           (d:B)) [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),20,19,18,17,22,26,25;
                  (((f:A->B) =
                    (\(x:A).
                         if (x:A) = (a:A)
                         then (f:A->B) (a:A)
                         else (\(x:A).
                                   if (x:A) IN (s:A->bool)
                                   then (f:A->B) (x:A)
                                   else (d:B))
                              (x:A)) /\
                    (f:A->B) (a:A) IN (t:B->bool)) /\
                   (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (\(x:A).
                                 if (x:A) IN (s:A->bool)
                                 then (f:A->B) (x:A)
                                 else (d:B))
                            (x:A) IN
                            (t:B->bool))) /\
                  (!(x:A).
                       ~((x:A) IN (s:A->bool))
                       ==> (\(x:A).
                                if (x:A) IN (s:A->bool)
                                then (f:A->B) (x:A)
                                else (d:B))
                           (x:A) =
                           (d:B)) [28]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM])),20,19,18,17,22,26,25,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(f:A->B) a";
  parse_term "\\x. if x IN s then (f:A->B) x else d"]),20,19,18,17,22,26,25,28;
                (!(x:A).
                     (x:A) = (a:A) \/ (x:A) IN (s:A->bool)
                     ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                (!(x:A).
                     ~((x:A) = (a:A) \/ (x:A) IN (s:A->bool))
                     ==> (f:A->B) (x:A) = (d:B))
                ==> (?(p1:B) (p2:A->B).
                         (((f:A->B) =
                           (\(x:A).
                                if (x:A) = (a:A)
                                then (p1:B)
                                else (p2:A->B) (x:A)) /\
                           (p1:B) IN (t:B->bool)) /\
                          (!(x:A).
                               (x:A) IN (s:A->bool)
                               ==> (p2:A->B) (x:A) IN (t:B->bool))) /\
                         (!(x:A).
                              ~((x:A) IN (s:A->bool))
                              ==> (p2:A->B) (x:A) = (d:B))) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),20,19,18,17,22,24;
                !(b:B) (g:A->B).
                    (!(x:A).
                         ~((x:A) IN (s:A->bool))
                         ==> (g:A->B) (x:A) = (d:B))
                    ==> (!(x:A).
                             (x:A) IN (s:A->bool)
                             ==> (g:A->B) (x:A) IN (t:B->bool))
                    ==> (b:B) IN (t:B->bool)
                    ==> (f:A->B) =
                        (\(x:A).
                             if (x:A) = (a:A)
                             then (b:B)
                             else (g:A->B) (x:A))
                    ==> (!(x:A).
                             (x:A) = (a:A) \/ (x:A) IN (s:A->bool)
                             ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                        (!(x:A).
                             ~((x:A) = (a:A) \/ (x:A) IN (s:A->bool))
                             ==> (f:A->B) (x:A) = (d:B)) [30]
                proof
                  let b be B;
                  let g be A->B;
                  assume !(x:A).
                             ~((x:A) IN (s:A->bool))
                             ==> (g:A->B) (x:A) = (d:B) [31];
                  assume !(x:A).
                             (x:A) IN (s:A->bool)
                             ==> (g:A->B) (x:A) IN (t:B->bool) [32];
                  assume (b:B) IN (t:B->bool) [33];
                  assume (f:A->B) =
                         (\(x:A).
                         if (x:A) = (a:A) then (b:B) else (g:A->B) (x:A)) [34];
                  (!(x:A).
                       (x:A) = (a:A) \/ (x:A) IN (s:A->bool)
                       ==> (if (x:A) = (a:A)
                            then (b:B)
                            else (g:A->B) (x:A)) IN
                           (t:B->bool)) /\
                  (!(x:A).
                       ~((x:A) = (a:A) \/ (x:A) IN (s:A->bool))
                       ==> (if (x:A) = (a:A)
                            then (b:B)
                            else (g:A->B) (x:A)) =
                           (d:B)) [35]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),20,19,18,17,22,34,33,32,31;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),20,19,18,17,22,34,33,32,31,35;
                (?(p1:B) (p2:A->B).
                     (((f:A->B) =
                       (\(x:A).
                            if (x:A) = (a:A)
                            then (p1:B)
                            else (p2:A->B) (x:A)) /\
                       (p1:B) IN (t:B->bool)) /\
                      (!(x:A).
                           (x:A) IN (s:A->bool)
                           ==> (p2:A->B) (x:A) IN (t:B->bool))) /\
                     (!(x:A).
                          ~((x:A) IN (s:A->bool))
                          ==> (p2:A->B) (x:A) = (d:B)))
                ==> (!(x:A).
                         (x:A) = (a:A) \/ (x:A) IN (s:A->bool)
                         ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                    (!(x:A).
                         ~((x:A) = (a:A) \/ (x:A) IN (s:A->bool))
                         ==> (f:A->B) (x:A) = (d:B)) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "b:B")
     (X_CHOOSE_THEN (parse_term "g:A->B") STRIP_ASSUME_TAC))),20,19,18,17,22,30;
                ((!(x:A).
                      (x:A) = (a:A) \/ (x:A) IN (s:A->bool)
                      ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                 (!(x:A).
                      ~((x:A) = (a:A) \/ (x:A) IN (s:A->bool))
                      ==> (f:A->B) (x:A) = (d:B))) =
                (?(p1:B) (p2:A->B).
                     (((f:A->B) =
                       (\(x:A).
                            if (x:A) = (a:A)
                            then (p1:B)
                            else (p2:A->B) (x:A)) /\
                       (p1:B) IN (t:B->bool)) /\
                      (!(x:A).
                           (x:A) IN (s:A->bool)
                           ==> (p2:A->B) (x:A) IN (t:B->bool))) /\
                     (!(x:A).
                          ~((x:A) IN (s:A->bool))
                          ==> (p2:A->B) (x:A) = (d:B))) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (EQ_TAC),20,19,18,17,22,29,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT]),20,19,18,17,22,37;
              !(x:A->B).
                  ((!(x':A).
                        (x':A) IN (a:A) INSERT (s:A->bool)
                        ==> (x:A->B) (x':A) IN (t:B->bool)) /\
                   (!(x':A).
                        ~((x':A) IN (a:A) INSERT (s:A->bool))
                        ==> (x:A->B) (x':A) = (d:B))) =
                  (?(p1:B) (p2:A->B).
                       (((x:A->B) =
                         (\(x:A).
                              if (x:A) = (a:A)
                              then (p1:B)
                              else (p2:A->B) (x:A)) /\
                         (p1:B) IN (t:B->bool)) /\
                        (!(x:A).
                             (x:A) IN (s:A->bool)
                             ==> (p2:A->B) (x:A) IN (t:B->bool))) /\
                       (!(x:A).
                            ~((x:A) IN (s:A->bool))
                            ==> (p2:A->B) (x:A) = (d:B))) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "f:A->B")),20,19,18,17,22,23;
              !(x:A->B).
                  ((!(x':A).
                        (x':A) IN (a:A) INSERT (s:A->bool)
                        ==> (x:A->B) (x':A) IN (t:B->bool)) /\
                   (!(x':A).
                        ~((x':A) IN (a:A) INSERT (s:A->bool))
                        ==> (x:A->B) (x':A) = (d:B))) =
                  (?(p1:B) (p2:A->B).
                       (x:A->B) =
                       (\(x:A).
                            if (x:A) = (a:A)
                            then (p1:B)
                            else (p2:A->B) (x:A)) /\
                       (?(b:B) (g:A->B).
                            ((b:B) IN (t:B->bool) /\
                             (!(x:A).
                                  (x:A) IN (s:A->bool)
                                  ==> (g:A->B) (x:A) IN (t:B->bool)) /\
                             (!(x:A).
                                  ~((x:A) IN (s:A->bool))
                                  ==> (g:A->B) (x:A) = (d:B))) /\
                            (p1:B),(p2:A->B) = (b:B),(g:A->B))) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; CONJ_ASSOC; ONCE_REWRITE_RULE [CONJ_SYM] UNWIND_THM1]),20,19,18,17,22,38;
              {(f:A->B) | (!(x:A).
                               (x:A) IN (a:A) INSERT (s:A->bool)
                               ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                          (!(x:A).
                               ~((x:A) IN (a:A) INSERT (s:A->bool))
                               ==> (f:A->B) (x:A) = (d:B))} =
              (IMAGE:(B#(A->B)->A->B)->(B#(A->B)->bool)->(A->B)->bool)
              (\((b:B),(g:A->B)) (x:A).
                   if (x:A) = (a:A) then (b:B) else (g:A->B) (x:A))
              {(b:B),(g:A->B) | (b:B) IN (t:B->bool) /\
                                (g:A->B) IN
                                {(f:A->B) | (!(x:A).
                                                 (x:A) IN (s:A->bool)
                                                 ==> (f:A->B) (x:A) IN
                                                     (t:B->bool)) /\
                                            (!(x:A).
                                                 ~((x:A) IN
                                                   (s:A->bool))
                                                 ==> (f:A->B) (x:A) =
                                                     (d:B))}} [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EXTENSION; IN_IMAGE; FORALL_PAIR_THM; IN_ELIM_THM; EXISTS_PAIR_THM]),20,19,18,17,22,39;
              !(p1:B) (p1':B) (p2:A->B) (p2':A->B).
                  ((((p1:B) IN (t:B->bool) /\
                     (!(x:A).
                          (x:A) IN (s:A->bool)
                          ==> (p2:A->B) (x:A) IN (t:B->bool))) /\
                    (!(x:A).
                         ~((x:A) IN (s:A->bool))
                         ==> (p2:A->B) (x:A) = (d:B))) /\
                   ((p1':B) IN (t:B->bool) /\
                    (!(x:A).
                         (x:A) IN (s:A->bool)
                         ==> (p2':A->B) (x:A) IN (t:B->bool))) /\
                   (!(x:A).
                        ~((x:A) IN (s:A->bool))
                        ==> (p2':A->B) (x:A) = (d:B))) /\
                  (!(x:A).
                       (if (x:A) = (a:A)
                        then (p1:B)
                        else (p2:A->B) (x:A)) =
                       (if (x:A) = (a:A)
                        then (p1':B)
                        else (p2':A->B) (x:A)))
                  ==> (p1:B) = (p1':B) /\
                      (!(x:A). (p2:A->B) (x:A) = (p2':A->B) (x:A)) [41]
              proof
                let p1 p1' be B;
                let p2 p2' be A->B;
                (!(x:A).
                     (if (x:A) = (a:A) then (p1:B) else (p2:A->B) (x:A)) =
                     (if (x:A) = (a:A)
                      then (p1':B)
                      else (p2':A->B) (x:A)))
                ==> (!(x:A).
                         ~((x:A) IN (s:A->bool))
                         ==> (p2':A->B) (x:A) = (d:B))
                ==> (!(x:A).
                         (x:A) IN (s:A->bool)
                         ==> (p2':A->B) (x:A) IN (t:B->bool))
                ==> (p1':B) IN (t:B->bool)
                ==> (!(x:A).
                         ~((x:A) IN (s:A->bool))
                         ==> (p2:A->B) (x:A) = (d:B))
                ==> (!(x:A).
                         (x:A) IN (s:A->bool)
                         ==> (p2:A->B) (x:A) IN (t:B->bool))
                ==> (p1:B) IN (t:B->bool)
                ==> (p1:B) = (p1':B) /\
                    (!(x:A). (p2:A->B) (x:A) = (p2':A->B) (x:A)) [42]
                proof
                  assume !(x:A).
                             (if (x:A) = (a:A)
                              then (p1:B)
                              else (p2:A->B) (x:A)) =
                             (if (x:A) = (a:A)
                              then (p1':B)
                              else (p2':A->B) (x:A)) [43];
                  assume !(x:A).
                             ~((x:A) IN (s:A->bool))
                             ==> (p2':A->B) (x:A) = (d:B) [44];
                  assume !(x:A).
                             (x:A) IN (s:A->bool)
                             ==> (p2':A->B) (x:A) IN (t:B->bool) [45];
                  assume (p1':B) IN (t:B->bool) [46];
                  assume !(x:A).
                             ~((x:A) IN (s:A->bool))
                             ==> (p2:A->B) (x:A) = (d:B) [47];
                  assume !(x:A).
                             (x:A) IN (s:A->bool)
                             ==> (p2:A->B) (x:A) IN (t:B->bool) [48];
                  assume (p1:B) IN (t:B->bool) [49];
                  (if (a:A) = (a:A) then (p1:B) else (p2:A->B) (a:A)) =
                  (if (a:A) = (a:A) then (p1':B) else (p2':A->B) (a:A))
                  ==> (p1:B) = (p1':B) [50]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),20,19,18,17,22,49,48,47,46,45,44;
                  (p1:B) = (p1':B) [51]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "a:A")))),20,19,18,17,22,49,48,47,46,45,44,43,50;
                  !(x:A). (p2:A->B) (x:A) = (p2':A->B) (x:A) [52]
                  proof
                    let x be A;
                    (if (x:A) = (a:A) then (p1:B) else (p2:A->B) (x:A)) =
                    (if (x:A) = (a:A)
                     then (p1':B)
                     else (p2':A->B) (x:A))
                    ==> (p2:A->B) (x:A) = (p2':A->B) (x:A) [53]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),20,19,18,17,22,49,48,47,46,45,44;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:A")))),20,19,18,17,22,49,48,47,46,45,44,43,53;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),20,19,18,17,22,49,48,47,46,45,44,43,51,52;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),20,19,18,17,22,42;
              !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
                  ((((p1:B) IN (t:B->bool) /\
                     (!(x:A).
                          (x:A) IN (s:A->bool)
                          ==> (p2:A->B) (x:A) IN (t:B->bool))) /\
                    (!(x:A).
                         ~((x:A) IN (s:A->bool))
                         ==> (p2:A->B) (x:A) = (d:B))) /\
                   ((p1':B) IN (t:B->bool) /\
                    (!(x:A).
                         (x:A) IN (s:A->bool)
                         ==> (p2':A->B) (x:A) IN (t:B->bool))) /\
                   (!(x:A).
                        ~((x:A) IN (s:A->bool))
                        ==> (p2':A->B) (x:A) = (d:B))) /\
                  (!(x:A).
                       (if (x:A) = (a:A)
                        then (p1:B)
                        else (p2:A->B) (x:A)) =
                       (if (x:A) = (a:A)
                        then (p1':B)
                        else (p2':A->B) (x:A)))
                  ==> (p1:B) = (p1':B) /\
                      (!(x:A). (p2:A->B) (x:A) = (p2':A->B) (x:A)) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),20,19,18,17,22,41;
              !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
                  ((((p1:B) IN (t:B->bool) /\
                     (!(x:A).
                          (x:A) IN (s:A->bool)
                          ==> (p2:A->B) (x:A) IN (t:B->bool))) /\
                    (!(x:A).
                         ~((x:A) IN (s:A->bool))
                         ==> (p2:A->B) (x:A) = (d:B))) /\
                   ((p1':B) IN (t:B->bool) /\
                    (!(x:A).
                         (x:A) IN (s:A->bool)
                         ==> (p2':A->B) (x:A) IN (t:B->bool))) /\
                   (!(x:A).
                        ~((x:A) IN (s:A->bool))
                        ==> (p2':A->B) (x:A) = (d:B))) /\
                  (\(x:A).
                       if (x:A) = (a:A)
                       then (p1:B)
                       else (p2:A->B) (x:A)) =
                  (\(x:A).
                       if (x:A) = (a:A)
                       then (p1':B)
                       else (p2':A->B) (x:A))
                  ==> (p1:B) = (p1':B) /\ (p2:A->B) = (p2':A->B) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),20,19,18,17,22,54;
              !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
                  ((?(b:B) (g:A->B).
                        ((((b:B) IN (t:B->bool) /\
                           (!(x:A).
                                (x:A) IN (s:A->bool)
                                ==> (g:A->B) (x:A) IN (t:B->bool))) /\
                          (!(x:A).
                               ~((x:A) IN (s:A->bool))
                               ==> (g:A->B) (x:A) = (d:B))) /\
                         (p1:B) = (b:B)) /\
                        (p2:A->B) = (g:A->B)) /\
                   (?(b:B) (g:A->B).
                        ((((b:B) IN (t:B->bool) /\
                           (!(x:A).
                                (x:A) IN (s:A->bool)
                                ==> (g:A->B) (x:A) IN (t:B->bool))) /\
                          (!(x:A).
                               ~((x:A) IN (s:A->bool))
                               ==> (g:A->B) (x:A) = (d:B))) /\
                         (p1':B) = (b:B)) /\
                        (p2':A->B) = (g:A->B))) /\
                  (\(x:A).
                       if (x:A) = (a:A)
                       then (p1:B)
                       else (p2:A->B) (x:A)) =
                  (\(x:A).
                       if (x:A) = (a:A)
                       then (p1':B)
                       else (p2':A->B) (x:A))
                  ==> (p1:B) = (p1':B) /\ (p2:A->B) = (p2':A->B) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [CONJ_SYM] UNWIND_THM1]),20,19,18,17,22,55;
              !(x:B#(A->B)) (y:B#(A->B)).
                  (x:B#(A->B)) IN
                  {(b:B),(g:A->B) | (b:B) IN (t:B->bool) /\
                                    (g:A->B) IN
                                    {(f:A->B) | (!(x:A).
                                                     (x:A) IN
                                                     (s:A->bool)
                                                     ==> (f:A->B) (x:A) IN
                                                         (t:B->bool)) /\
                                                (!(x:A).
                                                     ~((x:A) IN
                                                       (s:A->bool))
                                                     ==> (f:A->B) (x:A) =
                                                         (d:B))}} /\
                  (y:B#(A->B)) IN
                  {(b:B),(g:A->B) | (b:B) IN (t:B->bool) /\
                                    (g:A->B) IN
                                    {(f:A->B) | (!(x:A).
                                                     (x:A) IN
                                                     (s:A->bool)
                                                     ==> (f:A->B) (x:A) IN
                                                         (t:B->bool)) /\
                                                (!(x:A).
                                                     ~((x:A) IN
                                                       (s:A->bool))
                                                     ==> (f:A->B) (x:A) =
                                                         (d:B))}} /\
                  (\((b:B),(g:A->B)) (x:A).
                       if (x:A) = (a:A) then (b:B) else (g:A->B) (x:A))
                  (x:B#(A->B)) =
                  (\((b:B),(g:A->B)) (x:A).
                       if (x:A) = (a:A) then (b:B) else (g:A->B) (x:A))
                  (y:B#(A->B))
                  ==> (x:B#(A->B)) = (y:B#(A->B)) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ; CONJ_ASSOC]),20,19,18,17,22,56;
              (!(x:B#(A->B)) (y:B#(A->B)).
                   (x:B#(A->B)) IN
                   {(b:B),(g:A->B) | (b:B) IN (t:B->bool) /\
                                     (g:A->B) IN
                                     {(f:A->B) | (!(x:A).
                                                      (x:A) IN
                                                      (s:A->bool)
                                                      ==> (f:A->B)
                                                          (x:A) IN
                                                          (t:B->bool)) /\
                                                 (!(x:A).
                                                      ~((x:A) IN
                                                        (s:A->bool))
                                                      ==> (f:A->B)
                                                          (x:A) =
                                                          (d:B))}} /\
                   (y:B#(A->B)) IN
                   {(b:B),(g:A->B) | (b:B) IN (t:B->bool) /\
                                     (g:A->B) IN
                                     {(f:A->B) | (!(x:A).
                                                      (x:A) IN
                                                      (s:A->bool)
                                                      ==> (f:A->B)
                                                          (x:A) IN
                                                          (t:B->bool)) /\
                                                 (!(x:A).
                                                      ~((x:A) IN
                                                        (s:A->bool))
                                                      ==> (f:A->B)
                                                          (x:A) =
                                                          (d:B))}} /\
                   (\((b:B),(g:A->B)) (x:A).
                        if (x:A) = (a:A) then (b:B) else (g:A->B) (x:A))
                   (x:B#(A->B)) =
                   (\((b:B),(g:A->B)) (x:A).
                        if (x:A) = (a:A) then (b:B) else (g:A->B) (x:A))
                   (y:B#(A->B))
                   ==> (x:B#(A->B)) = (y:B#(A->B))) /\
              {(b:B),(g:A->B) | (b:B) IN (t:B->bool) /\
                                (g:A->B) IN
                                {(f:A->B) | (!(x:A).
                                                 (x:A) IN (s:A->bool)
                                                 ==> (f:A->B) (x:A) IN
                                                     (t:B->bool)) /\
                                            (!(x:A).
                                                 ~((x:A) IN
                                                   (s:A->bool))
                                                 ==> (f:A->B) (x:A) =
                                                     (d:B))}} HAS_SIZE
              (n:num) EXP (SUC:num->num) (m:num) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [EXP; HAS_SIZE_PRODUCT]),20,19,18,17,22,57;
              (IMAGE:(B#(A->B)->A->B)->(B#(A->B)->bool)->(A->B)->bool)
              (\((b:B),(g:A->B)) (x:A).
                   if (x:A) = (a:A) then (b:B) else (g:A->B) (x:A))
              {(b:B),(g:A->B) | (b:B) IN (t:B->bool) /\
                                (g:A->B) IN
                                {(f:A->B) | (!(x:A).
                                                 (x:A) IN (s:A->bool)
                                                 ==> (f:A->B) (x:A) IN
                                                     (t:B->bool)) /\
                                            (!(x:A).
                                                 ~((x:A) IN
                                                   (s:A->bool))
                                                 ==> (f:A->B) (x:A) =
                                                     (d:B))}} HAS_SIZE
              (n:num) EXP (SUC:num->num) (m:num) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),20,19,18,17,22,58;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{f:A->B | (!x. x IN a INSERT s ==> f x IN t) /\\\n              (!x. ~(x IN a INSERT s) ==> (f x = d))} =\n    IMAGE (\\(b,g) x. if x = a then b else g(x))\n          {b,g | b IN t /\\\n                 g IN {f | (!x. x IN s ==> f x IN t) /\\\n                           (!x. ~(x IN s) ==> (f x = d))}}")
  SUBST1_TAC),20,19,18,17,22,40,59;
            ((s:A->bool) HAS_SIZE (m:num) /\
             (t:B->bool) HAS_SIZE (n:num)
             ==> {(f:A->B) | (!(x:A).
                                  (x:A) IN (s:A->bool)
                                  ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                             (!(x:A).
                                  ~((x:A) IN (s:A->bool))
                                  ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
                 (n:num) EXP (m:num))
            ==> {(f:A->B) | (!(x:A).
                                 (x:A) IN (s0:A->bool)
                                 ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                            (!(x:A).
                                 ~((x:A) IN (s0:A->bool))
                                 ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
                (n:num) EXP (SUC:num->num) (m:num) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),20,19,18,17,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "s:A->bool")))),14,20,19,18,17,60;
        qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),14,16;
        !(s:A->bool) (a:A) (t':A->bool).
            ((t':A->bool) HAS_SIZE (m:num) /\
             ~((a:A) IN (t':A->bool)) /\
             (s:A->bool) = (a:A) INSERT (t':A->bool)) /\
            (t:B->bool) HAS_SIZE (n:num)
            ==> {(f:A->B) | (!(x:A).
                                 (x:A) IN (s:A->bool)
                                 ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                            (!(x:A).
                                 ~((x:A) IN (s:A->bool))
                                 ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
                (n:num) EXP (SUC:num->num) (m:num) [61]
          by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "s0:A->bool"; parse_term "a:A"; parse_term "s:A->bool"]),14,15;
        !(s:A->bool).
            (?(a:A) (t:A->bool).
                 (t:A->bool) HAS_SIZE (m:num) /\
                 ~((a:A) IN (t:A->bool)) /\
                 (s:A->bool) = (a:A) INSERT (t:A->bool)) /\
            (t:B->bool) HAS_SIZE (n:num)
            ==> {(f:A->B) | (!(x:A).
                                 (x:A) IN (s:A->bool)
                                 ==> (f:A->B) (x:A) IN (t:B->bool)) /\
                            (!(x:A).
                                 ~((x:A) IN (s:A->bool))
                                 ==> (f:A->B) (x:A) = (d:B))} HAS_SIZE
                (n:num) EXP (SUC:num->num) (m:num) [62]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM; LEFT_AND_EXISTS_THM]),14,61;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [HAS_SIZE_CLAUSES]),14,62;
    qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),12,13;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let CARD_FUNSPACE = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t
         ==> (CARD {f:A->B | (!x. x IN s ==> f(x) IN t) /\
                             (!x. ~(x IN s) ==> (f x = d))} =
             (CARD t) EXP (CARD s))`,
  ("@binding:sets.ml:3372:4:CARD_FUNSPACE:0", {miz|parameter d be B;
!(s:A->bool) t. (FINITE s /\ FINITE t
==> CARD
    {f | (forall x. x IN s ==> f x IN t) /\
         (forall x. ~(x IN s) ==> f x = d)} =
    CARD t EXP CARD s) by MESON_TAC [HAS_SIZE_FUNSPACE; HAS_SIZE];
|miz}));;

let FINITE_FUNSPACE = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t
         ==> FINITE {f:A->B | (!x. x IN s ==> f(x) IN t) /\
                              (!x. ~(x IN s) ==> (f x = d))}`,
  ("@binding:sets.ml:3379:4:FINITE_FUNSPACE:0", {miz|parameter d be B;
!(s:A->bool) t. (FINITE s /\ FINITE t
==> FINITE
    {f | (forall x. x IN s ==> f x IN t) /\
         (forall x. ~(x IN s) ==> f x = d)}) by MESON_TAC [HAS_SIZE_FUNSPACE; HAS_SIZE];
|miz}));;

let HAS_SIZE_FUNSPACE_UNIV = Miz3_inline.prove
 (`!m n. (:A) HAS_SIZE m /\ (:B) HAS_SIZE n ==> (:A->B) HAS_SIZE (n EXP m)`,
  ("@binding:sets.ml:3385:4:HAS_SIZE_FUNSPACE_UNIV:0", {miz|!m n. ((:A) HAS_SIZE m /\ (:B) HAS_SIZE n ==> (:A->B) HAS_SIZE n EXP m)
proof
  let m n be num;
qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP HAS_SIZE_FUNSPACE)) THEN REWRITE_TAC [IN_UNIV; UNIV_GSPEC]);
|miz}));;

let CARD_FUNSPACE_UNIV = Miz3_inline.prove
 (`FINITE(:A) /\ FINITE(:B) ==> CARD(:A->B) = CARD(:B) EXP CARD(:A)`,
  ("@binding:sets.ml:3391:4:CARD_FUNSPACE_UNIV:0", {miz|FINITE (:A) /\ FINITE (:B) ==> CARD (:A->B) = CARD (:B) EXP CARD (:A) by MESON_TAC [HAS_SIZE_FUNSPACE_UNIV; HAS_SIZE];
|miz}));;

let FINITE_FUNSPACE_UNIV = Miz3_inline.prove
 (`FINITE(:A) /\ FINITE(:B) ==> FINITE(:A->B)`,
  ("@binding:sets.ml:3395:4:FINITE_FUNSPACE_UNIV:0", {miz|FINITE (:A) /\ FINITE (:B) ==> FINITE (:A->B) by MESON_TAC [HAS_SIZE_FUNSPACE_UNIV; HAS_SIZE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cardinality of type bool.                                                 *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_BOOL = Miz3_inline.prove
 (`(:bool) HAS_SIZE 2`,
  ("@binding:sets.ml:3403:4:HAS_SIZE_BOOL:0", {miz|(:bool) HAS_SIZE 2
proof
  (:bool) = {false, true} [first] by (REWRITE_TAC [EXTENSION; IN_UNIV; IN_INSERT] THEN CONV_TAC TAUT);
  {false, true} HAS_SIZE 2 [second] by SIMP_TAC
    [HAS_SIZE;
    CARD_CLAUSES;
    FINITE_INSERT;
    FINITE_EMPTY;
    ARITH;
    IN_SING;
    NOT_IN_EMPTY];
qed by SUBGOAL_THEN (parse_term "(:bool) = {F,T}") SUBST1_TAC, first, second;
|miz}));;

let CARD_BOOL = Miz3_inline.prove
 (`CARD(:bool) = 2`,
  ("@binding:sets.ml:3410:4:CARD_BOOL:0", {miz|CARD (:bool) = 2 by MESON_TAC [HAS_SIZE_BOOL; HAS_SIZE];
|miz}));;

let FINITE_BOOL = Miz3_inline.prove
 (`FINITE(:bool)`,
  ("@binding:sets.ml:3414:4:FINITE_BOOL:0", {miz|FINITE (:bool) by MESON_TAC [HAS_SIZE_BOOL; HAS_SIZE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence cardinality of powerset.                                            *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_POWERSET = Miz3_inline.prove
 (`!(s:A->bool) n. s HAS_SIZE n ==> {t | t SUBSET s} HAS_SIZE (2 EXP n)`,
  ("@binding:sets.ml:3422:4:HAS_SIZE_POWERSET:0", {miz|!(s:A->bool) n. (s HAS_SIZE n ==> {t | t SUBSET s} HAS_SIZE 2 EXP n)
proof
  let s be A->bool;
  let n be num;
  assume s HAS_SIZE n [hyp];
  {t | t SUBSET s} =
  {f | (forall x. x IN s ==> f x IN (:bool)) /\
       (forall x. ~(x IN s) ==> (f x <=> false))} [first] by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_UNIV; SUBSET; IN; CONTRAPOS_THM];
  {f | (forall x. x IN s ==> f x IN (:bool)) /\
       (forall x. ~(x IN s) ==> (f x <=> false))} HAS_SIZE
  2 EXP n [second]
  proof
    ~(true <=> false) /\ (:bool) = {true, false} [sufficient4] by (REWRITE_TAC [EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC TAUT), hyp;
    exists a a'. ~(a <=> a') /\ (:bool) = {a, a'} [sufficient3] by MAP_EVERY EXISTS_TAC [`T`; `F`], hyp, sufficient4;
    (:bool) HAS_SIZE 2 [sufficient2] by CONV_TAC HAS_SIZE_CONV, hyp, sufficient3;
    s HAS_SIZE n /\ (:bool) HAS_SIZE 2 [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
  qed by MATCH_MP_TAC HAS_SIZE_FUNSPACE, sufficient;
qed by SUBGOAL_THEN
  `{t | t SUBSET s} =
    {f | (!x:A. x IN s ==> f(x) IN UNIV) /\ (!x. ~(x IN s) ==> (f x = F))}`
  SUBST1_TAC, hyp, first, second;
|miz}));;

let CARD_POWERSET = Miz3_inline.prove
 (`!s:A->bool. FINITE s ==> (CARD {t | t SUBSET s} = 2 EXP (CARD s))`,
  ("@binding:sets.ml:3434:4:CARD_POWERSET:0", {miz|!(s:A->bool). (FINITE s ==> CARD {t | t SUBSET s} = 2 EXP CARD s) by MESON_TAC [HAS_SIZE_POWERSET; HAS_SIZE];
|miz}));;

let FINITE_POWERSET = Miz3_inline.prove
 (`!s:A->bool. FINITE s ==> FINITE {t | t SUBSET s}`,
  ("@binding:sets.ml:3438:4:FINITE_POWERSET:0", {miz|!(s:A->bool). (FINITE s ==> FINITE {t | t SUBSET s}) by MESON_TAC [HAS_SIZE_POWERSET; HAS_SIZE];
|miz}));;

let FINITE_POWERSET_EQ = Miz3_inline.prove
 (`!s:A->bool. FINITE {t | t SUBSET s} <=> FINITE s`,
  ("@binding:sets.ml:3442:4:FINITE_POWERSET_EQ:0", {miz|!(s:A->bool). (FINITE {t | t SUBSET s} <=> FINITE s)
proof
  let s be A->bool;
  FINITE {t | t SUBSET s} ==> FINITE s [forward]
  proof
    assume FINITE {t | t SUBSET s} [hyp];
    FINITE (IMAGE (\x. {x}) s) [first]
    proof
      IMAGE (\x. {x}) s SUBSET {t | t SUBSET s} [sufficient] by SIMP_TAC [SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_SING];
    qed by FIRST_X_ASSUM
      ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET))), hyp, sufficient;
    FINITE (IMAGE (\x. {x}) s) ==> FINITE s [second]
    proof
      forall x y. x IN s /\ y IN s /\ (\x. {x}) x = (\x. {x}) y ==> x = y [sufficient3] by SET_TAC [], hyp;
      FINITE (IMAGE (\x. {x}) s) <=> FINITE s [sufficient2] by MATCH_MP_TAC FINITE_IMAGE_INJ_EQ, sufficient3;
    qed by MATCH_MP_TAC EQ_IMP, sufficient2;
  qed by SUBGOAL_THEN `FINITE(IMAGE (\x:A. {x}) s)` MP_TAC, hyp, first, second;
  FINITE s ==> FINITE {t | t SUBSET s} [backward] by REWRITE_TAC [FINITE_POWERSET];
qed by EQ_TAC, forward, backward;
|miz}));;

let FINITE_RESTRICTED_SUBSETS = Miz3_inline.prove
 (`!P s:A->bool. FINITE s ==> FINITE {t | t SUBSET s /\ P t}`,
  ("@binding:sets.ml:3452:4:FINITE_RESTRICTED_SUBSETS:0", {miz|!(P:(A->bool)->bool) s. (FINITE s ==> FINITE {t | t SUBSET s /\ P t})
proof
  let P be (A->bool)->bool;
  let s be A->bool;
  assume FINITE s [hyp];
  exists t. FINITE t /\ {t | t SUBSET s /\ P t} SUBSET t [sufficient]
  proof
    take {t | t SUBSET s};
  qed by (ASM_SIMP_TAC [FINITE_POWERSET] THEN SET_TAC []), hyp;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let FINITE_UNIONS = Miz3_inline.prove
 (`!s:(A->bool)->bool.
        FINITE(UNIONS s) <=> FINITE s /\ (!t. t IN s ==> FINITE t)`,
  ("@binding:sets.ml:3458:4:FINITE_UNIONS:0", {miz|!(s:(A->bool)->bool). (FINITE (UNIONS s) <=> FINITE s /\ (forall t. t IN s ==> FINITE t))
proof
  let s be (A->bool)->bool;
  cases;
  suppose FINITE s [case_hyp];
  qed by ASM_SIMP_TAC [FINITE_FINITE_UNIONS], case_hyp;
  suppose ~FINITE s [case_hyp2];
    s SUBSET {t | t SUBSET UNIONS s} [sufficient5] by SET_TAC [];
    FINITE {t | t SUBSET UNIONS s} ==> FINITE s [sufficient4] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient5;
    ~FINITE s ==> FINITE {t | t SUBSET UNIONS s} ==> false [sufficient3] by REWRITE_TAC [CONTRAPOS_THM], sufficient4;
    FINITE {t | t SUBSET UNIONS s} ==> false [sufficient2] by MATCH_MP_TAC, sufficient3, case_hyp2;
    ~FINITE (UNIONS s) [sufficient] by DISCH_THEN ((o) MP_TAC (MATCH_MP FINITE_POWERSET)), case_hyp2, sufficient2;
  qed by ASM_SIMP_TAC [FINITE_FINITE_UNIONS], case_hyp2, sufficient;
end;
|miz}));;

let FINITE_CARD_LE_UNIONS = Miz3_inline.prove
 (`!s (t:A->B->bool) m n.
        (!x. x IN s ==> FINITE(t x) /\ CARD(t x) <= n) /\
        FINITE s /\ CARD s <= m
        ==> FINITE(UNIONS {t x | x IN s}) /\
            CARD(UNIONS {t x | x IN s}) <= m * n`,
  ("@binding:sets.ml:3467:4:FINITE_CARD_LE_UNIONS:0", {miz|!(s:A->bool) (t:A->B->bool) (m:num) (n:num).
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (FINITE:(B->bool)->bool) ((t:A->B->bool) (x:A)) /\
             (CARD:(B->bool)->num) ((t:A->B->bool) (x:A)) <= (n:num)) /\
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (CARD:(A->bool)->num) (s:A->bool) <= (m:num)
    ==> (FINITE:(B->bool)->bool)
        ((UNIONS:((B->bool)->bool)->B->bool)
        {(t:A->B->bool) (x:A) | (x:A) IN (s:A->bool)}) /\
        (CARD:(B->bool)->num)
        ((UNIONS:((B->bool)->bool)->B->bool)
        {(t:A->B->bool) (x:A) | (x:A) IN (s:A->bool)}) <=
        (m:num) * (n:num) [1]
proof
  !(m:num) (n:num) (s:A->bool) (t:A->B->bool).
      (CARD:(A->bool)->num) (s:A->bool) <= (m:num)
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (FINITE:(B->bool)->bool) ((t:A->B->bool) (x:A)) /\
                   (CARD:(B->bool)->num) ((t:A->B->bool) (x:A)) <=
                   (n:num))
      ==> (FINITE:(B->bool)->bool)
          ((UNIONS:((B->bool)->bool)->B->bool)
          {(t:A->B->bool) (x:A) | (x:A) IN (s:A->bool)}) [2]
  proof
    let m n be num;
    let s be A->bool;
    let t be A->B->bool;
    assume (CARD:(A->bool)->num) (s:A->bool) <= (m:num) [3];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [4];
    assume !(x:A).
               (x:A) IN (s:A->bool)
               ==> (FINITE:(B->bool)->bool) ((t:A->B->bool) (x:A)) /\
                   (CARD:(B->bool)->num) ((t:A->B->bool) (x:A)) <=
                   (n:num) [5];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [FINITE_UNIONS; FORALL_IN_GSPEC; FINITE_IMAGE; SIMPLE_IMAGE]),5,4,3;
  !(s:A->bool) (t:A->B->bool) (m:num) (n:num).
      (CARD:(A->bool)->num) (s:A->bool) <= (m:num)
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (FINITE:(B->bool)->bool) ((t:A->B->bool) (x:A)) /\
                   (CARD:(B->bool)->num) ((t:A->B->bool) (x:A)) <=
                   (n:num))
      ==> (CARD:(B->bool)->num)
          ((UNIONS:((B->bool)->bool)->B->bool)
          {(t:A->B->bool) (x:A) | (x:A) IN (s:A->bool)}) <=
          (m:num) * (n:num) [6]
  proof
    let s be A->bool;
    let t be A->B->bool;
    let m n be num;
    assume (CARD:(A->bool)->num) (s:A->bool) <= (m:num) [7];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [8];
    assume !(x:A).
               (x:A) IN (s:A->bool)
               ==> (FINITE:(B->bool)->bool) ((t:A->B->bool) (x:A)) /\
                   (CARD:(B->bool)->num) ((t:A->B->bool) (x:A)) <=
                   (n:num) [9];
    (s:A->bool) HAS_SIZE (CARD:(A->bool)->num) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (FINITE:(B->bool)->bool) ((t:A->B->bool) (x:A)) /\
             (CARD:(B->bool)->num) ((t:A->B->bool) (x:A)) <= (n:num)) [10]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [HAS_SIZE]),9,8,7;
    (CARD:(B->bool)->num)
    ((UNIONS:((B->bool)->bool)->B->bool)
    {(t:A->B->bool) (x:A) | (x:A) IN (s:A->bool)}) <=
    (CARD:(A->bool)->num) (s:A->bool) * (n:num) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CARD_UNIONS_LE),9,8,7,10;
    (CARD:(B->bool)->num)
    ((UNIONS:((B->bool)->bool)->B->bool)
    ((IMAGE:(A->B->bool)->(A->bool)->(B->bool)->bool) (t:A->B->bool)
    (s:A->bool))) <=
    (CARD:(A->bool)->num) (s:A->bool) * (n:num) /\
    (CARD:(A->bool)->num) (s:A->bool) * (n:num) <= (m:num) * (n:num) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM SIMPLE_IMAGE; LE_MULT_RCANCEL]),9,8,7,11;
    (CARD:(B->bool)->num)
    ((UNIONS:((B->bool)->bool)->B->bool)
    ((IMAGE:(A->B->bool)->(A->bool)->(B->bool)->bool) (t:A->B->bool)
    (s:A->bool))) <=
    (m:num) * (n:num) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "CARD(s:A->bool) * n")),9,8,7,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_UNIONS; FORALL_IN_GSPEC; FINITE_IMAGE; SIMPLE_IMAGE]),9,8,7,13;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,6;
|miz}));;

let POWERSET_CLAUSES = Miz3_inline.prove
 (`{s:A->bool | s SUBSET {}} = {{}} /\
   (!a:A t. {s | s SUBSET (a INSERT t)} =
            {s | s SUBSET t} UNION IMAGE (\s. a INSERT s) {s | s SUBSET t})`,
  ("@binding:sets.ml:3479:4:POWERSET_CLAUSES:0", {miz|{(s :A->bool) | (s :A->bool) SUBSET {}} = {{}} /\
(forall a t.
     {(s :A->bool) | (s :A->bool) SUBSET a INSERT t} =
     {(s :A->bool) | (s :A->bool) SUBSET t} UNION
     IMAGE (\(s :A->bool). a INSERT (s :A->bool))
     {(s :A->bool) | (s :A->bool) SUBSET t})
proof
  forall a t.
      {(s :A->bool) | (s :A->bool) DELETE a SUBSET t} =
      {(s :A->bool) | (s :A->bool) SUBSET t} UNION
      IMAGE (\(s :A->bool). a INSERT (s :A->bool))
      {(s :A->bool) | (s :A->bool) SUBSET t} [sufficient]
  proof
    let a be A;
    let t be A->bool;
    {s | s DELETE a SUBSET t} SUBSET
    {s | s SUBSET t} UNION IMAGE (\s. a INSERT s) {s | s SUBSET t} /\
    {s | s SUBSET t} UNION IMAGE (\s. a INSERT s) {s | s SUBSET t} SUBSET
    {s | s DELETE a SUBSET t} [sufficient2]
    proof
      {s | s DELETE a SUBSET t} SUBSET
      {s | s SUBSET t} UNION IMAGE (\s. a INSERT s) {s | s SUBSET t} /\
      {s | s SUBSET t} SUBSET {s | s DELETE a SUBSET t} /\
      IMAGE (\s. a INSERT s) {s | s SUBSET t} SUBSET
      {s | s DELETE a SUBSET t} [sufficient3]
      proof
        (forall x.
             x IN {s | s DELETE a SUBSET t}
             ==> x IN
                 {s | s SUBSET t} UNION IMAGE (\s. a INSERT s) {s | s SUBSET t}) /\
        (forall x. x IN {s | s SUBSET t} ==> x IN {s | s DELETE a SUBSET t}) /\
        (forall x.
             x IN IMAGE (\s. a INSERT s) {s | s SUBSET t}
             ==> x IN {s | s DELETE a SUBSET t}) [sufficient4]
        proof
          (forall s.
               s DELETE a SUBSET t
               ==> s IN
                   {s | s SUBSET t} UNION IMAGE (\s. a INSERT s) {s | s SUBSET t}) /\
          (forall s. s SUBSET t ==> s IN {s | s DELETE a SUBSET t}) /\
          (forall s. s SUBSET t ==> a INSERT s IN {s | s DELETE a SUBSET t}) [sufficient5]
          proof
            (forall s.
                 s DELETE a SUBSET t
                 ==> s SUBSET t \/ (exists x. s = a INSERT x /\ x SUBSET t)) /\
            (forall s. s SUBSET t ==> s DELETE a SUBSET t) /\
            (forall s. s SUBSET t ==> (a INSERT s) DELETE a SUBSET t) [sufficient6]
            proof
              thus forall s.
                  s DELETE a SUBSET t
                  ==> s SUBSET t \/ (exists x. s = a INSERT x /\ x SUBSET t)
              proof
                let s be A->bool;
                cases;
                suppose a IN s [case_hyp];
                  assume s DELETE a SUBSET t [hyp];
                  exists x. s = a INSERT x /\ x SUBSET t [sufficient7]
                  proof
                    take s DELETE a;
                  qed by ASM SET_TAC [], case_hyp, hyp;
                qed by DISJ2_TAC, case_hyp, hyp, sufficient7;
                suppose ~(a IN s) [case_hyp2];
                qed by ASM SET_TAC [], case_hyp2;
              end;
              thus (forall s. s SUBSET t ==> s DELETE a SUBSET t) /\
              (forall s. s SUBSET t ==> (a INSERT s) DELETE a SUBSET t) by SET_TAC [];
            end;
          qed by REWRITE_TAC [IN_ELIM_THM; IN_UNION; IN_IMAGE], sufficient6;
        qed by REWRITE_TAC [FORALL_IN_IMAGE; FORALL_IN_GSPEC], sufficient5;
      qed by ONCE_REWRITE_TAC [SUBSET], sufficient4;
    qed by REWRITE_TAC [UNION_SUBSET], sufficient3;
  qed by MATCH_MP_TAC SUBSET_ANTISYM, sufficient2;
qed by REWRITE_TAC [SUBSET_INSERT_DELETE; SUBSET_EMPTY; SING_GSPEC], sufficient;
|miz}));;

let FINITE_IMAGE_INFINITE = Miz3_inline.prove
 (`!f:A->B s.
        INFINITE s /\ FINITE(IMAGE f s)
        ==> ?a. a IN s /\ INFINITE {x | x IN s /\ f x = f a}`,
  ("@binding:sets.ml:3495:4:FINITE_IMAGE_INFINITE:0", {miz|!(f:A->B) s. (INFINITE s /\ FINITE (IMAGE f s)
==> (exists a. a IN s /\ INFINITE {x | x IN s /\ f x = f a}))
proof
  let f be A->B;
  let s be A->bool;
  FINITE (IMAGE f s)
  ==> INFINITE s
  ==> (exists a. a IN s /\ INFINITE {x | x IN s /\ f x = f a}) [sufficient]
  proof
    assume FINITE (IMAGE f s) [hyp];
    ~(exists a. a IN s /\ INFINITE {x | x IN s /\ f x = f a})
    ==> ~INFINITE s [sufficient2]
    proof
      (forall a. a IN s ==> FINITE {x | x IN s /\ f x = f a}) ==> FINITE s [sufficient3]
      proof
        assume forall a. a IN s ==> FINITE {x | x IN s /\ f x = f a} [hyp2];
        s = UNIONS {{x | x IN s /\ f x = y} | y | y IN IMAGE f s} [first] by (REWRITE_TAC [UNIONS_GSPEC] THEN SET_TAC []), hyp, hyp2;
        FINITE (UNIONS {{x | x IN s /\ f x = y} | y | y IN IMAGE f s}) [second] by ASM_SIMP_TAC [FINITE_UNIONS; SIMPLE_IMAGE; FINITE_IMAGE; FORALL_IN_IMAGE], hyp, hyp2;
      qed by SUBGOAL_THEN
        `s = UNIONS {{x | x IN s /\ (f:A->B) x = y} |y| y IN IMAGE f s}`
        SUBST1_TAC, hyp, hyp2, first, second;
    qed by REWRITE_TAC
      [NOT_EXISTS_THM; INFINITE; TAUT `~(p /\ q) <=> p ==> ~q`], sufficient3;
  qed by GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM], hyp, sufficient2;
qed by REWRITE_TAC [IMP_CONJ_ALT], sufficient;
|miz}));;

let FINITE_RESTRICTED_POWERSET = Miz3_inline.prove
 (`!(s:A->bool) n.
        FINITE {t | t SUBSET s /\ t HAS_SIZE n} <=>
        FINITE s \/ n = 0`,
  ("@binding:sets.ml:3507:4:FINITE_RESTRICTED_POWERSET:0", {miz|!(s:A->bool) n. (FINITE {t | t SUBSET s /\ t HAS_SIZE n} <=> FINITE s \/ n = 0)
proof
  let s be A->bool;
  let n be num;
  cases;
  suppose n = 0 [case_hyp];
    FINITE {(t :A->bool) | (t :A->bool) = {}} [sufficient2] by REWRITE_TAC [SING_GSPEC; FINITE_SING];
    FINITE {t | t SUBSET s /\ t HAS_SIZE 0} [sufficient] by REWRITE_TAC
      [HAS_SIZE_0; SET_RULE `t SUBSET s /\ t = {} <=> t = {}`], sufficient2;
  qed by ASM_REWRITE_TAC [], case_hyp, sufficient;
  suppose ~(n = 0) [case_hyp2];
    FINITE {t | t SUBSET s /\ t HAS_SIZE n} <=> FINITE s [sufficient3]
    proof
      cases;
      suppose FINITE s [case_hyp3];
        FINITE {t | t IN {y | y SUBSET s} /\ t HAS_SIZE n} [sufficient5] by ASM_SIMP_TAC [FINITE_RESTRICT; FINITE_POWERSET], case_hyp3;
        FINITE {t | t SUBSET s /\ t HAS_SIZE n} [sufficient4] by ONCE_REWRITE_TAC
          [SET_RULE `{x | P x /\ Q x} = {x | x IN {y | P y} /\ Q x}`], sufficient5;
      qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp3, sufficient4;
      suppose ~FINITE s [case_hyp4];
        ~FINITE {t | t SUBSET s /\ t HAS_SIZE n} [sufficient6]
        proof
          now [sufficient7]
            assume FINITE {t | t SUBSET s /\ t HAS_SIZE n} [hyp];
            thus false
            proof
              FINITE s [first]
              proof
                exists t. FINITE t /\ s SUBSET t [sufficient8]
                proof
                  take UNIONS {t | t SUBSET s /\ t HAS_SIZE n};
                  thus FINITE (UNIONS {t | t SUBSET s /\ t HAS_SIZE n}) by (ASM_SIMP_TAC [FINITE_UNIONS; FORALL_IN_GSPEC] THEN SIMP_TAC [HAS_SIZE]), case_hyp2, case_hyp4, hyp;
                  thus s SUBSET UNIONS {t | t SUBSET s /\ t HAS_SIZE n}
                  proof
                    forall x. x IN s ==> x IN UNIONS {t | t SUBSET s /\ t HAS_SIZE n} [sufficient9]
                    proof
                      let x be A;
                      assume x IN s [hyp2];
                      {x} SUBSET s /\
                      FINITE {x} /\
                      CARD {x} <= n /\
                      (FINITE s ==> n <= CARD s) [sufficient12] by (ASM_REWRITE_TAC [SING_SUBSET; FINITE_SING; CARD_SING] THEN ASM_SIMP_TAC [LE_1]), case_hyp2, case_hyp4, hyp, hyp2;
                      exists t. {x} SUBSET t /\ t SUBSET s /\ t HAS_SIZE n [sufficient11] by MATCH_MP_TAC CHOOSE_SUBSET_BETWEEN, sufficient12;
                      exists t. (t SUBSET s /\ t HAS_SIZE n) /\ x IN t [sufficient10] by ONCE_REWRITE_TAC
                        [SET_RULE `P /\ x IN t <=> {x} SUBSET t /\ P`], sufficient11;
                    qed by REWRITE_TAC [UNIONS_GSPEC; IN_ELIM_THM], sufficient10;
                  qed by GEN_REWRITE_TAC I [SUBSET], case_hyp2, case_hyp4, hyp, sufficient9;
                end;
              qed by MATCH_MP_TAC FINITE_SUBSET, sufficient8;
              FINITE s ==> false [second] by ASM_REWRITE_TAC [], case_hyp4;
            qed by SUBGOAL_THEN `FINITE(s:A->bool)` MP_TAC, case_hyp2, case_hyp4, hyp, first, second;
          end;
        qed by DISCH_TAC, case_hyp2, case_hyp4, sufficient7;
      qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, sufficient6;
    end;
  qed by ASM_REWRITE_TAC [], case_hyp2, sufficient3;
end;
|miz}));;

let FINITE_RESTRICTED_FUNSPACE = Miz3_inline.prove
 (`!s:A->bool t:B->bool k.
        FINITE s /\ FINITE t
        ==> FINITE {f | IMAGE f s SUBSET t /\ {x | ~(f x = k x)} SUBSET s}`,
  ("@binding:sets.ml:3531:4:FINITE_RESTRICTED_FUNSPACE:0", {miz|!(s:A->bool) (t:B->bool) k. (FINITE s /\ FINITE t
==> FINITE {f | IMAGE f s SUBSET t /\ {x | ~(f x = k x)} SUBSET s})
proof
  let s be A->bool;
  let t be B->bool;
  let k be A->B;
  assume FINITE s /\ FINITE t [hyp];
  exists t'.
      FINITE t' /\
      {f | IMAGE f s SUBSET t /\ {x | ~(f x = k x)} SUBSET s} SUBSET t' [sufficient]
  proof
    take IMAGE (\u x. if exists y. x,y IN u then @y. x,y IN u else k x)
    {u | u SUBSET s CROSS t};
    {f | IMAGE f s SUBSET t /\ {x | ~(f x = k x)} SUBSET s} SUBSET
    IMAGE (\u x. if exists y. x,y IN u then @y. x,y IN u else k x)
    {u | u SUBSET s CROSS t} [sufficient2]
    proof
      forall x.
          x IN {f | IMAGE f s SUBSET t /\ {x | ~(f x = k x)} SUBSET s}
          ==> x IN
              IMAGE (\u x. if exists y. x,y IN u then @y. x,y IN u else k x)
              {u | u SUBSET s CROSS t} [sufficient3]
      proof
        forall f.
            IMAGE f s SUBSET t /\ {x | ~(f x = k x)} SUBSET s
            ==> f IN
                IMAGE (\u x. if exists y. x,y IN u then @y. x,y IN u else k x)
                {u | u SUBSET s CROSS t} [sufficient4]
        proof
          let f be A->B;
          assume IMAGE f s SUBSET t /\ {x | ~(f x = k x)} SUBSET s [hyp2];
          exists x.
              f = (\x'. if exists y. x',y IN x then @y. x',y IN x else k x') /\
              x SUBSET s CROSS t [sufficient5]
          proof
            take IMAGE (\x. x,f x) {x | ~(f x = k x)};
            thus f =
            (\x.
                 if exists y. x,y IN IMAGE (\x. x,f x) {x | ~(f x = k x)}
                 then @y. x,y IN IMAGE (\x. x,f x) {x | ~(f x = k x)}
                 else k x)
            proof
              forall x.
                  f x =
                  (if exists y. x,y IN IMAGE (\x. x,f x) {x | ~(f x = k x)}
                   then @y. x,y IN IMAGE (\x. x,f x) {x | ~(f x = k x)}
                   else k x) [sufficient6]
              proof
                let x be A;
                f x =
                (if exists y x'. (x = x' /\ y = f x') /\ ~(f x' = k x')
                 then @y. exists x'. (x = x' /\ y = f x') /\ ~(f x' = k x')
                 else k x) [sufficient7]
                proof
                  f x = (if ~(f x = k x) then @y. y = f x /\ ~(f x = k x) else k x) [sufficient8]
                  proof
                    cases;
                    suppose f x = k x [case_hyp];
                    qed by ASM_REWRITE_TAC [], case_hyp;
                    suppose ~(f x = k x) [case_hyp2];
                    qed by ASM_REWRITE_TAC [], case_hyp2;
                  end;
                qed by REWRITE_TAC [GSYM CONJ_ASSOC; UNWIND_THM1; UNWIND_THM2], sufficient8;
              qed by REWRITE_TAC [IN_IMAGE; IN_ELIM_THM; PAIR_EQ], sufficient7;
            qed by REWRITE_TAC [FUN_EQ_THM], sufficient6;
            thus IMAGE (\x. x,f x) {x | ~(f x = k x)} SUBSET s CROSS t by (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_CROSS] THEN ASM SET_TAC []), hyp, hyp2;
          end;
        qed by REWRITE_TAC [IN_IMAGE; IN_ELIM_THM], sufficient5;
      qed by REWRITE_TAC [FORALL_IN_GSPEC], sufficient4;
    qed by GEN_REWRITE_TAC I [SUBSET], hyp, sufficient3;
  qed by ASM_SIMP_TAC [FINITE_POWERSET; FINITE_CROSS; FINITE_IMAGE], hyp, sufficient2;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Set of numbers is infinite.                                               *)
(* ------------------------------------------------------------------------- *)

let NUMSEG_CLAUSES_LT = Miz3_inline.prove
 (`{i | i < 0} = {} /\
   (!k. {i | i < SUC k} = k INSERT {i | i < k})`,
  ("@binding:sets.ml:3557:4:NUMSEG_CLAUSES_LT:0", {miz|{i | i < 0} = {} /\ (forall k. {i | i < SUC k} = k INSERT {i | i < k}) by (REWRITE_TAC [LT] THEN SET_TAC []);
|miz}));;

let HAS_SIZE_NUMSEG_LT = Miz3_inline.prove
 (`!n. {m | m < n} HAS_SIZE n`,
  ("@binding:sets.ml:3562:4:HAS_SIZE_NUMSEG_LT:0", {miz|forall n. {m | m < n} HAS_SIZE n
proof
  forall n. FINITE {m | m < n} /\ CARD {m | m < n} = n [sufficient]
  proof
    FINITE {m | m < 0} /\ CARD {m | m < 0} = 0 [base] by ASM_SIMP_TAC
      [NUMSEG_CLAUSES_LT;
      FINITE_EMPTY;
      CARD_CLAUSES;
      FINITE_INSERT;
      IN_ELIM_THM;
      LT_REFL];
    now [step]
      let n be num;
      assume FINITE {m | m < n} /\ CARD {m | m < n} = n [hyp];
      thus FINITE {m | m < SUC n} /\ CARD {m | m < SUC n} = SUC n by ASM_SIMP_TAC
        [NUMSEG_CLAUSES_LT;
        FINITE_EMPTY;
        CARD_CLAUSES;
        FINITE_INSERT;
        IN_ELIM_THM;
        LT_REFL], hyp;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [HAS_SIZE], sufficient;
|miz}));;

let CARD_NUMSEG_LT = Miz3_inline.prove
 (`!n. CARD {m | m < n} = n`,
  ("@binding:sets.ml:3568:4:CARD_NUMSEG_LT:0", {miz|forall n. CARD {m | m < n} = n by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_LT];
|miz}));;

let FINITE_NUMSEG_LT = Miz3_inline.prove
 (`!n:num. FINITE {m | m < n}`,
  ("@binding:sets.ml:3572:4:FINITE_NUMSEG_LT:0", {miz|forall n. FINITE {m | m < n} by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_LT];
|miz}));;

let NUMSEG_CLAUSES_LE = Miz3_inline.prove
 (`{i | i <= 0} = {0} /\
   (!k. {i | i <= SUC k} = SUC k INSERT {i | i <= k})`,
  ("@binding:sets.ml:3576:4:NUMSEG_CLAUSES_LE:0", {miz|{i | i <= 0} = {0} /\
(forall k. {i | i <= SUC k} = SUC k INSERT {i | i <= k}) by (REWRITE_TAC [LE] THEN SET_TAC []);
|miz}));;

let HAS_SIZE_NUMSEG_LE = Miz3_inline.prove
 (`!n. {m | m <= n} HAS_SIZE (n + 1)`,
  ("@binding:sets.ml:3581:4:HAS_SIZE_NUMSEG_LE:0", {miz|forall n. {m | m <= n} HAS_SIZE n + 1 by REWRITE_TAC [GSYM LT_SUC_LE; HAS_SIZE_NUMSEG_LT; ADD1];
|miz}));;

let FINITE_NUMSEG_LE = Miz3_inline.prove
 (`!n. FINITE {m | m <= n}`,
  ("@binding:sets.ml:3585:4:FINITE_NUMSEG_LE:0", {miz|forall n. FINITE {m | m <= n} by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_LE];
|miz}));;

let CARD_NUMSEG_LE = Miz3_inline.prove
 (`!n. CARD {m | m <= n} = n + 1`,
  ("@binding:sets.ml:3589:4:CARD_NUMSEG_LE:0", {miz|forall n. CARD {m | m <= n} = n + 1 by REWRITE_TAC [REWRITE_RULE [HAS_SIZE] HAS_SIZE_NUMSEG_LE];
|miz}));;

let num_FINITE = Miz3_inline.prove
 (`!s:num->bool. FINITE s <=> ?a. !x. x IN s ==> x <= a`,
  ("@binding:sets.ml:3593:4:num_FINITE:0", {miz|forall s. FINITE s <=> (exists a. forall x. x IN s ==> x <= a)
proof
  let s be num->bool;
  FINITE s ==> (exists a. forall x. x IN s ==> x <= a) [forward]
  proof
    (exists a. forall x. x IN {} ==> x <= a) /\
    (forall x s.
         (exists a. forall x. x IN s ==> x <= a) /\ ~(x IN s) /\ FINITE s
         ==> (exists a. forall x'. x' IN x INSERT s ==> x' <= a)) [sufficient2] by (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC [LE_CASES; LE_TRANS]);
    forall s. FINITE s ==> (exists a. forall x. x IN s ==> x <= a) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
  qed by SPEC_TAC (`s:num->bool`, `s:num->bool`), sufficient;
  (exists a. forall x. x IN s ==> x <= a) ==> FINITE s [backward]
  proof
    assume exists a. forall x. x IN s ==> x <= a [given];
    consider n such that forall x. x IN s ==> x <= n [given_fact] by MESON_TAC, given;
    exists t. FINITE t /\ s SUBSET t [sufficient3]
    proof
      take {m | m <= n};
    qed by (REWRITE_TAC [FINITE_NUMSEG_LE] THEN ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]), given_fact;
  qed by MATCH_MP_TAC FINITE_SUBSET, sufficient3;
qed by EQ_TAC, forward, backward;
|miz}));;

let num_FINITE_AVOID = Miz3_inline.prove
 (`!s:num->bool. FINITE(s) ==> ?a. ~(a IN s)`,
  ("@binding:sets.ml:3603:4:num_FINITE_AVOID:0", {miz|!(s:num->bool). (FINITE s ==> (exists a. ~(a IN s))) by MESON_TAC [num_FINITE; LT; NOT_LT];
|miz}));;

let num_INFINITE_EQ = Miz3_inline.prove
 (`!s:num->bool. INFINITE s <=> !N. ?n. N <= n /\ n IN s`,
  ("@binding:sets.ml:3607:4:num_INFINITE_EQ:0", {miz|forall s. INFINITE s <=> (forall N. exists n. N <= n /\ n IN s)
proof
  let s be num->bool;
qed by (REWRITE_TAC [INFINITE; num_FINITE] THEN MESON_TAC [NOT_LE; LT_IMP_LE; LE_SUC_LT]);
|miz}));;

let num_INFINITE = Miz3_inline.prove
 (`INFINITE(:num)`,
  ("@binding:sets.ml:3612:4:num_INFINITE:0", {miz|INFINITE (:num) by (REWRITE_TAC [INFINITE] THEN MESON_TAC [num_FINITE_AVOID; IN_UNIV]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Set of strings is infinite.                                               *)
(* ------------------------------------------------------------------------- *)

let string_INFINITE = Miz3_inline.prove
 (`INFINITE(:string)`,
  ("@binding:sets.ml:3620:4:string_INFINITE:0", {miz|INFINITE (:(char)list)
proof
  IMAGE LENGTH (:(char)list) = (:num) [sufficient5] by (REWRITE_TAC [EXTENSION; IN_UNIV; IN_IMAGE] THEN MESON_TAC [LENGTH_REPLICATE]);
  FINITE (IMAGE LENGTH (:(char)list)) <=> FINITE (:num) [sufficient4] by AP_TERM_TAC, sufficient5;
  FINITE (IMAGE LENGTH (:(char)list)) ==> FINITE (:num) [sufficient3] by MATCH_MP_TAC EQ_IMP, sufficient4;
  FINITE (:(char)list) ==> FINITE (:num) [sufficient2] by DISCH_THEN
    ((o) ((o) MP_TAC (ISPEC `LENGTH:string->num`))
       (MATCH_MP FINITE_IMAGE)), sufficient3;
  INFINITE (:num) ==> INFINITE (:(char)list) [sufficient] by REWRITE_TAC [INFINITE; CONTRAPOS_THM], sufficient2;
qed by MP_TAC num_INFINITE, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Non-trivial intervals of reals are infinite.                              *)
(* ------------------------------------------------------------------------- *)

let FINITE_REAL_INTERVAL = Miz3_inline.prove
 (`(!a. ~FINITE {x:real | a < x}) /\
   (!a. ~FINITE {x:real | a <= x}) /\
   (!b. ~FINITE {x:real | x < b}) /\
   (!b. ~FINITE {x:real | x <= b}) /\
   (!a b. FINITE {x:real | a < x /\ x < b} <=> b <= a) /\
   (!a b. FINITE {x:real | a <= x /\ x < b} <=> b <= a) /\
   (!a b. FINITE {x:real | a < x /\ x <= b} <=> b <= a) /\
   (!a b. FINITE {x:real | a <= x /\ x <= b} <=> b <= a)`,
  ("@binding:sets.ml:3631:4:FINITE_REAL_INTERVAL:0", {miz|(forall a. ~(FINITE :(real->bool)->bool) {x | a < x}) /\
(forall a. ~(FINITE :(real->bool)->bool) {x | a <= x}) /\
(forall b. ~(FINITE :(real->bool)->bool) {x | x < b}) /\
(forall b. ~(FINITE :(real->bool)->bool) {x | x <= b}) /\
(forall a b.
     (FINITE :(real->bool)->bool) {x | a < x /\ x < b} <=> b <= a) /\
(forall a b.
     (FINITE :(real->bool)->bool) {x | a <= x /\ x < b} <=> b <= a) /\
(forall a b.
     (FINITE :(real->bool)->bool) {x | a < x /\ x <= b} <=> b <= a) /\
(forall a b.
     (FINITE :(real->bool)->bool) {x | a <= x /\ x <= b} <=> b <= a)
proof
  forall a b.
      (FINITE :(real->bool)->bool) {x | a < x /\ x < b} <=> b <= a [fact]
  proof
    let a b be real;
    FINITE {x | a < x /\ x < b} <=> ~(a < b) [sufficient12]
    proof
      cases;
      suppose a < b [case_hyp9];
        forall x y.
            x IN (:num) /\
            y IN (:num) /\
            (\n. a + (b - a) / (&n + &2)) x = (\n. a + (b - a) / (&n + &2)) y
            ==> x = y [sufficient26] by ASM_SIMP_TAC
          [REAL_OF_NUM_EQ;
          REAL_FIELD
            `a < b ==> (a + (b - a) / (&n + &2) = a + (b - a) / (&m + &2) <=>
                         &n:real = &m)`], case_hyp9;
        FINITE (IMAGE (\n. a + (b - a) / (&n + &2)) (:num)) <=> FINITE (:num) [sufficient25] by MATCH_MP_TAC FINITE_IMAGE_INJ_EQ, sufficient26;
        FINITE (:num) <=> FINITE (IMAGE (\n. a + (b - a) / (&n + &2)) (:num)) [sufficient24] by CONV_TAC SYM_CONV, case_hyp9, sufficient25;
        ~FINITE (:num) <=> ~FINITE (IMAGE (\n. a + (b - a) / (&n + &2)) (:num)) [sufficient23] by AP_TERM_TAC, sufficient24;
        ~FINITE (:num) ==> ~FINITE (IMAGE (\n. a + (b - a) / (&n + &2)) (:num)) [sufficient22] by MATCH_MP_TAC EQ_IMP, sufficient23;
        INFINITE (:num)
        ==> ~FINITE (IMAGE (\n. a + (b - a) / (&n + &2)) (:num)) [sufficient21] by REWRITE_TAC [INFINITE], sufficient22;
        ~FINITE (IMAGE (\n. a + (b - a) / (&n + &2)) (:num)) [sufficient20] by MP_TAC num_INFINITE, case_hyp9, sufficient21;
        (forall x. &0 < (b - a) * (&x + &1)) /\
        ~FINITE (IMAGE (\n. a + (b - a) / (&n + &2)) (:num)) [sufficient19] by ASM_SIMP_TAC
          [REAL_SUB_LT; REAL_LT_MUL; REAL_ARITH `&0:real < &n + &1`], case_hyp9, sufficient20;
        (forall x. b - a < (b - a) * (&x + &2)) /\
        ~FINITE (IMAGE (\n. a + (b - a) / (&n + &2)) (:num)) [sufficient18] by REWRITE_TAC
          [REAL_ARITH `x:real < x * (n + &2) <=> &0 < x * (n + &1)`], sufficient19;
        ~((forall x. &0 < (b - a) / (&x + &2) /\ (b - a) / (&x + &2) < b - a)
          ==> FINITE (IMAGE (\n. a + (b - a) / (&n + &2)) (:num))) [sufficient17] by ASM_SIMP_TAC
          [REAL_LT_DIV;
          REAL_SUB_LT;
          REAL_LT_LDIV_EQ;
          NOT_IMP;
          REAL_ARITH `&0:real < &n + &2`], case_hyp9, sufficient18;
        ~((forall x.
               a < a + (b - a) / (&x + &2) /\ a + (b - a) / (&x + &2) < b)
          ==> FINITE (IMAGE (\n. a + (b - a) / (&n + &2)) (:num))) [sufficient16] by SIMP_TAC
          [REAL_LT_ADDR; REAL_ARITH `a + x / y < b <=> x / y < b - a`], case_hyp9, sufficient17;
        (IMAGE (\n. a + (b - a) / (&n + &2)) (:num) SUBSET {x | a < x /\ x < b}
         ==> FINITE (IMAGE (\n. a + (b - a) / (&n + &2)) (:num)))
        ==> false [sufficient15] by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM], sufficient16;
        (forall s. s SUBSET {x | a < x /\ x < b} ==> FINITE s) ==> false [sufficient14] by DISCH_THEN
          ((o) MP_TAC
             (SPEC `IMAGE (\n. a + (b - a) / (&n + &2)) (:num)`)), case_hyp9, sufficient15;
        ~FINITE {x | a < x /\ x < b} [sufficient13] by DISCH_THEN ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET))), case_hyp9, sufficient14;
      qed by ASM_SIMP_TAC [REAL_ARITH `~(a:real < b) ==> ~(a < x /\ x < b)`], case_hyp9, sufficient13;
      suppose ~(a < b) [case_hyp10];
      qed by (ASM_SIMP_TAC [REAL_ARITH `~(a:real < b) ==> ~(a < x /\ x < b)`] THEN REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY]), case_hyp10;
    end;
  qed by REWRITE_TAC [GSYM REAL_NOT_LT], sufficient12;
  (forall a. ~(FINITE :(real->bool)->bool) {x | a < x}) /\
  (forall a. ~(FINITE :(real->bool)->bool) {x | a <= x}) /\
  (forall b. ~(FINITE :(real->bool)->bool) {x | x < b}) /\
  (forall b. ~(FINITE :(real->bool)->bool) {x | x <= b}) /\
  (forall a b.
       (FINITE :(real->bool)->bool) {x | a <= x /\ x < b} <=> b <= a) /\
  (forall a b.
       (FINITE :(real->bool)->bool) {x | a < x /\ x <= b} <=> b <= a) /\
  (forall a b.
       (FINITE :(real->bool)->bool) {x | a <= x /\ x <= b} <=> b <= a) [sufficient]
  proof
    forall a. ~(FINITE :(real->bool)->bool) {x | a < x} [branch]
    proof
      let a be real;
      ({x | a < x /\ x < a + &1} SUBSET {x | a < x}
       ==> FINITE {x | a < x /\ x < a + &1})
      ==> false [sufficient2] by (ASM_REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC), fact;
    qed by DISCH_THEN
      ((o) ((o) MP_TAC (SPEC `{x:real | a < x /\ x < a + &1}`))
         (MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET))), fact, sufficient2;
    forall a. ~(FINITE :(real->bool)->bool) {x | a <= x} [branch2]
    proof
      let a be real;
      ({x | a < x /\ x < a + &1} SUBSET {x | a <= x}
       ==> FINITE {x | a < x /\ x < a + &1})
      ==> false [sufficient3] by (ASM_REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC), fact;
    qed by DISCH_THEN
      ((o) ((o) MP_TAC (SPEC `{x:real | a < x /\ x < a + &1}`))
         (MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET))), fact, sufficient3;
    forall b. ~(FINITE :(real->bool)->bool) {x | x < b} [branch3]
    proof
      let b be real;
      ({x | b - &1 < x /\ x < b} SUBSET {x | x < b}
       ==> FINITE {x | b - &1 < x /\ x < b})
      ==> false [sufficient4] by (ASM_REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC), fact;
    qed by DISCH_THEN
      ((o) ((o) MP_TAC (SPEC `{x:real | b - &1 < x /\ x < b}`))
         (MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET))), fact, sufficient4;
    forall b. ~(FINITE :(real->bool)->bool) {x | x <= b} [branch4]
    proof
      let b be real;
      ({x | b - &1 < x /\ x < b} SUBSET {x | x <= b}
       ==> FINITE {x | b - &1 < x /\ x < b})
      ==> false [sufficient5] by (ASM_REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC), fact;
    qed by DISCH_THEN
      ((o) ((o) MP_TAC (SPEC `{x:real | b - &1 < x /\ x < b}`))
         (MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET))), fact, sufficient5;
    forall a b.
        (FINITE :(real->bool)->bool) {x | a <= x /\ x < b} <=> b <= a [branch5]
    proof
      let a b be real;
      FINITE {x | a < x /\ x < b \/ ~(b <= a) /\ x = a} <=> b <= a [sufficient6]
      proof
        b <= a /\ FINITE {x | ~(b <= a) /\ x = a} <=> b <= a [sufficient7]
        proof
          cases;
          suppose b <= a [case_hyp];
          qed by ASM_REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY], case_hyp;
          suppose ~(b <= a) [case_hyp2];
          qed by ASM_REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY], case_hyp2;
        end;
      qed by ASM_REWRITE_TAC
        [FINITE_UNION;
        SET_RULE `{x | p x \/ q x} = {x | p x} UNION {x | q x}`], fact, sufficient7;
    qed by REWRITE_TAC
      [REAL_ARITH
         `a:real <= x /\ x < b <=> (a < x /\ x < b) \/ ~(b <= a) /\ x = a`], sufficient6;
    forall a b.
        (FINITE :(real->bool)->bool) {x | a < x /\ x <= b} <=> b <= a [branch6]
    proof
      let a b be real;
      FINITE {x | a < x /\ x < b \/ ~(b <= a) /\ x = b} <=> b <= a [sufficient8]
      proof
        b <= a /\ FINITE {x | ~(b <= a) /\ x = b} <=> b <= a [sufficient9]
        proof
          cases;
          suppose b <= a [case_hyp3];
          qed by ASM_REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY], case_hyp3;
          suppose ~(b <= a) [case_hyp4];
          qed by ASM_REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY], case_hyp4;
        end;
      qed by ASM_REWRITE_TAC
        [FINITE_UNION;
        SET_RULE `{x | p x \/ q x} = {x | p x} UNION {x | q x}`], fact, sufficient9;
    qed by REWRITE_TAC
      [REAL_ARITH
         `a:real < x /\ x <= b <=> (a < x /\ x < b) \/ ~(b <= a) /\ x = b`], sufficient8;
    forall a b.
        (FINITE :(real->bool)->bool) {x | a <= x /\ x <= b} <=> b <= a [branch7]
    proof
      let a b be real;
      cases;
      suppose b = a [case_hyp5];
      qed by ASM_SIMP_TAC [REAL_LE_ANTISYM; REAL_LE_REFL; SING_GSPEC; FINITE_SING], case_hyp5;
      suppose ~(b = a) [case_hyp6];
        FINITE {x | a < x /\ x < b \/ ~(b <= a) /\ x = a \/ ~(b <= a) /\ x = b} <=>
        b <= a [sufficient10]
        proof
          b <= a /\
          FINITE {x | ~(b <= a) /\ x = a} /\
          FINITE {x | ~(b <= a) /\ x = b} <=>
          b <= a [sufficient11]
          proof
            cases;
            suppose b <= a [case_hyp7];
            qed by ASM_REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY], case_hyp7;
            suppose ~(b <= a) [case_hyp8];
            qed by ASM_REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY], case_hyp8;
          end;
        qed by ASM_REWRITE_TAC
          [FINITE_UNION;
          SET_RULE `{x | p x \/ q x} = {x | p x} UNION {x | q x}`], fact, case_hyp6, sufficient11;
      qed by ASM_SIMP_TAC
        [REAL_ARITH
           `~(b:real = a) ==>
              (a <= x /\ x <= b <=> (a < x /\ x < b) \/ ~(b <= a) /\ x = a \/
              ~(b <= a) /\ x = b)`], fact, case_hyp6, sufficient10;
    end;
  qed by REPEAT CONJ_TAC, fact, branch, branch2, branch3, branch4, branch5, branch6, branch7;
qed by ASM_REWRITE_TAC [], fact, sufficient;
|miz}));;

let real_INFINITE = Miz3_inline.prove
 (`INFINITE(:real)`,
  ("@binding:sets.ml:3689:4:real_INFINITE:0", {miz|INFINITE (:real)
proof
  ({x | (&0 :real) <= x} SUBSET (:real) ==> FINITE {x | (&0 :real) <= x})
  ==> false [sufficient2] by REWRITE_TAC [FINITE_REAL_INTERVAL; SUBSET_UNIV];
  ~FINITE (:real) [sufficient] by DISCH_THEN
    ((o) ((o) MP_TAC (SPEC `{x:real | &0 <= x}`))
       (MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET))), sufficient2;
qed by REWRITE_TAC [INFINITE], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Indexing of finite sets and enumeration of subsets of N in order.         *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_INDEX = Miz3_inline.prove
 (`!s n. s HAS_SIZE n
         ==> ?f:num->A. (!m. m < n ==> f(m) IN s) /\
                        (!x. x IN s ==> ?!m. m < n /\ (f m = x))`,
  ("@binding:sets.ml:3700:4:HAS_SIZE_INDEX:0", {miz|!(s:A->bool) (n:num).
    (s:A->bool) HAS_SIZE (n:num)
    ==> (?(f:num->A).
             (!(m:num).
                  (m:num) < (n:num)
                  ==> (f:num->A) (m:num) IN (s:A->bool)) /\
             (!(x:A).
                  (x:A) IN (s:A->bool)
                  ==> (?!(m:num).
                           (m:num) < (n:num) /\
                           (f:num->A) (m:num) = (x:A)))) [1]
proof
  !(s:A->bool).
      (s:A->bool) HAS_SIZE 0
      ==> (?(f:num->A).
               (!(m:num).
                    (m:num) < 0 ==> (f:num->A) (m:num) IN (s:A->bool)) /\
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (?!(m:num).
                             (m:num) < 0 /\ (f:num->A) (m:num) = (x:A)))) [2]
    by SIMP_TAC [HAS_SIZE_0; HAS_SIZE_SUC; LT; NOT_IN_EMPTY];
  !(n:num).
      (!(s:A->bool).
           (s:A->bool) HAS_SIZE (n:num)
           ==> (?(f:num->A).
                    (!(m:num).
                         (m:num) < (n:num)
                         ==> (f:num->A) (m:num) IN (s:A->bool)) /\
                    (!(x:A).
                         (x:A) IN (s:A->bool)
                         ==> (?!(m:num).
                                  (m:num) < (n:num) /\
                                  (f:num->A) (m:num) = (x:A)))))
      ==> (!(s:A->bool).
               (s:A->bool) HAS_SIZE (SUC:num->num) (n:num)
               ==> (?(f:num->A).
                        (!(m:num).
                             (m:num) < (SUC:num->num) (n:num)
                             ==> (f:num->A) (m:num) IN (s:A->bool)) /\
                        (!(x:A).
                             (x:A) IN (s:A->bool)
                             ==> (?!(m:num).
                                      (m:num) < (SUC:num->num) (n:num) /\
                                      (f:num->A) (m:num) = (x:A))))) [3]
  proof
    let n be num;
    assume !(s:A->bool).
               (s:A->bool) HAS_SIZE (n:num)
               ==> (?(f:num->A).
                        (!(m:num).
                             (m:num) < (n:num)
                             ==> (f:num->A) (m:num) IN (s:A->bool)) /\
                        (!(x:A).
                             (x:A) IN (s:A->bool)
                             ==> (?!(m:num).
                                      (m:num) < (n:num) /\
                                      (f:num->A) (m:num) = (x:A)))) [4];
    !(s:A->bool).
        ~((s:A->bool) = {}) /\
        (!(a:A).
             (a:A) IN (s:A->bool)
             ==> (s:A->bool) DELETE (a:A) HAS_SIZE (n:num))
        ==> (?(f:num->A).
                 (!(m:num).
                      (m:num) = (n:num) \/ (m:num) < (n:num)
                      ==> (f:num->A) (m:num) IN (s:A->bool)) /\
                 (!(x:A).
                      (x:A) IN (s:A->bool)
                      ==> (?!(m:num).
                               ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                               (f:num->A) (m:num) = (x:A)))) [5]
    proof
      let s be A->bool;
      !(a:A).
          (a:A) IN (s:A->bool)
          ==> ((a:A) IN (s:A->bool)
               ==> (s:A->bool) DELETE (a:A) HAS_SIZE (n:num))
          ==> (?(f:num->A).
                   (!(m:num).
                        (m:num) = (n:num) \/ (m:num) < (n:num)
                        ==> (f:num->A) (m:num) IN (s:A->bool)) /\
                   (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (?!(m:num).
                                 ((m:num) = (n:num) \/
                                  (m:num) < (n:num)) /\
                                 (f:num->A) (m:num) = (x:A)))) [6]
      proof
        let a be A;
        assume (a:A) IN (s:A->bool) [7];
        (s:A->bool) DELETE (a:A) HAS_SIZE (n:num)
        ==> (?(f:num->A).
                 (!(m:num).
                      (m:num) = (n:num) \/ (m:num) < (n:num)
                      ==> (f:num->A) (m:num) IN (s:A->bool)) /\
                 (!(x:A).
                      (x:A) IN (s:A->bool)
                      ==> (?!(m:num).
                               ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                               (f:num->A) (m:num) = (x:A)))) [8]
        proof
          assume (s:A->bool) DELETE (a:A) HAS_SIZE (n:num) [9];
          !(f:num->A).
              (!(x:A).
                   (x:A) IN (s:A->bool) DELETE (a:A)
                   ==> (?!(m:num).
                            (m:num) < (n:num) /\
                            (f:num->A) (m:num) = (x:A)))
              ==> (!(m:num).
                       (m:num) < (n:num)
                       ==> (f:num->A) (m:num) IN
                           (s:A->bool) DELETE (a:A))
              ==> (?(f:num->A).
                       (!(m:num).
                            (m:num) = (n:num) \/ (m:num) < (n:num)
                            ==> (f:num->A) (m:num) IN (s:A->bool)) /\
                       (!(x:A).
                            (x:A) IN (s:A->bool)
                            ==> (?!(m:num).
                                     ((m:num) = (n:num) \/
                                      (m:num) < (n:num)) /\
                                     (f:num->A) (m:num) = (x:A)))) [10]
          proof
            let f be num->A;
            assume !(x:A).
                       (x:A) IN (s:A->bool) DELETE (a:A)
                       ==> (?!(m:num).
                                (m:num) < (n:num) /\
                                (f:num->A) (m:num) = (x:A)) [11];
            assume !(m:num).
                       (m:num) < (n:num)
                       ==> (f:num->A) (m:num) IN
                           (s:A->bool) DELETE (a:A) [12];
            !(m:num).
                (m:num) = (n:num) \/ (m:num) < (n:num)
                ==> (\(m:num).
                         if (m:num) < (n:num)
                         then (f:num->A) (m:num)
                         else (a:A))
                    (m:num) IN
                    (s:A->bool) [13]
            proof
              let m be num;
              (m:num) < (n:num)
              ==> (m:num) = (n:num) \/ (T:bool)
              ==> (f:num->A) (m:num) IN (s:A->bool) [14]
              proof
                assume (m:num) < (n:num) [15];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_DELETE]),7,9,12,11,15;
              ~((m:num) < (n:num))
              ==> (m:num) = (n:num) \/ (F:bool)
              ==> (a:A) IN (s:A->bool) [16]
              proof
                assume ~((m:num) < (n:num)) [17];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_DELETE]),7,9,12,11,17;
              (m:num) = (n:num) \/ (m:num) < (n:num)
              ==> (if (m:num) < (n:num)
                   then (f:num->A) (m:num)
                   else (a:A)) IN
                  (s:A->bool) [18]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),7,9,12,11,14,16;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [])),7,9,12,11,18;
            !(x:A).
                (x:A) IN (s:A->bool)
                ==> (?!(m:num).
                         ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                         (\(m:num).
                              if (m:num) < (n:num)
                              then (f:num->A) (m:num)
                              else (a:A))
                         (m:num) =
                         (x:A)) [19]
            proof
              let x be A;
              (x:A) IN (s:A->bool)
              ==> (?!(m:num).
                       ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                       (\(m:num).
                            if (m:num) < (n:num)
                            then (f:num->A) (m:num)
                            else (a:A))
                       (m:num) =
                       (x:A)) [20]
              proof
                assume (x:A) IN (s:A->bool) [21];
                (a:A) = (x:A)
                ==> (~((x:A) = (a:A))
                     ==> (?!(m:num).
                              (m:num) < (n:num) /\
                              (f:num->A) (m:num) = (x:A)))
                ==> (?!(m:num).
                         ((m:num) < (n:num)
                          ==> ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                              (f:num->A) (m:num) = (x:A)) /\
                         (~((m:num) < (n:num))
                          ==> ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                              (a:A) = (x:A))) [22]
                proof
                  assume (a:A) = (x:A) [23];
                  ?!(m:num).
                      ((m:num) < (n:num)
                       ==> (f:num->A) (m:num) = (x:A)) /\
                      (~((m:num) < (n:num)) ==> (m:num) = (n:num)) [24]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_REFL; IN_DELETE]),7,9,12,21,23;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),7,9,12,21,23,24;
                ~((a:A) = (x:A))
                ==> (~((x:A) = (a:A))
                     ==> (?!(m:num).
                              (m:num) < (n:num) /\
                              (f:num->A) (m:num) = (x:A)))
                ==> (?!(m:num).
                         ((m:num) < (n:num)
                          ==> ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                              (f:num->A) (m:num) = (x:A)) /\
                         (~((m:num) < (n:num))
                          ==> ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                              (a:A) = (x:A))) [25]
                proof
                  assume ~((a:A) = (x:A)) [26];
                  (?!(m:num).
                       (m:num) < (n:num) /\ (f:num->A) (m:num) = (x:A))
                  ==> (?!(m:num).
                           ((m:num) < (n:num)
                            ==> (f:num->A) (m:num) = (x:A)) /\
                           (m:num) < (n:num)) [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_REFL; IN_DELETE]),7,9,12,21,26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),7,9,12,21,26,27;
                (~((x:A) = (a:A))
                 ==> (?!(m:num).
                          (m:num) < (n:num) /\
                          (f:num->A) (m:num) = (x:A)))
                ==> (?!(m:num).
                         ((m:num) < (n:num)
                          ==> ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                              (f:num->A) (m:num) = (x:A)) /\
                         (~((m:num) < (n:num))
                          ==> ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                              (a:A) = (x:A))) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "a:A = x")),7,9,12,21,22,25;
                (~((x:A) = (a:A))
                 ==> (?!(m:num).
                          (m:num) < (n:num) /\
                          (f:num->A) (m:num) = (x:A)))
                ==> (?!(m:num).
                         ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                         (if (m:num) < (n:num)
                          then (f:num->A) (m:num)
                          else (a:A)) =
                         (x:A)) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV COND_ELIM_CONV)),7,9,12,21,28;
                ((x:A) IN (s:A->bool) DELETE (a:A)
                 ==> (?!(m:num).
                          (m:num) < (n:num) /\
                          (f:num->A) (m:num) = (x:A)))
                ==> (?!(m:num).
                         ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                         (if (m:num) < (n:num)
                          then (f:num->A) (m:num)
                          else (a:A)) =
                         (x:A)) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_DELETE]),7,9,12,21,29;
                ?!(m:num).
                    ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                    (if (m:num) < (n:num)
                     then (f:num->A) (m:num)
                     else (a:A)) =
                    (x:A) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:A")))),7,9,12,11,21,30;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,9,12,11,21,31;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC)),7,9,12,11,20;
            (!(m:num).
                 (m:num) = (n:num) \/ (m:num) < (n:num)
                 ==> (\(m:num).
                          if (m:num) < (n:num)
                          then (f:num->A) (m:num)
                          else (a:A))
                     (m:num) IN
                     (s:A->bool)) /\
            (!(x:A).
                 (x:A) IN (s:A->bool)
                 ==> (?!(m:num).
                          ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                          (\(m:num).
                               if (m:num) < (n:num)
                               then (f:num->A) (m:num)
                               else (a:A))
                          (m:num) =
                          (x:A))) [32]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC)),7,9,12,11,13,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\m:num. if m < n then f(m) else a:A")),7,9,12,11,32;
          (?(f:num->A).
               (!(m:num).
                    (m:num) < (n:num)
                    ==> (f:num->A) (m:num) IN (s:A->bool) DELETE (a:A)) /\
               (!(x:A).
                    (x:A) IN (s:A->bool) DELETE (a:A)
                    ==> (?!(m:num).
                             (m:num) < (n:num) /\
                             (f:num->A) (m:num) = (x:A))))
          ==> (?(f:num->A).
                   (!(m:num).
                        (m:num) = (n:num) \/ (m:num) < (n:num)
                        ==> (f:num->A) (m:num) IN (s:A->bool)) /\
                   (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (?!(m:num).
                                 ((m:num) = (n:num) \/
                                  (m:num) < (n:num)) /\
                                 (f:num->A) (m:num) = (x:A)))) [33]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:num->A") STRIP_ASSUME_TAC)),7,9,10;
          ((s:A->bool) DELETE (a:A) HAS_SIZE (n:num)
           ==> (?(f:num->A).
                    (!(m:num).
                         (m:num) < (n:num)
                         ==> (f:num->A) (m:num) IN
                             (s:A->bool) DELETE (a:A)) /\
                    (!(x:A).
                         (x:A) IN (s:A->bool) DELETE (a:A)
                         ==> (?!(m:num).
                                  (m:num) < (n:num) /\
                                  (f:num->A) (m:num) = (x:A)))))
          ==> (?(f:num->A).
                   (!(m:num).
                        (m:num) = (n:num) \/ (m:num) < (n:num)
                        ==> (f:num->A) (m:num) IN (s:A->bool)) /\
                   (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (?!(m:num).
                                 ((m:num) = (n:num) \/
                                  (m:num) < (n:num)) /\
                                 (f:num->A) (m:num) = (x:A)))) [34]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),7,9,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "s DELETE (a:A)")))),4,7,9,34;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,7,8;
      (?(x:A). (x:A) IN (s:A->bool)) /\
      (!(a:A).
           (a:A) IN (s:A->bool)
           ==> (s:A->bool) DELETE (a:A) HAS_SIZE (n:num))
      ==> (?(f:num->A).
               (!(m:num).
                    (m:num) = (n:num) \/ (m:num) < (n:num)
                    ==> (f:num->A) (m:num) IN (s:A->bool)) /\
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (?!(m:num).
                             ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                             (f:num->A) (m:num) = (x:A)))) [35] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "a:A"))
     ((o) MP_TAC (SPEC (parse_term "a:A"))))),4,6;
      ~(!(x:A). ~((x:A) IN (s:A->bool))) /\
      (!(a:A).
           (a:A) IN (s:A->bool)
           ==> (s:A->bool) DELETE (a:A) HAS_SIZE (n:num))
      ==> (?(f:num->A).
               (!(m:num).
                    (m:num) = (n:num) \/ (m:num) < (n:num)
                    ==> (f:num->A) (m:num) IN (s:A->bool)) /\
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (?!(m:num).
                             ((m:num) = (n:num) \/ (m:num) < (n:num)) /\
                             (f:num->A) (m:num) = (x:A)))) [36]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_FORALL_THM]),4,35;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY]),4,36;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [HAS_SIZE_0; HAS_SIZE_SUC; LT; NOT_IN_EMPTY]),4,5;
  !(n:num) (s:A->bool).
      (s:A->bool) HAS_SIZE (n:num)
      ==> (?(f:num->A).
               (!(m:num).
                    (m:num) < (n:num)
                    ==> (f:num->A) (m:num) IN (s:A->bool)) /\
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (?!(m:num).
                             (m:num) < (n:num) /\
                             (f:num->A) (m:num) = (x:A)))) [37]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),37;
|miz}));;

let INFINITE_ENUMERATE = Miz3_inline.prove
 (`!s:num->bool.
       INFINITE s
       ==> ?r:num->num. (!m n. m < n ==> r(m) < r(n)) /\
                        IMAGE r (:num) = s`,
  ("@binding:sets.ml:3722:4:INFINITE_ENUMERATE:0", {miz|!(s:num->bool).
    (INFINITE:(num->bool)->bool) (s:num->bool)
    ==> (?(r:num->num).
             (!(m:num) (n:num).
                  (m:num) < (n:num)
                  ==> (r:num->num) (m:num) < (r:num->num) (n:num)) /\
             (IMAGE:(num->num)->(num->bool)->num->bool) (r:num->num)
             (:num) =
             (s:num->bool)) [1]
proof
  let s be num->bool;
  assume (INFINITE:(num->bool)->bool) (s:num->bool) [2];
  !(n:num). ?(x:num). (n:num) <= (x:num) /\ (x:num) IN (s:num->bool) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INFINITE; num_FINITE; LT_IMP_LE; NOT_LE]),2;
  !(next:num->num).
      ((!(n:num). (n:num) <= (next:num->num) (n:num)) /\
       (!(n:num). (next:num->num) (n:num) IN (s:num->bool))) /\
      (!(n:num) (m:num).
           (n:num) <= (m:num) /\ (m:num) < (next:num->num) (n:num)
           ==> ~((m:num) IN (s:num->bool)))
      ==> (?(r:num->num).
               (!(m:num) (n:num).
                    (m:num) < (n:num)
                    ==> (r:num->num) (m:num) < (r:num->num) (n:num)) /\
               (IMAGE:(num->num)->(num->bool)->num->bool) (r:num->num)
               (:num) =
               (s:num->bool)) [4]
  proof
    let next be num->num;
    (!(n:num) (m:num).
         (n:num) <= (m:num) /\ (m:num) < (next:num->num) (n:num)
         ==> ~((m:num) IN (s:num->bool)))
    ==> (!(n:num). (next:num->num) (n:num) IN (s:num->bool))
    ==> (!(n:num). (n:num) <= (next:num->num) (n:num))
    ==> (?(r:num->num).
             (!(m:num) (n:num).
                  (m:num) < (n:num)
                  ==> (r:num->num) (m:num) < (r:num->num) (n:num)) /\
             (IMAGE:(num->num)->(num->bool)->num->bool) (r:num->num)
             (:num) =
             (s:num->bool)) [5]
    proof
      assume !(n:num) (m:num).
                 (n:num) <= (m:num) /\
                 (m:num) < (next:num->num) (n:num)
                 ==> ~((m:num) IN (s:num->bool)) [6];
      assume !(n:num). (next:num->num) (n:num) IN (s:num->bool) [7];
      assume !(n:num). (n:num) <= (next:num->num) (n:num) [8];
      !(r:num->num).
          (r:num->num) 0 = (next:num->num) 0 /\
          (!(n:num).
               (r:num->num) ((SUC:num->num) (n:num)) =
               (next:num->num) ((r:num->num) (n:num) + 1))
          ==> (!(m:num) (n:num).
                   (m:num) < (n:num)
                   ==> (r:num->num) (m:num) < (r:num->num) (n:num)) /\
              (IMAGE:(num->num)->(num->bool)->num->bool) (r:num->num)
              (:num) =
              (s:num->bool) [9]
      proof
        let r be num->num;
        (!(n:num).
             (r:num->num) ((SUC:num->num) (n:num)) =
             (next:num->num) ((r:num->num) (n:num) + 1))
        ==> (r:num->num) 0 = (next:num->num) 0
        ==> (!(m:num) (n:num).
                 (m:num) < (n:num)
                 ==> (r:num->num) (m:num) < (r:num->num) (n:num)) /\
            (IMAGE:(num->num)->(num->bool)->num->bool) (r:num->num)
            (:num) =
            (s:num->bool) [10]
        proof
          assume !(n:num).
                     (r:num->num) ((SUC:num->num) (n:num)) =
                     (next:num->num) ((r:num->num) (n:num) + 1) [11];
          assume (r:num->num) 0 = (next:num->num) 0 [12];
          !(m:num) (n:num).
              (m:num) < (n:num)
              ==> (r:num->num) (m:num) < (r:num->num) (n:num) [13]
          proof
            let m be num;
            (m:num) < 0 ==> (r:num->num) (m:num) < (r:num->num) 0 [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT]),2,8,7,6,12,11;
            !(n:num).
                ((m:num) < (n:num)
                 ==> (r:num->num) (m:num) < (r:num->num) (n:num))
                ==> (m:num) < (SUC:num->num) (n:num)
                ==> (r:num->num) (m:num) <
                    (r:num->num) ((SUC:num->num) (n:num)) [15]
            proof
              let n be num;
              assume (m:num) < (n:num)
                     ==> (r:num->num) (m:num) < (r:num->num) (n:num) [16];
              (m:num) = (n:num) \/ (m:num) < (n:num)
              ==> (r:num->num) (m:num) <
                  (next:num->num) ((r:num->num) (n:num) + 1) [17]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "m <= n /\\ n + 1 <= p ==> m < p"); LE_LT]),2,8,7,6,12,11,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT]),2,8,7,6,12,11,16,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),2,8,7,6,12,11,14,15;
          (!(m:num) (n:num).
               (m:num) < (n:num)
               ==> (r:num->num) (m:num) < (r:num->num) (n:num))
          ==> (IMAGE:(num->num)->(num->bool)->num->bool) (r:num->num)
              (:num) =
              (s:num->bool) [18]
          proof
            assume !(m:num) (n:num).
                       (m:num) < (n:num)
                       ==> (r:num->num) (m:num) < (r:num->num) (n:num) [19];
            (r:num->num) 0 IN (s:num->bool) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,8,7,6,12,11,19;
            !(x:num).
                (r:num->num) (x:num) IN (s:num->bool)
                ==> (r:num->num) ((SUC:num->num) (x:num)) IN
                    (s:num->bool) [21]
            proof
              let x be num;
              assume (r:num->num) (x:num) IN (s:num->bool) [22];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,8,7,6,12,11,19,22;
            !(x:num). (r:num->num) (x:num) IN (s:num->bool) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),2,8,7,6,12,11,19,20,21;
            !(n:num).
                (!(m:num).
                     (m:num) < (n:num)
                     ==> (m:num) IN (s:num->bool)
                     ==> (?(x':num). (m:num) = (r:num->num) (x':num)))
                ==> (n:num) IN (s:num->bool)
                ==> (?(x':num). (n:num) = (r:num->num) (x':num)) [24]
            proof
              let n be num;
              (n:num) IN (s:num->bool)
              ==> (!(m:num).
                       (m:num) < (n:num)
                       ==> (m:num) IN (s:num->bool)
                       ==> (?(x':num). (m:num) = (r:num->num) (x':num)))
              ==> (?(x':num). (n:num) = (r:num->num) (x':num)) [25]
              proof
                assume (n:num) IN (s:num->bool) [26];
                assume !(m:num).
                           (m:num) < (n:num)
                           ==> (m:num) IN (s:num->bool)
                           ==> (?(x':num).
                                    (m:num) = (r:num->num) (x':num)) [27];
                (?(m:num).
                     (m:num) < (n:num) /\ (m:num) IN (s:num->bool))
                ==> (?(x':num). (n:num) = (r:num->num) (x':num)) [28]
                proof
                  assume ?(m:num).
                             (m:num) < (n:num) /\
                             (m:num) IN (s:num->bool) [29];
                  ?(M:num).
                      !(x:num).
                          (x:num) < (n:num) /\ (x:num) IN (s:num->bool)
                          ==> (x:num) <= (M:num) [30]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [LT_IMP_LE]),2,8,7,6,12,11,19,27,26,29;
                  !(p:num).
                      (!(x:num).
                           (x:num) < (n:num) /\
                           (x:num) IN (s:num->bool)
                           ==> (x:num) <= (p:num))
                      ==> (p:num) IN (s:num->bool)
                      ==> (p:num) < (n:num)
                      ==> (?(x':num). (n:num) = (r:num->num) (x':num)) [31]
                  proof
                    let p be num;
                    assume !(x:num).
                               (x:num) < (n:num) /\
                               (x:num) IN (s:num->bool)
                               ==> (x:num) <= (p:num) [32];
                    assume (p:num) IN (s:num->bool) [33];
                    assume (p:num) < (n:num) [34];
                    ?(q:num). (p:num) = (r:num->num) (q:num) [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,8,7,6,12,11,19,27,26,29,34,33,32;
                    !(q:num).
                        (!(x:num).
                             (x:num) < (n:num) /\
                             (x:num) IN (s:num->bool)
                             ==> (x:num) <= (r:num->num) (q:num))
                        ==> (r:num->num) (q:num) IN (s:num->bool)
                        ==> (r:num->num) (q:num) < (n:num)
                        ==> (?(x':num).
                                 (n:num) = (r:num->num) (x':num)) [36]
                    proof
                      let q be num;
                      assume !(x:num).
                                 (x:num) < (n:num) /\
                                 (x:num) IN (s:num->bool)
                                 ==> (x:num) <= (r:num->num) (q:num) [37];
                      assume (r:num->num) (q:num) IN (s:num->bool) [38];
                      assume (r:num->num) (q:num) < (n:num) [39];
                      ~((next:num->num) ((r:num->num) (q:num) + 1) <
                        (n:num)) /\
                      ~((n:num) <
                        (next:num->num) ((r:num->num) (q:num) + 1)) [40]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NOT_LE; ARITH_RULE (parse_term "r < p <=> r + 1 <= p")]),2,8,7,6,12,11,19,27,26,29,39,38,37;
                      (n:num) = (r:num->num) ((SUC:num->num) (q:num)) [41]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM LE_ANTISYM; GSYM NOT_LT]),2,8,7,6,12,11,19,27,26,29,39,38,37,40;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC q")),2,8,7,6,12,11,19,27,26,29,39,38,37,41;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?q. p = (r:num->num) q")
  (CHOOSE_THEN SUBST_ALL_TAC)),2,8,7,6,12,11,19,27,26,29,34,33,32,35,36;
                  (?(m:num).
                       ((m:num) < (n:num) /\ (m:num) IN (s:num->bool)) /\
                       (!(x:num).
                            (x:num) < (n:num) /\
                            (x:num) IN (s:num->bool)
                            ==> (x:num) <= (m:num)))
                  ==> (?(x':num). (n:num) = (r:num->num) (x':num)) [42]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),2,8,7,6,12,11,19,27,26,29,31;
                  (?(M:num).
                       !(x:num).
                           (x:num) < (n:num) /\
                           (x:num) IN (s:num->bool)
                           ==> (x:num) <= (M:num)) /\
                  ((?(m:num).
                        ((m:num) < (n:num) /\ (m:num) IN (s:num->bool)) /\
                        (!(x:num).
                             (x:num) < (n:num) /\
                             (x:num) IN (s:num->bool)
                             ==> (x:num) <= (m:num)))
                   ==> (?(x':num). (n:num) = (r:num->num) (x':num))) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,8,7,6,12,11,19,27,26,29,30,42;
                  (?(M:num).
                       !(x:num).
                           (x:num) < (n:num) /\
                           (x:num) IN (s:num->bool)
                           ==> (x:num) <= (M:num)) =
                  (?(m:num).
                       ((m:num) < (n:num) /\ (m:num) IN (s:num->bool)) /\
                       (!(x:num).
                            (x:num) < (n:num) /\
                            (x:num) IN (s:num->bool)
                            ==> (x:num) <= (m:num)))
                  ==> (?(x':num). (n:num) = (r:num->num) (x':num)) [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (q ==> r) ==> (p <=> q) ==> r"))),2,8,7,6,12,11,19,27,26,29,43;
                  ((?(x:num).
                        (\(m:num).
                             (m:num) < (n:num) /\
                             (m:num) IN (s:num->bool))
                        (x:num)) /\
                   (?(M:num).
                        !(x:num).
                            (\(m:num).
                                 (m:num) < (n:num) /\
                                 (m:num) IN (s:num->bool))
                            (x:num)
                            ==> (x:num) <= (M:num))) =
                  (?(m:num).
                       (\(m:num).
                            (m:num) < (n:num) /\
                            (m:num) IN (s:num->bool))
                       (m:num) /\
                       (!(x:num).
                            (\(m:num).
                                 (m:num) < (n:num) /\
                                 (m:num) IN (s:num->bool))
                            (x:num)
                            ==> (x:num) <= (m:num)))
                  ==> (?(x':num). (n:num) = (r:num->num) (x':num)) [45]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),2,8,7,6,12,11,19,27,26,29,44;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "\\m:num. m < n /\\ m IN s") num_MAX)),2,8,7,6,12,11,19,27,26,29,45;
                ~(?(m:num).
                      (m:num) < (n:num) /\ (m:num) IN (s:num->bool))
                ==> (?(x':num). (n:num) = (r:num->num) (x':num)) [46]
                proof
                  assume ~(?(m:num).
                               (m:num) < (n:num) /\
                               (m:num) IN (s:num->bool)) [47];
                  ~((next:num->num) 0 < (n:num)) /\
                  ~((n:num) < (next:num->num) 0) [48]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_0]),2,8,7,6,12,11,19,27,26,47;
                  (n:num) = (r:num->num) 0 [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM LE_ANTISYM; GSYM NOT_LT]),2,8,7,6,12,11,19,27,26,47,48;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),2,8,7,6,12,11,19,27,26,47,49;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?m:num. m < n /\\ m IN s")),2,8,7,6,12,11,19,27,26,28,46;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),2,8,7,6,12,11,19,25;
            !(x:num).
                (!(m:num).
                     (m:num) < (x:num)
                     ==> (m:num) IN (s:num->bool)
                     ==> (?(x':num). (m:num) = (r:num->num) (x':num)))
                ==> (x:num) IN (s:num->bool)
                ==> (?(x':num). (x:num) = (r:num->num) (x':num)) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),2,8,7,6,12,11,19,24;
            !(x:num).
                (x:num) IN (s:num->bool)
                ==> (?(x':num). (x:num) = (r:num->num) (x':num)) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC num_WF),2,8,7,6,12,11,19,50;
            (!(x:num). (r:num->num) (x:num) IN (s:num->bool)) /\
            (!(x:num).
                 (x:num) IN (s:num->bool)
                 ==> (?(x':num). (x:num) = (r:num->num) (x':num))) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,8,7,6,12,11,19,23,51;
            (!(x:num).
                 (x:num) IN (:num)
                 ==> (r:num->num) (x:num) IN (s:num->bool)) /\
            (!(x:num).
                 (x:num) IN (s:num->bool)
                 ==> (x:num) IN
                     (IMAGE:(num->num)->(num->bool)->num->bool)
                     (r:num->num)
                     (:num)) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_UNIV]),2,8,7,6,12,11,19,52;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM SUBSET_ANTISYM_EQ; FORALL_IN_IMAGE; SUBSET]),2,8,7,6,12,11,19,53;
          (!(m:num) (n:num).
               (m:num) < (n:num)
               ==> (r:num->num) (m:num) < (r:num->num) (n:num)) /\
          ((!(m:num) (n:num).
                (m:num) < (n:num)
                ==> (r:num->num) (m:num) < (r:num->num) (n:num))
           ==> (IMAGE:(num->num)->(num->bool)->num->bool) (r:num->num)
               (:num) =
               (s:num->bool)) [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,8,7,6,12,11,13,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),2,8,7,6,12,11,54;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),2,8,7,6,10;
      !(f:num->num).
          (f:num->num) 0 = (next:num->num) 0 /\
          (!(n:num).
               (f:num->num) ((SUC:num->num) (n:num)) =
               (next:num->num) ((f:num->num) (n:num) + 1))
          ==> (!(m:num) (n:num).
                   (m:num) < (n:num)
                   ==> (f:num->num) (m:num) < (f:num->num) (n:num)) /\
              (IMAGE:(num->num)->(num->bool)->num->bool) (f:num->num)
              (:num) =
              (s:num->bool) [55]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "r:num->num")),2,8,7,6,9;
      (?(f:num->num).
           (f:num->num) 0 = (next:num->num) 0 /\
           (!(n:num).
                (f:num->num) ((SUC:num->num) (n:num)) =
                (next:num->num) ((f:num->num) (n:num) + 1)))
      ==> (?(r:num->num).
               (!(m:num) (n:num).
                    (m:num) < (n:num)
                    ==> (r:num->num) (m:num) < (r:num->num) (n:num)) /\
               (IMAGE:(num->num)->(num->bool)->num->bool) (r:num->num)
               (:num) =
               (s:num->bool)) [56]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,8,7,6,55;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 ((o) MP_TAC (prove_recursive_functions_exist num_RECURSION)
  (parse_term "(f(0) = next 0) /\\ (!n. f(SUC n) = next(f n + 1))")),2,8,7,6,56;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,5;
  !(x:num->num).
      ((!(n:num). (n:num) <= (x:num->num) (n:num)) /\
       (!(n:num). (x:num->num) (n:num) IN (s:num->bool))) /\
      (!(n:num) (m:num).
           (n:num) <= (m:num) /\ (m:num) < (x:num->num) (n:num)
           ==> ~((m:num) IN (s:num->bool)))
      ==> (?(r:num->num).
               (!(m:num) (n:num).
                    (m:num) < (n:num)
                    ==> (r:num->num) (m:num) < (r:num->num) (n:num)) /\
               (IMAGE:(num->num)->(num->bool)->num->bool) (r:num->num)
               (:num) =
               (s:num->bool)) [57]
    by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "next:num->num")),2,4;
  !(x:num->num).
      ((!(n:num). (n:num) <= (x:num->num) (n:num)) /\
       (!(n:num). (x:num->num) (n:num) IN (s:num->bool))) /\
      (!(n:num) (m:num).
           (m:num) < (x:num->num) (n:num)
           ==> ~((n:num) <= (m:num) /\ (m:num) IN (s:num->bool)))
      ==> (?(r:num->num).
               (!(m:num) (n:num).
                    (m:num) < (n:num)
                    ==> (r:num->num) (m:num) < (r:num->num) (n:num)) /\
               (IMAGE:(num->num)->(num->bool)->num->bool) (r:num->num)
               (:num) =
               (s:num->bool)) [58]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "p ==> ~(q /\\ r) <=> q /\\ p ==> ~r")]),2,57;
  (!(n:num).
       ?(x:num).
           ((n:num) <= (x:num) /\ (x:num) IN (s:num->bool)) /\
           (!(m:num).
                (m:num) < (x:num)
                ==> ~((n:num) <= (m:num) /\ (m:num) IN (s:num->bool))))
  ==> (?(r:num->num).
           (!(m:num) (n:num).
                (m:num) < (n:num)
                ==> (r:num->num) (m:num) < (r:num->num) (n:num)) /\
           (IMAGE:(num->num)->(num->bool)->num->bool) (r:num->num)
           (:num) =
           (s:num->bool)) [59]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM; FORALL_AND_THM]),2,58;
  (!(n:num). ?(x:num). (n:num) <= (x:num) /\ (x:num) IN (s:num->bool))
  ==> (?(r:num->num).
           (!(m:num) (n:num).
                (m:num) < (n:num)
                ==> (r:num->num) (m:num) < (r:num->num) (n:num)) /\
           (IMAGE:(num->num)->(num->bool)->num->bool) (r:num->num)
           (:num) =
           (s:num->bool)) [60]
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [num_WOP]),2,59;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!n:num. ?x. n <= x /\\ x IN s") MP_TAC),2,3,60;
|miz}));;

let INFINITE_ENUMERATE_EQ = Miz3_inline.prove
 (`!s:num->bool.
     INFINITE s <=> ?r. (!m n:num. m < n ==> r m < r n) /\ IMAGE r (:num) = s`,
  ("@binding:sets.ml:3758:4:INFINITE_ENUMERATE_EQ:0", {miz|!s. (INFINITE s <=>
(exists r. (forall m n. m < n ==> r m < r n) /\ IMAGE r (:num) = s))
proof
  let s be num->bool;
  INFINITE s
  ==> (exists r. (forall m n. m < n ==> r m < r n) /\ IMAGE r (:num) = s) [forward] by REWRITE_TAC [INFINITE_ENUMERATE];
  (exists r. (forall m n. m < n ==> r m < r n) /\ IMAGE r (:num) = s)
  ==> INFINITE s [backward]
  proof
    now [sufficient]
      let r be num->num;
      assume forall m n. m < n ==> r m < r n [hyp];
      assume s = IMAGE r (:num) [hyp2];
      thus INFINITE s
      proof
        (forall x. r x = r x ==> x = x) /\
        (forall x n. r x = r n ==> x = n <=> r n = r x ==> n = x) /\
        (forall x n. x < n ==> r x = r n ==> x = n) [sufficient5] by ASM_MESON_TAC [LT_REFL], hyp, hyp2;
        forall x y. r x = r y ==> x = y [sufficient4] by MATCH_MP_TAC WLOG_LT, sufficient5;
        INFINITE (:num) /\
        (forall x y. x IN (:num) /\ y IN (:num) /\ r x = r y ==> x = y) [sufficient3] by REWRITE_TAC [num_INFINITE; IN_UNIV], sufficient4;
        INFINITE (IMAGE r (:num)) [sufficient2] by MATCH_MP_TAC INFINITE_IMAGE, sufficient3;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient2;
    end;
  qed by DISCH_THEN
    (X_CHOOSE_THEN `r:num->num` ((o) STRIP_ASSUME_TAC GSYM)), sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let INFINITE_ENUMERATE_SUBSET = Miz3_inline.prove
 (`!s. INFINITE s <=>
       ?f:num->A. (!x. f x IN s) /\ (!x y. f x = f y ==> x = y)`,
  ("@binding:sets.ml:3767:4:INFINITE_ENUMERATE_SUBSET:0", {miz|!s. (INFINITE s <=>
(exists (f :num->A).
     (forall x. (f :num->A) x IN s) /\
     (forall x y. (f :num->A) x = (f :num->A) y ==> x = y)))
proof
  let s be A->bool;
  now [forward]
    assume INFINITE s [hyp];
    thus exists (f :num->A).
        (forall x. (f :num->A) x IN s) /\
        (forall x y. (f :num->A) x = (f :num->A) y ==> x = y)
    proof
      exists f. forall n. f n IN s /\ (forall m. m < n ==> ~(f m = f n)) [first]
      proof
        (forall f g n y.
             (forall z. z < n ==> f z = g z)
             ==> (y IN s /\ (forall m. m < n ==> ~(f m = y)) <=>
                  y IN s /\ (forall m. m < n ==> ~(g m = y)))) /\
        (forall f n.
             (forall z.
                  z < n ==> f z IN s /\ (forall m. m < z ==> ~(f m = f z)))
             ==> (exists y. y IN s /\ (forall m. m < n ==> ~(f m = y)))) [sufficient]
        proof
          forall f n.
              (forall z.
                   z < n ==> f z IN s /\ (forall m. m < z ==> ~(f m = f z)))
              ==> (exists y. y IN s /\ (forall m. m < n ==> ~(f m = y))) [sufficient2]
          proof
            let f be num->A;
            let n be num;
            assume forall z. z < n ==> f z IN s /\ (forall m. m < z ==> ~(f m = f z)) [hyp2];
            INFINITE (s DIFF IMAGE f {m | m < n})
            ==> (exists y. y IN s /\ (forall m. m < n ==> ~(f m = y))) [sufficient4] by (DISCH_THEN ((o) MP_TAC (MATCH_MP INFINITE_NONEMPTY)) THEN SET_TAC []), hyp, hyp2;
            (FINITE (IMAGE f {m | m < n})
             ==> INFINITE (s DIFF IMAGE f {m | m < n}))
            ==> (exists y. y IN s /\ (forall m. m < n ==> ~(f m = y))) [sufficient3] by SIMP_TAC [FINITE_IMAGE; FINITE_NUMSEG_LT], hyp, hyp2, sufficient4;
          qed by FIRST_ASSUM
            ((o) ((o) MP_TAC (SPEC `IMAGE (f:num->A) {m | m < n}`))
               (MATCH_MP (REWRITE_RULE [IMP_CONJ] INFINITE_DIFF_FINITE))), hyp, hyp2, sufficient3;
        qed by SIMP_TAC [], hyp, sufficient2;
      qed by MATCH_MP_TAC (MATCH_MP WF_REC_EXISTS WF_num), sufficient;
      (exists (f :num->A).
           forall n.
               (f :num->A) n IN s /\
               (forall m. m < n ==> ~((f :num->A) m = (f :num->A) n)))
      ==> (exists (f :num->A).
               (forall x. (f :num->A) x IN s) /\
               (forall x y. (f :num->A) x = (f :num->A) y ==> x = y)) [second]
      proof
        forall f.
            (forall n. f n IN s /\ (forall m. m < n ==> ~(f m = f n)))
            ==> (forall x. f x IN s) /\ (forall x y. f x = f y ==> x = y) [sufficient5]
        proof
          let f be num->A;
          assume forall n. f n IN s /\ (forall m. m < n ==> ~(f m = f n)) [hyp3];
          (forall x. f x = f x ==> x = x) /\
          (forall x n. f x = f n ==> x = n <=> f n = f x ==> n = x) /\
          (forall x n. x < n ==> f x = f n ==> x = n) [sufficient7] by ASM SET_TAC [], hyp, hyp3;
          forall x y. f x = f y ==> x = y [sufficient6] by MATCH_MP_TAC WLOG_LT, sufficient7;
        qed by ASM_REWRITE_TAC [], hyp, hyp3, sufficient6;
      qed by MATCH_MP_TAC MONO_EXISTS, sufficient5;
    qed by SUBGOAL_THEN
      `?f:num->A. !n. f n IN s /\ !m. m < n ==> ~(f m = f n)`
      MP_TAC, hyp, first, second;
  end;
  (exists (f :num->A).
       (forall x. (f :num->A) x IN s) /\
       (forall x y. (f :num->A) x = (f :num->A) y ==> x = y))
  ==> INFINITE s [backward]
  proof
    now [sufficient8]
      let f be num->A;
      assume forall x. f x IN s [hyp4];
      assume forall x y. f x = f y ==> x = y [hyp5];
      thus INFINITE s
      proof
        exists s'. INFINITE s' /\ s' SUBSET s [sufficient9]
        proof
          take IMAGE f (:num);
        qed by (ASM_REWRITE_TAC [SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC [INFINITE_IMAGE_INJ; num_INFINITE]), hyp4, hyp5;
      qed by MATCH_MP_TAC INFINITE_SUPERSET, sufficient9;
    end;
  qed by STRIP_TAC, sufficient8;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Mapping between finite sets and lists.                                    *)
(* ------------------------------------------------------------------------- *)

let set_of_list = new_recursive_definition list_RECURSION
  `(set_of_list ([]:A list) = {}) /\
   (set_of_list (CONS (h:A) t) = h INSERT (set_of_list t))`;;

let list_of_set = new_definition
  `list_of_set s = @l:A list. set_of_list l = s /\ LENGTH l = CARD s`;;

let LIST_OF_SET_PROPERTIES = Miz3_inline.prove
 (`!s:A->bool. FINITE(s)
               ==> (set_of_list(list_of_set s) = s) /\
                   (LENGTH(list_of_set s) = CARD s)`,
  ("@binding:sets.ml:3797:4:LIST_OF_SET_PROPERTIES:0", {miz|!(s:A->bool). (FINITE s
==> set_of_list (list_of_set s) = s /\ LENGTH (list_of_set s) = CARD s)
proof
  forall (s :A->bool).
      FINITE (s :A->bool)
      ==> set_of_list
          (@l.
               set_of_list l = (s :A->bool) /\
               LENGTH l = CARD (s :A->bool)) =
          (s :A->bool) /\
          LENGTH
          (@l.
               set_of_list l = (s :A->bool) /\
               LENGTH l = CARD (s :A->bool)) =
          CARD (s :A->bool) [sufficient]
  proof
    forall (s :A->bool).
        FINITE (s :A->bool)
        ==> (exists l.
                 set_of_list l = (s :A->bool) /\
                 LENGTH l = CARD (s :A->bool)) [sufficient2]
    proof
      ((((/\) :bool->bool->bool)
        (((?) :((A)list->bool)->bool)
         (\(l :(A)list).
          ((((/\) :bool->bool->bool)
            ((((=) :(A->bool)->(A->bool)->bool)
              ((set_of_list :(A)list->A->bool) (l :(A)list)))
             (EMPTY :A->bool)))
           ((((=) :num->num->bool) ((LENGTH :(A)list->num) (l :(A)list)))
            ((CARD :(A->bool)->num) (EMPTY :A->bool)))))))
       (((!) :(A->bool)->bool)
        (\(x :A).
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((?) :((A)list->bool)->bool)
                (\(l :(A)list).
                 ((((/\) :bool->bool->bool)
                   ((((=) :(A->bool)->(A->bool)->bool)
                     ((set_of_list :(A)list->A->bool) (l :(A)list)))
                    (s :A->bool)))
                  ((((=) :num->num->bool)
                    ((LENGTH :(A)list->num) (l :(A)list)))
                   ((CARD :(A->bool)->num) (s :A->bool)))))))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
               ((FINITE :(A->bool)->bool) (s :A->bool)))))
            (((?) :((A)list->bool)->bool)
             (\(l :(A)list).
              ((((/\) :bool->bool->bool)
                ((((=) :(A->bool)->(A->bool)->bool)
                  ((set_of_list :(A)list->A->bool) (l :(A)list)))
                 ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))
               ((((=) :num->num->bool) ((LENGTH :(A)list->num) (l :(A)list)))
                ((CARD :(A->bool)->num)
                 ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))))))))))) [sufficient3]
      proof
        exists l.
            set_of_list l = ({} :A->bool) /\ LENGTH l = CARD ({} :A->bool) [first]
        proof
          take ([] :(A)list);
        qed by REWRITE_TAC [CARD_CLAUSES; LENGTH; set_of_list];
        now [second]
          let l be (A)list;
          let x be A;
          let s be A->bool;
          assume set_of_list l = s [hyp];
          assume LENGTH l = CARD s [hyp2];
          assume ~(x IN s) [hyp3];
          assume FINITE s [hyp4];
          thus exists l. set_of_list l = x INSERT s /\ LENGTH l = CARD (x INSERT s)
          proof
            take CONS x l;
            SUC (CARD s) = CARD (x INSERT s) [sufficient5] by (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP (CONJUNCT2 CARD_CLAUSES) th]) THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, hyp4;
            set_of_list (CONS x l) = x INSERT s /\ SUC (CARD s) = CARD (x INSERT s) [sufficient4] by ASM_REWRITE_TAC [set_of_list], hyp, hyp2, hyp3, hyp4, sufficient5;
          qed by ASM_REWRITE_TAC [LENGTH], hyp, hyp2, hyp3, hyp4, sufficient4;
        end;
      qed by REPEAT STRIP_TAC, first, second;
    qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient3;
  qed by CONV_TAC (BINDER_CONV (RAND_CONV SELECT_CONV)), sufficient2;
qed by REWRITE_TAC [list_of_set], sufficient;
|miz}));;

let SET_OF_LIST_OF_SET = Miz3_inline.prove
 (`!s:A->bool. FINITE(s) ==> (set_of_list(list_of_set s) = s)`,
  ("@binding:sets.ml:3811:4:SET_OF_LIST_OF_SET:0", {miz|!(s:A->bool). (FINITE s ==> set_of_list (list_of_set s) = s) by MESON_TAC [LIST_OF_SET_PROPERTIES];
|miz}));;

let LENGTH_LIST_OF_SET = Miz3_inline.prove
 (`!s:A->bool. FINITE(s) ==> (LENGTH(list_of_set s) = CARD s)`,
  ("@binding:sets.ml:3815:4:LENGTH_LIST_OF_SET:0", {miz|!(s:A->bool). (FINITE s ==> LENGTH (list_of_set s) = CARD s) by MESON_TAC [LIST_OF_SET_PROPERTIES];
|miz}));;

let MEM_LIST_OF_SET = Miz3_inline.prove
 (`!s:A->bool. FINITE(s) ==> !x. MEM x (list_of_set s) <=> x IN s`,
  ("@binding:sets.ml:3819:4:MEM_LIST_OF_SET:0", {miz|!(s:A->bool). (FINITE s ==> (forall x. MEM x (list_of_set s) <=> x IN s))
proof
  let s be A->bool;
  set_of_list (list_of_set s) = s
  ==> (forall x. MEM x (list_of_set s) <=> x IN s) [sufficient]
  proof
    forall x. MEM x (list_of_set s) <=> x IN set_of_list (list_of_set s) [sufficient2]
    proof
      forall l (x :A). MEM (x :A) l <=> (x :A) IN set_of_list l [sufficient3]
      proof
        (forall (x :A). MEM (x :A) [] <=> (x :A) IN set_of_list []) [base] by REWRITE_TAC [MEM; set_of_list; NOT_IN_EMPTY];
        now [step]
          let h be A;
          let t be (A)list;
          assume forall x. MEM x t <=> x IN set_of_list t [hyp];
          thus forall x. MEM x (CONS h t) <=> x IN set_of_list (CONS h t) by (REWRITE_TAC [MEM; set_of_list; NOT_IN_EMPTY] THEN ASM_REWRITE_TAC [IN_INSERT]), hyp;
        end;
      qed by LIST_INDUCT_TAC, base, step;
    qed by SPEC_TAC (`list_of_set(s:A->bool)`, `l:A list`), sufficient3;
  qed by DISCH_THEN
    (fun th -> GEN_REWRITE_TAC ((o) BINDER_CONV (funpow 2 RAND_CONV)) [GSYM th]), sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP SET_OF_LIST_OF_SET)), sufficient;
|miz}));;

let FINITE_SET_OF_LIST = Miz3_inline.prove
 (`!l:A list. FINITE(set_of_list l)`,
  ("@binding:sets.ml:3828:4:FINITE_SET_OF_LIST:0", {miz|!(l:(A)list). (FINITE (set_of_list l))
proof
  set P = (\l:(A)list. FINITE (set_of_list l));
  (P []) [empty] by SIMP_TAC, FINITE_RULES, set_of_list;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, FINITE_RULES, set_of_list, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let IN_SET_OF_LIST = Miz3_inline.prove
 (`!x l:A list. x IN (set_of_list l) <=> MEM x l`,
  ("@binding:sets.ml:3832:4:IN_SET_OF_LIST:0", {miz|!(x:A) l. (x IN set_of_list l <=> MEM x l)
proof
  let x be A;
  set P = (\l:(A)list. x IN set_of_list l <=> MEM x l);
  (P []) [empty] by SIMP_TAC, MEM, NOT_IN_EMPTY, set_of_list;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, IN_INSERT, MEM, set_of_list, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let SET_OF_LIST_APPEND = Miz3_inline.prove
 (`!l1 l2:A list.
        set_of_list(APPEND l1 l2) = set_of_list(l1) UNION set_of_list(l2)`,
  ("@binding:sets.ml:3838:4:SET_OF_LIST_APPEND:0", {miz|!(l1:(A)list) l2. (set_of_list (APPEND l1 l2) = set_of_list l1 UNION set_of_list l2) by REWRITE_TAC [EXTENSION; IN_SET_OF_LIST; IN_UNION; MEM_APPEND];
|miz}));;

let SET_OF_LIST_MAP = Miz3_inline.prove
 (`!(f:A->B) l. set_of_list(MAP f l) = IMAGE f (set_of_list l)`,
  ("@binding:sets.ml:3843:4:SET_OF_LIST_MAP:0", {miz|!(f:A->B) l. (set_of_list (MAP f l) = IMAGE f (set_of_list l))
proof
  let f be A->B;
  set P = (\l:(A)list. set_of_list (MAP f l) = IMAGE f (set_of_list l));
  (P []) [empty] by SIMP_TAC, IMAGE_CLAUSES, MAP, set_of_list;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, IMAGE_CLAUSES, MAP, set_of_list, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let SET_OF_LIST_EQ_EMPTY = Miz3_inline.prove
 (`!l:A list. set_of_list l = {} <=> l = []`,
  ("@binding:sets.ml:3848:4:SET_OF_LIST_EQ_EMPTY:0", {miz|!(l:(A)list). (set_of_list l = {} <=> l = [])
proof
  set P = (\l:(A)list. set_of_list l = {} <=> l = []);
  (P []) [empty] by SIMP_TAC, set_of_list;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, NOT_CONS_NIL, NOT_INSERT_EMPTY, set_of_list, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let LIST_OF_SET_EMPTY = Miz3_inline.prove
 (`list_of_set {}:A list = []`,
  ("@binding:sets.ml:3853:4:LIST_OF_SET_EMPTY:0", {miz|list_of_set {} = ([] :(A)list) by (REWRITE_TAC [GSYM LENGTH_EQ_NIL] THEN SIMP_TAC [LENGTH_LIST_OF_SET; FINITE_EMPTY; CARD_CLAUSES]);
|miz}));;

let LIST_OF_SET_SING = Miz3_inline.prove
 (`!a:A. list_of_set {a} = [a]`,
  ("@binding:sets.ml:3858:4:LIST_OF_SET_SING:0", {miz|!(a:A). (list_of_set {a} = [a])
proof
  let a be A;
  set P = (\y:(A)list. set_of_list y = {a} /\ LENGTH y = CARD {a} <=> y = [a]);
  (P []) [empty] by SIMP_TAC, CARD_CLAUSES, FINITE_EMPTY, LENGTH, NOT_CONS_NIL, NOT_IN_EMPTY, NOT_SUC;
  (!h. P [h]) [singleton] by (SIMP_TAC [CARD_CLAUSES; CONS_11; FINITE_EMPTY; LENGTH; set_of_list] THEN SET_TAC []);
  (!h k t. P (CONS h (CONS k t))) [longer] by SIMP_TAC, CARD_CLAUSES, CONS_11, FINITE_EMPTY, LENGTH, NOT_CONS_NIL, NOT_IN_EMPTY, NOT_SUC, SUC_INJ;
  !h t. P (CONS h t) [cons]
    by GEN_TAC THEN LIST_INDUCT_TAC, singleton, longer;
  !y. P y [unique] by LIST_INDUCT_TAC, empty, cons;
qed by REWRITE_TAC [list_of_set] THEN MATCH_MP_TAC SELECT_UNIQUE THEN BETA_TAC, unique;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Mappings from finite set enumerations to lists (no "setification").       *)
(* ------------------------------------------------------------------------- *)

let dest_setenum =
  let fn = splitlist (dest_binary "INSERT") in
  fun tm -> let l,n = fn tm in
            if is_const n && fst(dest_const n) = "EMPTY" then l
            else failwith "dest_setenum: not a finite set enumeration";;

let is_setenum = can dest_setenum;;

let mk_setenum =
  let insert_atm = `(INSERT):A->(A->bool)->(A->bool)`
  and nil_atm = `(EMPTY):A->bool` in
  fun (l,ty) ->
    let insert_tm = inst [ty,aty] insert_atm
    and nil_tm = inst [ty,aty] nil_atm in
    itlist (mk_binop insert_tm) l nil_tm;;

let mk_fset l = mk_setenum(l,type_of(hd l));;

(* ------------------------------------------------------------------------- *)
(* Pairwise property over sets and lists.                                    *)
(* ------------------------------------------------------------------------- *)

let pairwise = new_definition
  `pairwise r (s:A->bool) <=> !x y. x IN s /\ y IN s /\ ~(x = y) ==> r x y`;;

let PAIRWISE_EMPTY = Miz3_inline.prove
 (`!r:A->A->bool. pairwise r {} <=> T`,
  ("@binding:sets.ml:3897:4:PAIRWISE_EMPTY:0", {miz|!(r:A->A->bool). (pairwise r {} <=> true) by REWRITE_TAC [pairwise; NOT_IN_EMPTY];
|miz}));;

let PAIRWISE_SING = Miz3_inline.prove
 (`!r x:A. pairwise r {x} <=> T`,
  ("@binding:sets.ml:3901:4:PAIRWISE_SING:0", {miz|!(r:A->A->bool) x. (pairwise r {x} <=> true) by (REWRITE_TAC [pairwise; IN_SING] THEN MESON_TAC []);
|miz}));;

let PAIRWISE_IMP = Miz3_inline.prove
 (`!P Q s:A->bool.
        pairwise P s /\
        (!x y. x IN s /\ y IN s /\ P x y /\ ~(x = y) ==> Q x y)
        ==> pairwise Q s`,
  ("@binding:sets.ml:3905:4:PAIRWISE_IMP:0", {miz|!(P:A->A->bool) Q s. (pairwise P s /\
(forall x y. x IN s /\ y IN s /\ P x y /\ ~(x = y) ==> Q x y)
==> pairwise Q s) by (REWRITE_TAC [pairwise] THEN SET_TAC []);
|miz}));;

let PAIRWISE_MONO = Miz3_inline.prove
 (`!(r:A->A->bool) s t. pairwise r s /\ t SUBSET s ==> pairwise r t`,
  ("@binding:sets.ml:3912:4:PAIRWISE_MONO:0", {miz|!(r:A->A->bool) s t. (pairwise r s /\ t SUBSET s ==> pairwise r t) by (REWRITE_TAC [pairwise] THEN SET_TAC []);
|miz}));;

let PAIRWISE_AND = Miz3_inline.prove
 (`!R R' s. pairwise R s /\ pairwise R' s <=>
            pairwise (\x y:A. R x y /\ R' x y) s`,
  ("@binding:sets.ml:3916:4:PAIRWISE_AND:0", {miz|!(R:A->A->bool) R' s. (pairwise R s /\ pairwise R' s <=> pairwise (\x y. R x y /\ R' x y) s) by (REWRITE_TAC [pairwise] THEN SET_TAC []);
|miz}));;

let PAIRWISE_INSERT = Miz3_inline.prove
 (`!r x s.
        pairwise r (x INSERT s) <=>
        (!y:A. y IN s /\ ~(y = x) ==> r x y /\ r y x) /\
        pairwise r s`,
  ("@binding:sets.ml:3921:4:PAIRWISE_INSERT:0", {miz|!(r:A->A->bool) x s. (pairwise r (x INSERT s) <=>
(forall y. y IN s /\ ~(y = x) ==> r x y /\ r y x) /\ pairwise r s) by (REWRITE_TAC [pairwise; IN_INSERT] THEN MESON_TAC []);
|miz}));;

let PAIRWISE_INSERT_SYMMETRIC = Miz3_inline.prove
 (`!r (x:A) s.
        (!y. y IN s ==> (r x y <=> r y x))
        ==> (pairwise r (x INSERT s) <=>
             (!y. y IN s /\ ~(y = x) ==> r x y) /\ pairwise r s)`,
  ("@binding:sets.ml:3928:4:PAIRWISE_INSERT_SYMMETRIC:0", {miz|!(r:A->A->bool) x s. ((forall y. y IN s ==> (r x y <=> r y x))
==> (pairwise r (x INSERT s) <=>
     (forall y. y IN s /\ ~(y = x) ==> r x y) /\ pairwise r s)) by (REWRITE_TAC [PAIRWISE_INSERT] THEN MESON_TAC []);
|miz}));;

let PAIRWISE_IMAGE = Miz3_inline.prove
 (`!r (f:A->B).
        pairwise r (IMAGE f s) <=>
        pairwise (\x y. ~(f x = f y) ==> r (f x) (f y)) s`,
  ("@binding:sets.ml:3935:4:PAIRWISE_IMAGE:0", {miz|parameter s be A->bool;
!(r:B->B->bool) f. (pairwise r (IMAGE f s) <=>
pairwise (\x y. ~(f x = f y) ==> r (f x) (f y)) s) by (REWRITE_TAC [pairwise; IN_IMAGE] THEN MESON_TAC []);
|miz}));;

let PAIRWISE_UNION = Miz3_inline.prove
 (`!R s t. pairwise R (s UNION t) <=>
           pairwise R s /\ pairwise R t /\
           (!x y:A. x IN s DIFF t /\ y IN t DIFF s ==> R x y /\ R y x)`,
  ("@binding:sets.ml:3941:4:PAIRWISE_UNION:0", {miz|!(R:A->A->bool) s t. (pairwise R (s UNION t) <=>
pairwise R s /\
pairwise R t /\
(forall x y. x IN s DIFF t /\ y IN t DIFF s ==> R x y /\ R y x)) by (REWRITE_TAC [pairwise] THEN SET_TAC []);
|miz}));;

let PAIRWISE_CHAIN_UNIONS = Miz3_inline.prove
 (`!R:A->A->bool c.
        (!s. s IN c ==> pairwise R s) /\
        (!s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s)
        ==> pairwise R (UNIONS c)`,
  ("@binding:sets.ml:3947:4:PAIRWISE_CHAIN_UNIONS:0", {miz|!(R:A->A->bool) c. ((forall s. s IN c ==> pairwise R s) /\
(forall s t. s IN c /\ t IN c ==> s SUBSET t \/ t SUBSET s)
==> pairwise R (UNIONS c)) by (REWRITE_TAC [pairwise] THEN SET_TAC []);
|miz}));;

let DIFF_UNIONS_PAIRWISE_DISJOINT = Miz3_inline.prove
 (`!s t:(A->bool)->bool.
        pairwise DISJOINT s /\ t SUBSET s
        ==> UNIONS s DIFF UNIONS t = UNIONS(s DIFF t)`,
  ("@binding:sets.ml:3954:4:DIFF_UNIONS_PAIRWISE_DISJOINT:0", {miz|!(s:(A->bool)->bool) t. (pairwise DISJOINT s /\ t SUBSET s
==> UNIONS s DIFF UNIONS t = UNIONS (s DIFF t))
proof
  let s t be (A->bool)->bool;
  assume pairwise DISJOINT s /\ t SUBSET s [hyp];
  pairwise DISJOINT s [part] by MESON_TAC, hyp;
  t SUBSET s [part2] by MESON_TAC, hyp;
  UNIONS t UNION UNIONS (s DIFF t) = UNIONS s /\
  DISJOINT (UNIONS t) (UNIONS (s DIFF t)) [sufficient]
  proof
    thus UNIONS t UNION UNIONS (s DIFF t) = UNIONS s
    proof
      UNIONS (t UNION s DIFF t) = UNIONS s [sufficient6] by (AP_TERM_TAC THEN ASM SET_TAC []), part, part2;
    qed by REWRITE_TAC [GSYM UNIONS_UNION], sufficient6;
    thus DISJOINT (UNIONS t) (UNIONS (s DIFF t))
    proof
      forall x. x IN t ==> (forall x'. x' IN s DIFF t ==> x INTER x' = {}) [sufficient2]
      proof
        (forall x y. x IN s /\ y IN s /\ ~(x = y) ==> DISJOINT x y)
        ==> (forall x.
                 x IN t ==> (forall x'. x' IN s DIFF t ==> x INTER x' = {})) [sufficient3]
        proof
          (forall x y. x IN s /\ y IN s /\ ~(x = y) ==> x INTER y = {})
          ==> (forall x.
                   x IN t
                   ==> (forall x'. x' IN s /\ ~(x' IN t) ==> x INTER x' = {})) [sufficient4]
          proof
            assume forall x y. x IN s /\ y IN s /\ ~(x = y) ==> x INTER y = {} [hyp2];
            let x be A->bool;
            assume x IN t [hyp3];
            let x' be A->bool;
            assume x' IN s /\ ~(x' IN t) [hyp4];
            x' IN s [part3] by MESON_TAC, hyp4;
            ~(x' IN t) [part4] by MESON_TAC, hyp4;
            x IN s /\ x' IN s /\ ~(x = x') [sufficient5] by (REPEAT (thenl_ CONJ_TAC [ASM SET_TAC []; ALL_TAC]) THEN ASM_MESON_TAC []), part2, hyp3, part3, part4;
          qed by FIRST_X_ASSUM MATCH_MP_TAC, part2, hyp2, hyp3, part3, part4, sufficient5;
        qed by REWRITE_TAC [DISJOINT; IN_DIFF], sufficient4;
      qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [pairwise])), part, part2, sufficient3;
    qed by REWRITE_TAC [DISJOINT; INTER_UNIONS; EMPTY_UNIONS; FORALL_IN_GSPEC], sufficient2;
  end;
qed by MATCH_MP_TAC
  (SET_RULE `t UNION u = s /\ DISJOINT t u ==> s DIFF t = u`), sufficient;
|miz}));;

let INTER_UNIONS_PAIRWISE_DISJOINT = Miz3_inline.prove
 (`!s t:(A->bool)->bool.
        pairwise DISJOINT (s UNION t)
        ==> UNIONS s INTER UNIONS t = UNIONS(s INTER t)`,
  ("@binding:sets.ml:3968:4:INTER_UNIONS_PAIRWISE_DISJOINT:0", {miz|!(s:(A->bool)->bool) t. (pairwise DISJOINT (s UNION t)
==> UNIONS s INTER UNIONS t = UNIONS (s INTER t))
proof
  let s t be (A->bool)->bool;
  pairwise DISJOINT (s UNION t)
  ==> {y | exists x.
               x IN s /\ y IN {y | exists x'. x' IN t /\ y IN x INTER x'}} =
      UNIONS (s INTER t) [sufficient]
  proof
    pairwise DISJOINT (s UNION t)
    ==> (forall x.
             x IN
             {y | exists x.
                      x IN s /\
                      y IN {y | exists x'. x' IN t /\ y IN x INTER x'}} <=>
             x IN UNIONS (s INTER t)) [sufficient2]
    proof
      (forall x y.
           (x IN s \/ x IN t) /\ (y IN s \/ y IN t) /\ ~(x = y)
           ==> DISJOINT x y)
      ==> (forall x.
               (exists x'.
                    x' IN s /\ (exists x''. x'' IN t /\ x IN x' /\ x IN x'')) <=>
               (exists t'. (t' IN s /\ t' IN t) /\ x IN t')) [sufficient3]
      proof
        assume forall x y.
            (x IN s \/ x IN t) /\ (y IN s \/ y IN t) /\ ~(x = y)
            ==> DISJOINT x y [hyp];
        now [sufficient4]
          let z be A;
          thus (exists x. x IN s /\ (exists x'. x' IN t /\ z IN x /\ z IN x')) <=>
          (exists t'. (t' IN s /\ t' IN t) /\ z IN t')
          proof
            (exists x x'. x IN s /\ x' IN t /\ z IN x /\ z IN x') <=>
            (exists t'. (t' IN s /\ t' IN t) /\ z IN t') [sufficient5]
            proof
              (exists x x'. x IN s /\ x' IN t /\ z IN x /\ z IN x')
              ==> (exists t'. (t' IN s /\ t' IN t) /\ z IN t') [forward]
              proof
                forall x x'.
                    x IN s /\ x' IN t /\ z IN x /\ z IN x'
                    ==> (exists t'. (t' IN s /\ t' IN t) /\ z IN t') [sufficient6]
                proof
                  now [sufficient7]
                    let u v be A->bool;
                    thus u IN s /\ v IN t /\ z IN u /\ z IN v
                    ==> (exists t'. (t' IN s /\ t' IN t) /\ z IN t')
                    proof
                      assume u IN s /\ v IN t /\ z IN u /\ z IN v [hyp2];
                      (u IN s \/ u IN t) /\ (v IN s \/ v IN t) /\ ~(u = v) ==> DISJOINT u v [fact] by SPECL [`u:A->bool`; `v:A->bool`], hyp;
                      ((u IN s \/ u IN t) /\ (v IN s \/ v IN t) /\ ~(u = v) ==> DISJOINT u v)
                      ==> (exists t'. (t' IN s /\ t' IN t) /\ z IN t') [sufficient8]
                      proof
                        cases;
                        suppose u = v [case_hyp];
                        qed by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp2, case_hyp;
                        suppose ~(u = v) [case_hyp2];
                        qed by (ASM_REWRITE_TAC [] THEN ASM SET_TAC []), hyp2, case_hyp2;
                      end;
                    qed by MATCH_MP_TAC, sufficient8, fact;
                  end;
                qed by MAP_EVERY X_GEN_TAC [`u:A->bool`; `v:A->bool`], hyp, sufficient7;
              qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient6;
              (exists t'. (t' IN s /\ t' IN t) /\ z IN t')
              ==> (exists x x'. x IN s /\ x' IN t /\ z IN x /\ z IN x') [backward] by MESON_TAC [], hyp;
            qed by EQ_TAC, forward, backward;
          qed by REWRITE_TAC [RIGHT_AND_EXISTS_THM], sufficient5;
        end;
      qed by X_GEN_TAC `z:A`, hyp, sufficient4;
    qed by REWRITE_TAC [pairwise; IN_UNIONS; IN_INTER; IN_ELIM_THM; IN_UNION], sufficient3;
  qed by GEN_REWRITE_TAC RAND_CONV [EXTENSION], sufficient2;
qed by REWRITE_TAC [INTER_UNIONS; SIMPLE_IMAGE; UNIONS_IMAGE], sufficient;
|miz}));;

let PSUBSET_UNIONS_PAIRWISE_DISJOINT = Miz3_inline.prove
 (`!u v:(A->bool)->bool.
        pairwise DISJOINT v /\ u PSUBSET (v DELETE {})
        ==> UNIONS u PSUBSET UNIONS v`,
  ("@binding:sets.ml:3983:4:PSUBSET_UNIONS_PAIRWISE_DISJOINT:0", {miz|!(u:(A->bool)->bool) v. (pairwise DISJOINT v /\ u PSUBSET v DELETE {}
==> UNIONS u PSUBSET UNIONS v)
proof
  let u v be (A->bool)->bool;
  assume pairwise DISJOINT v /\ u PSUBSET v DELETE {} [hyp];
  pairwise DISJOINT v [part] by MESON_TAC, hyp;
  u PSUBSET v DELETE {} [part2] by MESON_TAC, hyp;
  UNIONS u SUBSET UNIONS v /\ ~(UNIONS v DIFF UNIONS u = {}) [sufficient]
  proof
    thus UNIONS u SUBSET UNIONS v by ASM SET_TAC [], part, part2;
    thus ~(UNIONS v DIFF UNIONS u = {})
    proof
      (pairwise DISJOINT v /\ u SUBSET v
       ==> UNIONS v DIFF UNIONS u = UNIONS (v DIFF u))
      ==> ~(UNIONS v DIFF UNIONS u = {}) [sufficient2]
      proof
        pairwise DISJOINT v /\ u SUBSET v [first] by ASM SET_TAC [], part, part2;
        UNIONS v DIFF UNIONS u = UNIONS (v DIFF u)
        ==> ~(UNIONS v DIFF UNIONS u = {}) [second]
        proof
          (exists a. a IN v DELETE {} /\ ~(a IN u))
          ==> ~(forall t. t IN v DIFF u ==> t = {}) [sufficient5] by (REWRITE_TAC [IN_DELETE; IN_DIFF] THEN MESON_TAC []), part, part2;
          ~(forall t. t IN v DIFF u ==> t = {}) [sufficient4] by FIRST_ASSUM ((o) ((o) MP_TAC CONJUNCT2) (GEN_REWRITE_RULE I [PSUBSET_ALT])), part, part2, sufficient5;
          ~(UNIONS (v DIFF u) = {}) [sufficient3] by REWRITE_TAC [EMPTY_UNIONS], sufficient4;
        qed by DISCH_THEN SUBST1_TAC, part, part2, sufficient3;
      qed by ANTS_TAC, part, part2, first, second;
    qed by W
      ((o)
         ((o)
            ((o)
               ((o) MP_TAC
                  (PART_MATCH ((o) lhand rand) DIFF_UNIONS_PAIRWISE_DISJOINT))
               lhand) rand) snd), part, part2, sufficient2;
  end;
qed by MATCH_MP_TAC
  (SET_RULE `u SUBSET v /\ ~(v DIFF u = {}) ==> u PSUBSET v`), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful idioms for being a suitable union/intersection of somethings.      *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("UNION_OF",(20,"right"));;
parse_as_infix("INTERSECTION_OF",(20,"right"));;

let UNION_OF = new_definition
 `P UNION_OF Q =
   \s:A->bool. ?u. P u /\ (!c. c IN u ==> Q c) /\ UNIONS u = s`;;

let INTERSECTION_OF = new_definition
 `P INTERSECTION_OF Q =
   \s:A->bool. ?u. P u /\ (!c. c IN u ==> Q c) /\ INTERS u = s`;;

let UNION_OF_INC = Miz3_inline.prove
 (`!P Q s:A->bool. P {s} /\ Q s ==> (P UNION_OF Q) s`,
  ("@binding:sets.ml:4012:4:UNION_OF_INC:0", {miz|!(P:((A->bool)->bool)->bool) Q s. (P {s} /\ Q s ==> (P UNION_OF Q) s)
proof
  let P be ((A->bool)->bool)->bool;
  let Q be (A->bool)->bool;
  let s be A->bool;
  assume P {s} /\ Q s [hyp];
  exists u. P u /\ (forall c. c IN u ==> Q c) /\ UNIONS u = s [sufficient]
  proof
    take {s};
  qed by ASM_SIMP_TAC [UNIONS_1; IN_SING], hyp;
qed by REWRITE_TAC [UNION_OF], sufficient;
|miz}));;

let INTERSECTION_OF_INC = Miz3_inline.prove
 (`!P Q s:A->bool. P {s} /\ Q s ==> (P INTERSECTION_OF Q) s`,
  ("@binding:sets.ml:4017:4:INTERSECTION_OF_INC:0", {miz|!(P:((A->bool)->bool)->bool) Q s. (P {s} /\ Q s ==> (P INTERSECTION_OF Q) s)
proof
  let P be ((A->bool)->bool)->bool;
  let Q be (A->bool)->bool;
  let s be A->bool;
  assume P {s} /\ Q s [hyp];
  exists u. P u /\ (forall c. c IN u ==> Q c) /\ INTERS u = s [sufficient]
  proof
    take {s};
  qed by ASM_SIMP_TAC [INTERS_1; IN_SING], hyp;
qed by REWRITE_TAC [INTERSECTION_OF], sufficient;
|miz}));;

let UNION_OF_MONO = Miz3_inline.prove
 (`!P Q Q' s:A->bool.
        (P UNION_OF Q) s /\ (!x. Q x ==> Q' x) ==> (P UNION_OF Q') s`,
  ("@binding:sets.ml:4022:4:UNION_OF_MONO:0", {miz|!(P:((A->bool)->bool)->bool) Q Q' s. ((P UNION_OF Q) s /\ (forall x. Q x ==> Q' x) ==> (P UNION_OF Q') s) by (REWRITE_TAC [UNION_OF] THEN MESON_TAC []);
|miz}));;

let INTERSECTION_OF_MONO = Miz3_inline.prove
 (`!P Q Q' s:A->bool.
        (P INTERSECTION_OF Q) s /\ (!x. Q x ==> Q' x)
        ==> (P INTERSECTION_OF Q') s`,
  ("@binding:sets.ml:4027:4:INTERSECTION_OF_MONO:0", {miz|!(P:((A->bool)->bool)->bool) Q Q' s. ((P INTERSECTION_OF Q) s /\ (forall x. Q x ==> Q' x)
==> (P INTERSECTION_OF Q') s) by (REWRITE_TAC [INTERSECTION_OF] THEN MESON_TAC []);
|miz}));;

let FORALL_UNION_OF = Miz3_inline.prove
 (`(!s:A->bool. (P UNION_OF Q) s ==> R s) <=>
   (!t. P t /\ (!c. c IN t ==> Q c) ==> R(UNIONS t))`,
  ("@binding:sets.ml:4033:4:FORALL_UNION_OF:0", {miz|parameter P be ((A->bool)->bool)->bool;
parameter Q R be (A->bool)->bool;
(forall s. (P UNION_OF Q) s ==> R s) <=>
(forall t. P t /\ (forall c. c IN t ==> Q c) ==> R (UNIONS t)) by (REWRITE_TAC [UNION_OF] THEN MESON_TAC []);
|miz}));;

let FORALL_INTERSECTION_OF = Miz3_inline.prove
 (`(!s:A->bool. (P INTERSECTION_OF Q) s ==> R s) <=>
   (!t. P t /\ (!c. c IN t ==> Q c) ==> R(INTERS t))`,
  ("@binding:sets.ml:4038:4:FORALL_INTERSECTION_OF:0", {miz|parameter P be ((A->bool)->bool)->bool;
parameter Q R be (A->bool)->bool;
(forall s. (P INTERSECTION_OF Q) s ==> R s) <=>
(forall t. P t /\ (forall c. c IN t ==> Q c) ==> R (INTERS t)) by (REWRITE_TAC [INTERSECTION_OF] THEN MESON_TAC []);
|miz}));;

let UNION_OF_EMPTY = Miz3_inline.prove
 (`!P Q:(A->bool)->bool. P {} ==> (P UNION_OF Q) {}`,
  ("@binding:sets.ml:4043:4:UNION_OF_EMPTY:0", {miz|!(P:((A->bool)->bool)->bool) Q. (P {} ==> (P UNION_OF Q) {})
proof
  let P be ((A->bool)->bool)->bool;
  let Q be (A->bool)->bool;
  assume P {} [hyp];
  exists u. P u /\ (forall c. c IN u ==> Q c) /\ UNIONS u = {} [sufficient]
  proof
    take ({} :(A->bool)->bool);
  qed by ASM_REWRITE_TAC [UNIONS_0; NOT_IN_EMPTY], hyp;
qed by REWRITE_TAC [UNION_OF], sufficient;
|miz}));;

let INTERSECTION_OF_EMPTY = Miz3_inline.prove
 (`!P Q:(A->bool)->bool. P {} ==> (P INTERSECTION_OF Q) UNIV`,
  ("@binding:sets.ml:4049:4:INTERSECTION_OF_EMPTY:0", {miz|!P Q. (P {} ==> (P INTERSECTION_OF Q) (:A))
proof
  let P be ((A->bool)->bool)->bool;
  let Q be (A->bool)->bool;
  assume P {} [hyp];
  exists u. P u /\ (forall c. c IN u ==> Q c) /\ INTERS u = (:A) [sufficient]
  proof
    take ({} :(A->bool)->bool);
  qed by ASM_REWRITE_TAC [INTERS_0; NOT_IN_EMPTY], hyp;
qed by REWRITE_TAC [INTERSECTION_OF], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The ARBITRARY and FINITE cases of UNION_OF / INTERSECTION_OF              *)
(* ------------------------------------------------------------------------- *)

let ARBITRARY = new_definition
 `ARBITRARY (s:(A->bool)->bool) <=> T`;;

let ARBITRARY_UNION_OF_ALT = Miz3_inline.prove
 (`!B s:A->bool.
        (ARBITRARY UNION_OF B) s <=>
        !x. x IN s ==>  ?u. u IN B /\ x IN u /\ u SUBSET s`,
  ("@binding:sets.ml:4062:4:ARBITRARY_UNION_OF_ALT:0", {miz|!(B:(A->bool)->bool) s. ((ARBITRARY UNION_OF B) s <=>
(forall x. x IN s ==> (exists u. u IN B /\ x IN u /\ u SUBSET s)))
proof
  let B be (A->bool)->bool;
  (forall s.
       (ARBITRARY UNION_OF B) s
       ==> (forall x.
                x IN s ==> (exists u. u IN B /\ x IN u /\ u SUBSET s))) /\
  (forall s.
       (forall x. x IN s ==> (exists u. u IN B /\ x IN u /\ u SUBSET s))
       ==> (ARBITRARY UNION_OF B) s) [sufficient]
  proof
    (forall t.
         (forall c. c IN t ==> B c)
         ==> (forall x.
                  x IN UNIONS t
                  ==> (exists u. u IN B /\ x IN u /\ u SUBSET UNIONS t))) /\
    (forall s.
         (forall x. x IN s ==> (exists u. u IN B /\ x IN u /\ u SUBSET s))
         ==> (ARBITRARY UNION_OF B) s) [sufficient2]
    proof
      thus forall t.
          (forall c. c IN t ==> B c)
          ==> (forall x.
                   x IN UNIONS t
                   ==> (exists u. u IN B /\ x IN u /\ u SUBSET UNIONS t)) by SET_TAC [];
      thus forall s.
          (forall x. x IN s ==> (exists u. u IN B /\ x IN u /\ u SUBSET s))
          ==> (ARBITRARY UNION_OF B) s
      proof
        let s be A->bool;
        assume forall x. x IN s ==> (exists u. u IN B /\ x IN u /\ u SUBSET s) [hyp];
        exists u. (forall c. c IN u ==> B c) /\ UNIONS u = s [sufficient3]
        proof
          take {u | u IN B /\ u SUBSET s};
        qed by ASM SET_TAC [], hyp;
      qed by REWRITE_TAC [ARBITRARY; UNION_OF], sufficient3;
    end;
  qed by REWRITE_TAC [FORALL_UNION_OF; ARBITRARY], sufficient2;
qed by REWRITE_TAC
  [FORALL_AND_THM; TAUT `(p <=> q) <=> (p ==> q) /\ (q ==> p)`], sufficient;
|miz}));;

let ARBITRARY_UNION_OF_EMPTY = Miz3_inline.prove
 (`!P:(A->bool)->bool. (ARBITRARY UNION_OF P) {}`,
  ("@binding:sets.ml:4074:4:ARBITRARY_UNION_OF_EMPTY:0", {miz|!(P:(A->bool)->bool). ((ARBITRARY UNION_OF P) {}) by SIMP_TAC [UNION_OF_EMPTY; ARBITRARY];
|miz}));;

let ARBITRARY_INTERSECTION_OF_EMPTY = Miz3_inline.prove
 (`!P:(A->bool)->bool. (ARBITRARY INTERSECTION_OF P) UNIV`,
  ("@binding:sets.ml:4078:4:ARBITRARY_INTERSECTION_OF_EMPTY:0", {miz|!P. ((ARBITRARY INTERSECTION_OF P) (:A)) by SIMP_TAC [INTERSECTION_OF_EMPTY; ARBITRARY];
|miz}));;

let ARBITRARY_UNION_OF_INC = Miz3_inline.prove
 (`!P s:A->bool. P s ==> (ARBITRARY UNION_OF P) s`,
  ("@binding:sets.ml:4082:4:ARBITRARY_UNION_OF_INC:0", {miz|!(P:(A->bool)->bool) s. (P s ==> (ARBITRARY UNION_OF P) s) by SIMP_TAC [UNION_OF_INC; ARBITRARY];
|miz}));;

let ARBITRARY_INTERSECTION_OF_INC = Miz3_inline.prove
 (`!P s:A->bool. P s ==> (ARBITRARY INTERSECTION_OF P) s`,
  ("@binding:sets.ml:4086:4:ARBITRARY_INTERSECTION_OF_INC:0", {miz|!(P:(A->bool)->bool) s. (P s ==> (ARBITRARY INTERSECTION_OF P) s) by SIMP_TAC [INTERSECTION_OF_INC; ARBITRARY];
|miz}));;

let ARBITRARY_UNION_OF_COMPLEMENT = Miz3_inline.prove
 (`!P s. (ARBITRARY UNION_OF P) s <=>
         (ARBITRARY INTERSECTION_OF (\s. P((:A) DIFF s))) ((:A) DIFF s)`,
  ("@binding:sets.ml:4090:4:ARBITRARY_UNION_OF_COMPLEMENT:0", {miz|!P s. ((ARBITRARY UNION_OF P) s <=>
(ARBITRARY INTERSECTION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF s))
proof
  let P be (A->bool)->bool;
  let s be A->bool;
  (exists u. ARBITRARY u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s) <=>
  (exists u.
       ARBITRARY u /\
       (forall c. c IN u ==> P ((:A) DIFF c)) /\
       INTERS u = (:A) DIFF s) [sufficient]
  proof
    (exists u. ARBITRARY u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s)
    ==> (exists u.
             ARBITRARY u /\
             (forall c. c IN u ==> P ((:A) DIFF c)) /\
             INTERS u = (:A) DIFF s) [forward]
    proof
      now [sufficient2]
        let u be (A->bool)->bool;
        assume ARBITRARY u [hyp];
        assume forall c. c IN u ==> P c [hyp2];
        assume UNIONS u = s [hyp3];
        thus exists u.
            ARBITRARY u /\
            (forall c. c IN u ==> P ((:A) DIFF c)) /\
            INTERS u = (:A) DIFF s
        proof
          take IMAGE (\c. (:A) DIFF c) u;
          (:A) DIFF UNIONS {(:A) DIFF t | t IN IMAGE (\c. (:A) DIFF c) u} =
          (:A) DIFF s [sufficient4] by (REWRITE_TAC
            [SET_RULE `{f y | y IN IMAGE g s} = IMAGE (\x. f(g x)) s`] THEN ASM_REWRITE_TAC [IMAGE_ID; COMPL_COMPL]), hyp, hyp2, hyp3;
          INTERS (IMAGE (\c. (:A) DIFF c) u) = (:A) DIFF s [sufficient3] by ONCE_REWRITE_TAC [UNIONS_INTERS; INTERS_UNIONS], sufficient4;
        qed by ASM_SIMP_TAC [ARBITRARY; FORALL_IN_IMAGE; COMPL_COMPL], hyp, hyp2, hyp3, sufficient3;
      end;
    qed by DISCH_THEN (X_CHOOSE_THEN `u:(A->bool)->bool` STRIP_ASSUME_TAC), sufficient2;
    (exists u.
         ARBITRARY u /\
         (forall c. c IN u ==> P ((:A) DIFF c)) /\
         INTERS u = (:A) DIFF s)
    ==> (exists u.
             ARBITRARY u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s) [backward]
    proof
      now [sufficient5]
        let u be (A->bool)->bool;
        assume ARBITRARY u [hyp4];
        assume forall c. c IN u ==> P ((:A) DIFF c) [hyp5];
        assume INTERS u = (:A) DIFF s [hyp6];
        thus exists u. ARBITRARY u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s
        proof
          take IMAGE (\c. (:A) DIFF c) u;
          (:A) DIFF INTERS {(:A) DIFF t | t IN IMAGE (\c. (:A) DIFF c) u} = s [sufficient7] by (REWRITE_TAC
            [SET_RULE `{f y | y IN IMAGE g s} = IMAGE (\x. f(g x)) s`] THEN ASM_REWRITE_TAC [IMAGE_ID; COMPL_COMPL]), hyp4, hyp5, hyp6;
          UNIONS (IMAGE (\c. (:A) DIFF c) u) = s [sufficient6] by ONCE_REWRITE_TAC [UNIONS_INTERS; INTERS_UNIONS], sufficient7;
        qed by ASM_SIMP_TAC [ARBITRARY; FORALL_IN_IMAGE; COMPL_COMPL], hyp4, hyp5, hyp6, sufficient6;
      end;
    qed by DISCH_THEN (X_CHOOSE_THEN `u:(A->bool)->bool` STRIP_ASSUME_TAC), sufficient5;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [UNION_OF; INTERSECTION_OF], sufficient;
|miz}));;

let ARBITRARY_INTERSECTION_OF_COMPLEMENT = Miz3_inline.prove
 (`!P s. (ARBITRARY INTERSECTION_OF P) s <=>
         (ARBITRARY UNION_OF (\s. P((:A) DIFF s))) ((:A) DIFF s)`,
  ("@binding:sets.ml:4102:4:ARBITRARY_INTERSECTION_OF_COMPLEMENT:0", {miz|!P s. ((ARBITRARY INTERSECTION_OF P) s <=>
(ARBITRARY UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF s)) by REWRITE_TAC [ARBITRARY_UNION_OF_COMPLEMENT; ETA_AX; COMPL_COMPL];
|miz}));;

let ARBITRARY_UNION_OF_IDEMPOT = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        ARBITRARY UNION_OF ARBITRARY UNION_OF P = ARBITRARY UNION_OF P`,
  ("@binding:sets.ml:4108:4:ARBITRARY_UNION_OF_IDEMPOT:0", {miz|!(P:(A->bool)->bool). (ARBITRARY UNION_OF ARBITRARY UNION_OF P = ARBITRARY UNION_OF P)
proof
  let P be (A->bool)->bool;
  forall x.
      (ARBITRARY UNION_OF ARBITRARY UNION_OF P) x <=>
      (ARBITRARY UNION_OF P) x [sufficient]
  proof
    now [sufficient2]
      let s be A->bool;
      thus (ARBITRARY UNION_OF ARBITRARY UNION_OF P) s <=>
      (ARBITRARY UNION_OF P) s
      proof
        (ARBITRARY UNION_OF ARBITRARY UNION_OF P) s
        ==> (ARBITRARY UNION_OF P) s [forward]
        proof
          forall u.
              ARBITRARY u /\
              (forall c.
                   c IN u
                   ==> (exists u.
                            ARBITRARY u /\
                            (forall c. c IN u ==> P c) /\
                            UNIONS u = c)) /\
              UNIONS u = s
              ==> (exists u.
                       ARBITRARY u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s) [sufficient3]
          proof
            let u be (A->bool)->bool;
            now [sufficient4]
              assume ARBITRARY u [hyp];
              thus (forall c.
                   c IN u
                   ==> (exists u.
                            ARBITRARY u /\ (forall c. c IN u ==> P c) /\ UNIONS u = c)) /\
              UNIONS u = s
              ==> (exists u.
                       ARBITRARY u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s)
              proof
                (forall c.
                     c IN u
                     ==> (exists u.
                              ARBITRARY u /\ (forall c. c IN u ==> P c) /\ UNIONS u = c))
                ==> (exists u'.
                         ARBITRARY u' /\
                         (forall c. c IN u' ==> P c) /\
                         UNIONS u' = UNIONS u) [sufficient5]
                proof
                  (forall c.
                       exists u'.
                           c IN u
                           ==> ARBITRARY u' /\
                               (forall c. c IN u' ==> P c) /\
                               UNIONS u' = c)
                  ==> (exists u'.
                           ARBITRARY u' /\
                           (forall c. c IN u' ==> P c) /\
                           UNIONS u' = UNIONS u) [sufficient6]
                  proof
                    forall u'.
                        (forall c.
                             c IN u
                             ==> ARBITRARY (u' c) /\
                                 (forall c'. c' IN u' c ==> P c') /\
                                 UNIONS (u' c) = c)
                        ==> (exists u'.
                                 ARBITRARY u' /\
                                 (forall c. c IN u' ==> P c) /\
                                 UNIONS u' = UNIONS u) [sufficient7]
                    proof
                      now [sufficient8]
                        let f be (A->bool)->(A->bool)->bool;
                        thus (forall c.
                             c IN u
                             ==> ARBITRARY (f c) /\
                                 (forall c'. c' IN f c ==> P c') /\
                                 UNIONS (f c) = c)
                        ==> (exists u'.
                                 ARBITRARY u' /\
                                 (forall c. c IN u' ==> P c) /\
                                 UNIONS u' = UNIONS u)
                        proof
                          assume forall c.
                              c IN u
                              ==> ARBITRARY (f c) /\
                                  (forall c'. c' IN f c ==> P c') /\
                                  UNIONS (f c) = c [hyp2];
                          take IMAGE SND {s,t | s IN u /\ t IN f s};
                          (forall c. c IN IMAGE SND {s,t | s IN u /\ t IN f s} ==> P c) /\
                          UNIONS (IMAGE SND {s,t | s IN u /\ t IN f s}) = UNIONS u [sufficient9]
                          proof
                            (forall s t. s IN u /\ t IN f s ==> P t) /\
                            UNIONS (IMAGE SND {s,t | s IN u /\ t IN f s}) = UNIONS u [sufficient10]
                            proof
                              thus forall s t. s IN u /\ t IN f s ==> P t by ASM SET_TAC [], hyp, hyp2;
                              thus UNIONS (IMAGE SND {s,t | s IN u /\ t IN f s}) = UNIONS u
                              proof
                                {y | exists x. x IN {s,t | s IN u /\ t IN f s} /\ y IN SND x} =
                                UNIONS u [sufficient11] by (REWRITE_TAC [EXISTS_IN_GSPEC] THEN ASM SET_TAC []), hyp, hyp2;
                              qed by REWRITE_TAC [UNIONS_IMAGE], sufficient11;
                            end;
                          qed by REWRITE_TAC [FORALL_IN_IMAGE; FORALL_IN_GSPEC], sufficient10;
                        qed by ASM_SIMP_TAC [ARBITRARY], hyp, hyp2, sufficient9;
                      end;
                    qed by X_GEN_TAC `f:(A->bool)->(A->bool)->bool`, hyp, sufficient8;
                  qed by REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM], sufficient7;
                qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM], hyp, sufficient6;
              qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ((o) SUBST1_TAC SYM)), hyp, sufficient5;
            end;
          qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient4;
        qed by REWRITE_TAC [UNION_OF; LEFT_IMP_EXISTS_THM], sufficient3;
        (ARBITRARY UNION_OF P) s
        ==> (ARBITRARY UNION_OF ARBITRARY UNION_OF P) s [backward] by REWRITE_TAC [ARBITRARY_UNION_OF_INC];
      qed by EQ_TAC, forward, backward;
    end;
  qed by X_GEN_TAC `s:A->bool`, sufficient2;
qed by REWRITE_TAC [FUN_EQ_THM], sufficient;
|miz}));;

let ARBITRARY_INTERSECTION_OF_IDEMPOT = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        ARBITRARY INTERSECTION_OF ARBITRARY INTERSECTION_OF P =
        ARBITRARY INTERSECTION_OF P`,
  ("@binding:sets.ml:4127:4:ARBITRARY_INTERSECTION_OF_IDEMPOT:0", {miz|!(P:(A->bool)->bool). (ARBITRARY INTERSECTION_OF ARBITRARY INTERSECTION_OF P =
ARBITRARY INTERSECTION_OF P) by REWRITE_TAC [COMPL_COMPL; ETA_AX; REWRITE_RULE [GSYM FUN_EQ_THM; ETA_AX] ARBITRARY_INTERSECTION_OF_COMPLEMENT; ARBITRARY_UNION_OF_IDEMPOT];
|miz}));;

let ARBITRARY_UNION_OF_UNIONS = Miz3_inline.prove
 (`!P u:(A->bool)->bool.
        (!s. s IN u ==> (ARBITRARY UNION_OF P) s)
        ==> (ARBITRARY UNION_OF P) (UNIONS u)`,
  ("@binding:sets.ml:4135:4:ARBITRARY_UNION_OF_UNIONS:0", {miz|!(P:(A->bool)->bool) u. ((forall s. s IN u ==> (ARBITRARY UNION_OF P) s)
==> (ARBITRARY UNION_OF P) (UNIONS u))
proof
  let P u be (A->bool)->bool;
  assume forall s. s IN u ==> (ARBITRARY UNION_OF P) s [hyp];
  (ARBITRARY UNION_OF ARBITRARY UNION_OF P) (UNIONS u) [sufficient]
  proof
    (\s.
         exists u.
             ARBITRARY u /\
             (forall c. c IN u ==> (ARBITRARY UNION_OF P) c) /\
             UNIONS u = s)
    (UNIONS u) [sufficient2]
    proof
      exists u'.
          ARBITRARY u' /\
          (forall c. c IN u' ==> (ARBITRARY UNION_OF P) c) /\
          UNIONS u' = UNIONS u [sufficient3]
      proof
        take u;
      qed by ASM_REWRITE_TAC [ARBITRARY], hyp;
    qed by REWRITE_TAC [], sufficient3;
  qed by ONCE_REWRITE_TAC [UNION_OF], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM ARBITRARY_UNION_OF_IDEMPOT], sufficient;
|miz}));;

let ARBITRARY_UNION_OF_UNION = Miz3_inline.prove
 (`!P s t:A->bool.
        (ARBITRARY UNION_OF P) s /\ (ARBITRARY UNION_OF P) t
        ==> (ARBITRARY UNION_OF P) (s UNION t)`,
  ("@binding:sets.ml:4143:4:ARBITRARY_UNION_OF_UNION:0", {miz|!(P:(A->bool)->bool) s t. ((ARBITRARY UNION_OF P) s /\ (ARBITRARY UNION_OF P) t
==> (ARBITRARY UNION_OF P) (s UNION t))
proof
  let P be (A->bool)->bool;
  let s t be A->bool;
  assume (ARBITRARY UNION_OF P) s /\ (ARBITRARY UNION_OF P) t [hyp];
  forall s'. s' IN {s, t} ==> (ARBITRARY UNION_OF P) s' [sufficient2] by (ASM_REWRITE_TAC [ARBITRARY; FORALL_IN_INSERT] THEN REWRITE_TAC [ARBITRARY; NOT_IN_EMPTY]), hyp;
  (ARBITRARY UNION_OF P) (UNIONS {s, t}) [sufficient] by MATCH_MP_TAC ARBITRARY_UNION_OF_UNIONS, sufficient2;
qed by REWRITE_TAC [GSYM UNIONS_2], sufficient;
|miz}));;

let ARBITRARY_INTERSECTION_OF_INTERS = Miz3_inline.prove
 (`!P u:(A->bool)->bool.
        (!s. s IN u ==> (ARBITRARY INTERSECTION_OF P) s)
        ==> (ARBITRARY INTERSECTION_OF P) (INTERS u)`,
  ("@binding:sets.ml:4152:4:ARBITRARY_INTERSECTION_OF_INTERS:0", {miz|!(P:(A->bool)->bool) u. ((forall s. s IN u ==> (ARBITRARY INTERSECTION_OF P) s)
==> (ARBITRARY INTERSECTION_OF P) (INTERS u))
proof
  let P u be (A->bool)->bool;
  assume forall s. s IN u ==> (ARBITRARY INTERSECTION_OF P) s [hyp];
  (ARBITRARY INTERSECTION_OF ARBITRARY INTERSECTION_OF P) (INTERS u) [sufficient]
  proof
    (\s.
         exists u.
             ARBITRARY u /\
             (forall c. c IN u ==> (ARBITRARY INTERSECTION_OF P) c) /\
             INTERS u = s)
    (INTERS u) [sufficient2]
    proof
      exists u'.
          ARBITRARY u' /\
          (forall c. c IN u' ==> (ARBITRARY INTERSECTION_OF P) c) /\
          INTERS u' = INTERS u [sufficient3]
      proof
        take u;
      qed by ASM_REWRITE_TAC [ARBITRARY], hyp;
    qed by REWRITE_TAC [], sufficient3;
  qed by ONCE_REWRITE_TAC [INTERSECTION_OF], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM ARBITRARY_INTERSECTION_OF_IDEMPOT], sufficient;
|miz}));;

let ARBITRARY_INTERSECTION_OF_INTER = Miz3_inline.prove
 (`!P s t:A->bool.
        (ARBITRARY INTERSECTION_OF P) s /\ (ARBITRARY INTERSECTION_OF P) t
        ==> (ARBITRARY INTERSECTION_OF P) (s INTER t)`,
  ("@binding:sets.ml:4161:4:ARBITRARY_INTERSECTION_OF_INTER:0", {miz|!(P:(A->bool)->bool) s t. ((ARBITRARY INTERSECTION_OF P) s /\ (ARBITRARY INTERSECTION_OF P) t
==> (ARBITRARY INTERSECTION_OF P) (s INTER t))
proof
  let P be (A->bool)->bool;
  let s t be A->bool;
  assume (ARBITRARY INTERSECTION_OF P) s /\ (ARBITRARY INTERSECTION_OF P) t [hyp];
  forall s'. s' IN {s, t} ==> (ARBITRARY INTERSECTION_OF P) s' [sufficient2] by (ASM_REWRITE_TAC [ARBITRARY; FORALL_IN_INSERT] THEN REWRITE_TAC [ARBITRARY; NOT_IN_EMPTY]), hyp;
  (ARBITRARY INTERSECTION_OF P) (INTERS {s, t}) [sufficient] by MATCH_MP_TAC ARBITRARY_INTERSECTION_OF_INTERS, sufficient2;
qed by REWRITE_TAC [GSYM INTERS_2], sufficient;
|miz}));;

let ARBITRARY_UNION_OF_INTER_EQ = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        (!s t. (ARBITRARY UNION_OF P) s /\ (ARBITRARY UNION_OF P) t
               ==> (ARBITRARY UNION_OF P) (s INTER t)) <=>
        (!s t. P s /\ P t ==> (ARBITRARY UNION_OF P) (s INTER t))`,
  ("@binding:sets.ml:4170:4:ARBITRARY_UNION_OF_INTER_EQ:0", {miz|!(P:(A->bool)->bool). ((forall s t.
     (ARBITRARY UNION_OF P) s /\ (ARBITRARY UNION_OF P) t
     ==> (ARBITRARY UNION_OF P) (s INTER t)) <=>
(forall s t. P s /\ P t ==> (ARBITRARY UNION_OF P) (s INTER t)))
proof
  let P be (A->bool)->bool;
  (forall s t.
       (ARBITRARY UNION_OF P) s /\ (ARBITRARY UNION_OF P) t
       ==> (ARBITRARY UNION_OF P) (s INTER t))
  ==> (forall s t. P s /\ P t ==> (ARBITRARY UNION_OF P) (s INTER t)) [forward] by MESON_TAC [ARBITRARY_UNION_OF_INC];
  now [backward]
    assume forall s t. P s /\ P t ==> (ARBITRARY UNION_OF P) (s INTER t) [hyp];
    thus forall s t.
        (ARBITRARY UNION_OF P) s /\ (ARBITRARY UNION_OF P) t
        ==> (ARBITRARY UNION_OF P) (s INTER t)
    proof
      let s t be A->bool;
      (\s.
           exists u.
               ARBITRARY u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s)
      s /\
      (\s.
           exists u.
               ARBITRARY u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s)
      t
      ==> (ARBITRARY UNION_OF P) (s INTER t) [sufficient]
      proof
        (exists u. ARBITRARY u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s) /\
        (exists u. ARBITRARY u /\ (forall c. c IN u ==> P c) /\ UNIONS u = t)
        ==> (ARBITRARY UNION_OF P) (s INTER t) [sufficient2]
        proof
          now [sufficient3]
            let u' u be (A->bool)->bool;
            assume ARBITRARY u [hyp2];
            assume forall c. c IN u ==> P c [hyp3];
            assume s = UNIONS u [hyp4];
            assume ARBITRARY u' [hyp5];
            assume forall c. c IN u' ==> P c [hyp6];
            assume t = UNIONS u' [hyp7];
            thus (ARBITRARY UNION_OF P) (s INTER t)
            proof
              (ARBITRARY UNION_OF P)
              (UNIONS {UNIONS {x INTER x' | x' IN u'} | x IN u}) [sufficient4] by REPLICATE_TAC 2
                (then_
                   (then_ (MATCH_MP_TAC ARBITRARY_UNION_OF_UNIONS)
                      (ASM_SIMP_TAC [SIMPLE_IMAGE; ARBITRARY; FORALL_IN_IMAGE]))
                   (REPEAT STRIP_TAC)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
            qed by ASM_REWRITE_TAC [INTER_UNIONS], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient4;
          end;
        qed by DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM), hyp, sufficient3;
      qed by REWRITE_TAC [], sufficient2;
    qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [UNION_OF], hyp, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let ARBITRARY_UNION_OF_INTER = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        (!s t. P s /\ P t ==> P(s INTER t))
        ==> (!s t. (ARBITRARY UNION_OF P) s /\ (ARBITRARY UNION_OF P) t
                   ==> (ARBITRARY UNION_OF P) (s INTER t))`,
  ("@binding:sets.ml:4186:4:ARBITRARY_UNION_OF_INTER:0", {miz|!(P:(A->bool)->bool). ((forall s t. P s /\ P t ==> P (s INTER t))
==> (forall s t.
         (ARBITRARY UNION_OF P) s /\ (ARBITRARY UNION_OF P) t
         ==> (ARBITRARY UNION_OF P) (s INTER t))) by (REWRITE_TAC [ARBITRARY_UNION_OF_INTER_EQ] THEN MESON_TAC [ARBITRARY_UNION_OF_INC]);
|miz}));;

let ARBITRARY_INTERSECTION_OF_UNION_EQ = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        (!s t. (ARBITRARY INTERSECTION_OF P) s /\
               (ARBITRARY INTERSECTION_OF P) t
               ==> (ARBITRARY INTERSECTION_OF P) (s UNION t)) <=>
        (!s t. P s /\ P t ==> (ARBITRARY INTERSECTION_OF P) (s UNION t))`,
  ("@binding:sets.ml:4194:4:ARBITRARY_INTERSECTION_OF_UNION_EQ:0", {miz|!(P:(A->bool)->bool). ((forall s t.
     (ARBITRARY INTERSECTION_OF P) s /\ (ARBITRARY INTERSECTION_OF P) t
     ==> (ARBITRARY INTERSECTION_OF P) (s UNION t)) <=>
(forall s t. P s /\ P t ==> (ARBITRARY INTERSECTION_OF P) (s UNION t)))
proof
  forall P.
      (forall s t.
           P ((:A) DIFF s) /\ P ((:A) DIFF t)
           ==> (ARBITRARY UNION_OF (\s. P ((:A) DIFF s)))
               ((:A) DIFF ((:A) DIFF s UNION (:A) DIFF t))) <=>
      (forall s t.
           P s /\ P t
           ==> (ARBITRARY UNION_OF (\s. P ((:A) DIFF s)))
               ((:A) DIFF
                ((:A) DIFF ((:A) DIFF s) UNION (:A) DIFF ((:A) DIFF t)))) [sufficient5] by REWRITE_TAC [MESON [COMPL_COMPL] `(!s. P(UNIV DIFF s)) <=> (!s. P s)`; COMPL_COMPL];
  forall P.
      (forall s t.
           P ((:A) DIFF s) /\ P ((:A) DIFF t)
           ==> (ARBITRARY UNION_OF (\s. P ((:A) DIFF s))) (s INTER t)) <=>
      (forall s t.
           P s /\ P t
           ==> (ARBITRARY UNION_OF (\s. P ((:A) DIFF s)))
               (((:A) DIFF s) INTER ((:A) DIFF t))) [sufficient4] by REWRITE_TAC
    [SET_RULE
       `s INTER t = UNIV DIFF ((UNIV DIFF s) UNION (UNIV DIFF t))`], sufficient5;
  forall P.
      (forall s t.
           (ARBITRARY UNION_OF (\s. P ((:A) DIFF s))) s /\
           (ARBITRARY UNION_OF (\s. P ((:A) DIFF s))) t
           ==> (ARBITRARY UNION_OF (\s. P ((:A) DIFF s))) (s INTER t)) <=>
      (forall s t.
           P s /\ P t
           ==> (ARBITRARY UNION_OF (\s. P ((:A) DIFF s)))
               (((:A) DIFF s) INTER ((:A) DIFF t))) [sufficient3] by REWRITE_TAC [ARBITRARY_UNION_OF_INTER_EQ], sufficient4;
  forall P.
      (forall s t.
           (ARBITRARY UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF s) /\
           (ARBITRARY UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF t)
           ==> (ARBITRARY UNION_OF (\s. P ((:A) DIFF s)))
               (((:A) DIFF s) INTER ((:A) DIFF t))) <=>
      (forall s t.
           P s /\ P t
           ==> (ARBITRARY UNION_OF (\s. P ((:A) DIFF s)))
               (((:A) DIFF s) INTER ((:A) DIFF t))) [sufficient2] by REWRITE_TAC
    [MESON [COMPL_COMPL] `(!s. P(UNIV DIFF s)) <=> (!s. P s)`], sufficient3;
  forall P.
      (forall s t.
           (ARBITRARY UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF s) /\
           (ARBITRARY UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF t)
           ==> (ARBITRARY UNION_OF (\s. P ((:A) DIFF s)))
               ((:A) DIFF (s UNION t))) <=>
      (forall s t.
           P s /\ P t
           ==> (ARBITRARY UNION_OF (\s. P ((:A) DIFF s)))
               ((:A) DIFF (s UNION t))) [sufficient] by REWRITE_TAC
    [SET_RULE
       `UNIV DIFF (s UNION t) = (UNIV DIFF s) INTER (UNIV DIFF t)`], sufficient2;
qed by ONCE_REWRITE_TAC [ARBITRARY_INTERSECTION_OF_COMPLEMENT], sufficient;
|miz}));;

let ARBITRARY_INTERSECTION_OF_UNION = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        (!s t. P s /\ P t ==> P(s UNION t))
        ==> (!s t. (ARBITRARY INTERSECTION_OF P) s /\
                   (ARBITRARY INTERSECTION_OF P) t
                   ==> (ARBITRARY INTERSECTION_OF P) (s UNION t))`,
  ("@binding:sets.ml:4210:4:ARBITRARY_INTERSECTION_OF_UNION:0", {miz|!(P:(A->bool)->bool). ((forall s t. P s /\ P t ==> P (s UNION t))
==> (forall s t.
         (ARBITRARY INTERSECTION_OF P) s /\
         (ARBITRARY INTERSECTION_OF P) t
         ==> (ARBITRARY INTERSECTION_OF P) (s UNION t))) by (REWRITE_TAC [ARBITRARY_INTERSECTION_OF_UNION_EQ] THEN MESON_TAC [ARBITRARY_INTERSECTION_OF_INC]);
|miz}));;

let FINITE_UNION_OF_EMPTY = Miz3_inline.prove
 (`!P:(A->bool)->bool. (FINITE UNION_OF P) {}`,
  ("@binding:sets.ml:4219:4:FINITE_UNION_OF_EMPTY:0", {miz|!(P:(A->bool)->bool). ((FINITE UNION_OF P) {}) by SIMP_TAC [UNION_OF_EMPTY; FINITE_EMPTY];
|miz}));;

let FINITE_INTERSECTION_OF_EMPTY = Miz3_inline.prove
 (`!P:(A->bool)->bool. (FINITE INTERSECTION_OF P) UNIV`,
  ("@binding:sets.ml:4223:4:FINITE_INTERSECTION_OF_EMPTY:0", {miz|!P. ((FINITE INTERSECTION_OF P) (:A)) by SIMP_TAC [INTERSECTION_OF_EMPTY; FINITE_EMPTY];
|miz}));;

let FINITE_UNION_OF_INC = Miz3_inline.prove
 (`!P s:A->bool. P s ==> (FINITE UNION_OF P) s`,
  ("@binding:sets.ml:4227:4:FINITE_UNION_OF_INC:0", {miz|!(P:(A->bool)->bool) s. (P s ==> (FINITE UNION_OF P) s) by SIMP_TAC [UNION_OF_INC; FINITE_SING];
|miz}));;

let FINITE_INTERSECTION_OF_INC = Miz3_inline.prove
 (`!P s:A->bool. P s ==> (FINITE INTERSECTION_OF P) s`,
  ("@binding:sets.ml:4231:4:FINITE_INTERSECTION_OF_INC:0", {miz|!(P:(A->bool)->bool) s. (P s ==> (FINITE INTERSECTION_OF P) s) by SIMP_TAC [INTERSECTION_OF_INC; FINITE_SING];
|miz}));;

let FINITE_UNION_OF_COMPLEMENT = Miz3_inline.prove
 (`!P s. (FINITE UNION_OF P) s <=>
         (FINITE INTERSECTION_OF (\s. P((:A) DIFF s))) ((:A) DIFF s)`,
  ("@binding:sets.ml:4235:4:FINITE_UNION_OF_COMPLEMENT:0", {miz|!P s. ((FINITE UNION_OF P) s <=>
(FINITE INTERSECTION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF s))
proof
  let P be (A->bool)->bool;
  let s be A->bool;
  (exists u. FINITE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s) <=>
  (exists u.
       FINITE u /\
       (forall c. c IN u ==> P ((:A) DIFF c)) /\
       INTERS u = (:A) DIFF s) [sufficient]
  proof
    (exists u. FINITE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s)
    ==> (exists u.
             FINITE u /\
             (forall c. c IN u ==> P ((:A) DIFF c)) /\
             INTERS u = (:A) DIFF s) [forward]
    proof
      now [sufficient2]
        let u be (A->bool)->bool;
        assume FINITE u [hyp];
        assume forall c. c IN u ==> P c [hyp2];
        assume UNIONS u = s [hyp3];
        thus exists u.
            FINITE u /\
            (forall c. c IN u ==> P ((:A) DIFF c)) /\
            INTERS u = (:A) DIFF s
        proof
          take IMAGE (\c. (:A) DIFF c) u;
          (:A) DIFF UNIONS {(:A) DIFF t | t IN IMAGE (\c. (:A) DIFF c) u} =
          (:A) DIFF s [sufficient4] by (REWRITE_TAC
            [SET_RULE `{f y | y IN IMAGE g s} = IMAGE (\x. f(g x)) s`] THEN ASM_REWRITE_TAC [IMAGE_ID; COMPL_COMPL]), hyp, hyp2, hyp3;
          INTERS (IMAGE (\c. (:A) DIFF c) u) = (:A) DIFF s [sufficient3] by ONCE_REWRITE_TAC [UNIONS_INTERS; INTERS_UNIONS], sufficient4;
        qed by ASM_SIMP_TAC [FINITE_IMAGE; FORALL_IN_IMAGE; COMPL_COMPL], hyp, hyp2, hyp3, sufficient3;
      end;
    qed by DISCH_THEN (X_CHOOSE_THEN `u:(A->bool)->bool` STRIP_ASSUME_TAC), sufficient2;
    (exists u.
         FINITE u /\
         (forall c. c IN u ==> P ((:A) DIFF c)) /\
         INTERS u = (:A) DIFF s)
    ==> (exists u. FINITE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s) [backward]
    proof
      now [sufficient5]
        let u be (A->bool)->bool;
        assume FINITE u [hyp4];
        assume forall c. c IN u ==> P ((:A) DIFF c) [hyp5];
        assume INTERS u = (:A) DIFF s [hyp6];
        thus exists u. FINITE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s
        proof
          take IMAGE (\c. (:A) DIFF c) u;
          (:A) DIFF INTERS {(:A) DIFF t | t IN IMAGE (\c. (:A) DIFF c) u} = s [sufficient7] by (REWRITE_TAC
            [SET_RULE `{f y | y IN IMAGE g s} = IMAGE (\x. f(g x)) s`] THEN ASM_REWRITE_TAC [IMAGE_ID; COMPL_COMPL]), hyp4, hyp5, hyp6;
          UNIONS (IMAGE (\c. (:A) DIFF c) u) = s [sufficient6] by ONCE_REWRITE_TAC [UNIONS_INTERS; INTERS_UNIONS], sufficient7;
        qed by ASM_SIMP_TAC [FINITE_IMAGE; FORALL_IN_IMAGE; COMPL_COMPL], hyp4, hyp5, hyp6, sufficient6;
      end;
    qed by DISCH_THEN (X_CHOOSE_THEN `u:(A->bool)->bool` STRIP_ASSUME_TAC), sufficient5;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [UNION_OF; INTERSECTION_OF], sufficient;
|miz}));;

let FINITE_INTERSECTION_OF_COMPLEMENT = Miz3_inline.prove
 (`!P s. (FINITE INTERSECTION_OF P) s <=>
         (FINITE UNION_OF (\s. P((:A) DIFF s))) ((:A) DIFF s)`,
  ("@binding:sets.ml:4247:4:FINITE_INTERSECTION_OF_COMPLEMENT:0", {miz|!P s. ((FINITE INTERSECTION_OF P) s <=>
(FINITE UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF s)) by REWRITE_TAC [FINITE_UNION_OF_COMPLEMENT; ETA_AX; COMPL_COMPL];
|miz}));;

let FINITE_UNION_OF_IDEMPOT = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        FINITE UNION_OF FINITE UNION_OF P = FINITE UNION_OF P`,
  ("@binding:sets.ml:4253:4:FINITE_UNION_OF_IDEMPOT:0", {miz|!(P:(A->bool)->bool). (FINITE UNION_OF FINITE UNION_OF P = FINITE UNION_OF P)
proof
  let P be (A->bool)->bool;
  forall x.
      (FINITE UNION_OF FINITE UNION_OF P) x <=> (FINITE UNION_OF P) x [sufficient]
  proof
    now [sufficient2]
      let s be A->bool;
      thus (FINITE UNION_OF FINITE UNION_OF P) s <=> (FINITE UNION_OF P) s
      proof
        (FINITE UNION_OF FINITE UNION_OF P) s ==> (FINITE UNION_OF P) s [forward]
        proof
          forall u.
              FINITE u /\
              (forall c.
                   c IN u
                   ==> (exists u.
                            FINITE u /\
                            (forall c. c IN u ==> P c) /\
                            UNIONS u = c)) /\
              UNIONS u = s
              ==> (exists u.
                       FINITE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s) [sufficient3]
          proof
            let u be (A->bool)->bool;
            now [sufficient4]
              assume FINITE u [hyp];
              thus (forall c.
                   c IN u
                   ==> (exists u.
                            FINITE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = c)) /\
              UNIONS u = s
              ==> (exists u. FINITE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s)
              proof
                (forall c.
                     c IN u
                     ==> (exists u.
                              FINITE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = c))
                ==> (exists u'.
                         FINITE u' /\
                         (forall c. c IN u' ==> P c) /\
                         UNIONS u' = UNIONS u) [sufficient5]
                proof
                  (forall c.
                       exists u'.
                           c IN u
                           ==> FINITE u' /\ (forall c. c IN u' ==> P c) /\ UNIONS u' = c)
                  ==> (exists u'.
                           FINITE u' /\
                           (forall c. c IN u' ==> P c) /\
                           UNIONS u' = UNIONS u) [sufficient6]
                  proof
                    forall u'.
                        (forall c.
                             c IN u
                             ==> FINITE (u' c) /\
                                 (forall c'. c' IN u' c ==> P c') /\
                                 UNIONS (u' c) = c)
                        ==> (exists u'.
                                 FINITE u' /\
                                 (forall c. c IN u' ==> P c) /\
                                 UNIONS u' = UNIONS u) [sufficient7]
                    proof
                      now [sufficient8]
                        let f be (A->bool)->(A->bool)->bool;
                        thus (forall c.
                             c IN u
                             ==> FINITE (f c) /\
                                 (forall c'. c' IN f c ==> P c') /\
                                 UNIONS (f c) = c)
                        ==> (exists u'.
                                 FINITE u' /\
                                 (forall c. c IN u' ==> P c) /\
                                 UNIONS u' = UNIONS u)
                        proof
                          assume forall c.
                              c IN u
                              ==> FINITE (f c) /\
                                  (forall c'. c' IN f c ==> P c') /\
                                  UNIONS (f c) = c [hyp2];
                          take IMAGE SND {s,t | s IN u /\ t IN f s};
                          (forall c. c IN IMAGE SND {s,t | s IN u /\ t IN f s} ==> P c) /\
                          UNIONS (IMAGE SND {s,t | s IN u /\ t IN f s}) = UNIONS u [sufficient9]
                          proof
                            (forall s t. s IN u /\ t IN f s ==> P t) /\
                            UNIONS (IMAGE SND {s,t | s IN u /\ t IN f s}) = UNIONS u [sufficient10]
                            proof
                              thus forall s t. s IN u /\ t IN f s ==> P t by ASM SET_TAC [], hyp, hyp2;
                              thus UNIONS (IMAGE SND {s,t | s IN u /\ t IN f s}) = UNIONS u
                              proof
                                {y | exists x. x IN {s,t | s IN u /\ t IN f s} /\ y IN SND x} =
                                UNIONS u [sufficient11] by (REWRITE_TAC [EXISTS_IN_GSPEC] THEN ASM SET_TAC []), hyp, hyp2;
                              qed by REWRITE_TAC [UNIONS_IMAGE], sufficient11;
                            end;
                          qed by REWRITE_TAC [FORALL_IN_IMAGE; FORALL_IN_GSPEC], sufficient10;
                        qed by ASM_SIMP_TAC [FINITE_IMAGE; FINITE_PRODUCT_DEPENDENT], hyp, hyp2, sufficient9;
                      end;
                    qed by X_GEN_TAC `f:(A->bool)->(A->bool)->bool`, hyp, sufficient8;
                  qed by REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM], sufficient7;
                qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM], hyp, sufficient6;
              qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ((o) SUBST1_TAC SYM)), hyp, sufficient5;
            end;
          qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient4;
        qed by REWRITE_TAC [UNION_OF; LEFT_IMP_EXISTS_THM], sufficient3;
        (FINITE UNION_OF P) s ==> (FINITE UNION_OF FINITE UNION_OF P) s [backward] by REWRITE_TAC [FINITE_UNION_OF_INC];
      qed by EQ_TAC, forward, backward;
    end;
  qed by X_GEN_TAC `s:A->bool`, sufficient2;
qed by REWRITE_TAC [FUN_EQ_THM], sufficient;
|miz}));;

let FINITE_INTERSECTION_OF_IDEMPOT = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        FINITE INTERSECTION_OF FINITE INTERSECTION_OF P =
        FINITE INTERSECTION_OF P`,
  ("@binding:sets.ml:4272:4:FINITE_INTERSECTION_OF_IDEMPOT:0", {miz|!(P:(A->bool)->bool). (FINITE INTERSECTION_OF FINITE INTERSECTION_OF P =
FINITE INTERSECTION_OF P) by REWRITE_TAC [COMPL_COMPL; ETA_AX; REWRITE_RULE [GSYM FUN_EQ_THM; ETA_AX] FINITE_INTERSECTION_OF_COMPLEMENT; FINITE_UNION_OF_IDEMPOT];
|miz}));;

let FINITE_UNION_OF_UNIONS = Miz3_inline.prove
 (`!P u:(A->bool)->bool.
        FINITE u /\ (!s. s IN u ==> (FINITE UNION_OF P) s)
        ==> (FINITE UNION_OF P) (UNIONS u)`,
  ("@binding:sets.ml:4280:4:FINITE_UNION_OF_UNIONS:0", {miz|!(P:(A->bool)->bool) u. (FINITE u /\ (forall s. s IN u ==> (FINITE UNION_OF P) s)
==> (FINITE UNION_OF P) (UNIONS u))
proof
  let P u be (A->bool)->bool;
  assume FINITE u /\ (forall s. s IN u ==> (FINITE UNION_OF P) s) [hyp];
  (FINITE UNION_OF FINITE UNION_OF P) (UNIONS u) [sufficient]
  proof
    (\s.
         exists u.
             FINITE u /\
             (forall c. c IN u ==> (FINITE UNION_OF P) c) /\
             UNIONS u = s)
    (UNIONS u) [sufficient2]
    proof
      exists u'.
          FINITE u' /\
          (forall c. c IN u' ==> (FINITE UNION_OF P) c) /\
          UNIONS u' = UNIONS u [sufficient3]
      proof
        take u;
      qed by ASM_REWRITE_TAC [], hyp;
    qed by REWRITE_TAC [], sufficient3;
  qed by ONCE_REWRITE_TAC [UNION_OF], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM FINITE_UNION_OF_IDEMPOT], sufficient;
|miz}));;

let FINITE_UNION_OF_UNION = Miz3_inline.prove
 (`!P s t:A->bool.
        (FINITE UNION_OF P) s /\ (FINITE UNION_OF P) t
        ==> (FINITE UNION_OF P) (s UNION t)`,
  ("@binding:sets.ml:4288:4:FINITE_UNION_OF_UNION:0", {miz|!(P:(A->bool)->bool) s t. ((FINITE UNION_OF P) s /\ (FINITE UNION_OF P) t
==> (FINITE UNION_OF P) (s UNION t))
proof
  let P be (A->bool)->bool;
  let s t be A->bool;
  assume (FINITE UNION_OF P) s /\ (FINITE UNION_OF P) t [hyp];
  FINITE {s, t} /\ (forall s'. s' IN {s, t} ==> (FINITE UNION_OF P) s') [sufficient2] by (ASM_REWRITE_TAC [FINITE_INSERT; FORALL_IN_INSERT] THEN REWRITE_TAC [FINITE_EMPTY; NOT_IN_EMPTY]), hyp;
  (FINITE UNION_OF P) (UNIONS {s, t}) [sufficient] by MATCH_MP_TAC FINITE_UNION_OF_UNIONS, sufficient2;
qed by REWRITE_TAC [GSYM UNIONS_2], sufficient;
|miz}));;

let FINITE_INTERSECTION_OF_INTERS = Miz3_inline.prove
 (`!P u:(A->bool)->bool.
        FINITE u /\ (!s. s IN u ==> (FINITE INTERSECTION_OF P) s)
        ==> (FINITE INTERSECTION_OF P) (INTERS u)`,
  ("@binding:sets.ml:4297:4:FINITE_INTERSECTION_OF_INTERS:0", {miz|!(P:(A->bool)->bool) u. (FINITE u /\ (forall s. s IN u ==> (FINITE INTERSECTION_OF P) s)
==> (FINITE INTERSECTION_OF P) (INTERS u))
proof
  let P u be (A->bool)->bool;
  assume FINITE u /\ (forall s. s IN u ==> (FINITE INTERSECTION_OF P) s) [hyp];
  (FINITE INTERSECTION_OF FINITE INTERSECTION_OF P) (INTERS u) [sufficient]
  proof
    (\s.
         exists u.
             FINITE u /\
             (forall c. c IN u ==> (FINITE INTERSECTION_OF P) c) /\
             INTERS u = s)
    (INTERS u) [sufficient2]
    proof
      exists u'.
          FINITE u' /\
          (forall c. c IN u' ==> (FINITE INTERSECTION_OF P) c) /\
          INTERS u' = INTERS u [sufficient3]
      proof
        take u;
      qed by ASM_REWRITE_TAC [], hyp;
    qed by REWRITE_TAC [], sufficient3;
  qed by ONCE_REWRITE_TAC [INTERSECTION_OF], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM FINITE_INTERSECTION_OF_IDEMPOT], sufficient;
|miz}));;

let FINITE_INTERSECTION_OF_INTER = Miz3_inline.prove
 (`!P s t:A->bool.
        (FINITE INTERSECTION_OF P) s /\ (FINITE INTERSECTION_OF P) t
        ==> (FINITE INTERSECTION_OF P) (s INTER t)`,
  ("@binding:sets.ml:4306:4:FINITE_INTERSECTION_OF_INTER:0", {miz|!(P:(A->bool)->bool) s t. ((FINITE INTERSECTION_OF P) s /\ (FINITE INTERSECTION_OF P) t
==> (FINITE INTERSECTION_OF P) (s INTER t))
proof
  let P be (A->bool)->bool;
  let s t be A->bool;
  assume (FINITE INTERSECTION_OF P) s /\ (FINITE INTERSECTION_OF P) t [hyp];
  FINITE {s, t} /\
  (forall s'. s' IN {s, t} ==> (FINITE INTERSECTION_OF P) s') [sufficient2] by (ASM_REWRITE_TAC [FINITE_INSERT; FORALL_IN_INSERT] THEN REWRITE_TAC [FINITE_EMPTY; NOT_IN_EMPTY]), hyp;
  (FINITE INTERSECTION_OF P) (INTERS {s, t}) [sufficient] by MATCH_MP_TAC FINITE_INTERSECTION_OF_INTERS, sufficient2;
qed by REWRITE_TAC [GSYM INTERS_2], sufficient;
|miz}));;

let FINITE_UNION_OF_INTER_EQ = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        (!s t. (FINITE UNION_OF P) s /\ (FINITE UNION_OF P) t
                   ==> (FINITE UNION_OF P) (s INTER t)) <=>
        (!s t. P s /\ P t ==> (FINITE UNION_OF P) (s INTER t))`,
  ("@binding:sets.ml:4315:4:FINITE_UNION_OF_INTER_EQ:0", {miz|!(P:(A->bool)->bool). ((forall s t.
     (FINITE UNION_OF P) s /\ (FINITE UNION_OF P) t
     ==> (FINITE UNION_OF P) (s INTER t)) <=>
(forall s t. P s /\ P t ==> (FINITE UNION_OF P) (s INTER t)))
proof
  let P be (A->bool)->bool;
  (forall s t.
       (FINITE UNION_OF P) s /\ (FINITE UNION_OF P) t
       ==> (FINITE UNION_OF P) (s INTER t))
  ==> (forall s t. P s /\ P t ==> (FINITE UNION_OF P) (s INTER t)) [forward] by MESON_TAC [FINITE_UNION_OF_INC];
  now [backward]
    assume forall s t. P s /\ P t ==> (FINITE UNION_OF P) (s INTER t) [hyp];
    thus forall s t.
        (FINITE UNION_OF P) s /\ (FINITE UNION_OF P) t
        ==> (FINITE UNION_OF P) (s INTER t)
    proof
      let s t be A->bool;
      (\s. exists u. FINITE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s)
      s /\
      (\s. exists u. FINITE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s)
      t
      ==> (FINITE UNION_OF P) (s INTER t) [sufficient]
      proof
        (exists u. FINITE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = s) /\
        (exists u. FINITE u /\ (forall c. c IN u ==> P c) /\ UNIONS u = t)
        ==> (FINITE UNION_OF P) (s INTER t) [sufficient2]
        proof
          now [sufficient3]
            let u' u be (A->bool)->bool;
            assume FINITE u [hyp2];
            assume forall c. c IN u ==> P c [hyp3];
            assume s = UNIONS u [hyp4];
            assume FINITE u' [hyp5];
            assume forall c. c IN u' ==> P c [hyp6];
            assume t = UNIONS u' [hyp7];
            thus (FINITE UNION_OF P) (s INTER t)
            proof
              (FINITE UNION_OF P) (UNIONS {UNIONS {x INTER x' | x' IN u'} | x IN u}) [sufficient4] by REPLICATE_TAC 2
                (then_
                   (then_ (MATCH_MP_TAC FINITE_UNION_OF_UNIONS)
                      (ASM_SIMP_TAC [SIMPLE_IMAGE; FINITE_IMAGE; FORALL_IN_IMAGE]))
                   (REPEAT STRIP_TAC)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
            qed by ASM_REWRITE_TAC [INTER_UNIONS], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient4;
          end;
        qed by DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM), hyp, sufficient3;
      qed by REWRITE_TAC [], sufficient2;
    qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [UNION_OF], hyp, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let FINITE_UNION_OF_INTER = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        (!s t. P s /\ P t ==> P(s INTER t))
        ==> (!s t. (FINITE UNION_OF P) s /\ (FINITE UNION_OF P) t
                   ==> (FINITE UNION_OF P) (s INTER t))`,
  ("@binding:sets.ml:4331:4:FINITE_UNION_OF_INTER:0", {miz|!(P:(A->bool)->bool). ((forall s t. P s /\ P t ==> P (s INTER t))
==> (forall s t.
         (FINITE UNION_OF P) s /\ (FINITE UNION_OF P) t
         ==> (FINITE UNION_OF P) (s INTER t))) by (REWRITE_TAC [FINITE_UNION_OF_INTER_EQ] THEN MESON_TAC [FINITE_UNION_OF_INC]);
|miz}));;

let FINITE_INTERSECTION_OF_UNION_EQ = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        (!s t. (FINITE INTERSECTION_OF P) s /\
               (FINITE INTERSECTION_OF P) t
               ==> (FINITE INTERSECTION_OF P) (s UNION t)) <=>
        (!s t. P s /\ P t ==> (FINITE INTERSECTION_OF P) (s UNION t))`,
  ("@binding:sets.ml:4339:4:FINITE_INTERSECTION_OF_UNION_EQ:0", {miz|!(P:(A->bool)->bool). ((forall s t.
     (FINITE INTERSECTION_OF P) s /\ (FINITE INTERSECTION_OF P) t
     ==> (FINITE INTERSECTION_OF P) (s UNION t)) <=>
(forall s t. P s /\ P t ==> (FINITE INTERSECTION_OF P) (s UNION t)))
proof
  forall P.
      (forall s t.
           P ((:A) DIFF s) /\ P ((:A) DIFF t)
           ==> (FINITE UNION_OF (\s. P ((:A) DIFF s)))
               ((:A) DIFF ((:A) DIFF s UNION (:A) DIFF t))) <=>
      (forall s t.
           P s /\ P t
           ==> (FINITE UNION_OF (\s. P ((:A) DIFF s)))
               ((:A) DIFF
                ((:A) DIFF ((:A) DIFF s) UNION (:A) DIFF ((:A) DIFF t)))) [sufficient5] by REWRITE_TAC [MESON [COMPL_COMPL] `(!s. P(UNIV DIFF s)) <=> (!s. P s)`; COMPL_COMPL];
  forall P.
      (forall s t.
           P ((:A) DIFF s) /\ P ((:A) DIFF t)
           ==> (FINITE UNION_OF (\s. P ((:A) DIFF s))) (s INTER t)) <=>
      (forall s t.
           P s /\ P t
           ==> (FINITE UNION_OF (\s. P ((:A) DIFF s)))
               (((:A) DIFF s) INTER ((:A) DIFF t))) [sufficient4] by REWRITE_TAC
    [SET_RULE
       `s INTER t = UNIV DIFF ((UNIV DIFF s) UNION (UNIV DIFF t))`], sufficient5;
  forall P.
      (forall s t.
           (FINITE UNION_OF (\s. P ((:A) DIFF s))) s /\
           (FINITE UNION_OF (\s. P ((:A) DIFF s))) t
           ==> (FINITE UNION_OF (\s. P ((:A) DIFF s))) (s INTER t)) <=>
      (forall s t.
           P s /\ P t
           ==> (FINITE UNION_OF (\s. P ((:A) DIFF s)))
               (((:A) DIFF s) INTER ((:A) DIFF t))) [sufficient3] by REWRITE_TAC [FINITE_UNION_OF_INTER_EQ], sufficient4;
  forall P.
      (forall s t.
           (FINITE UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF s) /\
           (FINITE UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF t)
           ==> (FINITE UNION_OF (\s. P ((:A) DIFF s)))
               (((:A) DIFF s) INTER ((:A) DIFF t))) <=>
      (forall s t.
           P s /\ P t
           ==> (FINITE UNION_OF (\s. P ((:A) DIFF s)))
               (((:A) DIFF s) INTER ((:A) DIFF t))) [sufficient2] by REWRITE_TAC
    [MESON [COMPL_COMPL] `(!s. P(UNIV DIFF s)) <=> (!s. P s)`], sufficient3;
  forall P.
      (forall s t.
           (FINITE UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF s) /\
           (FINITE UNION_OF (\s. P ((:A) DIFF s))) ((:A) DIFF t)
           ==> (FINITE UNION_OF (\s. P ((:A) DIFF s)))
               ((:A) DIFF (s UNION t))) <=>
      (forall s t.
           P s /\ P t
           ==> (FINITE UNION_OF (\s. P ((:A) DIFF s)))
               ((:A) DIFF (s UNION t))) [sufficient] by REWRITE_TAC
    [SET_RULE
       `UNIV DIFF (s UNION t) = (UNIV DIFF s) INTER (UNIV DIFF t)`], sufficient2;
qed by ONCE_REWRITE_TAC [FINITE_INTERSECTION_OF_COMPLEMENT], sufficient;
|miz}));;

let FINITE_INTERSECTION_OF_UNION = Miz3_inline.prove
 (`!P:(A->bool)->bool.
        (!s t. P s /\ P t ==> P(s UNION t))
        ==> (!s t. (FINITE INTERSECTION_OF P) s /\
                   (FINITE INTERSECTION_OF P) t
                   ==> (FINITE INTERSECTION_OF P) (s UNION t))`,
  ("@binding:sets.ml:4355:4:FINITE_INTERSECTION_OF_UNION:0", {miz|!(P:(A->bool)->bool). ((forall s t. P s /\ P t ==> P (s UNION t))
==> (forall s t.
         (FINITE INTERSECTION_OF P) s /\ (FINITE INTERSECTION_OF P) t
         ==> (FINITE INTERSECTION_OF P) (s UNION t))) by (REWRITE_TAC [FINITE_INTERSECTION_OF_UNION_EQ] THEN MESON_TAC [FINITE_INTERSECTION_OF_INC]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some additional properties of "set_of_list".                              *)
(* ------------------------------------------------------------------------- *)

let CARD_SET_OF_LIST_LE = Miz3_inline.prove
 (`!l:A list. CARD(set_of_list l) <= LENGTH l`,
  ("@binding:sets.ml:4368:4:CARD_SET_OF_LIST_LE:0", {miz|!(l:(A)list). (CARD (set_of_list l) <= LENGTH l)
proof
  CARD (set_of_list ([] :(A)list)) <= LENGTH ([] :(A)list) [base] by (SIMP_TAC [LENGTH; set_of_list; CARD_CLAUSES; FINITE_SET_OF_LIST] THEN ASM_ARITH_TAC);
  now [step]
    let h be A;
    let t be (A)list;
    assume CARD (set_of_list t) <= LENGTH t [hyp];
    thus CARD (set_of_list (CONS h t)) <= LENGTH (CONS h t) by (SIMP_TAC [LENGTH; set_of_list; CARD_CLAUSES; FINITE_SET_OF_LIST] THEN ASM_ARITH_TAC), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let HAS_SIZE_SET_OF_LIST = Miz3_inline.prove
 (`!l. (set_of_list l) HAS_SIZE (LENGTH l) <=> PAIRWISE (\x y:A. ~(x = y)) l`,
  ("@binding:sets.ml:4374:4:HAS_SIZE_SET_OF_LIST:0", {miz|!(l:(A)list). (set_of_list l HAS_SIZE LENGTH l <=> PAIRWISE (\x y. ~(x = y)) l)
proof
  forall (l :(A)list).
      CARD (set_of_list (l :(A)list)) = LENGTH (l :(A)list) <=>
      PAIRWISE (\x y. ~(x = y)) (l :(A)list) [sufficient]
  proof
    CARD (set_of_list ([] :(A)list)) = LENGTH ([] :(A)list) <=>
    PAIRWISE (\x y. ~(x = y)) ([] :(A)list) [base] by ASM_SIMP_TAC
      [CARD_CLAUSES;
      LENGTH;
      set_of_list;
      PAIRWISE;
      ALL;
      FINITE_SET_OF_LIST;
      GSYM ALL_MEM;
      IN_SET_OF_LIST];
    now [step]
      let h be A;
      let t be (A)list;
      assume CARD (set_of_list t) = LENGTH t <=> PAIRWISE (\x y. ~(x = y)) t [hyp];
      thus CARD (set_of_list (CONS h t)) = LENGTH (CONS h t) <=>
      PAIRWISE (\x y. ~(x = y)) (CONS h t)
      proof
        (if MEM h t then CARD (set_of_list t) else SUC (CARD (set_of_list t))) =
        SUC (LENGTH t) <=>
        (forall x. MEM x t ==> ~(h = x)) /\ PAIRWISE (\x y. ~(x = y)) t [sufficient2]
        proof
          cases;
          suppose MEM h t [case_hyp];
            CARD (set_of_list t) = SUC (LENGTH t) <=>
            (forall x. MEM x t ==> ~(h = x)) /\ PAIRWISE (\x y. ~(x = y)) t [reduced] by ASM_MESON_TAC [CARD_SET_OF_LIST_LE; ARITH_RULE `~(SUC n <= n)`], hyp, case_hyp;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~MEM h t [case_hyp2];
            SUC (CARD (set_of_list t)) = SUC (LENGTH t) <=>
            (forall x. MEM x t ==> ~(h = x)) /\ PAIRWISE (\x y. ~(x = y)) t [reduced2] by (ASM_REWRITE_TAC [SUC_INJ] THEN ASM_MESON_TAC [CARD_SET_OF_LIST_LE; ARITH_RULE `~(SUC n <= n)`]), hyp, case_hyp2;
          qed by REWRITE_TAC, case_hyp2, reduced2;
        end;
      qed by ASM_SIMP_TAC
        [CARD_CLAUSES;
        LENGTH;
        set_of_list;
        PAIRWISE;
        ALL;
        FINITE_SET_OF_LIST;
        GSYM ALL_MEM;
        IN_SET_OF_LIST], hyp, sufficient2;
    end;
  qed by LIST_INDUCT_TAC, base, step;
qed by REWRITE_TAC [HAS_SIZE; FINITE_SET_OF_LIST], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Classic result on function of finite set into itself.                     *)
(* ------------------------------------------------------------------------- *)

let SURJECTIVE_IFF_INJECTIVE_GEN = Miz3_inline.prove
 (`!s t f:A->B.
        FINITE s /\ FINITE t /\ (CARD s = CARD t) /\ (IMAGE f s) SUBSET t
        ==> ((!y. y IN t ==> ?x. x IN s /\ (f x = y)) <=>
             (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)))`,
  ("@binding:sets.ml:4386:4:SURJECTIVE_IFF_INJECTIVE_GEN:0", {miz|!(s:A->bool) (t:B->bool) f. (FINITE s /\ FINITE t /\ CARD s = CARD t /\ IMAGE f s SUBSET t
==> ((forall y. y IN t ==> (exists x. x IN s /\ f x = y)) <=>
     (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)))
proof
  let s be A->bool;
  let t be B->bool;
  let f be A->B;
  assume FINITE s /\ FINITE t /\ CARD s = CARD t /\ IMAGE f s SUBSET t [hyp];
  now [forward]
    assume forall y. y IN t ==> (exists x. x IN s /\ f x = y) [hyp2];
    let x y be A;
    assume x IN s /\ y IN s /\ f x = f y [hyp3];
    thus x = y
    proof
      cases;
      suppose x = y [case_hyp];
      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp;
      suppose ~(x = y) [case_hyp2];
        false [sufficient]
        proof
          CARD s <= CARD (IMAGE f (s DELETE y)) [first]
          proof
            t SUBSET IMAGE f (s DELETE y) [sufficient4] by (REWRITE_TAC [SUBSET; IN_IMAGE; IN_DELETE] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, case_hyp2;
            t SUBSET IMAGE f (s DELETE y) /\ FINITE (IMAGE f (s DELETE y)) [sufficient3] by ASM_SIMP_TAC [FINITE_IMAGE; FINITE_DELETE], hyp, hyp2, hyp3, case_hyp2, sufficient4;
            CARD t <= CARD (IMAGE f (s DELETE y)) [sufficient2] by MATCH_MP_TAC CARD_SUBSET, sufficient3;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp2, sufficient2;
          CARD s <= CARD (IMAGE f (s DELETE y)) ==> false [second]
          proof
            CARD (IMAGE f (s DELETE y)) < CARD s [sufficient5]
            proof
              exists n. CARD (IMAGE f (s DELETE y)) <= n /\ n < CARD s [sufficient6]
              proof
                take CARD (s DELETE y);
                CARD (s DELETE y) < CARD t [sufficient7] by (ASM_SIMP_TAC [CARD_DELETE; ARITH_RULE `x - 1 < x <=> ~(x = 0)`] THEN ASM_MESON_TAC [CARD_EQ_0; MEMBER_NOT_EMPTY]), hyp, hyp2, hyp3, case_hyp2;
              qed by ASM_SIMP_TAC [CARD_IMAGE_LE; FINITE_DELETE], hyp, hyp2, hyp3, case_hyp2, sufficient7;
            qed by MATCH_MP_TAC LET_TRANS, sufficient6;
          qed by REWRITE_TAC [NOT_LE], sufficient5;
        qed by SUBGOAL_THEN `CARD s <= CARD (IMAGE (f:A->B) (s DELETE y))`
          MP_TAC, hyp, hyp2, hyp3, case_hyp2, first, second;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp2, sufficient;
    end;
  end;
  now [backward]
    assume forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [hyp4];
    let y be B;
    assume y IN t [hyp5];
    thus exists x. x IN s /\ f x = y
    proof
      IMAGE f s = t [first2] by ASM_MESON_TAC [CARD_SUBSET_EQ; CARD_IMAGE_INJ], hyp, hyp4, hyp5;
      IMAGE f s = t ==> (exists x. x IN s /\ f x = y) [second2] by ASM_MESON_TAC [EXTENSION; IN_IMAGE], hyp, hyp4, hyp5;
    qed by SUBGOAL_THEN `IMAGE (f:A->B) s = t` MP_TAC, hyp, hyp4, hyp5, first2, second2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let SURJECTIVE_IFF_INJECTIVE = Miz3_inline.prove
 (`!s f:A->A.
        FINITE s /\ (IMAGE f s) SUBSET s
        ==> ((!y. y IN s ==> ?x. x IN s /\ (f x = y)) <=>
             (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)))`,
  ("@binding:sets.ml:4406:4:SURJECTIVE_IFF_INJECTIVE:0", {miz|!(s:A->bool) f. (FINITE s /\ IMAGE f s SUBSET s
==> ((forall y. y IN s ==> (exists x. x IN s /\ f x = y)) <=>
     (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))) by SIMP_TAC [SURJECTIVE_IFF_INJECTIVE_GEN];
|miz}));;

let IMAGE_IMP_INJECTIVE_GEN = Miz3_inline.prove
 (`!s t f:A->B.
        FINITE s /\ (CARD s = CARD t) /\ (IMAGE f s = t)
        ==> !x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)`,
  ("@binding:sets.ml:4413:4:IMAGE_IMP_INJECTIVE_GEN:0", {miz|!(s:A->bool) (t:B->bool) f. (FINITE s /\ CARD s = CARD t /\ IMAGE f s = t
==> (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
proof
  let s be A->bool;
  let t be B->bool;
  let f be A->B;
  now [sufficient]
    assume FINITE s /\ CARD t = CARD s /\ t = IMAGE f s [hyp];
    thus forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y
    proof
      (FINITE s /\ FINITE t /\ CARD s = CARD t /\ IMAGE f s SUBSET t
       ==> ((forall y. y IN t ==> (exists x. x IN s /\ f x = y)) <=>
            (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)))
      ==> (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [sufficient2] by (ASM_SIMP_TAC [SUBSET_REFL; FINITE_IMAGE] THEN ASM_MESON_TAC [EXTENSION; IN_IMAGE]), hyp;
    qed by MP_TAC
      (ISPECL
         [`s:A->bool`; `t:B->bool`; `f:A->B`]
         SURJECTIVE_IFF_INJECTIVE_GEN), hyp, sufficient2;
  end;
qed by DISCH_THEN ((o) ASSUME_TAC GSYM), sufficient;
|miz}));;

let IMAGE_IMP_INJECTIVE = Miz3_inline.prove
 (`!s f:A->A.
        FINITE s /\ IMAGE f s = s
        ==> !x y. x IN s /\ y IN s /\ f x = f y ==> x = y`,
  ("@binding:sets.ml:4423:4:IMAGE_IMP_INJECTIVE:0", {miz|!(s:A->bool) f. (FINITE s /\ IMAGE f s = s
==> (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)) by MESON_TAC [IMAGE_IMP_INJECTIVE_GEN];
|miz}));;

let HAS_SIZE_IMAGE_INJ_RESTRICT = Miz3_inline.prove
 (`!(f:A->B) s t P n.
      FINITE s /\ FINITE t /\ CARD s = CARD t /\
      IMAGE f s SUBSET t /\
      (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
      {x | x IN s /\ P(f x)} HAS_SIZE n
      ==> {x | x IN t /\ P x} HAS_SIZE n`,
  ("@binding:sets.ml:4429:4:HAS_SIZE_IMAGE_INJ_RESTRICT:0", {miz|!(f:A->B) s t P n. (FINITE s /\
FINITE t /\
CARD s = CARD t /\
IMAGE f s SUBSET t /\
(forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
{x | x IN s /\ P (f x)} HAS_SIZE n
==> {x | x IN t /\ P x} HAS_SIZE n)
proof
  let f be A->B;
  let s be A->bool;
  let t P be B->bool;
  let n be num;
  assume FINITE s /\
  FINITE t /\
  CARD s = CARD t /\
  IMAGE f s SUBSET t /\
  (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
  {x | x IN s /\ P (f x)} HAS_SIZE n [hyp];
  {x | x IN t /\ P x} = IMAGE f {x | x IN s /\ P (f x)} [first]
  proof
    (FINITE s /\ FINITE t /\ CARD s = CARD t /\ IMAGE f s SUBSET t
     ==> ((forall y. y IN t ==> (exists x. x IN s /\ f x = y)) <=>
          (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)))
    ==> {x | x IN t /\ P x} = IMAGE f {x | x IN s /\ P (f x)} [sufficient] by (ASM_REWRITE_TAC [] THEN ASM SET_TAC []), hyp;
  qed by MP_TAC
    (ISPECL
       [`s:A->bool`; `t:B->bool`; `f:A->B`]
       SURJECTIVE_IFF_INJECTIVE_GEN), hyp, sufficient;
  IMAGE f {x | x IN s /\ P (f x)} HAS_SIZE n [second]
  proof
    (forall x y.
         x IN {x | x IN s /\ P (f x)} /\
         y IN {x | x IN s /\ P (f x)} /\
         f x = f y
         ==> x = y) /\
    {x | x IN s /\ P (f x)} HAS_SIZE n [sufficient2] by (ASM_REWRITE_TAC [] THEN ASM SET_TAC []), hyp;
  qed by MATCH_MP_TAC HAS_SIZE_IMAGE_INJ, sufficient2;
qed by SUBGOAL_THEN
  `{x | x IN t /\ P x} = IMAGE (f:A->B) {x | x IN s /\ P(f x)}`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Converse relation between cardinality and injection.                      *)
(* ------------------------------------------------------------------------- *)

let CARD_LE_INJ = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t /\ CARD s <= CARD t
   ==> ?f:A->B. (IMAGE f s) SUBSET t /\
                !x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)`,
  ("@binding:sets.ml:4450:4:CARD_LE_INJ:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ FINITE t /\ CARD s <= CARD t
==> (exists f.
         IMAGE f s SUBSET t /\
         (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)))
proof
  forall (s :A->bool) (t :B->bool).
      FINITE (s :A->bool)
      ==> FINITE (t :B->bool)
      ==> CARD (s :A->bool) <= CARD (t :B->bool)
      ==> (exists f.
               IMAGE f (s :A->bool) SUBSET (t :B->bool) /\
               (forall x y.
                    x IN (s :A->bool)
                    ==> y IN (s :A->bool)
                    ==> f x = f y
                    ==> x = y)) [sufficient]
  proof
    forall (s :A->bool).
        FINITE (s :A->bool)
        ==> (forall (t :B->bool).
                 FINITE (t :B->bool)
                 ==> CARD (s :A->bool) <= CARD (t :B->bool)
                 ==> (exists f.
                          IMAGE f (s :A->bool) SUBSET (t :B->bool) /\
                          (forall x.
                               x IN (s :A->bool)
                               ==> (forall y.
                                        y IN (s :A->bool)
                                        ==> f x = f y
                                        ==> x = y)))) [sufficient2]
    proof
      ((((/\) :bool->bool->bool)
        (((!) :((B->bool)->bool)->bool)
         (\(t :B->bool).
          ((((==>) :bool->bool->bool)
            ((FINITE :(B->bool)->bool) (t :B->bool)))
           ((((==>) :bool->bool->bool)
             ((((<=) :num->num->bool)
               ((CARD :(A->bool)->num) (EMPTY :A->bool)))
              ((CARD :(B->bool)->num) (t :B->bool))))
            (((?) :((A->B)->bool)->bool)
             (\(f :A->B).
              ((((/\) :bool->bool->bool)
                ((((SUBSET) :(B->bool)->(B->bool)->bool)
                  (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
                   (EMPTY :A->bool))) (t :B->bool)))
               (((!) :(A->bool)->bool)
                (\(x :A).
                 ((((==>) :bool->bool->bool)
                   ((((IN) :A->(A->bool)->bool) (x :A)) (EMPTY :A->bool)))
                  (((!) :(A->bool)->bool)
                   (\(y :A).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (y :A)) (EMPTY :A->bool)))
                     ((((==>) :bool->bool->bool)
                       ((((=) :B->B->bool) ((f :A->B) (x :A)))
                        ((f :A->B) (y :A))))
                      ((((=) :A->A->bool) (x :A)) (y :A)))))))))))))))))
       (((!) :(A->bool)->bool)
        (\(x :A).
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :((B->bool)->bool)->bool)
                (\(t :B->bool).
                 ((((==>) :bool->bool->bool)
                   ((FINITE :(B->bool)->bool) (t :B->bool)))
                  ((((==>) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((CARD :(A->bool)->num) (s :A->bool)))
                     ((CARD :(B->bool)->num) (t :B->bool))))
                   (((?) :((A->B)->bool)->bool)
                    (\(f :A->B).
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(B->bool)->(B->bool)->bool)
                         (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
                          (s :A->bool))) (t :B->bool)))
                      (((!) :(A->bool)->bool)
                       (\(x :A).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                         (((!) :(A->bool)->bool)
                          (\(y :A).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (y :A))
                              (s :A->bool)))
                            ((((==>) :bool->bool->bool)
                              ((((=) :B->B->bool) ((f :A->B) (x :A)))
                               ((f :A->B) (y :A))))
                             ((((=) :A->A->bool) (x :A)) (y :A)))))))))))))))))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
               ((FINITE :(A->bool)->bool) (s :A->bool)))))
            (((!) :((B->bool)->bool)->bool)
             (\(t :B->bool).
              ((((==>) :bool->bool->bool)
                ((FINITE :(B->bool)->bool) (t :B->bool)))
               ((((==>) :bool->bool->bool)
                 ((((<=) :num->num->bool)
                   ((CARD :(A->bool)->num)
                    ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))
                  ((CARD :(B->bool)->num) (t :B->bool))))
                (((?) :((A->B)->bool)->bool)
                 (\(f :A->B).
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(B->bool)->(B->bool)->bool)
                      (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
                       ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                        (s :A->bool)))) (t :B->bool)))
                   (((!) :(A->bool)->bool)
                    (\(x' :A).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x' :A))
                        ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                         (s :A->bool))))
                      (((!) :(A->bool)->bool)
                       (\(y :A).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) (y :A))
                           ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                            (s :A->bool))))
                         ((((==>) :bool->bool->bool)
                           ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                            ((f :A->B) (y :A))))
                          ((((=) :A->A->bool) (x' :A)) (y :A)))))))))))))))))))))) [sufficient3]
      proof
        forall x (s :A->bool).
            (forall (t :B->bool).
                 FINITE (t :B->bool)
                 ==> CARD (s :A->bool) <= CARD (t :B->bool)
                 ==> (exists f.
                          IMAGE f (s :A->bool) SUBSET (t :B->bool) /\
                          (forall x.
                               x IN (s :A->bool)
                               ==> (forall y.
                                        y IN (s :A->bool)
                                        ==> f x = f y
                                        ==> x = y)))) /\
            ~(x IN (s :A->bool)) /\
            FINITE (s :A->bool)
            ==> (forall (t :B->bool).
                     FINITE (t :B->bool)
                     ==> CARD (x INSERT (s :A->bool)) <= CARD (t :B->bool)
                     ==> (exists f.
                              f x INSERT IMAGE f (s :A->bool) SUBSET
                              (t :B->bool) /\
                              (forall x'.
                                   x' IN x INSERT (s :A->bool)
                                   ==> (forall y.
                                            y IN x INSERT (s :A->bool)
                                            ==> f x' = f y
                                            ==> x' = y)))) [sufficient4]
        proof
          forall x (s :A->bool).
              (forall (t :B->bool).
                   FINITE (t :B->bool)
                   ==> CARD (s :A->bool) <= CARD (t :B->bool)
                   ==> (exists f.
                            IMAGE f (s :A->bool) SUBSET (t :B->bool) /\
                            (forall x.
                                 x IN (s :A->bool)
                                 ==> (forall y.
                                          y IN (s :A->bool)
                                          ==> f x = f y
                                          ==> x = y)))) /\
              ~(x IN (s :A->bool)) /\
              FINITE (s :A->bool)
              ==> (forall (t :B->bool).
                       FINITE (t :B->bool)
                       ==> SUC (CARD (s :A->bool)) <= CARD (t :B->bool)
                       ==> (exists f.
                                f x INSERT IMAGE f (s :A->bool) SUBSET
                                (t :B->bool) /\
                                (forall x'.
                                     x' IN x INSERT (s :A->bool)
                                     ==> (forall y.
                                              y IN x INSERT (s :A->bool)
                                              ==> f x' = f y
                                              ==> x' = y)))) [sufficient5]
          proof
            let x be A;
            let s be A->bool;
            assume (forall (t :B->bool).
                 FINITE (t :B->bool)
                 ==> CARD s <= CARD (t :B->bool)
                 ==> (exists f.
                          IMAGE f s SUBSET (t :B->bool) /\
                          (forall x.
                               x IN s
                               ==> (forall y. y IN s ==> f x = f y ==> x = y)))) /\
            ~(x IN s) /\
            FINITE s [hyp];
            forall (t :B->bool).
                FINITE (t :B->bool)
                ==> CARD s <= CARD (t :B->bool)
                ==> (exists f.
                         IMAGE f s SUBSET (t :B->bool) /\
                         (forall x.
                              x IN s ==> (forall y. y IN s ==> f x = f y ==> x = y))) [part] by MESON_TAC, hyp;
            ~(x IN s) [part2] by MESON_TAC, hyp;
            FINITE s [part3] by MESON_TAC, hyp;
            ((((/\) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((SUC :num->num) ((CARD :(A->bool)->num) (s :A->bool))))
                 ((CARD :(B->bool)->num) (EMPTY :B->bool))))
               (((?) :((A->B)->bool)->bool)
                (\(f :A->B).
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(B->bool)->(B->bool)->bool)
                     ((((INSERT) :B->(B->bool)->B->bool) ((f :A->B) (x :A)))
                      (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
                       (s :A->bool)))) (EMPTY :B->bool)))
                  (((!) :(A->bool)->bool)
                   (\(x' :A).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x' :A))
                       ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))
                     (((!) :(A->bool)->bool)
                      (\(y :A).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (y :A))
                          ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))
                        ((((==>) :bool->bool->bool)
                          ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                           ((f :A->B) (y :A))))
                         ((((=) :A->A->bool) (x' :A)) (y :A))))))))))))))
             (((!) :(B->bool)->bool)
              (\(x' :B).
               (((!) :((B->bool)->bool)->bool)
                (\(t :B->bool).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((==>) :bool->bool->bool)
                       ((((<=) :num->num->bool)
                         ((SUC :num->num) ((CARD :(A->bool)->num) (s :A->bool))))
                        ((CARD :(B->bool)->num) (t :B->bool))))
                      (((?) :((A->B)->bool)->bool)
                       (\(f :A->B).
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(B->bool)->(B->bool)->bool)
                            ((((INSERT) :B->(B->bool)->B->bool) ((f :A->B) (x :A)))
                             (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
                              (s :A->bool)))) (t :B->bool)))
                         (((!) :(A->bool)->bool)
                          (\(x' :A).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (x' :A))
                              ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                               (s :A->bool))))
                            (((!) :(A->bool)->bool)
                             (\(y :A).
                              ((((==>) :bool->bool->bool)
                                ((((IN) :A->(A->bool)->bool) (y :A))
                                 ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                                  (s :A->bool))))
                               ((((==>) :bool->bool->bool)
                                 ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                                  ((f :A->B) (y :A))))
                                ((((=) :A->A->bool) (x' :A)) (y :A))))))))))))))
                    ((((/\) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((IN) :B->(B->bool)->bool) (x' :B)) (t :B->bool))))
                     ((FINITE :(B->bool)->bool) (t :B->bool)))))
                  ((((==>) :bool->bool->bool)
                    ((((<=) :num->num->bool)
                      ((SUC :num->num) ((CARD :(A->bool)->num) (s :A->bool))))
                     ((CARD :(B->bool)->num)
                      ((((INSERT) :B->(B->bool)->B->bool) (x' :B)) (t :B->bool)))))
                   (((?) :((A->B)->bool)->bool)
                    (\(f :A->B).
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(B->bool)->(B->bool)->bool)
                         ((((INSERT) :B->(B->bool)->B->bool) ((f :A->B) (x :A)))
                          (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
                           (s :A->bool))))
                        ((((INSERT) :B->(B->bool)->B->bool) (x' :B)) (t :B->bool))))
                      (((!) :(A->bool)->bool)
                       (\(x' :A).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) (x' :A))
                           ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                            (s :A->bool))))
                         (((!) :(A->bool)->bool)
                          (\(y :A).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (y :A))
                              ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                               (s :A->bool))))
                            ((((==>) :bool->bool->bool)
                              ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                               ((f :A->B) (y :A))))
                             ((((=) :A->A->bool) (x' :A)) (y :A))))))))))))))))))) [sufficient6]
            proof
              forall x' (t :B->bool).
                  (SUC (CARD s) <= CARD (t :B->bool)
                   ==> (exists f.
                            f x INSERT IMAGE f s SUBSET (t :B->bool) /\
                            (forall x'.
                                 x' IN x INSERT s
                                 ==> (forall y.
                                          y IN x INSERT s ==> f x' = f y ==> x' = y)))) /\
                  ~(x' IN (t :B->bool)) /\
                  FINITE (t :B->bool)
                  ==> SUC (CARD s) <= CARD (x' INSERT (t :B->bool))
                  ==> (exists f.
                           f x INSERT IMAGE f s SUBSET x' INSERT (t :B->bool) /\
                           (forall x'.
                                x' IN x INSERT s
                                ==> (forall y.
                                         y IN x INSERT s ==> f x' = f y ==> x' = y))) [sufficient7]
              proof
                now [sufficient8]
                  let y be B;
                  let t be B->bool;
                  thus (SUC (CARD s) <= CARD t
                   ==> (exists f.
                            f x INSERT IMAGE f s SUBSET t /\
                            (forall x'.
                                 x' IN x INSERT s
                                 ==> (forall y.
                                          y IN x INSERT s ==> f x' = f y ==> x' = y)))) /\
                  ~(y IN t) /\
                  FINITE t
                  ==> SUC (CARD s) <= CARD (y INSERT t)
                  ==> (exists f.
                           f x INSERT IMAGE f s SUBSET y INSERT t /\
                           (forall x'.
                                x' IN x INSERT s
                                ==> (forall y. y IN x INSERT s ==> f x' = f y ==> x' = y)))
                  proof
                    (SUC (CARD s) <= CARD t
                     ==> (exists f.
                              f x INSERT IMAGE f s SUBSET t /\
                              (forall x'.
                                   x' IN x INSERT s
                                   ==> (forall y.
                                            y IN x INSERT s ==> f x' = f y ==> x' = y)))) /\
                    ~(y IN t) /\
                    FINITE t
                    ==> SUC (CARD s) <= SUC (CARD t)
                    ==> (exists f.
                             f x INSERT IMAGE f s SUBSET y INSERT t /\
                             (forall x'.
                                  x' IN x INSERT s
                                  ==> (forall y. y IN x INSERT s ==> f x' = f y ==> x' = y))) [sufficient9]
                    proof
                      now [sufficient10]
                        assume ~(y IN t) [hyp2];
                        assume FINITE t [hyp3];
                        thus SUC (CARD s) <= SUC (CARD t)
                        ==> (exists f.
                                 f x INSERT IMAGE f s SUBSET y INSERT t /\
                                 (forall x'.
                                      x' IN x INSERT s
                                      ==> (forall y. y IN x INSERT s ==> f x' = f y ==> x' = y)))
                        proof
                          CARD s <= CARD t
                          ==> (exists f.
                                   f x INSERT IMAGE f s SUBSET y INSERT t /\
                                   (forall x'.
                                        x' IN x INSERT s
                                        ==> (forall y. y IN x INSERT s ==> f x' = f y ==> x' = y))) [sufficient11]
                          proof
                            assume CARD s <= CARD t [hyp4];
                            FINITE t
                            ==> CARD s <= CARD t
                            ==> (exists f.
                                     IMAGE f s SUBSET t /\
                                     (forall x.
                                          x IN s ==> (forall y. y IN s ==> f x = f y ==> x = y))) [fact] by SPEC `t:B->bool`, part;
                            (FINITE t
                             ==> CARD s <= CARD t
                             ==> (exists f.
                                      IMAGE f s SUBSET t /\
                                      (forall x.
                                           x IN s ==> (forall y. y IN s ==> f x = f y ==> x = y))))
                            ==> (exists f.
                                     f x INSERT IMAGE f s SUBSET y INSERT t /\
                                     (forall x'.
                                          x' IN x INSERT s
                                          ==> (forall y. y IN x INSERT s ==> f x' = f y ==> x' = y))) [sufficient12]
                            proof
                              (exists f.
                                   IMAGE f s SUBSET t /\
                                   (forall x. x IN s ==> (forall y. y IN s ==> f x = f y ==> x = y)))
                              ==> (exists f.
                                       f x INSERT IMAGE f s SUBSET y INSERT t /\
                                       (forall x'.
                                            x' IN x INSERT s
                                            ==> (forall y. y IN x INSERT s ==> f x' = f y ==> x' = y))) [sufficient13]
                              proof
                                now [sufficient14]
                                  let f be A->B;
                                  assume IMAGE f s SUBSET t [hyp5];
                                  assume forall x. x IN s ==> (forall y. y IN s ==> f x = f y ==> x = y) [hyp6];
                                  thus exists f.
                                      f x INSERT IMAGE f s SUBSET y INSERT t /\
                                      (forall x'.
                                           x' IN x INSERT s
                                           ==> (forall y. y IN x INSERT s ==> f x' = f y ==> x' = y))
                                  proof
                                    take \z. if z = x then y else f z;
                                  qed by (REWRITE_TAC [IN_INSERT; SUBSET; IN_IMAGE] THEN ASM_MESON_TAC [SUBSET; IN_IMAGE]), part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6;
                                end;
                              qed by DISCH_THEN (X_CHOOSE_THEN `f:A->B` STRIP_ASSUME_TAC), part2, part3, hyp2, hyp3, hyp4, sufficient14;
                            qed by ASM_REWRITE_TAC [], part2, part3, hyp2, hyp3, hyp4, sufficient13;
                          qed by MATCH_MP_TAC, sufficient12, fact;
                        qed by REWRITE_TAC [LE_SUC], sufficient11;
                      end;
                    qed by DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC), part, part2, part3, sufficient10;
                  qed by SIMP_TAC [CARD_CLAUSES], part, part2, part3, sufficient9;
                end;
              qed by MAP_EVERY X_GEN_TAC [`y:B`; `t:B->bool`], part, part2, part3, sufficient8;
            qed by REWRITE_TAC [CARD_CLAUSES; LE; NOT_SUC], sufficient7;
          qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient6;
        qed by SIMP_TAC [CARD_CLAUSES], sufficient5;
      qed by REWRITE_TAC [IMAGE_CLAUSES; EMPTY_SUBSET; NOT_IN_EMPTY], sufficient4;
    qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient3;
  qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Occasionally handy rewrites.                                              *)
(* ------------------------------------------------------------------------- *)

let FORALL_IN_CLAUSES = Miz3_inline.prove
 (`(!P. (!x:A. x IN {} ==> P x) <=> T) /\
   (!P a s. (!x:A. x IN (a INSERT s) ==> P x) <=> P a /\ (!x. x IN s ==> P x))`,
  ("@binding:sets.ml:4475:4:FORALL_IN_CLAUSES:0", {miz|(forall P. (forall (x :A). (x :A) IN {} ==> P (x :A)) <=> true) /\
(forall P a s.
     (forall (x :A). (x :A) IN a INSERT s ==> P (x :A)) <=>
     P a /\ (forall (x :A). (x :A) IN s ==> P (x :A))) by (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC []);
|miz}));;

let EXISTS_IN_CLAUSES = Miz3_inline.prove
 (`(!P. (?x:A. x IN {} /\ P x) <=> F) /\
   (!P a s. (?x:A. x IN (a INSERT s) /\ P x) <=> P a \/ (?x. x IN s /\ P x))`,
  ("@binding:sets.ml:4480:4:EXISTS_IN_CLAUSES:0", {miz|(forall P. (exists (x :A). (x :A) IN {} /\ P (x :A)) <=> false) /\
(forall P a s.
     (exists (x :A). (x :A) IN a INSERT s /\ P (x :A)) <=>
     P a \/ (exists (x :A). (x :A) IN s /\ P (x :A))) by (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Injectivity and surjectivity of image and preimage under a function.      *)
(* ------------------------------------------------------------------------- *)

let INJECTIVE_ON_IMAGE = Miz3_inline.prove
 (`!f:A->B u.
    (!s t. s SUBSET u /\ t SUBSET u /\ IMAGE f s = IMAGE f t ==> s = t) <=>
    (!x y. x IN u /\ y IN u /\ f x = f y ==> x = y)`,
  ("@binding:sets.ml:4489:4:INJECTIVE_ON_IMAGE:0", {miz|!(f:A->B) (u:A->bool).
    (!(s:A->bool) (t:A->bool).
         (s:A->bool) SUBSET (u:A->bool) /\
         (t:A->bool) SUBSET (u:A->bool) /\
         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (t:A->bool)
         ==> (s:A->bool) = (t:A->bool)) =
    (!(x:A) (y:A).
         (x:A) IN (u:A->bool) /\
         (y:A) IN (u:A->bool) /\
         (f:A->B) (x:A) = (f:A->B) (y:A)
         ==> (x:A) = (y:A)) [1]
proof
  !(u:A->bool) (f:A->B).
      (!(s:A->bool) (t:A->bool).
           (s:A->bool) SUBSET (u:A->bool) /\
           (t:A->bool) SUBSET (u:A->bool) /\
           (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
           (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (t:A->bool)
           ==> (s:A->bool) = (t:A->bool)) =
      (!(x:A) (y:A).
           (x:A) IN (u:A->bool) /\
           (y:A) IN (u:A->bool) /\
           (f:A->B) (x:A) = (f:A->B) (y:A)
           ==> (x:A) = (y:A)) [2]
  proof
    let u be A->bool;
    let f be A->B;
    (!(s:A->bool) (t:A->bool).
         (s:A->bool) SUBSET (u:A->bool) /\
         (t:A->bool) SUBSET (u:A->bool) /\
         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (t:A->bool)
         ==> (s:A->bool) = (t:A->bool))
    ==> (!(x:A) (y:A).
             (x:A) IN (u:A->bool) /\
             (y:A) IN (u:A->bool) /\
             (f:A->B) (x:A) = (f:A->B) (y:A)
             ==> (x:A) = (y:A)) [3]
    proof
      assume !(s:A->bool) (t:A->bool).
                 (s:A->bool) SUBSET (u:A->bool) /\
                 (t:A->bool) SUBSET (u:A->bool) /\
                 (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                 (s:A->bool) =
                 (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                 (t:A->bool)
                 ==> (s:A->bool) = (t:A->bool) [4];
      let x y be A;
      (f:A->B) (x:A) = (f:A->B) (y:A)
      ==> (y:A) IN (u:A->bool)
      ==> (x:A) IN (u:A->bool)
      ==> (x:A) = (y:A) [5]
      proof
        assume (f:A->B) (x:A) = (f:A->B) (y:A) [6];
        assume (y:A) IN (u:A->bool) [7];
        assume (x:A) IN (u:A->bool) [8];
        {(x:A)} = {(y:A)} ==> (x:A) = (y:A) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),8,7,6;
        ({(x:A)} SUBSET (u:A->bool) /\
         {(y:A)} SUBSET (u:A->bool) /\
         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) {(x:A)} =
         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) {(y:A)}
         ==> {(x:A)} = {(y:A)})
        ==> (x:A) = (y:A) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [SING_SUBSET; IMAGE_CLAUSES]),8,7,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "{x:A}"; parse_term "{y:A}"]))),4,8,7,6,10;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
    (!(x:A) (y:A).
         (x:A) IN (u:A->bool) /\
         (y:A) IN (u:A->bool) /\
         (f:A->B) (x:A) = (f:A->B) (y:A)
         ==> (x:A) = (y:A))
    ==> (!(s:A->bool) (t:A->bool).
             (s:A->bool) SUBSET (u:A->bool) /\
             (t:A->bool) SUBSET (u:A->bool) /\
             (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool) =
             (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (t:A->bool)
             ==> (s:A->bool) = (t:A->bool)) [12] by SET_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INJECTIVE_IMAGE = Miz3_inline.prove
 (`!f:A->B.
    (!s t. IMAGE f s = IMAGE f t ==> s = t) <=> (!x y. f x = f y ==> x = y)`,
  ("@binding:sets.ml:4498:4:INJECTIVE_IMAGE:0", {miz|!(f:A->B). ((forall s t. IMAGE f s = IMAGE f t ==> s = t) <=>
(forall x y. f x = f y ==> x = y))
proof
  let f be A->B;
qed by (MP_TAC (ISPECL [`f:A->B`; `(:A)`] INJECTIVE_ON_IMAGE) THEN REWRITE_TAC [IN_UNIV; SUBSET_UNIV]);
|miz}));;

let SURJECTIVE_ON_IMAGE = Miz3_inline.prove
 (`!f:A->B u v.
        (!t. t SUBSET v ==> ?s. s SUBSET u /\ IMAGE f s = t) <=>
        (!y. y IN v ==> ?x. x IN u /\ f x = y)`,
  ("@binding:sets.ml:4504:4:SURJECTIVE_ON_IMAGE:0", {miz|!(f:A->B) u v. ((forall t. t SUBSET v ==> (exists s. s SUBSET u /\ IMAGE f s = t)) <=>
(forall y. y IN v ==> (exists x. x IN u /\ f x = y)))
proof
  let f be A->B;
  let u be A->bool;
  let v be B->bool;
  now [forward]
    assume forall t. t SUBSET v ==> (exists s. s SUBSET u /\ IMAGE f s = t) [hyp];
    thus forall y. y IN v ==> (exists x. x IN u /\ f x = y)
    proof
      let y be B;
      assume y IN v [hyp2];
      {y} SUBSET v ==> (exists s. s SUBSET u /\ IMAGE f s = {y}) [fact] by SPEC `{y:B}`, hyp;
      ({y} SUBSET v ==> (exists s. s SUBSET u /\ IMAGE f s = {y}))
      ==> (exists x. x IN u /\ f x = y) [sufficient] by ASM SET_TAC [], hyp2;
    qed by MATCH_MP_TAC, sufficient, fact;
  end;
  now [backward]
    assume forall y. y IN v ==> (exists x. x IN u /\ f x = y) [hyp3];
    thus forall t. t SUBSET v ==> (exists s. s SUBSET u /\ IMAGE f s = t)
    proof
      let t be B->bool;
      assume t SUBSET v [hyp4];
      take {x | x IN u /\ f x IN t};
    qed by ASM SET_TAC [], hyp3, hyp4;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let SURJECTIVE_IMAGE = Miz3_inline.prove
 (`!f:A->B. (!t. ?s. IMAGE f s = t) <=> (!y. ?x. f x = y)`,
  ("@binding:sets.ml:4514:4:SURJECTIVE_IMAGE:0", {miz|!(f:A->B). ((forall t. exists s. IMAGE f s = t) <=> (forall y. exists x. f x = y))
proof
  let f be A->B;
  ((forall t.
        t SUBSET (:B) ==> (exists s. s SUBSET (:A) /\ IMAGE f s = t)) <=>
   (forall y. y IN (:B) ==> (exists x. x IN (:A) /\ f x = y)))
  ==> ((forall t. exists s. IMAGE f s = t) <=>
       (forall y. exists x. f x = y)) [sufficient] by REWRITE_TAC [IN_UNIV; SUBSET_UNIV];
qed by MP_TAC
  (ISPECL [`f:A->B`; `(:A)`; `(:B)`]
     SURJECTIVE_ON_IMAGE), sufficient;
|miz}));;

let INJECTIVE_ON_PREIMAGE = Miz3_inline.prove
 (`!f:A->B s u.
        (!t t'. t SUBSET u /\ t' SUBSET u /\
                {x | x IN s /\ f x IN t} = {x | x IN s /\ f x IN t'}
                ==> t = t') <=>
        u SUBSET IMAGE f s`,
  ("@binding:sets.ml:4520:4:INJECTIVE_ON_PREIMAGE:0", {miz|!(f:A->B) s u. ((forall t t'.
     t SUBSET u /\
     t' SUBSET u /\
     {x | x IN s /\ f x IN t} = {x | x IN s /\ f x IN t'}
     ==> t = t') <=>
u SUBSET IMAGE f s)
proof
  let f be A->B;
  let s be A->bool;
  let u be B->bool;
  now [forward]
    assume forall t t'.
        t SUBSET u /\
        t' SUBSET u /\
        {x | x IN s /\ f x IN t} = {x | x IN s /\ f x IN t'}
        ==> t = t' [hyp];
    thus u SUBSET IMAGE f s
    proof
      forall x. x IN u ==> x IN IMAGE f s [sufficient]
      proof
        now [sufficient2]
          let y be B;
          thus y IN u ==> y IN IMAGE f s
          proof
            {y} SUBSET u /\
            {} SUBSET u /\
            {x | x IN s /\ f x IN {y}} = {x | x IN s /\ f x IN {}}
            ==> {y} = {} [fact] by SPECL [`{y:B}`; `{}:B->bool`], hyp;
            ({y} SUBSET u /\
             {} SUBSET u /\
             {x | x IN s /\ f x IN {y}} = {x | x IN s /\ f x IN {}}
             ==> {y} = {})
            ==> y IN u
            ==> y IN IMAGE f s [sufficient3] by ASM SET_TAC [];
          qed by MATCH_MP_TAC, sufficient3, fact;
        end;
      qed by X_GEN_TAC `y:B`, hyp, sufficient2;
    qed by REWRITE_TAC [SUBSET], sufficient;
  end;
  now [backward]
    assume u SUBSET IMAGE f s [hyp2];
    thus forall t t'.
        t SUBSET u /\
        t' SUBSET u /\
        {x | x IN s /\ f x IN t} = {x | x IN s /\ f x IN t'}
        ==> t = t' by ASM SET_TAC [], hyp2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let SURJECTIVE_ON_PREIMAGE = Miz3_inline.prove
 (`!f:A->B s u.
        (!k. k SUBSET s
             ==> ?t. t SUBSET u /\ {x | x IN s /\ f x IN t} = k) <=>
        IMAGE f s SUBSET u /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)`,
  ("@binding:sets.ml:4530:4:SURJECTIVE_ON_PREIMAGE:0", {miz|!(f:A->B) s u. ((forall k.
     k SUBSET s
     ==> (exists t. t SUBSET u /\ {x | x IN s /\ f x IN t} = k)) <=>
IMAGE f s SUBSET u /\
(forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
proof
  let f be A->B;
  let s be A->bool;
  let u be B->bool;
  now [forward]
    assume forall k.
        k SUBSET s
        ==> (exists t. t SUBSET u /\ {x | x IN s /\ f x IN t} = k) [hyp];
    thus IMAGE f s SUBSET u /\
    (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
    proof
      thus IMAGE f s SUBSET u
      proof
        forall x. x IN s ==> f x IN u [sufficient2]
        proof
          let x be A;
          assume x IN s [hyp3];
          {x} SUBSET s
          ==> (exists t. t SUBSET u /\ {x | x IN s /\ f x IN t} = {x}) [fact2] by SPEC `{x:A}`, hyp;
          ({x} SUBSET s
           ==> (exists t. t SUBSET u /\ {x | x IN s /\ f x IN t} = {x}))
          ==> f x IN u [sufficient3] by ASM SET_TAC [], hyp3;
        qed by MATCH_MP_TAC, sufficient3, fact2;
      qed by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE], sufficient2;
      thus forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y
      proof
        let x y be A;
        assume x IN s /\ y IN s /\ f x = f y [hyp2];
        {x} SUBSET s
        ==> (exists t. t SUBSET u /\ {x | x IN s /\ f x IN t} = {x}) [fact] by SPEC `{x:A}`, hyp;
        ({x} SUBSET s
         ==> (exists t. t SUBSET u /\ {x | x IN s /\ f x IN t} = {x}))
        ==> x = y [sufficient] by ASM SET_TAC [], hyp2;
      qed by MATCH_MP_TAC, sufficient, fact;
    end;
  end;
  now [backward]
    assume IMAGE f s SUBSET u /\
    (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [hyp4];
    thus forall k.
        k SUBSET s
        ==> (exists t. t SUBSET u /\ {x | x IN s /\ f x IN t} = k)
    proof
      let k be A->bool;
      assume k SUBSET s [hyp5];
      take IMAGE f k;
    qed by ASM SET_TAC [], hyp4, hyp5;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let INJECTIVE_PREIMAGE = Miz3_inline.prove
 (`!f:A->B.
        (!t t'. {x | f x IN t} = {x | f x IN t'} ==> t = t') <=>
        IMAGE f UNIV = UNIV`,
  ("@binding:sets.ml:4545:4:INJECTIVE_PREIMAGE:0", {miz|!f. ((forall t t'. {x | f x IN t} = {x | f x IN t'} ==> t = t') <=>
IMAGE f (:A) = (:B))
proof
  let f be A->B;
  ((forall t t'.
        t SUBSET (:B) /\
        t' SUBSET (:B) /\
        {x | x IN (:A) /\ f x IN t} = {x | x IN (:A) /\ f x IN t'}
        ==> t = t') <=>
   (:B) SUBSET IMAGE f (:A))
  ==> ((forall t t'. {x | f x IN t} = {x | f x IN t'} ==> t = t') <=>
       IMAGE f (:A) = (:B)) [sufficient] by (REWRITE_TAC [IN_UNIV; SUBSET_UNIV] THEN SET_TAC []);
qed by MP_TAC
  (ISPECL [`f:A->B`; `(:A)`; `(:B)`]
     INJECTIVE_ON_PREIMAGE), sufficient;
|miz}));;

let SURJECTIVE_PREIMAGE = Miz3_inline.prove
 (`!f:A->B. (!k. ?t. {x | f x IN t} = k) <=> (!x y. f x = f y ==> x = y)`,
  ("@binding:sets.ml:4554:4:SURJECTIVE_PREIMAGE:0", {miz|!(f:A->B). ((forall k. exists t. {x | f x IN t} = k) <=>
(forall x y. f x = f y ==> x = y))
proof
  let f be A->B;
  ((forall k.
        k SUBSET (:A)
        ==> (exists t. t SUBSET (:B) /\ {x | x IN (:A) /\ f x IN t} = k)) <=>
   IMAGE f (:A) SUBSET (:B) /\
   (forall x y. x IN (:A) /\ y IN (:A) /\ f x = f y ==> x = y))
  ==> ((forall k. exists t. {x | f x IN t} = k) <=>
       (forall x y. f x = f y ==> x = y)) [sufficient] by REWRITE_TAC [IN_UNIV; SUBSET_UNIV];
qed by MP_TAC
  (ISPECL [`f:A->B`; `(:A)`; `(:B)`]
     SURJECTIVE_ON_PREIMAGE), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Existence of bijections between two finite sets of same size.             *)
(* ------------------------------------------------------------------------- *)

let CARD_EQ_BIJECTION = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t /\ CARD s = CARD t
   ==> ?f:A->B. (!x. x IN s ==> f(x) IN t) /\
                (!y. y IN t ==> ?x. x IN s /\ f x = y) /\
                !x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)`,
  ("@binding:sets.ml:4565:4:CARD_EQ_BIJECTION:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ FINITE t /\ CARD s = CARD t
==> (exists f.
         (forall x. x IN s ==> f x IN t) /\
         (forall y. y IN t ==> (exists x. x IN s /\ f x = y)) /\
         (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)))
proof
  (forall (s :A->bool) (t :B->bool).
       FINITE (s :A->bool) /\
       FINITE (t :B->bool) /\
       CARD (s :A->bool) <= CARD (t :B->bool)
       ==> (exists f.
                IMAGE f (s :A->bool) SUBSET (t :B->bool) /\
                (forall x y.
                     x IN (s :A->bool) /\ y IN (s :A->bool) /\ f x = f y
                     ==> x = y)))
  ==> (forall (s :A->bool) (t :B->bool).
           FINITE (s :A->bool) /\
           FINITE (t :B->bool) /\
           CARD (s :A->bool) = CARD (t :B->bool)
           ==> (exists f.
                    (forall x. x IN (s :A->bool) ==> f x IN (t :B->bool)) /\
                    (forall y.
                         y IN (t :B->bool)
                         ==> (exists x. x IN (s :A->bool) /\ f x = y)) /\
                    (forall x y.
                         x IN (s :A->bool) /\
                         y IN (s :A->bool) /\
                         f x = f y
                         ==> x = y))) [sufficient]
  proof
    now [sufficient2]
      let t be B->bool;
      let s be A->bool;
      thus (FINITE s /\ FINITE t /\ CARD s <= CARD t
       ==> (exists f.
                IMAGE f s SUBSET t /\
                (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)))
      ==> FINITE s /\ FINITE t /\ CARD s = CARD t
      ==> (exists f.
               (forall x. x IN s ==> f x IN t) /\
               (forall y. y IN t ==> (exists x. x IN s /\ f x = y)) /\
               (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
      proof
        now [sufficient3]
          assume FINITE s [hyp];
          assume FINITE t [hyp2];
          assume CARD s = CARD t [hyp3];
          thus (FINITE s /\ FINITE t /\ CARD s <= CARD t
           ==> (exists f.
                    IMAGE f s SUBSET t /\
                    (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)))
          ==> (exists f.
                   (forall x. x IN s ==> f x IN t) /\
                   (forall y. y IN t ==> (exists x. x IN s /\ f x = y)) /\
                   (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
          proof
            forall f.
                IMAGE f s SUBSET t /\
                (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
                ==> (forall x. x IN s ==> f x IN t) /\
                    (forall y. y IN t ==> (exists x. x IN s /\ f x = y)) /\
                    (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) [sufficient5] by (ASM_SIMP_TAC [SURJECTIVE_IFF_INJECTIVE_GEN] THEN MESON_TAC [SUBSET; IN_IMAGE]), hyp, hyp2, hyp3;
            (exists f.
                 IMAGE f s SUBSET t /\
                 (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
            ==> (exists f.
                     (forall x. x IN s ==> f x IN t) /\
                     (forall y. y IN t ==> (exists x. x IN s /\ f x = y)) /\
                     (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)) [sufficient4] by MATCH_MP_TAC MONO_EXISTS, sufficient5;
          qed by ASM_REWRITE_TAC [LE_REFL], hyp, hyp2, hyp3, sufficient4;
        end;
      qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient3;
    end;
  qed by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC CARD_LE_INJ, sufficient;
|miz}));;

let CARD_EQ_BIJECTIONS = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t /\ CARD s = CARD t
   ==> ?f:A->B g. (!x. x IN s ==> f(x) IN t /\ g(f x) = x) /\
                  (!y. y IN t ==> g(y) IN s /\ f(g y) = y)`,
  ("@binding:sets.ml:4576:4:CARD_EQ_BIJECTIONS:0", {miz|!(s:A->bool) (t:B->bool). (FINITE s /\ FINITE t /\ CARD s = CARD t
==> (exists f g.
         (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
         (forall y. y IN t ==> g y IN s /\ f (g y) = y)))
proof
  let s be A->bool;
  let t be B->bool;
  (exists f.
       (forall x. x IN s ==> f x IN t) /\
       (forall y. y IN t ==> (exists x. x IN s /\ f x = y)) /\
       (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
  ==> (exists f g.
           (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
           (forall y. y IN t ==> g y IN s /\ f (g y) = y)) [sufficient]
  proof
    forall f.
        (forall x. x IN s ==> f x IN t) /\
        (forall y. y IN t ==> (exists x. x IN s /\ f x = y)) /\
        (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> (exists g.
                 (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
                 (forall y. y IN t ==> g y IN s /\ f (g y) = y)) [sufficient2]
    proof
      forall f.
          (forall x. x IN s ==> f x IN t) /\
          (exists g. forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
          (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
          ==> (exists g.
                   (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
                   (forall y. y IN t ==> g y IN s /\ f (g y) = y)) [sufficient3]
      proof
        let f be A->B;
        forall g.
            (forall x. x IN s ==> f x IN t) /\
            (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
            (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
            ==> (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
                (forall y. y IN t ==> g y IN s /\ f (g y) = y) [sufficient5] by MESON_TAC [];
        (exists g.
             (forall x. x IN s ==> f x IN t) /\
             (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
             (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y))
        ==> (exists g.
                 (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
                 (forall y. y IN t ==> g y IN s /\ f (g y) = y)) [sufficient4] by MATCH_MP_TAC MONO_EXISTS, sufficient5;
      qed by REWRITE_TAC [LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM], sufficient4;
    qed by REWRITE_TAC [SURJECTIVE_ON_RIGHT_INVERSE], sufficient3;
  qed by MATCH_MP_TAC MONO_EXISTS, sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_EQ_BIJECTION)), sufficient;
|miz}));;

let CARD_EQ_BIJECTIONS_SPECIAL = Miz3_inline.prove
 (`!s t (a:A) (b:B).
         FINITE s /\ FINITE t /\ CARD s = CARD t /\ a IN s /\ b IN t
         ==> ?f g. f a = b /\ g b = a /\
                   (!x. x IN s ==> f x IN t /\ g (f x) = x) /\
                   (!y. y IN t ==> g y IN s /\ f (g y) = y)`,
  ("@binding:sets.ml:4585:4:CARD_EQ_BIJECTIONS_SPECIAL:0", {miz|!(s:A->bool) (t:B->bool) a b. (FINITE s /\ FINITE t /\ CARD s = CARD t /\ a IN s /\ b IN t
==> (exists f g.
         f a = b /\
         g b = a /\
         (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
         (forall y. y IN t ==> g y IN s /\ f (g y) = y)))
proof
  let s be A->bool;
  let t be B->bool;
  let a be A;
  let b be B;
  assume FINITE s /\ FINITE t /\ CARD s = CARD t /\ a IN s /\ b IN t [hyp];
  (FINITE (s DELETE a) /\
   FINITE (t DELETE b) /\
   CARD (s DELETE a) = CARD (t DELETE b)
   ==> (exists f g.
            (forall x.
                 x IN s DELETE a ==> f x IN t DELETE b /\ g (f x) = x) /\
            (forall y.
                 y IN t DELETE b ==> g y IN s DELETE a /\ f (g y) = y)))
  ==> (exists f g.
           f a = b /\
           g b = a /\
           (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
           (forall y. y IN t ==> g y IN s /\ f (g y) = y)) [sufficient]
  proof
    forall f g.
        (forall x.
             x IN s /\ ~(x = a) ==> (f x IN t /\ ~(f x = b)) /\ g (f x) = x) /\
        (forall y.
             y IN t /\ ~(y = b) ==> (g y IN s /\ ~(g y = a)) /\ f (g y) = y)
        ==> (exists f g.
                 f a = b /\
                 g b = a /\
                 (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
                 (forall y. y IN t ==> g y IN s /\ f (g y) = y)) [sufficient2]
    proof
      let f be A->B;
      let g be B->A;
      assume (forall x.
           x IN s /\ ~(x = a) ==> (f x IN t /\ ~(f x = b)) /\ g (f x) = x) /\
      (forall y.
           y IN t /\ ~(y = b) ==> (g y IN s /\ ~(g y = a)) /\ f (g y) = y) [hyp2];
      take \x. if x = a then b else f x;
      take \y. if y = b then a else g y;
    qed by ASM_MESON_TAC [], hyp, hyp2;
  qed by ASM_SIMP_TAC [FINITE_DELETE; CARD_DELETE; IN_DELETE; LEFT_IMP_EXISTS_THM], hyp, sufficient2;
qed by MP_TAC
  (ISPECL [`s DELETE (a:A)`; `t DELETE (b:B)`]
     CARD_EQ_BIJECTIONS), hyp, sufficient;
|miz}));;

let BIJECTIONS_HAS_SIZE = Miz3_inline.prove
 (`!s t f:A->B g.
        (!x. x IN s ==> f(x) IN t /\ g(f x) = x) /\
        (!y. y IN t ==> g(y) IN s /\ f(g y) = y) /\
        s HAS_SIZE n
        ==> t HAS_SIZE n`,
  ("@binding:sets.ml:4600:4:BIJECTIONS_HAS_SIZE:0", {miz|parameter n be num;
!(s:A->bool) (t:B->bool) f g. ((forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
(forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
s HAS_SIZE n
==> t HAS_SIZE n)
proof
  let s be A->bool;
  let t be B->bool;
  let f be A->B;
  let g be B->A;
  assume (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
  (forall y. y IN t ==> g y IN s /\ f (g y) = y) /\
  s HAS_SIZE n [hyp];
  forall x. x IN s ==> f x IN t /\ g (f x) = x [part] by MESON_TAC, hyp;
  forall y. y IN t ==> g y IN s /\ f (g y) = y [part2] by MESON_TAC, hyp;
  s HAS_SIZE n [part3] by MESON_TAC, hyp;
  t = IMAGE f s [first] by ASM SET_TAC [], part, part2, part3;
  now [second]
    assume forall x. x IN s ==> f x IN IMAGE f s /\ g (f x) = x [hyp2];
    assume forall y. y IN IMAGE f s ==> g y IN s /\ f (g y) = y [hyp3];
    thus IMAGE f s HAS_SIZE n
    proof
      (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ s HAS_SIZE n [sufficient] by ASM_MESON_TAC [], hyp2, hyp3, part3;
    qed by MATCH_MP_TAC HAS_SIZE_IMAGE_INJ, sufficient;
  end;
qed by SUBGOAL_THEN `t = IMAGE (f:A->B) s` SUBST_ALL_TAC, part, part2, part3, first, second;
|miz}));;

let BIJECTIONS_HAS_SIZE_EQ = Miz3_inline.prove
 (`!s t f:A->B g.
        (!x. x IN s ==> f(x) IN t /\ g(f x) = x) /\
        (!y. y IN t ==> g(y) IN s /\ f(g y) = y)
        ==> !n. s HAS_SIZE n <=> t HAS_SIZE n`,
  ("@binding:sets.ml:4610:4:BIJECTIONS_HAS_SIZE_EQ:0", {miz|!(s:A->bool) (t:B->bool) f g. ((forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
(forall y. y IN t ==> g y IN s /\ f (g y) = y)
==> (forall n. s HAS_SIZE n <=> t HAS_SIZE n))
proof
  let s be A->bool;
  let t be B->bool;
  let f be A->B;
  let g be B->A;
  assume (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
  (forall y. y IN t ==> g y IN s /\ f (g y) = y) [hyp];
  let n be num;
  s HAS_SIZE n ==> t HAS_SIZE n [forward]
  proof
    exists f g.
        (forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
        (forall y. y IN t ==> g y IN s /\ f (g y) = y) [sufficient] by (MAP_EVERY EXISTS_TAC [`f:A->B`; `g:B->A`] THEN ASM_MESON_TAC []), hyp;
  qed by MATCH_MP_TAC
    (ONCE_REWRITE_RULE
       [TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`]
       BIJECTIONS_HAS_SIZE), sufficient;
  t HAS_SIZE n ==> s HAS_SIZE n [backward]
  proof
    exists f g.
        (forall x. x IN t ==> f x IN s /\ g (f x) = x) /\
        (forall y. y IN s ==> g y IN t /\ f (g y) = y) [sufficient2] by (MAP_EVERY EXISTS_TAC [`g:B->A`; `f:A->B`] THEN ASM_MESON_TAC []), hyp;
  qed by MATCH_MP_TAC
    (ONCE_REWRITE_RULE
       [TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`]
       BIJECTIONS_HAS_SIZE), sufficient2;
qed by EQ_TAC, forward, backward;
|miz}));;

let BIJECTIONS_CARD_EQ = Miz3_inline.prove
 (`!s t f:A->B g.
        (FINITE s \/ FINITE t) /\
        (!x. x IN s ==> f(x) IN t /\ g(f x) = x) /\
        (!y. y IN t ==> g(y) IN s /\ f(g y) = y)
        ==> CARD s = CARD t`,
  ("@binding:sets.ml:4622:4:BIJECTIONS_CARD_EQ:0", {miz|!(s:A->bool) (t:B->bool) f g. ((FINITE s \/ FINITE t) /\
(forall x. x IN s ==> f x IN t /\ g (f x) = x) /\
(forall y. y IN t ==> g y IN s /\ f (g y) = y)
==> CARD s = CARD t)
proof
  let s be A->bool;
  let t be B->bool;
  let f be A->B;
  let g be B->A;
  (forall n. s HAS_SIZE n <=> t HAS_SIZE n)
  ==> FINITE s \/ FINITE t
  ==> CARD s = CARD t [sufficient] by MESON_TAC [HAS_SIZE];
qed by DISCH_THEN
  (CONJUNCTS_THEN2 MP_TAC ((o) MP_TAC (MATCH_MP BIJECTIONS_HAS_SIZE_EQ))), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Transitive relation with finitely many predecessors is wellfounded.       *)
(* ------------------------------------------------------------------------- *)

let WF_FINITE = Miz3_inline.prove
 (`!(<<). (!x. ~(x << x)) /\ (!x y z. x << y /\ y << z ==> x << z) /\
          (!x:A. FINITE {y | y << x})
          ==> WF(<<)`,
  ("@binding:sets.ml:4636:4:WF_FINITE:0", {miz|!(v:A->A->bool). ((forall x. ~v x x) /\
(forall x y z. v x y /\ v y z ==> v x z) /\
(forall x. FINITE {y | v y x})
==> WF v)
proof
  let << be A->A->bool;
  assume (forall x. ~(x << x)) /\
  (forall x y z. x << y /\ y << z ==> x << z) /\
  (forall x. FINITE {y | y << x}) [hyp];
  ~(exists s. forall n. s (SUC n) << s n) [sufficient]
  proof
    now [sufficient2]
      let s be num->A;
      assume forall n. s (SUC n) << s n [hyp2];
      thus false
      proof
        forall m n. m < n ==> s n << s m [fact]
        proof
          (forall x y z. s y << s x /\ s z << s y ==> s z << s x) /\
          (forall n. s (SUC n) << s n) [sufficient10] by ASM_MESON_TAC [], hyp, hyp2;
        qed by MATCH_MP_TAC TRANSITIVE_STEPWISE_LT, sufficient10;
        ((forall x y. s x = s y ==> x = y)
         ==> (forall s'. INFINITE s' ==> INFINITE (IMAGE s s')))
        ==> false [sufficient3]
        proof
          forall x y. s x = s y ==> x = y [first] by ASM_MESON_TAC [LT_CASES], hyp, hyp2, fact;
          (forall s'. INFINITE s' ==> INFINITE (IMAGE s s')) ==> false [second]
          proof
            (INFINITE (:num) ==> INFINITE (IMAGE s (:num))) ==> false [sufficient4]
            proof
              ~INFINITE (IMAGE s (:num)) [sufficient5]
              proof
                FINITE (IMAGE s (:num)) [sufficient6]
                proof
                  exists t. FINITE t /\ IMAGE s (:num) SUBSET t [sufficient7]
                  proof
                    take s 0 INSERT {y | y << s 0};
                    IMAGE s (:num) SUBSET s 0 INSERT {y | y << s 0} [sufficient8]
                    proof
                      forall x. s x = s 0 \/ s x IN {y | y << s 0} [sufficient9]
                      proof
                        s 0 = s 0 \/ s 0 IN {y | y << s 0} [base] by REWRITE_TAC [IN_ELIM_THM];
                        now [step]
                          let x be num;
                          assume s x = s 0 \/ s x IN {y | y << s 0} [hyp3];
                          thus s (SUC x) = s 0 \/ s (SUC x) IN {y | y << s 0} by (REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [LT_0]), hyp, hyp2, fact, hyp3;
                        end;
                      qed by INDUCT_TAC, base, step;
                    qed by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_INSERT], sufficient9;
                  qed by ASM_REWRITE_TAC [FINITE_INSERT], hyp, hyp2, fact, sufficient8;
                qed by MATCH_MP_TAC FINITE_SUBSET, sufficient7;
              qed by REWRITE_TAC [INFINITE], sufficient6;
            qed by REWRITE_TAC [num_INFINITE], sufficient5;
          qed by DISCH_THEN ((o) MP_TAC (SPEC `(:num)`)), hyp, hyp2, fact, sufficient4;
        qed by ANTS_TAC, hyp, hyp2, fact, first, second;
      qed by MP_TAC (ISPEC `s:num->A` INFINITE_IMAGE_INJ), hyp, hyp2, fact, sufficient3;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `s:num->A` STRIP_ASSUME_TAC), hyp, sufficient2;
qed by REWRITE_TAC [WF_DCHAIN], sufficient;
|miz}));;

let WF_PSUBSET = Miz3_inline.prove
 (`!s:A->bool. FINITE s ==> WF (\t1 t2. t1 PSUBSET t2 /\ t2 SUBSET s)`,
  ("@binding:sets.ml:4654:4:WF_PSUBSET:0", {miz|!(s:A->bool). (FINITE s ==> WF (\t1 t2. t1 PSUBSET t2 /\ t2 SUBSET s))
proof
  let s be A->bool;
  assume FINITE s [hyp];
  (forall x. ~(\t1 t2. t1 PSUBSET t2 /\ t2 SUBSET s) x x) /\
  (forall x y z.
       (\t1 t2. t1 PSUBSET t2 /\ t2 SUBSET s) x y /\
       (\t1 t2. t1 PSUBSET t2 /\ t2 SUBSET s) y z
       ==> (\t1 t2. t1 PSUBSET t2 /\ t2 SUBSET s) x z) /\
  (forall x. FINITE {y | (\t1 t2. t1 PSUBSET t2 /\ t2 SUBSET s) y x}) [sufficient]
  proof
    ((forall x. ~(x PSUBSET x /\ x SUBSET s)) /\
     (forall x y z.
          ((x PSUBSET y /\ y SUBSET s) /\ y PSUBSET z) /\ z SUBSET s
          ==> x PSUBSET z)) /\
    (forall x. FINITE {y | y PSUBSET x /\ x SUBSET s}) [sufficient2]
    proof
      thus (forall x. ~(x PSUBSET x /\ x SUBSET s)) /\
      (forall x y z.
           ((x PSUBSET y /\ y SUBSET s) /\ y PSUBSET z) /\ z SUBSET s
           ==> x PSUBSET z) by SET_TAC [], hyp;
      thus forall x. FINITE {y | y PSUBSET x /\ x SUBSET s}
      proof
        now [sufficient3]
          let t be A->bool;
          thus FINITE {y | y PSUBSET t /\ t SUBSET s}
          proof
            exists t'. FINITE t' /\ {y | y PSUBSET t /\ t SUBSET s} SUBSET t' [sufficient4]
            proof
              take {t | t SUBSET s};
            qed by (ASM_SIMP_TAC [FINITE_POWERSET] THEN SET_TAC []), hyp;
          qed by MATCH_MP_TAC FINITE_SUBSET, sufficient4;
        end;
      qed by X_GEN_TAC `t:A->bool`, hyp, sufficient3;
    end;
  qed by SIMP_TAC [CONJ_ASSOC], hyp, sufficient2;
qed by MATCH_MP_TAC WF_FINITE, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cardinal comparisons (more theory in Library/card.ml)                     *)
(* ------------------------------------------------------------------------- *)

let le_c = new_definition
  `s <=_c t <=>
   ?f:A->B. (!x. x IN s ==> f(x) IN t) /\
            (!x y. x IN s /\ y IN s /\ f(x) = f(y) ==> x = y)`;;

let lt_c = new_definition
  `(s:A->bool) <_c (t:B->bool) <=> s <=_c t /\ ~(t <=_c s)`;;

let eq_c = new_definition
  `(s:A->bool) =_c (t:B->bool) <=>
   ?f. (!x. x IN s ==> f(x) IN t) /\
       !y. y IN t ==> ?!x. x IN s /\ (f x = y)`;;

let ge_c = new_definition
 `(s:A->bool) >=_c (t:B->bool) <=> t <=_c s`;;

let gt_c = new_definition
 `(s:A->bool) >_c (t:B->bool) <=> t <_c s`;;

let LE_C = Miz3_inline.prove
 (`!s t. s <=_c t <=> ?g:A->B. !x. x IN s ==> ?y. y IN t /\ g y = x`,
  ("@binding:sets.ml:4684:4:LE_C:0", {miz|!(s:B->bool) (t:A->bool). (s <=_c t <=>
(exists g. forall x. x IN s ==> (exists y. y IN t /\ g y = x)))
proof
  forall s t.
      (exists (f :B->A) g.
           (forall x. x IN s ==> (f :B->A) x IN t) /\
           (forall x. x IN s ==> g ((f :B->A) x) = x)) <=>
      (exists g g'. forall x. x IN s ==> g' x IN t /\ g (g' x) = x) [sufficient] by MESON_TAC [];
qed by REWRITE_TAC
  [le_c;
  INJECTIVE_ON_LEFT_INVERSE;
  SURJECTIVE_ON_RIGHT_INVERSE;
  RIGHT_IMP_EXISTS_THM;
  SKOLEM_THM;
  RIGHT_AND_EXISTS_THM], sufficient;
|miz}));;

let GE_C = Miz3_inline.prove
 (`!s t. s >=_c t <=> ?f:A->B. !y. y IN t ==> ?x. x IN s /\ (y = f x)`,
  ("@binding:sets.ml:4690:4:GE_C:0", {miz|!(s:A->bool) (t:B->bool). (s >=_c t <=>
(exists f. forall y. y IN t ==> (exists x. x IN s /\ y = f x))) by (REWRITE_TAC [ge_c; LE_C] THEN MESON_TAC []);
|miz}));;

let COUNTABLE = new_definition
  `COUNTABLE (t:A->bool) <=> (:num) >=_c t`;;

(* ------------------------------------------------------------------------- *)
(* Supremum and infimum.                                                     *)
(* ------------------------------------------------------------------------- *)

let sup = new_definition
  `sup s = @a:real. (!x. x IN s ==> x <= a) /\
                    !b. (!x. x IN s ==> x <= b) ==> a <= b`;;

let SUP_EQ = Miz3_inline.prove
 (`!s t. (!b. (!x. x IN s ==> x <= b) <=> (!x. x IN t ==> x <= b))
         ==> sup s = sup t`,
  ("@binding:sets.ml:4705:4:SUP_EQ:0", {miz|forall s t.
    (forall b.
         (forall x. x IN s ==> x <= b) <=>
         (forall x. x IN t ==> x <= b))
    ==> sup s = sup t by SIMP_TAC [sup];
|miz}));;

let SUP = Miz3_inline.prove
 (`!s. ~(s = {}) /\ (?b. !x. x IN s ==> x <= b)
       ==> (!x. x IN s ==> x <= sup s) /\
           !b. (!x. x IN s ==> x <= b) ==> sup s <= b`,
  ("@binding:sets.ml:4710:4:SUP:0", {miz|!s. (~(s = {}) /\ (exists b. forall x. x IN s ==> x <= b)
==> (forall x. x IN s ==> x <= sup s) /\
    (forall b. (forall x. x IN s ==> x <= b) ==> sup s <= b))
proof
  forall s.
      ~(s = ({} :real->bool)) /\ (exists b. forall x. x IN s ==> x <= b)
      ==> (forall x.
               x IN s
               ==> x <=
                   (@a.
                        (forall x. x IN s ==> x <= a) /\
                        (forall b.
                             (forall x. x IN s ==> x <= b) ==> a <= b))) /\
          (forall b.
               (forall x. x IN s ==> x <= b)
               ==> (@a.
                        (forall x. x IN s ==> x <= a) /\
                        (forall b.
                             (forall x. x IN s ==> x <= b) ==> a <= b)) <=
                   b) [sufficient]
  proof
    forall s.
        ~(s = ({} :real->bool)) /\ (exists b. forall x. x IN s ==> x <= b)
        ==> (exists a.
                 (forall x. x IN s ==> x <= a) /\
                 (forall b. (forall x. x IN s ==> x <= b) ==> a <= b)) [sufficient2]
    proof
      now [sufficient3]
        let b be real;
        let s be real->bool;
        assume ~(s = {}) [hyp];
        assume forall x. x IN s ==> x <= b [hyp2];
        thus exists a.
            (forall x. x IN s ==> x <= a) /\
            (forall b. (forall x. x IN s ==> x <= b) ==> a <= b)
        proof
          (exists x. x IN s) /\ (exists a. forall x. x IN s ==> x <= a) [sufficient4] by ASM_MESON_TAC [MEMBER_NOT_EMPTY], hyp, hyp2;
        qed by MATCH_MP_TAC REAL_COMPLETE, sufficient4;
      end;
    qed by REPEAT STRIP_TAC, sufficient3;
  qed by CONV_TAC (ONCE_DEPTH_CONV SELECT_CONV), sufficient2;
qed by REWRITE_TAC [sup], sufficient;
|miz}));;

let SUP_FINITE_LEMMA = Miz3_inline.prove
 (`!s. FINITE s /\ ~(s = {}) ==> ?b:real. b IN s /\ !x. x IN s ==> x <= b`,
  ("@binding:sets.ml:4718:4:SUP_FINITE_LEMMA:0", {miz|!(s:real->bool).
    (FINITE:(real->bool)->bool) (s:real->bool) /\
    ~((s:real->bool) = {})
    ==> (?(b:real).
             (b:real) IN (s:real->bool) /\
             (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (x:real) (b:real))) [1]
proof
  !(x:real) (s:real->bool).
      ((?(x:real). (x:real) IN (s:real->bool))
       ==> (?(b:real).
                (b:real) IN (s:real->bool) /\
                (!(x:real).
                     (x:real) IN (s:real->bool)
                     ==> (real_le:real->real->bool) (x:real) (b:real)))) /\
      ~((x:real) IN (s:real->bool)) /\
      (FINITE:(real->bool)->bool) (s:real->bool)
      ==> (?(b:real).
               ((b:real) = (x:real) \/ (b:real) IN (s:real->bool)) /\
               (!(x':real).
                    (x':real) = (x:real) \/ (x':real) IN (s:real->bool)
                    ==> (real_le:real->real->bool) (x':real) (b:real))) [2]
    by MESON_TAC [REAL_LE_TOTAL; REAL_LE_TRANS];
  !(x:real) (s:real->bool).
      (~((s:real->bool) = {})
       ==> (?(b:real).
                (b:real) IN (s:real->bool) /\
                (!(x:real).
                     (x:real) IN (s:real->bool)
                     ==> (real_le:real->real->bool) (x:real) (b:real)))) /\
      ~((x:real) IN (s:real->bool)) /\
      (FINITE:(real->bool)->bool) (s:real->bool)
      ==> (?(b:real).
               ((b:real) = (x:real) \/ (b:real) IN (s:real->bool)) /\
               (!(x':real).
                    (x':real) = (x:real) \/ (x':real) IN (s:real->bool)
                    ==> (real_le:real->real->bool) (x':real) (b:real))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY]),2;
  ((((/\) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :(real->bool)->(real->bool)->bool) (EMPTY :real->bool))
        (EMPTY :real->bool))))
     (((?) :(real->bool)->bool)
      (\(b :real).
       ((((/\) :bool->bool->bool)
         ((((IN) :real->(real->bool)->bool) (b :real))
          (EMPTY :real->bool)))
        (((!) :(real->bool)->bool)
         (\(x :real).
          ((((==>) :bool->bool->bool)
            ((((IN) :real->(real->bool)->bool) (x :real))
             (EMPTY :real->bool)))
           (((real_le :real->real->bool) (x :real)) (b :real))))))))))
   (((!) :(real->bool)->bool)
    (\(x :real).
     (((!) :((real->bool)->bool)->bool)
      (\(s :real->bool).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :(real->bool)->(real->bool)->bool)
                (s :real->bool)) (EMPTY :real->bool))))
            (((?) :(real->bool)->bool)
             (\(b :real).
              ((((/\) :bool->bool->bool)
                ((((IN) :real->(real->bool)->bool) (b :real))
                 (s :real->bool)))
               (((!) :(real->bool)->bool)
                (\(x :real).
                 ((((==>) :bool->bool->bool)
                   ((((IN) :real->(real->bool)->bool) (x :real))
                    (s :real->bool)))
                  (((real_le :real->real->bool) (x :real)) (b :real))))))))))
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :real->(real->bool)->bool) (x :real))
              (s :real->bool))))
           ((FINITE :(real->bool)->bool) (s :real->bool)))))
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :(real->bool)->(real->bool)->bool)
             ((((INSERT) :real->(real->bool)->real->bool) (x :real))
              (s :real->bool))) (EMPTY :real->bool))))
         (((?) :(real->bool)->bool)
          (\(b :real).
           ((((/\) :bool->bool->bool)
             ((((IN) :real->(real->bool)->bool) (b :real))
              ((((INSERT) :real->(real->bool)->real->bool) (x :real))
               (s :real->bool))))
            (((!) :(real->bool)->bool)
             (\(x' :real).
              ((((==>) :bool->bool->bool)
                ((((IN) :real->(real->bool)->bool) (x' :real))
                 ((((INSERT) :real->(real->bool)->real->bool)
                   (x :real)) (s :real->bool))))
               (((real_le :real->real->bool) (x' :real)) (b :real))))))))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_INSERT_EMPTY; IN_INSERT]),3;
  !(s:real->bool).
      (FINITE:(real->bool)->bool) (s:real->bool)
      ==> ~((s:real->bool) = {})
      ==> (?(b:real).
               (b:real) IN (s:real->bool) /\
               (!(x:real).
                    (x:real) IN (s:real->bool)
                    ==> (real_le:real->real->bool) (x:real) (b:real))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ]),5;
|miz}));;

let SUP_FINITE = Miz3_inline.prove
 (`!s. FINITE s /\ ~(s = {}) ==> (sup s) IN s /\ !x. x IN s ==> x <= sup s`,
  ("@binding:sets.ml:4726:4:SUP_FINITE:0", {miz|forall s.
    FINITE s /\ ~(s = {})
    ==> sup s IN s /\ (forall x. x IN s ==> x <= sup s)
proof
  let s be real->bool;
  assume FINITE s /\ ~(s = {}) [hyp];
  exists b. b IN s /\ (forall x. x IN s ==> x <= b) [fact] by MATCH_MP SUP_FINITE_LEMMA, hyp;
  (exists b. b IN s /\ (forall x. x IN s ==> x <= b))
  ==> sup s IN s /\ (forall x. x IN s ==> x <= sup s) [sufficient] by ASM_MESON_TAC [REAL_LE_ANTISYM; REAL_LE_TOTAL; SUP], hyp;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let REAL_LE_SUP_FINITE = Miz3_inline.prove
 (`!s a. FINITE s /\ ~(s = {}) ==> (a <= sup s <=> ?x. x IN s /\ a <= x)`,
  ("@binding:sets.ml:4732:4:REAL_LE_SUP_FINITE:0", {miz|forall s a.
    FINITE s /\ ~(s = {})
    ==> (a <= sup s <=> (exists x. x IN s /\ a <= x)) by MESON_TAC [SUP_FINITE; REAL_LE_TRANS];
|miz}));;

let REAL_SUP_LE_FINITE = Miz3_inline.prove
 (`!s a. FINITE s /\ ~(s = {}) ==> (sup s <= a <=> !x. x IN s ==> x <= a)`,
  ("@binding:sets.ml:4736:4:REAL_SUP_LE_FINITE:0", {miz|forall s a.
    FINITE s /\ ~(s = {})
    ==> (sup s <= a <=> (forall x. x IN s ==> x <= a)) by MESON_TAC [SUP_FINITE; REAL_LE_TRANS];
|miz}));;

let REAL_LT_SUP_FINITE = Miz3_inline.prove
 (`!s a. FINITE s /\ ~(s = {}) ==> (a < sup s <=> ?x. x IN s /\ a < x)`,
  ("@binding:sets.ml:4740:4:REAL_LT_SUP_FINITE:0", {miz|forall s a.
    FINITE s /\ ~(s = {})
    ==> (a < sup s <=> (exists x. x IN s /\ a < x)) by MESON_TAC [SUP_FINITE; REAL_LTE_TRANS];
|miz}));;

let REAL_SUP_LT_FINITE = Miz3_inline.prove
 (`!s a. FINITE s /\ ~(s = {}) ==> (sup s < a <=> !x. x IN s ==> x < a)`,
  ("@binding:sets.ml:4744:4:REAL_SUP_LT_FINITE:0", {miz|forall s a.
    FINITE s /\ ~(s = {})
    ==> (sup s < a <=> (forall x. x IN s ==> x < a)) by MESON_TAC [SUP_FINITE; REAL_LET_TRANS];
|miz}));;

let REAL_SUP_UNIQUE = Miz3_inline.prove
 (`!s b. (!x. x IN s ==> x <= b) /\
         (!b'. b' < b ==> ?x. x IN s /\ b' < x)
         ==> sup s = b`,
  ("@binding:sets.ml:4748:4:REAL_SUP_UNIQUE:0", {miz|forall s b.
    (forall x. x IN s ==> x <= b) /\
    (forall b'. b' < b ==> (exists x. x IN s /\ b' < x))
    ==> sup s = b
proof
  let s be real->bool;
  let b be real;
  assume (forall x. x IN s ==> x <= b) /\
  (forall b'. b' < b ==> (exists x. x IN s /\ b' < x)) [hyp];
  forall y.
      (\a.
           (forall x. x IN s ==> x <= a) /\
           (forall b. (forall x. x IN s ==> x <= b) ==> a <= b))
      y <=>
      y = b [sufficient2] by ASM_MESON_TAC [REAL_NOT_LE; REAL_LE_ANTISYM], hyp;
  (@a.
       (forall x. x IN s ==> x <= a) /\
       (forall b. (forall x. x IN s ==> x <= b) ==> a <= b)) =
  b [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [sup], sufficient;
|miz}));;

let REAL_SUP_LE = Miz3_inline.prove
 (`!b. ~(s = {}) /\ (!x. x IN s ==> x <= b) ==> sup s <= b`,
  ("@binding:sets.ml:4755:4:REAL_SUP_LE:0", {miz|parameter s be real->bool;
forall b. ~(s = {}) /\ (forall x. x IN s ==> x <= b) ==> sup s <= b by MESON_TAC [SUP];
|miz}));;

let REAL_SUP_LE_SUBSET = Miz3_inline.prove
 (`!s t. ~(s = {}) /\ s SUBSET t /\ (?b. !x. x IN t ==> x <= b)
         ==> sup s <= sup t`,
  ("@binding:sets.ml:4759:4:REAL_SUP_LE_SUBSET:0", {miz|forall s t.
    ~(s = {}) /\ s SUBSET t /\ (exists b. forall x. x IN t ==> x <= b)
    ==> sup s <= sup t
proof
  now [sufficient]
    let b be real;
    let s t be real->bool;
    assume ~(s = {}) [hyp];
    assume s SUBSET t [hyp2];
    assume forall x. x IN t ==> x <= b [hyp3];
    thus sup s <= sup t
    proof
      ~(s = {}) /\ (forall x. x IN s ==> x <= sup t) [sufficient2] by (MP_TAC (SPEC `t:real->bool` SUP) THEN ASM SET_TAC []), hyp, hyp2, hyp3;
    qed by MATCH_MP_TAC REAL_SUP_LE, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let REAL_SUP_BOUNDS = Miz3_inline.prove
 (`!s a b. ~(s = {}) /\ (!x. x IN s ==> a <= x /\ x <= b)
           ==> a <= sup s /\ sup s <= b`,
  ("@binding:sets.ml:4765:4:REAL_SUP_BOUNDS:0", {miz|forall s a b.
    ~(s = {}) /\ (forall x. x IN s ==> a <= x /\ x <= b)
    ==> a <= sup s /\ sup s <= b
proof
  let s be real->bool;
  let a b be real;
  assume ~(s = {}) /\ (forall x. x IN s ==> a <= x /\ x <= b) [hyp];
  ~(s = {}) [part] by MESON_TAC, hyp;
  forall x. x IN s ==> a <= x /\ x <= b [part2] by MESON_TAC, hyp;
  (~(s = {}) /\ (exists b. forall x. x IN s ==> x <= b)
   ==> (forall x. x IN s ==> x <= sup s) /\
       (forall b. (forall x. x IN s ==> x <= b) ==> sup s <= b))
  ==> a <= sup s /\ sup s <= b [sufficient]
  proof
    ~(s = {}) /\ (exists b. forall x. x IN s ==> x <= b) [first] by ASM_MESON_TAC [], part, part2;
    (forall x. x IN s ==> x <= sup s) /\
    (forall b. (forall x. x IN s ==> x <= b) ==> sup s <= b)
    ==> a <= sup s /\ sup s <= b [second]
    proof
      (exists x. x IN s)
      ==> (forall x. x IN s ==> x <= sup s) /\
          (forall b. (forall x. x IN s ==> x <= b) ==> sup s <= b)
      ==> a <= sup s /\ sup s <= b [sufficient2] by ASM_MESON_TAC [REAL_LE_TRANS], part2;
    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])), part, part2, sufficient2;
  qed by ANTS_TAC, part, part2, first, second;
qed by MP_TAC (SPEC `s:real->bool` SUP), part, part2, sufficient;
|miz}));;

let REAL_ABS_SUP_LE = Miz3_inline.prove
 (`!s a. ~(s = {}) /\ (!x. x IN s ==> abs(x) <= a) ==> abs(sup s) <= a`,
  ("@binding:sets.ml:4774:4:REAL_ABS_SUP_LE:0", {miz|forall s a.
    ~(s = {}) /\ (forall x. x IN s ==> abs x <= a) ==> abs (sup s) <= a by REWRITE_TAC [GSYM REAL_BOUNDS_LE; REAL_SUP_BOUNDS];
|miz}));;

let REAL_SUP_ASCLOSE = Miz3_inline.prove
 (`!s l e. ~(s = {}) /\ (!x. x IN s ==> abs(x - l) <= e)
           ==> abs(sup s - l) <= e`,
  ("@binding:sets.ml:4778:4:REAL_SUP_ASCLOSE:0", {miz|forall s l e.
    ~(s = {}) /\ (forall x. x IN s ==> abs (x - l) <= e)
    ==> abs (sup s - l) <= e by (SIMP_TAC
  [REAL_ARITH
     `abs(x - l):real <= e <=> l - e <= x /\ x <= l + e`] THEN REWRITE_TAC [REAL_SUP_BOUNDS]);
|miz}));;

let SUP_UNIQUE_FINITE = Miz3_inline.prove
 (`!s. FINITE s /\ ~(s = {})
       ==> (sup s = a <=> a IN s /\ !y. y IN s ==> y <= a)`,
   ("@binding:sets.ml:4784:4:SUP_UNIQUE_FINITE:0", {miz|parameter a be real;
forall s.
    FINITE s /\ ~(s = {})
    ==> (sup s = a <=> a IN s /\ (forall y. y IN s ==> y <= a))
proof
  forall s.
      FINITE s /\ ~(s = {})
      ==> ((forall x. x IN s ==> x <= a) /\ (exists x. x IN s /\ a <= x) <=>
           a IN s /\ (forall y. y IN s ==> y <= a)) [sufficient] by MESON_TAC [REAL_LE_REFL; REAL_LE_TRANS; REAL_LE_ANTISYM];
qed by ASM_SIMP_TAC
  [GSYM REAL_LE_ANTISYM;
  REAL_LE_SUP_FINITE;
  REAL_SUP_LE_FINITE;
  NOT_INSERT_EMPTY;
  FINITE_INSERT;
  FINITE_EMPTY], sufficient;
|miz}));;

let SUP_INSERT_FINITE = Miz3_inline.prove
 (`!x s. FINITE s ==> sup(x INSERT s) = if s = {} then x else max x (sup s)`,
  ("@binding:sets.ml:4791:4:SUP_INSERT_FINITE:0", {miz|forall x s.
    FINITE s
    ==> sup (x INSERT s) = (if s = {} then x else max x (sup s))
proof
  let x be real;
  let s be real->bool;
  assume FINITE s [hyp];
  cases;
  suppose s = {} [case_hyp];
    x IN {x} /\ x <= x [sufficient] by REWRITE_TAC [IN_SING; REAL_LE_REFL];
    sup (x INSERT s) = x [reduced] by ASM_SIMP_TAC
      [SUP_UNIQUE_FINITE;
      FINITE_INSERT;
      FINITE_EMPTY;
      NOT_INSERT_EMPTY;
      FORALL_IN_INSERT;
      NOT_IN_EMPTY], hyp, case_hyp, sufficient;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~(s = {}) [case_hyp2];
    sup (x INSERT s) = max x (sup s) [reduced2]
    proof
      max x (sup s) IN x INSERT s /\
      x <= max x (sup s) /\
      (forall y. y IN s ==> y <= max x (sup s)) [sufficient2]
      proof
        (if x <= sup s then sup s else x) IN x INSERT s /\
        x <= (if x <= sup s then sup s else x) /\
        (forall y. y IN s ==> y <= (if x <= sup s then sup s else x)) [sufficient3]
        proof
          cases;
          suppose x <= sup s [case_hyp3];
          qed by ASM_SIMP_TAC [SUP_FINITE; IN_INSERT; REAL_LE_REFL], hyp, case_hyp2, case_hyp3;
          suppose ~(x <= sup s) [case_hyp4];
            x IN x INSERT s /\ x <= x /\ (forall y. y IN s ==> y <= x) [reduced3] by (ASM_SIMP_TAC [SUP_FINITE; IN_INSERT; REAL_LE_REFL] THEN ASM_MESON_TAC [SUP_FINITE; REAL_LE_TOTAL; REAL_LE_TRANS]), hyp, case_hyp2, case_hyp4;
          qed by REWRITE_TAC, case_hyp4, reduced3;
        end;
      qed by REWRITE_TAC [real_max], sufficient3;
    qed by ASM_SIMP_TAC
      [SUP_UNIQUE_FINITE;
      FINITE_INSERT;
      FINITE_EMPTY;
      NOT_INSERT_EMPTY;
      FORALL_IN_INSERT;
      NOT_IN_EMPTY], hyp, case_hyp2, sufficient2;
  qed by REWRITE_TAC, case_hyp2, reduced2;
end;
|miz}));;

let SUP_SING = Miz3_inline.prove
 (`!a. sup {a} = a`,
  ("@binding:sets.ml:4801:4:SUP_SING:0", {miz|forall a. sup {a} = a by SIMP_TAC [SUP_INSERT_FINITE; FINITE_EMPTY];
|miz}));;

let SUP_INSERT_INSERT = Miz3_inline.prove
 (`!a b s. sup (b INSERT a INSERT s) = sup (max a b INSERT s)`,
  ("@binding:sets.ml:4805:4:SUP_INSERT_INSERT:0", {miz|forall a b s. sup (b INSERT a INSERT s) = sup (max a b INSERT s)
proof
  let a b be real;
  let s be real->bool;
  forall b'.
      (forall x. x IN b INSERT a INSERT s ==> x <= b') <=>
      (forall x. x IN max a b INSERT s ==> x <= b') [sufficient]
  proof
    now [sufficient2]
      let c be real;
      thus (forall x. x IN b INSERT a INSERT s ==> x <= c) <=>
      (forall x. x IN max a b INSERT s ==> x <= c)
      proof
        b <= c /\ a <= c /\ (forall x. x IN s ==> x <= c) <=>
        max a b <= c /\ (forall x. x IN s ==> x <= c) [sufficient3]
        proof
          cases;
          suppose forall x. x IN s ==> x <= c [case_hyp];
          qed by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), case_hyp;
          suppose ~(forall x. x IN s ==> x <= c) [case_hyp2];
          qed by ASM_REWRITE_TAC [], case_hyp2;
        end;
      qed by REWRITE_TAC [FORALL_IN_INSERT], sufficient3;
    end;
  qed by X_GEN_TAC `c:real`, sufficient2;
qed by MATCH_MP_TAC SUP_EQ, sufficient;
|miz}));;

let REAL_LE_SUP = Miz3_inline.prove
 (`!s a b y. y IN s /\ a <= y /\ (!x. x IN s ==> x <= b) ==> a <= sup s`,
  ("@binding:sets.ml:4812:4:REAL_LE_SUP:0", {miz|forall s a b y.
    y IN s /\ a <= y /\ (forall x. x IN s ==> x <= b) ==> a <= sup s by MESON_TAC [SUP; MEMBER_NOT_EMPTY; REAL_LE_TRANS];
|miz}));;

let REAL_SUP_LE_EQ = Miz3_inline.prove
 (`!s y. ~(s = {}) /\ (?b. !x. x IN s ==> x <= b)
         ==> (sup s <= y <=> !x. x IN s ==> x <= y)`,
  ("@binding:sets.ml:4816:4:REAL_SUP_LE_EQ:0", {miz|forall s y.
    ~(s = {}) /\ (exists b. forall x. x IN s ==> x <= b)
    ==> (sup s <= y <=> (forall x. x IN s ==> x <= y)) by MESON_TAC [SUP; REAL_LE_TRANS];
|miz}));;

let SUP_UNIQUE = Miz3_inline.prove
 (`!s b. (!c. (!x. x IN s ==> x <= c) <=> b <= c) ==> sup s = b`,
  ("@binding:sets.ml:4821:4:SUP_UNIQUE:0", {miz|forall s b.
    (forall c. (forall x. x IN s ==> x <= c) <=> b <= c) ==> sup s = b
proof
  let s be real->bool;
  let b be real;
  assume forall c. (forall x. x IN s ==> x <= c) <=> b <= c [hyp];
  forall b'.
      (forall x. x IN s ==> x <= b') <=> (forall x. x IN {b} ==> x <= b') [sufficient2] by ASM SET_TAC [], hyp;
  sup s = sup {b} [sufficient] by MATCH_MP_TAC SUP_EQ, sufficient2;
qed by GEN_REWRITE_TAC RAND_CONV [GSYM SUP_SING], hyp, sufficient;
|miz}));;

let SUP_UNION = Miz3_inline.prove
 (`!s t. ~(s = {}) /\ ~(t = {}) /\
         (?b. !x. x IN s ==> x <= b) /\ (?c. !x. x IN t ==> x <= c)
         ==> sup(s UNION t) = max (sup s) (sup t)`,
  ("@binding:sets.ml:4826:4:SUP_UNION:0", {miz|forall s t.
    ~(s = {}) /\
    ~(t = {}) /\
    (exists b. forall x. x IN s ==> x <= b) /\
    (exists c. forall x. x IN t ==> x <= c)
    ==> sup (s UNION t) = max (sup s) (sup t)
proof
  now [sufficient]
    let c b be real;
    let s t be real->bool;
    assume ~(s = {}) [hyp];
    assume ~(t = {}) [hyp2];
    assume forall x. x IN s ==> x <= b [hyp3];
    assume forall x. x IN t ==> x <= c [hyp4];
    thus sup (s UNION t) = max (sup s) (sup t)
    proof
      forall c.
          (forall x. x IN s UNION t ==> x <= c) <=> max (sup s) (sup t) <= c [sufficient2] by (REWRITE_TAC [FORALL_IN_UNION; REAL_MAX_LE] THEN ASM_MESON_TAC [SUP; REAL_LE_TRANS]), hyp, hyp2, hyp3, hyp4;
    qed by MATCH_MP_TAC SUP_UNIQUE, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let ELEMENT_LE_SUP = Miz3_inline.prove
 (`!s a. (?b. !x. x IN s ==> x <= b) /\ a IN s ==> a <= sup s`,
  ("@binding:sets.ml:4834:4:ELEMENT_LE_SUP:0", {miz|forall s a.
    (exists b. forall x. x IN s ==> x <= b) /\ a IN s ==> a <= sup s by MESON_TAC [REAL_LE_SUP; REAL_LE_REFL];
|miz}));;

let SUP_APPROACH = Miz3_inline.prove
 (`!s c. ~(s = {}) /\ (?b. !x. x IN s ==> x <= b) /\ c < sup s
         ==> ?x. x IN s /\ c < x`,
  ("@binding:sets.ml:4838:4:SUP_APPROACH:0", {miz|!(s:real->bool) (c:real).
    ~((s:real->bool) = {}) /\
    (?(b:real).
         !(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (x:real) (b:real)) /\
    (real_lt:real->real->bool) (c:real)
    ((sup:(real->bool)->real) (s:real->bool))
    ==> (?(x:real).
             (x:real) IN (s:real->bool) /\
             (real_lt:real->real->bool) (c:real) (x:real)) [1]
proof
  !(s:real->bool) (c:real).
      (real_lt:real->real->bool) (c:real)
      ((sup:(real->bool)->real) (s:real->bool))
      ==> (?(b:real).
               !(x:real).
                   (x:real) IN (s:real->bool)
                   ==> (real_le:real->real->bool) (x:real) (b:real))
      ==> ~((s:real->bool) = {})
      ==> (?(x:real).
               (x:real) IN (s:real->bool) /\
               (real_lt:real->real->bool) (c:real) (x:real)) [2]
  proof
    let s be real->bool;
    let c be real;
    assume (real_lt:real->real->bool) (c:real)
           ((sup:(real->bool)->real) (s:real->bool)) [3];
    assume ?(b:real).
               !(x:real).
                   (x:real) IN (s:real->bool)
                   ==> (real_le:real->real->bool) (x:real) (b:real) [4];
    assume ~((s:real->bool) = {}) [5];
    (!(x:real).
         ~((x:real) IN (s:real->bool)) \/
         (real_le:real->real->bool) (x:real) (c:real))
    ==> (F:bool) [6]
    proof
      assume !(x:real).
               ~((x:real) IN (s:real->bool)) \/
               (real_le:real->real->bool) (x:real) (c:real) [7];
      (!(b:real).
           (!(x:real).
                (x:real) IN (s:real->bool)
                ==> (real_le:real->real->bool) (x:real) (b:real))
           ==> (real_le:real->real->bool)
               ((sup:(real->bool)->real) (s:real->bool))
               (b:real))
      ==> (real_le:real->real->bool)
          ((sup:(real->bool)->real) (s:real->bool))
          (c:real) [8]
      proof
        assume !(b:real).
                   (!(x:real).
                        (x:real) IN (s:real->bool)
                        ==> (real_le:real->real->bool) (x:real)
                            (b:real))
                   ==> (real_le:real->real->bool)
                       ((sup:(real->bool)->real) (s:real->bool))
                       (b:real) [9];
        !(x:real).
            (x:real) IN (s:real->bool)
            ==> (real_le:real->real->bool) (x:real) (c:real) [10]
          by MIZ3_HOL_CONTEXT ["npty"; "bound"; "hp"] (ASM_MESON_TAC []),5,4,7;
      qed
        by MIZ3_HOL_BRANCHES ["npty"; "bound"; "hp"; "sup"] 1 (REMOVE_THEN "sup" MATCH_MP_TAC),5,4,7,9,10;
      (!(x:real).
           (x:real) IN (s:real->bool)
           ==> (real_le:real->real->bool) (x:real)
               ((sup:(real->bool)->real) (s:real->bool))) /\
      (!(b:real).
           (!(x:real).
                (x:real) IN (s:real->bool)
                ==> (real_le:real->real->bool) (x:real) (b:real))
           ==> (real_le:real->real->bool)
               ((sup:(real->bool)->real) (s:real->bool))
               (b:real))
      ==> (real_le:real->real->bool)
          ((sup:(real->bool)->real) (s:real->bool))
          (c:real) [11]
        by MIZ3_HOL_BRANCHES ["npty"; "bound"; "hp"] 1 (INTRO_TAC "_ sup"),5,4,7,8;
      (real_le:real->real->bool)
      ((sup:(real->bool)->real) (s:real->bool))
      (c:real) [12]
        by MIZ3_HOL_BRANCHES ["npty"; "bound"; "hp"] 1 (HYP ((o) ((o) MP_TAC (MATCH_MP SUP)) (end_itlist CONJ)) "npty bound" []),5,4,7,11;
      (real_lt:real->real->bool) (c:real)
      ((sup:(real->bool)->real) (s:real->bool))
      ==> (F:bool) [13]
        by MIZ3_HOL_BRANCHES ["npty"; "bound"; "hp"] 1 (REWRITE_TAC [REAL_NOT_LT]),5,4,7,12;
    qed
      by MIZ3_HOL_BRANCHES ["npty"; "bound"; "lt"; "hp"] 1 (REMOVE_THEN "lt" MP_TAC),5,4,3,7,13;
  qed
    by MIZ3_HOL_BRANCHES ["npty"; "bound"; "lt"] 1 (REFUTE_THEN
  ((o) (LABEL_TAC "hp")
     (REWRITE_RULE [NOT_EXISTS_THM; DE_MORGAN_THM; REAL_NOT_LT]))),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!s c; npty bound lt"),2;
|miz}));;

let REAL_MAX_SUP = Miz3_inline.prove
 (`!x y. max x y = sup {x,y}`,
  ("@binding:sets.ml:4849:4:REAL_MAX_SUP:0", {miz|forall x y. max x y = sup {x, y}
proof
  (((!) :(real->bool)->bool)
   (\(x :real).
    (((!) :(real->bool)->bool)
     (\(y :real).
      ((((/\) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((?) :(real->bool)->bool)
           (\(x' :real).
            ((((/\) :bool->bool->bool)
              ((((IN) :real->(real->bool)->bool) (x' :real))
               ((((INSERT) :real->(real->bool)->real->bool) (x :real))
                ((((INSERT) :real->(real->bool)->real->bool) (y :real))
                 (EMPTY :real->bool)))))
             (((real_le :real->real->bool) (x :real)) (x' :real))))))
         (((?) :(real->bool)->bool)
          (\(x' :real).
           ((((/\) :bool->bool->bool)
             ((((IN) :real->(real->bool)->bool) (x' :real))
              ((((INSERT) :real->(real->bool)->real->bool) (x :real))
               ((((INSERT) :real->(real->bool)->real->bool) (y :real))
                (EMPTY :real->bool)))))
            (((real_le :real->real->bool) (y :real)) (x' :real)))))))
       (((!) :(real->bool)->bool)
        (\(x' :real).
         ((((==>) :bool->bool->bool)
           ((((IN) :real->(real->bool)->bool) (x' :real))
            ((((INSERT) :real->(real->bool)->real->bool) (x :real))
             ((((INSERT) :real->(real->bool)->real->bool) (y :real))
              (EMPTY :real->bool)))))
          ((((\/) :bool->bool->bool)
            (((real_le :real->real->bool) (x' :real)) (x :real)))
           (((real_le :real->real->bool) (x' :real)) (y :real))))))))))) [sufficient] by (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC [REAL_LE_TOTAL]);
qed by SIMP_TAC
  [GSYM REAL_LE_ANTISYM;
  REAL_SUP_LE_FINITE;
  REAL_LE_SUP_FINITE;
  FINITE_RULES;
  NOT_INSERT_EMPTY;
  REAL_MAX_LE;
  REAL_LE_MAX], sufficient;
|miz}));;

let inf = new_definition
  `inf s = @a:real. (!x. x IN s ==> a <= x) /\
                    !b. (!x. x IN s ==> b <= x) ==> b <= a`;;

let INF_EQ = Miz3_inline.prove
 (`!s t. (!a. (!x. x IN s ==> a <= x) <=> (!x. x IN t ==> a <= x))
         ==> inf s = inf t`,
  ("@binding:sets.ml:4859:4:INF_EQ:0", {miz|forall s t.
    (forall a.
         (forall x. x IN s ==> a <= x) <=>
         (forall x. x IN t ==> a <= x))
    ==> inf s = inf t by SIMP_TAC [inf];
|miz}));;

let INF = Miz3_inline.prove
 (`!s. ~(s = {}) /\ (?b. !x. x IN s ==> b <= x)
       ==> (!x. x IN s ==> inf s <= x) /\
           !b. (!x. x IN s ==> b <= x) ==> b <= inf s`,
  ("@binding:sets.ml:4864:4:INF:0", {miz|!s. (~(s = {}) /\ (exists b. forall x. x IN s ==> b <= x)
==> (forall x. x IN s ==> inf s <= x) /\
    (forall b. (forall x. x IN s ==> b <= x) ==> b <= inf s))
proof
  let s be real->bool;
  assume ~(s = {}) /\ (exists b. forall x. x IN s ==> b <= x) [given];
  ~(s = {}) [given_fact] by MESON_TAC, given;
  consider b such that forall x. x IN s ==> b <= x [given_fact2] by MESON_TAC, given;
  (forall x.
       x IN s
       ==> (@a.
                (forall x. x IN s ==> a <= x) /\
                (forall b. (forall x. x IN s ==> b <= x) ==> b <= a)) <=
           x) /\
  (forall b.
       (forall x. x IN s ==> b <= x)
       ==> b <=
           (@a.
                (forall x. x IN s ==> a <= x) /\
                (forall b. (forall x. x IN s ==> b <= x) ==> b <= a))) [sufficient]
  proof
    exists a.
        (forall x. x IN s ==> a <= x) /\
        (forall b. (forall x. x IN s ==> b <= x) ==> b <= a) [sufficient2]
    proof
      exists a.
          (forall x. x IN s ==> --x <= --a) /\
          (forall b. (forall x. x IN s ==> --x <= --b) ==> --a <= --b) [sufficient3]
      proof
        take --sup (IMAGE (--) s);
        (~(IMAGE (--) s = {}) /\
         (exists b. forall x. x IN IMAGE (--) s ==> x <= b)
         ==> (forall x. x IN IMAGE (--) s ==> x <= sup (IMAGE (--) s)) /\
             (forall b.
                  (forall x. x IN IMAGE (--) s ==> x <= b)
                  ==> sup (IMAGE (--) s) <= b))
        ==> (forall x. x IN s ==> --x <= -- --sup (IMAGE (--) s)) /\
            (forall b.
                 (forall x. x IN s ==> --x <= --b)
                 ==> -- --sup (IMAGE (--) s) <= --b) [sufficient4]
        proof
          (~(IMAGE (--) s = {}) /\
           (exists b. forall x. x IN IMAGE (--) s ==> x <= b)
           ==> (forall x. x IN IMAGE (--) s ==> x <= sup (IMAGE (--) s)) /\
               (forall b.
                    (forall x. x IN IMAGE (--) s ==> x <= b)
                    ==> sup (IMAGE (--) s) <= b))
          ==> (forall x. x IN s ==> --x <= sup (IMAGE (--) s)) /\
              (forall b.
                   (forall x. x IN s ==> --x <= --b)
                   ==> sup (IMAGE (--) s) <= --b) [sufficient5]
          proof
            now [sufficient6]
              let a be real;
              assume sup (IMAGE (--) s) = a [hyp];
              thus (~(IMAGE (--) s = {}) /\
               (exists b. forall x. x IN IMAGE (--) s ==> x <= b)
               ==> (forall x. x IN IMAGE (--) s ==> x <= a) /\
                   (forall b. (forall x. x IN IMAGE (--) s ==> x <= b) ==> a <= b))
              ==> (forall x. x IN s ==> --x <= a) /\
                  (forall b. (forall x. x IN s ==> --x <= --b) ==> a <= --b) by (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_IMAGE] THEN ASM_MESON_TAC [REAL_NEG_NEG; MEMBER_NOT_EMPTY; REAL_LE_NEG2]), given_fact, given_fact2, hyp;
            end;
          qed by ABBREV_TAC `a = sup (IMAGE (--) s)`, given_fact, given_fact2, sufficient6;
        qed by REWRITE_TAC [REAL_NEG_NEG], sufficient5;
      qed by MP_TAC (SPEC `IMAGE (--) (s:real->bool)` SUP), given_fact, given_fact2, sufficient4;
    qed by ONCE_REWRITE_TAC [GSYM REAL_LE_NEG2], sufficient3;
  qed by CONV_TAC (ONCE_DEPTH_CONV SELECT_CONV), given_fact, given_fact2, sufficient2;
qed by REWRITE_TAC [inf], sufficient;
|miz}));;

let INF_FINITE_LEMMA = Miz3_inline.prove
 (`!s. FINITE s /\ ~(s = {}) ==> ?b:real. b IN s /\ !x. x IN s ==> b <= x`,
  ("@binding:sets.ml:4878:4:INF_FINITE_LEMMA:0", {miz|!(s:real->bool).
    (FINITE:(real->bool)->bool) (s:real->bool) /\
    ~((s:real->bool) = {})
    ==> (?(b:real).
             (b:real) IN (s:real->bool) /\
             (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (b:real) (x:real))) [1]
proof
  !(x:real) (s:real->bool).
      ((?(x:real). (x:real) IN (s:real->bool))
       ==> (?(b:real).
                (b:real) IN (s:real->bool) /\
                (!(x:real).
                     (x:real) IN (s:real->bool)
                     ==> (real_le:real->real->bool) (b:real) (x:real)))) /\
      ~((x:real) IN (s:real->bool)) /\
      (FINITE:(real->bool)->bool) (s:real->bool)
      ==> (?(b:real).
               ((b:real) = (x:real) \/ (b:real) IN (s:real->bool)) /\
               (!(x':real).
                    (x':real) = (x:real) \/ (x':real) IN (s:real->bool)
                    ==> (real_le:real->real->bool) (b:real) (x':real))) [2]
    by MESON_TAC [REAL_LE_TOTAL; REAL_LE_TRANS];
  !(x:real) (s:real->bool).
      (~((s:real->bool) = {})
       ==> (?(b:real).
                (b:real) IN (s:real->bool) /\
                (!(x:real).
                     (x:real) IN (s:real->bool)
                     ==> (real_le:real->real->bool) (b:real) (x:real)))) /\
      ~((x:real) IN (s:real->bool)) /\
      (FINITE:(real->bool)->bool) (s:real->bool)
      ==> (?(b:real).
               ((b:real) = (x:real) \/ (b:real) IN (s:real->bool)) /\
               (!(x':real).
                    (x':real) = (x:real) \/ (x':real) IN (s:real->bool)
                    ==> (real_le:real->real->bool) (b:real) (x':real))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY]),2;
  ((((/\) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :(real->bool)->(real->bool)->bool) (EMPTY :real->bool))
        (EMPTY :real->bool))))
     (((?) :(real->bool)->bool)
      (\(b :real).
       ((((/\) :bool->bool->bool)
         ((((IN) :real->(real->bool)->bool) (b :real))
          (EMPTY :real->bool)))
        (((!) :(real->bool)->bool)
         (\(x :real).
          ((((==>) :bool->bool->bool)
            ((((IN) :real->(real->bool)->bool) (x :real))
             (EMPTY :real->bool)))
           (((real_le :real->real->bool) (b :real)) (x :real))))))))))
   (((!) :(real->bool)->bool)
    (\(x :real).
     (((!) :((real->bool)->bool)->bool)
      (\(s :real->bool).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :(real->bool)->(real->bool)->bool)
                (s :real->bool)) (EMPTY :real->bool))))
            (((?) :(real->bool)->bool)
             (\(b :real).
              ((((/\) :bool->bool->bool)
                ((((IN) :real->(real->bool)->bool) (b :real))
                 (s :real->bool)))
               (((!) :(real->bool)->bool)
                (\(x :real).
                 ((((==>) :bool->bool->bool)
                   ((((IN) :real->(real->bool)->bool) (x :real))
                    (s :real->bool)))
                  (((real_le :real->real->bool) (b :real)) (x :real))))))))))
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :real->(real->bool)->bool) (x :real))
              (s :real->bool))))
           ((FINITE :(real->bool)->bool) (s :real->bool)))))
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :(real->bool)->(real->bool)->bool)
             ((((INSERT) :real->(real->bool)->real->bool) (x :real))
              (s :real->bool))) (EMPTY :real->bool))))
         (((?) :(real->bool)->bool)
          (\(b :real).
           ((((/\) :bool->bool->bool)
             ((((IN) :real->(real->bool)->bool) (b :real))
              ((((INSERT) :real->(real->bool)->real->bool) (x :real))
               (s :real->bool))))
            (((!) :(real->bool)->bool)
             (\(x' :real).
              ((((==>) :bool->bool->bool)
                ((((IN) :real->(real->bool)->bool) (x' :real))
                 ((((INSERT) :real->(real->bool)->real->bool)
                   (x :real)) (s :real->bool))))
               (((real_le :real->real->bool) (b :real)) (x' :real))))))))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_INSERT_EMPTY; IN_INSERT]),3;
  !(s:real->bool).
      (FINITE:(real->bool)->bool) (s:real->bool)
      ==> ~((s:real->bool) = {})
      ==> (?(b:real).
               (b:real) IN (s:real->bool) /\
               (!(x:real).
                    (x:real) IN (s:real->bool)
                    ==> (real_le:real->real->bool) (b:real) (x:real))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ]),5;
|miz}));;

let INF_FINITE = Miz3_inline.prove
 (`!s. FINITE s /\ ~(s = {}) ==> (inf s) IN s /\ !x. x IN s ==> inf s <= x`,
  ("@binding:sets.ml:4886:4:INF_FINITE:0", {miz|forall s.
    FINITE s /\ ~(s = {})
    ==> inf s IN s /\ (forall x. x IN s ==> inf s <= x)
proof
  let s be real->bool;
  assume FINITE s /\ ~(s = {}) [hyp];
  exists b. b IN s /\ (forall x. x IN s ==> b <= x) [fact] by MATCH_MP INF_FINITE_LEMMA, hyp;
  (exists b. b IN s /\ (forall x. x IN s ==> b <= x))
  ==> inf s IN s /\ (forall x. x IN s ==> inf s <= x) [sufficient] by ASM_MESON_TAC [REAL_LE_ANTISYM; REAL_LE_TOTAL; INF], hyp;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let REAL_LE_INF_FINITE = Miz3_inline.prove
(`!s a. FINITE s /\ ~(s = {}) ==> (a <= inf s <=> !x. x IN s ==> a <= x)`,
  ("@binding:sets.ml:4892:4:REAL_LE_INF_FINITE:0", {miz|forall s a.
    FINITE s /\ ~(s = {})
    ==> (a <= inf s <=> (forall x. x IN s ==> a <= x)) by MESON_TAC [INF_FINITE; REAL_LE_TRANS];
|miz}));;

let REAL_INF_LE_FINITE = Miz3_inline.prove
 (`!s a. FINITE s /\ ~(s = {}) ==> (inf s <= a <=> ?x. x IN s /\ x <= a)`,
  ("@binding:sets.ml:4896:4:REAL_INF_LE_FINITE:0", {miz|forall s a.
    FINITE s /\ ~(s = {})
    ==> (inf s <= a <=> (exists x. x IN s /\ x <= a)) by MESON_TAC [INF_FINITE; REAL_LE_TRANS];
|miz}));;

let REAL_LT_INF_FINITE = Miz3_inline.prove
 (`!s a. FINITE s /\ ~(s = {}) ==> (a < inf s <=> !x. x IN s ==> a < x)`,
  ("@binding:sets.ml:4900:4:REAL_LT_INF_FINITE:0", {miz|forall s a.
    FINITE s /\ ~(s = {})
    ==> (a < inf s <=> (forall x. x IN s ==> a < x)) by MESON_TAC [INF_FINITE; REAL_LTE_TRANS];
|miz}));;

let REAL_INF_LT_FINITE = Miz3_inline.prove
 (`!s a. FINITE s /\ ~(s = {}) ==> (inf s < a <=> ?x. x IN s /\ x < a)`,
  ("@binding:sets.ml:4904:4:REAL_INF_LT_FINITE:0", {miz|forall s a.
    FINITE s /\ ~(s = {})
    ==> (inf s < a <=> (exists x. x IN s /\ x < a)) by MESON_TAC [INF_FINITE; REAL_LET_TRANS];
|miz}));;

let REAL_INF_UNIQUE = Miz3_inline.prove
 (`!s b. (!x. x IN s ==> b <= x) /\
         (!b'. b < b' ==> ?x. x IN s /\ x < b')
         ==> inf s = b`,
  ("@binding:sets.ml:4908:4:REAL_INF_UNIQUE:0", {miz|forall s b.
    (forall x. x IN s ==> b <= x) /\
    (forall b'. b < b' ==> (exists x. x IN s /\ x < b'))
    ==> inf s = b
proof
  let s be real->bool;
  let b be real;
  assume (forall x. x IN s ==> b <= x) /\
  (forall b'. b < b' ==> (exists x. x IN s /\ x < b')) [hyp];
  forall y.
      (\a.
           (forall x. x IN s ==> a <= x) /\
           (forall b. (forall x. x IN s ==> b <= x) ==> b <= a))
      y <=>
      y = b [sufficient2] by ASM_MESON_TAC [REAL_NOT_LE; REAL_LE_ANTISYM], hyp;
  (@a.
       (forall x. x IN s ==> a <= x) /\
       (forall b. (forall x. x IN s ==> b <= x) ==> b <= a)) =
  b [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [inf], sufficient;
|miz}));;

let REAL_LE_INF = Miz3_inline.prove
 (`!b. ~(s = {}) /\ (!x. x IN s ==> b <= x) ==> b <= inf s`,
  ("@binding:sets.ml:4915:4:REAL_LE_INF:0", {miz|parameter s be real->bool;
forall b. ~(s = {}) /\ (forall x. x IN s ==> b <= x) ==> b <= inf s by MESON_TAC [INF];
|miz}));;

let REAL_LE_INF_SUBSET = Miz3_inline.prove
 (`!s t. ~(t = {}) /\ t SUBSET s /\ (?b. !x. x IN s ==> b <= x)
         ==> inf s <= inf t`,
  ("@binding:sets.ml:4919:4:REAL_LE_INF_SUBSET:0", {miz|forall s t.
    ~(t = {}) /\ t SUBSET s /\ (exists b. forall x. x IN s ==> b <= x)
    ==> inf s <= inf t
proof
  now [sufficient]
    let b be real;
    let s t be real->bool;
    assume ~(t = {}) [hyp];
    assume t SUBSET s [hyp2];
    assume forall x. x IN s ==> b <= x [hyp3];
    thus inf s <= inf t
    proof
      ~(t = {}) /\ (forall x. x IN t ==> inf s <= x) [sufficient2] by (MP_TAC (SPEC `s:real->bool` INF) THEN ASM SET_TAC []), hyp, hyp2, hyp3;
    qed by MATCH_MP_TAC REAL_LE_INF, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let REAL_INF_BOUNDS = Miz3_inline.prove
 (`!s a b. ~(s = {}) /\ (!x. x IN s ==> a <= x /\ x <= b)
           ==> a <= inf s /\ inf s <= b`,
  ("@binding:sets.ml:4925:4:REAL_INF_BOUNDS:0", {miz|forall s a b.
    ~(s = {}) /\ (forall x. x IN s ==> a <= x /\ x <= b)
    ==> a <= inf s /\ inf s <= b
proof
  let s be real->bool;
  let a b be real;
  assume ~(s = {}) /\ (forall x. x IN s ==> a <= x /\ x <= b) [hyp];
  ~(s = {}) [part] by MESON_TAC, hyp;
  forall x. x IN s ==> a <= x /\ x <= b [part2] by MESON_TAC, hyp;
  (~(s = {}) /\ (exists b. forall x. x IN s ==> b <= x)
   ==> (forall x. x IN s ==> inf s <= x) /\
       (forall b. (forall x. x IN s ==> b <= x) ==> b <= inf s))
  ==> a <= inf s /\ inf s <= b [sufficient]
  proof
    ~(s = {}) /\ (exists b. forall x. x IN s ==> b <= x) [first] by ASM_MESON_TAC [], part, part2;
    (forall x. x IN s ==> inf s <= x) /\
    (forall b. (forall x. x IN s ==> b <= x) ==> b <= inf s)
    ==> a <= inf s /\ inf s <= b [second]
    proof
      (exists x. x IN s)
      ==> (forall x. x IN s ==> inf s <= x) /\
          (forall b. (forall x. x IN s ==> b <= x) ==> b <= inf s)
      ==> a <= inf s /\ inf s <= b [sufficient2] by ASM_MESON_TAC [REAL_LE_TRANS], part2;
    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])), part, part2, sufficient2;
  qed by ANTS_TAC, part, part2, first, second;
qed by MP_TAC (SPEC `s:real->bool` INF), part, part2, sufficient;
|miz}));;

let REAL_ABS_INF_LE = Miz3_inline.prove
 (`!s a. ~(s = {}) /\ (!x. x IN s ==> abs(x) <= a) ==> abs(inf s) <= a`,
  ("@binding:sets.ml:4934:4:REAL_ABS_INF_LE:0", {miz|forall s a.
    ~(s = {}) /\ (forall x. x IN s ==> abs x <= a) ==> abs (inf s) <= a by REWRITE_TAC [GSYM REAL_BOUNDS_LE; REAL_INF_BOUNDS];
|miz}));;

let REAL_INF_ASCLOSE = Miz3_inline.prove
 (`!s l e. ~(s = {}) /\ (!x. x IN s ==> abs(x - l) <= e)
           ==> abs(inf s - l) <= e`,
  ("@binding:sets.ml:4938:4:REAL_INF_ASCLOSE:0", {miz|forall s l e.
    ~(s = {}) /\ (forall x. x IN s ==> abs (x - l) <= e)
    ==> abs (inf s - l) <= e by (SIMP_TAC
  [REAL_ARITH
     `abs(x - l):real <= e <=> l - e <= x /\ x <= l + e`] THEN REWRITE_TAC [REAL_INF_BOUNDS]);
|miz}));;

let INF_UNIQUE_FINITE = Miz3_inline.prove
 (`!s. FINITE s /\ ~(s = {})
       ==> (inf s = a <=> a IN s /\ !y. y IN s ==> a <= y)`,
   ("@binding:sets.ml:4944:4:INF_UNIQUE_FINITE:0", {miz|parameter a be real;
forall s.
    FINITE s /\ ~(s = {})
    ==> (inf s = a <=> a IN s /\ (forall y. y IN s ==> a <= y))
proof
  forall s.
      FINITE s /\ ~(s = {})
      ==> ((exists x. x IN s /\ x <= a) /\ (forall x. x IN s ==> a <= x) <=>
           a IN s /\ (forall y. y IN s ==> a <= y)) [sufficient] by MESON_TAC [REAL_LE_REFL; REAL_LE_TRANS; REAL_LE_ANTISYM];
qed by ASM_SIMP_TAC
  [GSYM REAL_LE_ANTISYM;
  REAL_LE_INF_FINITE;
  REAL_INF_LE_FINITE;
  NOT_INSERT_EMPTY;
  FINITE_INSERT;
  FINITE_EMPTY], sufficient;
|miz}));;

let INF_INSERT_FINITE = Miz3_inline.prove
 (`!x s. FINITE s ==> inf(x INSERT s) = if s = {} then x else min x (inf s)`,
  ("@binding:sets.ml:4951:4:INF_INSERT_FINITE:0", {miz|forall x s.
    FINITE s
    ==> inf (x INSERT s) = (if s = {} then x else min x (inf s))
proof
  let x be real;
  let s be real->bool;
  assume FINITE s [hyp];
  cases;
  suppose s = {} [case_hyp];
    x IN {x} /\ x <= x [sufficient] by REWRITE_TAC [IN_SING; REAL_LE_REFL];
    inf (x INSERT s) = x [reduced] by ASM_SIMP_TAC
      [INF_UNIQUE_FINITE;
      FINITE_INSERT;
      FINITE_EMPTY;
      NOT_INSERT_EMPTY;
      FORALL_IN_INSERT;
      NOT_IN_EMPTY], hyp, case_hyp, sufficient;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~(s = {}) [case_hyp2];
    inf (x INSERT s) = min x (inf s) [reduced2]
    proof
      min x (inf s) IN x INSERT s /\
      min x (inf s) <= x /\
      (forall y. y IN s ==> min x (inf s) <= y) [sufficient2]
      proof
        (if x <= inf s then x else inf s) IN x INSERT s /\
        (if x <= inf s then x else inf s) <= x /\
        (forall y. y IN s ==> (if x <= inf s then x else inf s) <= y) [sufficient3]
        proof
          cases;
          suppose x <= inf s [case_hyp3];
            x IN x INSERT s /\ x <= x /\ (forall y. y IN s ==> x <= y) [reduced3] by (ASM_SIMP_TAC [INF_FINITE; IN_INSERT; REAL_LE_REFL] THEN ASM_MESON_TAC [INF_FINITE; REAL_LE_TOTAL; REAL_LE_TRANS]), hyp, case_hyp2, case_hyp3;
          qed by REWRITE_TAC, case_hyp3, reduced3;
          suppose ~(x <= inf s) [case_hyp4];
            inf s IN x INSERT s /\ inf s <= x /\ (forall y. y IN s ==> inf s <= y) [reduced4] by (ASM_SIMP_TAC [INF_FINITE; IN_INSERT; REAL_LE_REFL] THEN ASM_MESON_TAC [INF_FINITE; REAL_LE_TOTAL; REAL_LE_TRANS]), hyp, case_hyp2, case_hyp4;
          qed by REWRITE_TAC, case_hyp4, reduced4;
        end;
      qed by REWRITE_TAC [real_min], sufficient3;
    qed by ASM_SIMP_TAC
      [INF_UNIQUE_FINITE;
      FINITE_INSERT;
      FINITE_EMPTY;
      NOT_INSERT_EMPTY;
      FORALL_IN_INSERT;
      NOT_IN_EMPTY], hyp, case_hyp2, sufficient2;
  qed by REWRITE_TAC, case_hyp2, reduced2;
end;
|miz}));;

let INF_SING = Miz3_inline.prove
 (`!a. inf {a} = a`,
  ("@binding:sets.ml:4961:4:INF_SING:0", {miz|forall a. inf {a} = a by SIMP_TAC [INF_INSERT_FINITE; FINITE_EMPTY];
|miz}));;

let INF_INSERT_INSERT = Miz3_inline.prove
 (`!a b s. inf (b INSERT a INSERT s) = inf (min a b INSERT s)`,
  ("@binding:sets.ml:4965:4:INF_INSERT_INSERT:0", {miz|forall a b s. inf (b INSERT a INSERT s) = inf (min a b INSERT s)
proof
  let a b be real;
  let s be real->bool;
  forall a'.
      (forall x. x IN b INSERT a INSERT s ==> a' <= x) <=>
      (forall x. x IN min a b INSERT s ==> a' <= x) [sufficient]
  proof
    now [sufficient2]
      let c be real;
      thus (forall x. x IN b INSERT a INSERT s ==> c <= x) <=>
      (forall x. x IN min a b INSERT s ==> c <= x)
      proof
        c <= b /\ c <= a /\ (forall x. x IN s ==> c <= x) <=>
        c <= min a b /\ (forall x. x IN s ==> c <= x) [sufficient3]
        proof
          cases;
          suppose forall x. x IN s ==> c <= x [case_hyp];
          qed by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), case_hyp;
          suppose ~(forall x. x IN s ==> c <= x) [case_hyp2];
          qed by ASM_REWRITE_TAC [], case_hyp2;
        end;
      qed by REWRITE_TAC [FORALL_IN_INSERT], sufficient3;
    end;
  qed by X_GEN_TAC `c:real`, sufficient2;
qed by MATCH_MP_TAC INF_EQ, sufficient;
|miz}));;

let REAL_SUP_EQ_INF = Miz3_inline.prove
 (`!s. ~(s = {}) /\ (?B. !x. x IN s ==> abs(x) <= B)
       ==> (sup s = inf s <=> ?a. s = {a})`,
  ("@binding:sets.ml:4972:4:REAL_SUP_EQ_INF:0", {miz|forall s.
    ~(s = {}) /\ (exists B. forall x. x IN s ==> abs x <= B)
    ==> (sup s = inf s <=> (exists a. s = {a}))
proof
  now [sufficient]
    let B be real;
    let s be real->bool;
    assume ~(s = {}) [hyp];
    assume forall x. x IN s ==> abs x <= B [hyp2];
    thus sup s = inf s <=> (exists a. s = {a})
    proof
      now [forward]
        assume sup s = inf s [hyp3];
        thus exists a. s = {a}
        proof
          take sup s;
          ~(s = {}) /\ (forall x. x IN s ==> x = sup s) [sufficient2] by (ASM_REWRITE_TAC [GSYM REAL_LE_ANTISYM] THEN ASM_MESON_TAC [SUP; REAL_ABS_BOUNDS; INF]), hyp, hyp2, hyp3;
        qed by MATCH_MP_TAC
          (SET_RULE `~(s = {}) /\ (!x. x IN s ==> x = a) ==> s = {a}`), sufficient2;
      end;
      (exists a. s = {a}) ==> sup s = inf s [backward]
      proof
        assume exists a. s = {a} [given];
        consider a such that s = {a} [given_fact] by MESON_TAC, given;
      qed by ASM_SIMP_TAC [SUP_INSERT_FINITE; INF_INSERT_FINITE; FINITE_EMPTY], given_fact;
    qed by EQ_TAC, forward, backward;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let REAL_INF_LE = Miz3_inline.prove
 (`!s a b y. y IN s /\ y <= b /\ (!x. x IN s ==> a <= x) ==> inf s <= b`,
  ("@binding:sets.ml:4983:4:REAL_INF_LE:0", {miz|forall s a b y.
    y IN s /\ y <= b /\ (forall x. x IN s ==> a <= x) ==> inf s <= b by MESON_TAC [INF; MEMBER_NOT_EMPTY; REAL_LE_TRANS];
|miz}));;

let REAL_LE_INF_EQ = Miz3_inline.prove
 (`!s y. ~(s = {}) /\ (?b. !x. x IN s ==> b <= x)
         ==> (y <= inf s <=> !x. x IN s ==> y <= x)`,
  ("@binding:sets.ml:4987:4:REAL_LE_INF_EQ:0", {miz|forall s y.
    ~(s = {}) /\ (exists b. forall x. x IN s ==> b <= x)
    ==> (y <= inf s <=> (forall x. x IN s ==> y <= x)) by MESON_TAC [INF; REAL_LE_TRANS];
|miz}));;

let INF_UNIQUE = Miz3_inline.prove
 (`!s b. (!c. (!x. x IN s ==> c <= x) <=> c <= b) ==> inf s = b`,
  ("@binding:sets.ml:4992:4:INF_UNIQUE:0", {miz|forall s b.
    (forall c. (forall x. x IN s ==> c <= x) <=> c <= b) ==> inf s = b
proof
  let s be real->bool;
  let b be real;
  assume forall c. (forall x. x IN s ==> c <= x) <=> c <= b [hyp];
  forall a.
      (forall x. x IN s ==> a <= x) <=> (forall x. x IN {b} ==> a <= x) [sufficient2] by ASM SET_TAC [], hyp;
  inf s = inf {b} [sufficient] by MATCH_MP_TAC INF_EQ, sufficient2;
qed by GEN_REWRITE_TAC RAND_CONV [GSYM INF_SING], hyp, sufficient;
|miz}));;

let INF_UNION = Miz3_inline.prove
 (`!s t. ~(s = {}) /\ ~(t = {}) /\
         (?b. !x. x IN s ==> b <= x) /\ (?c. !x. x IN t ==> c <= x)
         ==> inf(s UNION t) = min (inf s) (inf t)`,
  ("@binding:sets.ml:4997:4:INF_UNION:0", {miz|forall s t.
    ~(s = {}) /\
    ~(t = {}) /\
    (exists b. forall x. x IN s ==> b <= x) /\
    (exists c. forall x. x IN t ==> c <= x)
    ==> inf (s UNION t) = min (inf s) (inf t)
proof
  now [sufficient]
    let c b be real;
    let s t be real->bool;
    assume ~(s = {}) [hyp];
    assume ~(t = {}) [hyp2];
    assume forall x. x IN s ==> b <= x [hyp3];
    assume forall x. x IN t ==> c <= x [hyp4];
    thus inf (s UNION t) = min (inf s) (inf t)
    proof
      forall c.
          (forall x. x IN s UNION t ==> c <= x) <=> c <= min (inf s) (inf t) [sufficient2] by (REWRITE_TAC [FORALL_IN_UNION; REAL_LE_MIN] THEN ASM_MESON_TAC [INF; REAL_LE_TRANS]), hyp, hyp2, hyp3, hyp4;
    qed by MATCH_MP_TAC INF_UNIQUE, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let INF_LE_ELEMENT = Miz3_inline.prove
 (`!s a. (?b. !x. x IN s ==> b <= x) /\ a IN s ==> inf s <= a`,
  ("@binding:sets.ml:5005:4:INF_LE_ELEMENT:0", {miz|forall s a.
    (exists b. forall x. x IN s ==> b <= x) /\ a IN s ==> inf s <= a by MESON_TAC [REAL_INF_LE; REAL_LE_REFL];
|miz}));;

let INF_APPROACH = Miz3_inline.prove
 (`!s c. ~(s = {}) /\ (?b. !x. x IN s ==> b <= x) /\ inf s < c
         ==> ?x. x IN s /\ x < c`,
  ("@binding:sets.ml:5009:4:INF_APPROACH:0", {miz|!(s:real->bool) (c:real).
    ~((s:real->bool) = {}) /\
    (?(b:real).
         !(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (b:real) (x:real)) /\
    (real_lt:real->real->bool)
    ((inf:(real->bool)->real) (s:real->bool))
    (c:real)
    ==> (?(x:real).
             (x:real) IN (s:real->bool) /\
             (real_lt:real->real->bool) (x:real) (c:real)) [1]
proof
  !(s:real->bool) (c:real).
      (real_lt:real->real->bool)
      ((inf:(real->bool)->real) (s:real->bool))
      (c:real)
      ==> (?(b:real).
               !(x:real).
                   (x:real) IN (s:real->bool)
                   ==> (real_le:real->real->bool) (b:real) (x:real))
      ==> ~((s:real->bool) = {})
      ==> (?(x:real).
               (x:real) IN (s:real->bool) /\
               (real_lt:real->real->bool) (x:real) (c:real)) [2]
  proof
    let s be real->bool;
    let c be real;
    assume (real_lt:real->real->bool)
           ((inf:(real->bool)->real) (s:real->bool))
           (c:real) [3];
    assume ?(b:real).
               !(x:real).
                   (x:real) IN (s:real->bool)
                   ==> (real_le:real->real->bool) (b:real) (x:real) [4];
    assume ~((s:real->bool) = {}) [5];
    (!(x:real).
         ~((x:real) IN (s:real->bool)) \/
         (real_le:real->real->bool) (c:real) (x:real))
    ==> (F:bool) [6]
    proof
      assume !(x:real).
               ~((x:real) IN (s:real->bool)) \/
               (real_le:real->real->bool) (c:real) (x:real) [7];
      (!(b:real).
           (!(x:real).
                (x:real) IN (s:real->bool)
                ==> (real_le:real->real->bool) (b:real) (x:real))
           ==> (real_le:real->real->bool) (b:real)
               ((inf:(real->bool)->real) (s:real->bool)))
      ==> (real_le:real->real->bool) (c:real)
          ((inf:(real->bool)->real) (s:real->bool)) [8]
      proof
        assume !(b:real).
                   (!(x:real).
                        (x:real) IN (s:real->bool)
                        ==> (real_le:real->real->bool) (b:real)
                            (x:real))
                   ==> (real_le:real->real->bool) (b:real)
                       ((inf:(real->bool)->real) (s:real->bool)) [9];
        !(x:real).
            (x:real) IN (s:real->bool)
            ==> (real_le:real->real->bool) (c:real) (x:real) [10]
          by MIZ3_HOL_CONTEXT ["npty"; "bound"; "hp"] (ASM_MESON_TAC []),5,4,7;
      qed
        by MIZ3_HOL_BRANCHES ["npty"; "bound"; "hp"; "inf"] 1 (REMOVE_THEN "inf" MATCH_MP_TAC),5,4,7,9,10;
      (!(x:real).
           (x:real) IN (s:real->bool)
           ==> (real_le:real->real->bool)
               ((inf:(real->bool)->real) (s:real->bool))
               (x:real)) /\
      (!(b:real).
           (!(x:real).
                (x:real) IN (s:real->bool)
                ==> (real_le:real->real->bool) (b:real) (x:real))
           ==> (real_le:real->real->bool) (b:real)
               ((inf:(real->bool)->real) (s:real->bool)))
      ==> (real_le:real->real->bool) (c:real)
          ((inf:(real->bool)->real) (s:real->bool)) [11]
        by MIZ3_HOL_BRANCHES ["npty"; "bound"; "hp"] 1 (INTRO_TAC "_ inf"),5,4,7,8;
      (real_le:real->real->bool) (c:real)
      ((inf:(real->bool)->real) (s:real->bool)) [12]
        by MIZ3_HOL_BRANCHES ["npty"; "bound"; "hp"] 1 (HYP ((o) ((o) MP_TAC (MATCH_MP INF)) (end_itlist CONJ)) "npty bound" []),5,4,7,11;
      (real_lt:real->real->bool)
      ((inf:(real->bool)->real) (s:real->bool))
      (c:real)
      ==> (F:bool) [13]
        by MIZ3_HOL_BRANCHES ["npty"; "bound"; "hp"] 1 (REWRITE_TAC [REAL_NOT_LT]),5,4,7,12;
    qed
      by MIZ3_HOL_BRANCHES ["npty"; "bound"; "lt"; "hp"] 1 (REMOVE_THEN "lt" MP_TAC),5,4,3,7,13;
  qed
    by MIZ3_HOL_BRANCHES ["npty"; "bound"; "lt"] 1 (REFUTE_THEN
  ((o) (LABEL_TAC "hp")
     (REWRITE_RULE [NOT_EXISTS_THM; DE_MORGAN_THM; REAL_NOT_LT]))),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!s c; npty bound lt"),2;
|miz}));;

let REAL_MIN_INF = Miz3_inline.prove
 (`!x y. min x y = inf {x,y}`,
  ("@binding:sets.ml:5020:4:REAL_MIN_INF:0", {miz|forall x y. min x y = inf {x, y}
proof
  (((!) :(real->bool)->bool)
   (\(x :real).
    (((!) :(real->bool)->bool)
     (\(y :real).
      ((((/\) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          (((!) :(real->bool)->bool)
           (\(x' :real).
            ((((==>) :bool->bool->bool)
              ((((IN) :real->(real->bool)->bool) (x' :real))
               ((((INSERT) :real->(real->bool)->real->bool) (x :real))
                ((((INSERT) :real->(real->bool)->real->bool) (y :real))
                 (EMPTY :real->bool)))))
             (((real_le :real->real->bool) (x :real)) (x' :real))))))
         (((!) :(real->bool)->bool)
          (\(x' :real).
           ((((==>) :bool->bool->bool)
             ((((IN) :real->(real->bool)->bool) (x' :real))
              ((((INSERT) :real->(real->bool)->real->bool) (x :real))
               ((((INSERT) :real->(real->bool)->real->bool) (y :real))
                (EMPTY :real->bool)))))
            (((real_le :real->real->bool) (y :real)) (x' :real)))))))
       (((?) :(real->bool)->bool)
        (\(x' :real).
         ((((/\) :bool->bool->bool)
           ((((IN) :real->(real->bool)->bool) (x' :real))
            ((((INSERT) :real->(real->bool)->real->bool) (x :real))
             ((((INSERT) :real->(real->bool)->real->bool) (y :real))
              (EMPTY :real->bool)))))
          ((((/\) :bool->bool->bool)
            (((real_le :real->real->bool) (x' :real)) (x :real)))
           (((real_le :real->real->bool) (x' :real)) (y :real))))))))))) [sufficient] by (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC [REAL_LE_TOTAL]);
qed by SIMP_TAC
  [GSYM REAL_LE_ANTISYM;
  REAL_INF_LE_FINITE;
  REAL_LE_INF_FINITE;
  FINITE_RULES;
  NOT_INSERT_EMPTY;
  REAL_MIN_LE;
  REAL_LE_MIN], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Relational counterparts of sup and inf.                                   *)
(* ------------------------------------------------------------------------- *)

parse_as_infix ("has_inf",(12,"right"));;
parse_as_infix ("has_sup",(12,"right"));;

let has_inf = new_definition
  `s has_inf b <=> (!c. (!x:real. x IN s ==> c <= x) <=> c <= b)`;;

let has_sup = new_definition
  `s has_sup b <=> (!c. (!x:real. x IN s ==> x <= c) <=> b <= c)`;;

let HAS_INF_LBOUND = Miz3_inline.prove
 (`!s b x. s has_inf b /\ x IN s ==> b <= x`,
  ("@binding:sets.ml:5039:4:HAS_INF_LBOUND:0", {miz|forall s b x. s has_inf b /\ x IN s ==> b <= x
proof
  let s be real->bool;
  let b x be real;
qed by (REWRITE_TAC [has_inf] THEN MESON_TAC [REAL_LE_REFL]);
|miz}));;

let HAS_SUP_UBOUND = Miz3_inline.prove
 (`!s b x. s has_sup b /\ x IN s ==> x <= b`,
  ("@binding:sets.ml:5043:4:HAS_SUP_UBOUND:0", {miz|forall s b x. s has_sup b /\ x IN s ==> x <= b
proof
  let s be real->bool;
  let b x be real;
qed by (REWRITE_TAC [has_sup] THEN MESON_TAC [REAL_LE_REFL]);
|miz}));;

let HAS_INF_INF = Miz3_inline.prove
 (`!s l. s has_inf l <=>
         ~(s = {}) /\
         (?b. !x. x IN s ==> b <= x) /\
         inf s = l`,
  ("@binding:sets.ml:5047:4:HAS_INF_INF:0", {miz|!(s:real->bool) (l:real).
    ((s:real->bool) has_inf (l:real)) =
    (~((s:real->bool) = {}) /\
     (?(b:real).
          !(x:real).
              (x:real) IN (s:real->bool)
              ==> (real_le:real->real->bool) (b:real) (x:real)) /\
     (inf:(real->bool)->real) (s:real->bool) = (l:real)) [1]
proof
  let s be real->bool;
  !(l:real).
      ((s:real->bool) has_inf (l:real)) =
      (~((s:real->bool) = {}) /\
       (?(b:real).
            !(x:real).
                (x:real) IN (s:real->bool)
                ==> (real_le:real->real->bool) (b:real) (x:real)) /\
       (inf:(real->bool)->real) (s:real->bool) = (l:real)) [2]
  proof
    let l be real;
    (!(c:real).
         (!(x:real).
              (x:real) IN (s:real->bool)
              ==> (real_le:real->real->bool) (c:real) (x:real)) =
         (real_le:real->real->bool) (c:real) (l:real))
    ==> ~((s:real->bool) = {}) /\
        (?(b:real).
             !(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (b:real) (x:real)) /\
        (inf:(real->bool)->real) (s:real->bool) = (l:real) [3]
    proof
      assume !(c:real).
                 (!(x:real).
                      (x:real) IN (s:real->bool)
                      ==> (real_le:real->real->bool) (c:real) (x:real)) =
                 (real_le:real->real->bool) (c:real) (l:real) [4];
      (!(c:real).
           (!(x:real).
                (x:real) IN {}
                ==> (real_le:real->real->bool) (c:real) (x:real)) =
           (real_le:real->real->bool) (c:real) (l:real))
      ==> (F:bool) [5]
      proof
        assume !(c:real).
                   (!(x:real).
                        (x:real) IN {}
                        ==> (real_le:real->real->bool) (c:real)
                            (x:real)) =
                   (real_le:real->real->bool) (c:real) (l:real) [6];
        ~(real_le:real->real->bool)
         ((real_add:real->real->real) (l:real)
         ((real_of_num:num->real)1))
         (l:real) [7] from REAL_ARITH_TAC;
        ?(c:real). ~(real_le:real->real->bool) (c:real) (l:real) [8]
          by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "l + &1:real")),7;
        (!(c:real).
             (!(x:real).
                  (x:real) IN {}
                  ==> (real_le:real->real->bool) (c:real) (x:real)) =
             (real_le:real->real->bool) (c:real) (l:real))
        ==> (F:bool) [9]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IN_EMPTY; NOT_FORALL_THM]),8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,9;
      ~((s:real->bool) = {}) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (REFUTE_THEN SUBST_ALL_TAC),4,5;
      ?(b:real). (real_le:real->real->bool) (b:real) (l:real) [11]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [REAL_LE_REFL]),4;
      ?(b:real).
          !(x:real).
              (x:real) IN (s:real->bool)
              ==> (real_le:real->real->bool) (b:real) (x:real) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,11;
      (inf:(real->bool)->real) (s:real->bool) = (l:real) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INF_UNIQUE),4,4;
      (?(b:real).
           !(x:real).
               (x:real) IN (s:real->bool)
               ==> (real_le:real->real->bool) (b:real) (x:real)) /\
      (inf:(real->bool)->real) (s:real->bool) = (l:real) [14]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,12,13;
    qed by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,10,14;
    !(b:real).
        (inf:(real->bool)->real) (s:real->bool) = (l:real)
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (b:real) (x:real))
        ==> ~((s:real->bool) = {})
        ==> (!(c:real).
                 (!(x:real).
                      (x:real) IN (s:real->bool)
                      ==> (real_le:real->real->bool) (c:real) (x:real)) =
                 (real_le:real->real->bool) (c:real) (l:real)) [15]
    proof
      let b be real;
      assume (inf:(real->bool)->real) (s:real->bool) = (l:real) [16];
      assume !(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (b:real) (x:real) [17];
      assume ~((s:real->bool) = {}) [18];
      !(c:real).
          (!(x:real).
               (x:real) IN (s:real->bool)
               ==> (real_le:real->real->bool) (c:real) (x:real)) =
          (real_le:real->real->bool) (c:real) (l:real) [19]
      proof
        let c be real;
        ?(b:real).
            !(x:real).
                (x:real) IN (s:real->bool)
                ==> (real_le:real->real->bool) (b:real) (x:real) [20]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),18,17,16;
        ~((s:real->bool) = {}) /\
        (?(b:real).
             !(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (b:real) (x:real)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),18,17,16,20;
        (!(b:real).
             (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (b:real) (x:real))
             ==> (real_le:real->real->bool) (b:real) (l:real))
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (l:real) (x:real))
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (c:real) (x:real)) =
            (real_le:real->real->bool) (c:real) (l:real) [22]
        proof
          assume !(b:real).
                     (!(x:real).
                          (x:real) IN (s:real->bool)
                          ==> (real_le:real->real->bool) (b:real)
                              (x:real))
                     ==> (real_le:real->real->bool) (b:real) (l:real) [23];
          assume !(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (l:real) (x:real) [24];
          (!(x:real).
               (x:real) IN (s:real->bool)
               ==> (real_le:real->real->bool) (c:real) (x:real))
          ==> (real_le:real->real->bool) (c:real) (l:real) [25]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),18,17,24,23;
          !(x:real).
              (x:real) IN (s:real->bool)
              ==> (real_le:real->real->bool) (c:real) (l:real)
              ==> (real_le:real->real->bool) (c:real) (x:real) [26]
          proof
            let x be real;
            assume (x:real) IN (s:real->bool) [27];
            assume (real_le:real->real->bool) (c:real) (l:real) [28];
            (real_le:real->real->bool) (c:real) (l:real) /\
            (real_le:real->real->bool) (l:real) (x:real) [29]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),18,17,24,23,28,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRANS_TAC REAL_LE_TRANS (parse_term "l:real")),18,17,24,23,28,27,29;
          (real_le:real->real->bool) (c:real) (l:real)
          ==> (!(x:real).
                   (x:real) IN (s:real->bool)
                   ==> (real_le:real->real->bool) (c:real) (x:real)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),18,17,24,23,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (EQ_TAC),18,17,24,23,25,30;
        (!(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (l:real) (x:real)) /\
        (!(b:real).
             (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (b:real) (x:real))
             ==> (real_le:real->real->bool) (b:real) (l:real))
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (c:real) (x:real)) =
            (real_le:real->real->bool) (c:real) (l:real) [31]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),18,17,22;
        (!(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool)
                 ((inf:(real->bool)->real) (s:real->bool))
                 (x:real)) /\
        (!(b:real).
             (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (b:real) (x:real))
             ==> (real_le:real->real->bool) (b:real)
                 ((inf:(real->bool)->real) (s:real->bool)))
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (c:real) (x:real)) =
            (real_le:real->real->bool) (c:real) (l:real) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM SUBST_ALL_TAC),18,17,16,31;
        (~((s:real->bool) = {}) /\
         (?(b:real).
              !(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (b:real) (x:real))
         ==> (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool)
                      ((inf:(real->bool)->real) (s:real->bool))
                      (x:real)) /\
             (!(b:real).
                  (!(x:real).
                       (x:real) IN (s:real->bool)
                       ==> (real_le:real->real->bool) (b:real) (x:real))
                  ==> (real_le:real->real->bool) (b:real)
                      ((inf:(real->bool)->real) (s:real->bool))))
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (c:real) (x:real)) =
            (real_le:real->real->bool) (c:real) (l:real) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),18,17,16,21,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "s:real->bool") INF)),18,17,16,33;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),18,17,16,19;
    ~((s:real->bool) = {}) /\
    (?(b:real).
         !(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (b:real) (x:real)) /\
    (inf:(real->bool)->real) (s:real->bool) = (l:real)
    ==> (!(c:real).
             (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (c:real) (x:real)) =
             (real_le:real->real->bool) (c:real) (l:real)) [34]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),15;
    (!(c:real).
         (!(x:real).
              (x:real) IN (s:real->bool)
              ==> (real_le:real->real->bool) (c:real) (x:real)) =
         (real_le:real->real->bool) (c:real) (l:real)) =
    (~((s:real->bool) = {}) /\
     (?(b:real).
          !(x:real).
              (x:real) IN (s:real->bool)
              ==> (real_le:real->real->bool) (b:real) (x:real)) /\
     (inf:(real->bool)->real) (s:real->bool) = (l:real)) [35]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,34;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [has_inf]),35;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let HAS_SUP_SUP = Miz3_inline.prove
 (`!s l. s has_sup l <=>
         ~(s = {}) /\
         (?b. !x. x IN s ==> x <= b) /\
         sup s = l`,
  ("@binding:sets.ml:5068:4:HAS_SUP_SUP:0", {miz|!(s:real->bool) (l:real).
    ((s:real->bool) has_sup (l:real)) =
    (~((s:real->bool) = {}) /\
     (?(b:real).
          !(x:real).
              (x:real) IN (s:real->bool)
              ==> (real_le:real->real->bool) (x:real) (b:real)) /\
     (sup:(real->bool)->real) (s:real->bool) = (l:real)) [1]
proof
  let s be real->bool;
  !(l:real).
      ((s:real->bool) has_sup (l:real)) =
      (~((s:real->bool) = {}) /\
       (?(b:real).
            !(x:real).
                (x:real) IN (s:real->bool)
                ==> (real_le:real->real->bool) (x:real) (b:real)) /\
       (sup:(real->bool)->real) (s:real->bool) = (l:real)) [2]
  proof
    let l be real;
    (!(c:real).
         (!(x:real).
              (x:real) IN (s:real->bool)
              ==> (real_le:real->real->bool) (x:real) (c:real)) =
         (real_le:real->real->bool) (l:real) (c:real))
    ==> ~((s:real->bool) = {}) /\
        (?(b:real).
             !(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (b:real)) /\
        (sup:(real->bool)->real) (s:real->bool) = (l:real) [3]
    proof
      assume !(c:real).
                 (!(x:real).
                      (x:real) IN (s:real->bool)
                      ==> (real_le:real->real->bool) (x:real) (c:real)) =
                 (real_le:real->real->bool) (l:real) (c:real) [4];
      (!(c:real).
           (!(x:real).
                (x:real) IN {}
                ==> (real_le:real->real->bool) (x:real) (c:real)) =
           (real_le:real->real->bool) (l:real) (c:real))
      ==> (F:bool) [5]
      proof
        assume !(c:real).
                   (!(x:real).
                        (x:real) IN {}
                        ==> (real_le:real->real->bool) (x:real)
                            (c:real)) =
                   (real_le:real->real->bool) (l:real) (c:real) [6];
        ~(real_le:real->real->bool) (l:real)
         ((real_sub:real->real->real) (l:real)
         ((real_of_num:num->real)1)) [7] from REAL_ARITH_TAC;
        ?(c:real). ~(real_le:real->real->bool) (l:real) (c:real) [8]
          by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "l - &1:real")),7;
        (!(c:real).
             (!(x:real).
                  (x:real) IN {}
                  ==> (real_le:real->real->bool) (x:real) (c:real)) =
             (real_le:real->real->bool) (l:real) (c:real))
        ==> (F:bool) [9]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IN_EMPTY; NOT_FORALL_THM]),8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,9;
      ~((s:real->bool) = {}) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (REFUTE_THEN SUBST_ALL_TAC),4,5;
      ?(b:real). (real_le:real->real->bool) (l:real) (b:real) [11]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [REAL_LE_REFL]),4;
      ?(b:real).
          !(x:real).
              (x:real) IN (s:real->bool)
              ==> (real_le:real->real->bool) (x:real) (b:real) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,11;
      (sup:(real->bool)->real) (s:real->bool) = (l:real) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUP_UNIQUE),4,4;
      (?(b:real).
           !(x:real).
               (x:real) IN (s:real->bool)
               ==> (real_le:real->real->bool) (x:real) (b:real)) /\
      (sup:(real->bool)->real) (s:real->bool) = (l:real) [14]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,12,13;
    qed by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,10,14;
    !(b:real).
        (sup:(real->bool)->real) (s:real->bool) = (l:real)
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (b:real))
        ==> ~((s:real->bool) = {})
        ==> (!(c:real).
                 (!(x:real).
                      (x:real) IN (s:real->bool)
                      ==> (real_le:real->real->bool) (x:real) (c:real)) =
                 (real_le:real->real->bool) (l:real) (c:real)) [15]
    proof
      let b be real;
      assume (sup:(real->bool)->real) (s:real->bool) = (l:real) [16];
      assume !(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (b:real) [17];
      assume ~((s:real->bool) = {}) [18];
      !(c:real).
          (!(x:real).
               (x:real) IN (s:real->bool)
               ==> (real_le:real->real->bool) (x:real) (c:real)) =
          (real_le:real->real->bool) (l:real) (c:real) [19]
      proof
        let c be real;
        ?(b:real).
            !(x:real).
                (x:real) IN (s:real->bool)
                ==> (real_le:real->real->bool) (x:real) (b:real) [20]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),18,17,16;
        ~((s:real->bool) = {}) /\
        (?(b:real).
             !(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (b:real)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),18,17,16,20;
        (!(b:real).
             (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (x:real) (b:real))
             ==> (real_le:real->real->bool) (l:real) (b:real))
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (l:real))
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (c:real)) =
            (real_le:real->real->bool) (l:real) (c:real) [22]
        proof
          assume !(b:real).
                     (!(x:real).
                          (x:real) IN (s:real->bool)
                          ==> (real_le:real->real->bool) (x:real)
                              (b:real))
                     ==> (real_le:real->real->bool) (l:real) (b:real) [23];
          assume !(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (l:real) [24];
          (!(x:real).
               (x:real) IN (s:real->bool)
               ==> (real_le:real->real->bool) (x:real) (c:real))
          ==> (real_le:real->real->bool) (l:real) (c:real) [25]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),18,17,24,23;
          !(x:real).
              (x:real) IN (s:real->bool)
              ==> (real_le:real->real->bool) (l:real) (c:real)
              ==> (real_le:real->real->bool) (x:real) (c:real) [26]
          proof
            let x be real;
            assume (x:real) IN (s:real->bool) [27];
            assume (real_le:real->real->bool) (l:real) (c:real) [28];
            (real_le:real->real->bool) (x:real) (l:real) /\
            (real_le:real->real->bool) (l:real) (c:real) [29]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),18,17,24,23,28,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRANS_TAC REAL_LE_TRANS (parse_term "l:real")),18,17,24,23,28,27,29;
          (real_le:real->real->bool) (l:real) (c:real)
          ==> (!(x:real).
                   (x:real) IN (s:real->bool)
                   ==> (real_le:real->real->bool) (x:real) (c:real)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),18,17,24,23,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (EQ_TAC),18,17,24,23,25,30;
        (!(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (x:real) (l:real)) /\
        (!(b:real).
             (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (x:real) (b:real))
             ==> (real_le:real->real->bool) (l:real) (b:real))
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (c:real)) =
            (real_le:real->real->bool) (l:real) (c:real) [31]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),18,17,22;
        (!(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (x:real)
                 ((sup:(real->bool)->real) (s:real->bool))) /\
        (!(b:real).
             (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (x:real) (b:real))
             ==> (real_le:real->real->bool)
                 ((sup:(real->bool)->real) (s:real->bool))
                 (b:real))
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (c:real)) =
            (real_le:real->real->bool) (l:real) (c:real) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM SUBST_ALL_TAC),18,17,16,31;
        (~((s:real->bool) = {}) /\
         (?(b:real).
              !(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (x:real) (b:real))
         ==> (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (x:real)
                      ((sup:(real->bool)->real) (s:real->bool))) /\
             (!(b:real).
                  (!(x:real).
                       (x:real) IN (s:real->bool)
                       ==> (real_le:real->real->bool) (x:real) (b:real))
                  ==> (real_le:real->real->bool)
                      ((sup:(real->bool)->real) (s:real->bool))
                      (b:real)))
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (c:real)) =
            (real_le:real->real->bool) (l:real) (c:real) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),18,17,16,21,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "s:real->bool") SUP)),18,17,16,33;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),18,17,16,19;
    ~((s:real->bool) = {}) /\
    (?(b:real).
         !(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (x:real) (b:real)) /\
    (sup:(real->bool)->real) (s:real->bool) = (l:real)
    ==> (!(c:real).
             (!(x:real).
                  (x:real) IN (s:real->bool)
                  ==> (real_le:real->real->bool) (x:real) (c:real)) =
             (real_le:real->real->bool) (l:real) (c:real)) [34]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),15;
    (!(c:real).
         (!(x:real).
              (x:real) IN (s:real->bool)
              ==> (real_le:real->real->bool) (x:real) (c:real)) =
         (real_le:real->real->bool) (l:real) (c:real)) =
    (~((s:real->bool) = {}) /\
     (?(b:real).
          !(x:real).
              (x:real) IN (s:real->bool)
              ==> (real_le:real->real->bool) (x:real) (b:real)) /\
     (sup:(real->bool)->real) (s:real->bool) = (l:real)) [35]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,34;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [has_sup]),35;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let INF_EXISTS = Miz3_inline.prove
 (`!s. (?l. s has_inf l) <=> ~(s = {}) /\ (?b. !x. x IN s ==> b <= x)`,
  ("@binding:sets.ml:5090:4:INF_EXISTS:0", {miz|forall s.
    (exists l. s has_inf l) <=>
    ~(s = {}) /\ (exists b. forall x. x IN s ==> b <= x) by MESON_TAC [HAS_INF_INF];
|miz}));;

let SUP_EXISTS = Miz3_inline.prove
 (`!s. (?l. s has_sup l) <=> ~(s = {}) /\ (?b. !x. x IN s ==> x <= b)`,
  ("@binding:sets.ml:5094:4:SUP_EXISTS:0", {miz|forall s.
    (exists l. s has_sup l) <=>
    ~(s = {}) /\ (exists b. forall x. x IN s ==> x <= b) by MESON_TAC [HAS_SUP_SUP];
|miz}));;

let HAS_INF_APPROACH = Miz3_inline.prove
 (`!s l c. s has_inf l /\ l < c ==> ?x. x IN s /\ x < c`,
  ("@binding:sets.ml:5098:4:HAS_INF_APPROACH:0", {miz|forall s l c. s has_inf l /\ l < c ==> (exists x. x IN s /\ x < c) by (REWRITE_TAC [HAS_INF_INF] THEN MESON_TAC [INF_APPROACH]);
|miz}));;

let HAS_SUP_APPROACH = Miz3_inline.prove
 (`!s l c. s has_sup l /\ c < l ==> ?x. x IN s /\ c < x`,
  ("@binding:sets.ml:5102:4:HAS_SUP_APPROACH:0", {miz|forall s l c. s has_sup l /\ c < l ==> (exists x. x IN s /\ c < x) by (REWRITE_TAC [HAS_SUP_SUP] THEN MESON_TAC [SUP_APPROACH]);
|miz}));;

let HAS_INF = Miz3_inline.prove
 (`!s l. s has_inf l <=>
         ~(s = {}) /\
         (!x. x IN s ==> l <= x) /\
         (!c. l < c ==> ?x. x IN s /\ x < c)`,
  ("@binding:sets.ml:5106:4:HAS_INF:0", {miz|!(s:real->bool) (l:real).
    ((s:real->bool) has_inf (l:real)) =
    (~((s:real->bool) = {}) /\
     (!(x:real).
          (x:real) IN (s:real->bool)
          ==> (real_le:real->real->bool) (l:real) (x:real)) /\
     (!(c:real).
          (real_lt:real->real->bool) (l:real) (c:real)
          ==> (?(x:real).
                   (x:real) IN (s:real->bool) /\
                   (real_lt:real->real->bool) (x:real) (c:real)))) [1]
proof
  !(l:real) (s:real->bool).
      ((s:real->bool) has_inf (l:real)) =
      (~((s:real->bool) = {}) /\
       (!(x:real).
            (x:real) IN (s:real->bool)
            ==> (real_le:real->real->bool) (l:real) (x:real)) /\
       (!(c:real).
            (real_lt:real->real->bool) (l:real) (c:real)
            ==> (?(x:real).
                     (x:real) IN (s:real->bool) /\
                     (real_lt:real->real->bool) (x:real) (c:real)))) [2]
  proof
    let l be real;
    let s be real->bool;
    (s:real->bool) has_inf (l:real)
    ==> ~((s:real->bool) = {}) /\
        (!(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (l:real) (x:real)) /\
        (!(c:real).
             (real_lt:real->real->bool) (l:real) (c:real)
             ==> (?(x:real).
                      (x:real) IN (s:real->bool) /\
                      (real_lt:real->real->bool) (x:real) (c:real))) [3]
    proof
      assume (s:real->bool) has_inf (l:real) [4];
      ~((s:real->bool) = {}) /\
      (?(b:real).
           !(x:real).
               (x:real) IN (s:real->bool)
               ==> (real_le:real->real->bool) (b:real) (x:real)) /\
      (inf:(real->bool)->real) (s:real->bool) = (l:real)
      ==> ~((s:real->bool) = {}) [5]
      proof
        assume ~((s:real->bool) = {}) /\
               (?(b:real).
                    !(x:real).
                        (x:real) IN (s:real->bool)
                        ==> (real_le:real->real->bool) (b:real)
                            (x:real)) /\
               (inf:(real->bool)->real) (s:real->bool) = (l:real) [6];
      qed by MIZ3_HOL_CONTEXT ["hp"] (ASM_REWRITE_TAC []),6;
      ~((s:real->bool) = {}) [7]
        by MIZ3_HOL_BRANCHES ["hp"] 1 (HYP_TAC "hp" (REWRITE_RULE [HAS_INF_INF])),4,5;
      !(x:real).
          (x:real) IN (s:real->bool)
          ==> (real_le:real->real->bool) (l:real) (x:real) [8]
        by MIZ3_HOL_CONTEXT ["hp"] (ASM_MESON_TAC [HAS_INF_LBOUND]),4;
      !(c:real).
          (real_lt:real->real->bool) (l:real) (c:real)
          ==> (?(x:real).
                   (x:real) IN (s:real->bool) /\
                   (real_lt:real->real->bool) (x:real) (c:real)) [9]
        by MIZ3_HOL_CONTEXT ["hp"] (ASM_MESON_TAC [HAS_INF_APPROACH]),4;
      (!(x:real).
           (x:real) IN (s:real->bool)
           ==> (real_le:real->real->bool) (l:real) (x:real)) /\
      (!(c:real).
           (real_lt:real->real->bool) (l:real) (c:real)
           ==> (?(x:real).
                    (x:real) IN (s:real->bool) /\
                    (real_lt:real->real->bool) (x:real) (c:real))) [10]
        by MIZ3_HOL_BRANCHES ["hp"] 2 (CONJ_TAC),4,8,9;
    qed by MIZ3_HOL_BRANCHES ["hp"] 2 (CONJ_TAC),4,7,10;
    (!(c:real).
         (real_lt:real->real->bool) (l:real) (c:real)
         ==> (?(x:real).
                  (x:real) IN (s:real->bool) /\
                  (real_lt:real->real->bool) (x:real) (c:real)))
    ==> (!(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (l:real) (x:real))
    ==> ~((s:real->bool) = {})
    ==> (s:real->bool) has_inf (l:real) [11]
    proof
      assume !(c:real).
                 (real_lt:real->real->bool) (l:real) (c:real)
                 ==> (?(x:real).
                          (x:real) IN (s:real->bool) /\
                          (real_lt:real->real->bool) (x:real) (c:real)) [12];
      assume !(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (l:real) (x:real) [13];
      assume ~((s:real->bool) = {}) [14];
      !(c:real).
          (!(x:real).
               (x:real) IN (s:real->bool)
               ==> (real_le:real->real->bool) (c:real) (x:real)) =
          (real_le:real->real->bool) (c:real) (l:real) [15]
      proof
        let c be real;
        (!(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (c:real) (x:real))
        ==> (real_le:real->real->bool) (c:real) (l:real) [16]
        proof
          assume !(x:real).
                     (x:real) IN (s:real->bool)
                     ==> (real_le:real->real->bool) (c:real) (x:real) [17];
          (real_lt:real->real->bool) (l:real) (c:real) ==> (F:bool) [18]
          proof
            assume (real_lt:real->real->bool) (l:real) (c:real) [19];
            (real_lt:real->real->bool) (l:real)
            ((real_div:real->real->real)
             ((real_add:real->real->real) (l:real) (c:real))
            ((real_of_num:num->real)2)) [20]
              by MIZ3_HOL_CONTEXT ["ne"; "bound"; "hp"; "lc"] (ASM_REAL_ARITH_TAC),14,13,17,19;
            !(x0:real).
                (x0:real) IN (s:real->bool)
                ==> (real_lt:real->real->bool) (x0:real)
                    ((real_div:real->real->real)
                     ((real_add:real->real->real) (l:real) (c:real))
                    ((real_of_num:num->real)2))
                ==> (F:bool) [21]
            proof
              let x0 be real;
              assume (x0:real) IN (s:real->bool) [22];
              (real_le:real->real->bool) (c:real) (x0:real)
              ==> (real_lt:real->real->bool) (x0:real)
                  ((real_div:real->real->real)
                   ((real_add:real->real->real) (l:real) (c:real))
                  ((real_of_num:num->real)2))
              ==> (F:bool) [23]
              proof
                assume (real_le:real->real->bool) (c:real) (x0:real) [24];
              qed
                by MIZ3_HOL_CONTEXT ["ne"; "bound"; "lc"; "x0"; "hp"] (ASM_REAL_ARITH_TAC),14,13,19,22,24;
            qed
              by MIZ3_HOL_BRANCHES ["ne"; "bound"; "hp"; "lc"; "x0"] 1 (USE_THEN "x0" ((o) (HYP_TAC "hp") (C MATCH_MP))),14,13,17,19,22,23;
            (?(x:real).
                 (x:real) IN (s:real->bool) /\
                 (real_lt:real->real->bool) (x:real)
                 ((real_div:real->real->real)
                  ((real_add:real->real->real) (l:real) (c:real))
                 ((real_of_num:num->real)2)))
            ==> (F:bool) [25]
              by MIZ3_HOL_BRANCHES ["ne"; "bound"; "hp"; "lc"] 1 (INTRO_TAC "@x0. x0 +"),14,13,17,19,21;
            ((real_lt:real->real->bool) (l:real)
             ((real_div:real->real->real)
              ((real_add:real->real->real) (l:real) (c:real))
             ((real_of_num:num->real)2))
             ==> (?(x:real).
                      (x:real) IN (s:real->bool) /\
                      (real_lt:real->real->bool) (x:real)
                      ((real_div:real->real->real)
                       ((real_add:real->real->real) (l:real) (c:real))
                      ((real_of_num:num->real)2))))
            ==> (F:bool) [26]
              by MIZ3_HOL_BRANCHES ["ne"; "bound"; "hp"; "lc"] 2 (ANTS_TAC),14,13,17,19,20,25;
          qed
            by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"; "hp"; "lc"] 1 (REMOVE_THEN "approach" ((o) MP_TAC (SPEC (parse_term "(l + c) / &2")))),14,13,12,17,19,26;
          ~(real_lt:real->real->bool) (l:real) (c:real) [27]
            by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"; "hp"] 1 (INTRO_TAC "lc"),14,13,12,17,18;
        qed
          by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"; "hp"] 1 (REWRITE_TAC [GSYM REAL_NOT_LT]),14,13,12,17,27;
        !(x:real).
            (x:real) IN (s:real->bool)
            ==> (real_le:real->real->bool) (c:real) (l:real)
            ==> (real_le:real->real->bool) (c:real) (x:real) [28]
        proof
          let x be real;
          assume (x:real) IN (s:real->bool) [29];
          assume (real_le:real->real->bool) (c:real) (l:real) [30];
          (real_le:real->real->bool) (c:real) (l:real) /\
          (real_le:real->real->bool) (l:real) (x:real) [31]
            by MIZ3_HOL_CONTEXT ["ne"; "bound"; "approach"; "hp"; "x"] (ASM_SIMP_TAC []),14,13,12,30,29;
        qed
          by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"; "hp"; "x"] 1 (TRANS_TAC REAL_LE_TRANS (parse_term "l:real")),14,13,12,30,29,31;
        (real_le:real->real->bool) (c:real) (l:real)
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (c:real) (x:real)) [32]
          by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"] 1 (INTRO_TAC "hp; !x; x"),14,13,12,28;
      qed
        by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"] 2 (EQ_TAC),14,13,12,16,32;
    qed
      by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"] 1 (ASM_REWRITE_TAC [has_inf]),14,13,12,15;
    ~((s:real->bool) = {}) /\
    (!(x:real).
         (x:real) IN (s:real->bool)
         ==> (real_le:real->real->bool) (l:real) (x:real)) /\
    (!(c:real).
         (real_lt:real->real->bool) (l:real) (c:real)
         ==> (?(x:real).
                  (x:real) IN (s:real->bool) /\
                  (real_lt:real->real->bool) (x:real) (c:real)))
    ==> (s:real->bool) has_inf (l:real) [33]
      by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "ne bound approach"),11;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,33;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let HAS_SUP = Miz3_inline.prove
 (`!s l. s has_sup l <=>
         ~(s = {}) /\
         (!x. x IN s ==> x <= l) /\
         (!c. c < l ==> ?x. x IN s /\ c < x)`,
  ("@binding:sets.ml:5127:4:HAS_SUP:0", {miz|!(s:real->bool) (l:real).
    ((s:real->bool) has_sup (l:real)) =
    (~((s:real->bool) = {}) /\
     (!(x:real).
          (x:real) IN (s:real->bool)
          ==> (real_le:real->real->bool) (x:real) (l:real)) /\
     (!(c:real).
          (real_lt:real->real->bool) (c:real) (l:real)
          ==> (?(x:real).
                   (x:real) IN (s:real->bool) /\
                   (real_lt:real->real->bool) (c:real) (x:real)))) [1]
proof
  !(l:real) (s:real->bool).
      ((s:real->bool) has_sup (l:real)) =
      (~((s:real->bool) = {}) /\
       (!(x:real).
            (x:real) IN (s:real->bool)
            ==> (real_le:real->real->bool) (x:real) (l:real)) /\
       (!(c:real).
            (real_lt:real->real->bool) (c:real) (l:real)
            ==> (?(x:real).
                     (x:real) IN (s:real->bool) /\
                     (real_lt:real->real->bool) (c:real) (x:real)))) [2]
  proof
    let l be real;
    let s be real->bool;
    (s:real->bool) has_sup (l:real)
    ==> ~((s:real->bool) = {}) /\
        (!(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (x:real) (l:real)) /\
        (!(c:real).
             (real_lt:real->real->bool) (c:real) (l:real)
             ==> (?(x:real).
                      (x:real) IN (s:real->bool) /\
                      (real_lt:real->real->bool) (c:real) (x:real))) [3]
    proof
      assume (s:real->bool) has_sup (l:real) [4];
      ~((s:real->bool) = {}) /\
      (?(b:real).
           !(x:real).
               (x:real) IN (s:real->bool)
               ==> (real_le:real->real->bool) (x:real) (b:real)) /\
      (sup:(real->bool)->real) (s:real->bool) = (l:real)
      ==> ~((s:real->bool) = {}) [5]
      proof
        assume ~((s:real->bool) = {}) /\
               (?(b:real).
                    !(x:real).
                        (x:real) IN (s:real->bool)
                        ==> (real_le:real->real->bool) (x:real)
                            (b:real)) /\
               (sup:(real->bool)->real) (s:real->bool) = (l:real) [6];
      qed by MIZ3_HOL_CONTEXT ["hp"] (ASM_REWRITE_TAC []),6;
      ~((s:real->bool) = {}) [7]
        by MIZ3_HOL_BRANCHES ["hp"] 1 (HYP_TAC "hp" (REWRITE_RULE [HAS_SUP_SUP])),4,5;
      !(x:real).
          (x:real) IN (s:real->bool)
          ==> (real_le:real->real->bool) (x:real) (l:real) [8]
        by MIZ3_HOL_CONTEXT ["hp"] (ASM_MESON_TAC [HAS_SUP_UBOUND]),4;
      !(c:real).
          (real_lt:real->real->bool) (c:real) (l:real)
          ==> (?(x:real).
                   (x:real) IN (s:real->bool) /\
                   (real_lt:real->real->bool) (c:real) (x:real)) [9]
        by MIZ3_HOL_CONTEXT ["hp"] (ASM_MESON_TAC [HAS_SUP_APPROACH]),4;
      (!(x:real).
           (x:real) IN (s:real->bool)
           ==> (real_le:real->real->bool) (x:real) (l:real)) /\
      (!(c:real).
           (real_lt:real->real->bool) (c:real) (l:real)
           ==> (?(x:real).
                    (x:real) IN (s:real->bool) /\
                    (real_lt:real->real->bool) (c:real) (x:real))) [10]
        by MIZ3_HOL_BRANCHES ["hp"] 2 (CONJ_TAC),4,8,9;
    qed by MIZ3_HOL_BRANCHES ["hp"] 2 (CONJ_TAC),4,7,10;
    (!(c:real).
         (real_lt:real->real->bool) (c:real) (l:real)
         ==> (?(x:real).
                  (x:real) IN (s:real->bool) /\
                  (real_lt:real->real->bool) (c:real) (x:real)))
    ==> (!(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (x:real) (l:real))
    ==> ~((s:real->bool) = {})
    ==> (s:real->bool) has_sup (l:real) [11]
    proof
      assume !(c:real).
                 (real_lt:real->real->bool) (c:real) (l:real)
                 ==> (?(x:real).
                          (x:real) IN (s:real->bool) /\
                          (real_lt:real->real->bool) (c:real) (x:real)) [12];
      assume !(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (l:real) [13];
      assume ~((s:real->bool) = {}) [14];
      !(c:real).
          (!(x:real).
               (x:real) IN (s:real->bool)
               ==> (real_le:real->real->bool) (x:real) (c:real)) =
          (real_le:real->real->bool) (l:real) (c:real) [15]
      proof
        let c be real;
        (!(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (x:real) (c:real))
        ==> (real_le:real->real->bool) (l:real) (c:real) [16]
        proof
          assume !(x:real).
                     (x:real) IN (s:real->bool)
                     ==> (real_le:real->real->bool) (x:real) (c:real) [17];
          (real_lt:real->real->bool) (c:real) (l:real) ==> (F:bool) [18]
          proof
            assume (real_lt:real->real->bool) (c:real) (l:real) [19];
            (real_lt:real->real->bool)
            ((real_div:real->real->real)
             ((real_add:real->real->real) (l:real) (c:real))
            ((real_of_num:num->real)2))
            (l:real) [20]
              by MIZ3_HOL_CONTEXT ["ne"; "bound"; "hp"; "lc"] (ASM_REAL_ARITH_TAC),14,13,17,19;
            !(x0:real).
                (x0:real) IN (s:real->bool)
                ==> (real_lt:real->real->bool)
                    ((real_div:real->real->real)
                     ((real_add:real->real->real) (l:real) (c:real))
                    ((real_of_num:num->real)2))
                    (x0:real)
                ==> (F:bool) [21]
            proof
              let x0 be real;
              assume (x0:real) IN (s:real->bool) [22];
              (real_le:real->real->bool) (x0:real) (c:real)
              ==> (real_lt:real->real->bool)
                  ((real_div:real->real->real)
                   ((real_add:real->real->real) (l:real) (c:real))
                  ((real_of_num:num->real)2))
                  (x0:real)
              ==> (F:bool) [23]
              proof
                assume (real_le:real->real->bool) (x0:real) (c:real) [24];
              qed
                by MIZ3_HOL_CONTEXT ["ne"; "bound"; "lc"; "x0"; "hp"] (ASM_REAL_ARITH_TAC),14,13,19,22,24;
            qed
              by MIZ3_HOL_BRANCHES ["ne"; "bound"; "hp"; "lc"; "x0"] 1 (USE_THEN "x0" ((o) (HYP_TAC "hp") (C MATCH_MP))),14,13,17,19,22,23;
            (?(x:real).
                 (x:real) IN (s:real->bool) /\
                 (real_lt:real->real->bool)
                 ((real_div:real->real->real)
                  ((real_add:real->real->real) (l:real) (c:real))
                 ((real_of_num:num->real)2))
                 (x:real))
            ==> (F:bool) [25]
              by MIZ3_HOL_BRANCHES ["ne"; "bound"; "hp"; "lc"] 1 (INTRO_TAC "@x0. x0 +"),14,13,17,19,21;
            ((real_lt:real->real->bool)
             ((real_div:real->real->real)
              ((real_add:real->real->real) (l:real) (c:real))
             ((real_of_num:num->real)2))
             (l:real)
             ==> (?(x:real).
                      (x:real) IN (s:real->bool) /\
                      (real_lt:real->real->bool)
                      ((real_div:real->real->real)
                       ((real_add:real->real->real) (l:real) (c:real))
                      ((real_of_num:num->real)2))
                      (x:real)))
            ==> (F:bool) [26]
              by MIZ3_HOL_BRANCHES ["ne"; "bound"; "hp"; "lc"] 2 (ANTS_TAC),14,13,17,19,20,25;
          qed
            by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"; "hp"; "lc"] 1 (REMOVE_THEN "approach" ((o) MP_TAC (SPEC (parse_term "(l + c) / &2")))),14,13,12,17,19,26;
          ~(real_lt:real->real->bool) (c:real) (l:real) [27]
            by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"; "hp"] 1 (INTRO_TAC "lc"),14,13,12,17,18;
        qed
          by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"; "hp"] 1 (REWRITE_TAC [GSYM REAL_NOT_LT]),14,13,12,17,27;
        !(x:real).
            (x:real) IN (s:real->bool)
            ==> (real_le:real->real->bool) (l:real) (c:real)
            ==> (real_le:real->real->bool) (x:real) (c:real) [28]
        proof
          let x be real;
          assume (x:real) IN (s:real->bool) [29];
          assume (real_le:real->real->bool) (l:real) (c:real) [30];
          (real_le:real->real->bool) (x:real) (l:real) /\
          (real_le:real->real->bool) (l:real) (c:real) [31]
            by MIZ3_HOL_CONTEXT ["ne"; "bound"; "approach"; "hp"; "x"] (ASM_SIMP_TAC []),14,13,12,30,29;
        qed
          by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"; "hp"; "x"] 1 (TRANS_TAC REAL_LE_TRANS (parse_term "l:real")),14,13,12,30,29,31;
        (real_le:real->real->bool) (l:real) (c:real)
        ==> (!(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (c:real)) [32]
          by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"] 1 (INTRO_TAC "hp; !x; x"),14,13,12,28;
      qed
        by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"] 2 (EQ_TAC),14,13,12,16,32;
    qed
      by MIZ3_HOL_BRANCHES ["ne"; "bound"; "approach"] 1 (ASM_REWRITE_TAC [has_sup]),14,13,12,15;
    ~((s:real->bool) = {}) /\
    (!(x:real).
         (x:real) IN (s:real->bool)
         ==> (real_le:real->real->bool) (x:real) (l:real)) /\
    (!(c:real).
         (real_lt:real->real->bool) (c:real) (l:real)
         ==> (?(x:real).
                  (x:real) IN (s:real->bool) /\
                  (real_lt:real->real->bool) (c:real) (x:real)))
    ==> (s:real->bool) has_sup (l:real) [33]
      by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "ne bound approach"),11;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,33;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let HAS_INF_LE = Miz3_inline.prove
 (`!s t l m. s has_inf l /\ t has_inf m /\
             (!y. y IN t ==> ?x. x IN s /\ x <= y)
             ==> l <= m`,
  ("@binding:sets.ml:5148:4:HAS_INF_LE:0", {miz|!(s:real->bool) (t:real->bool) (l:real) (m:real).
    (s:real->bool) has_inf (l:real) /\
    (t:real->bool) has_inf (m:real) /\
    (!(y:real).
         (y:real) IN (t:real->bool)
         ==> (?(x:real).
                  (x:real) IN (s:real->bool) /\
                  (real_le:real->real->bool) (x:real) (y:real)))
    ==> (real_le:real->real->bool) (l:real) (m:real) [1]
proof
  !(t:real->bool) (s:real->bool) (l:real) (m:real).
      (!(y:real).
           (y:real) IN (t:real->bool)
           ==> (?(x:real).
                    (x:real) IN (s:real->bool) /\
                    (real_le:real->real->bool) (x:real) (y:real)))
      ==> (t:real->bool) has_inf (m:real)
      ==> (s:real->bool) has_inf (l:real)
      ==> (real_le:real->real->bool) (l:real) (m:real) [2]
  proof
    let t s be real->bool;
    let l m be real;
    assume !(y:real).
               (y:real) IN (t:real->bool)
               ==> (?(x:real).
                        (x:real) IN (s:real->bool) /\
                        (real_le:real->real->bool) (x:real) (y:real)) [3];
    assume (t:real->bool) has_inf (m:real) [4];
    assume (s:real->bool) has_inf (l:real) [5];
    (!(c:real).
         (real_lt:real->real->bool) (l:real) (c:real)
         ==> (?(x:real).
                  (x:real) IN (s:real->bool) /\
                  (real_lt:real->real->bool) (x:real) (c:real)))
    ==> (!(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (l:real) (x:real))
    ==> ~((s:real->bool) = {})
    ==> (real_le:real->real->bool) (l:real) (m:real) [6]
    proof
      assume !(c:real).
                 (real_lt:real->real->bool) (l:real) (c:real)
                 ==> (?(x:real).
                          (x:real) IN (s:real->bool) /\
                          (real_lt:real->real->bool) (x:real) (c:real)) [7];
      assume !(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (l:real) (x:real) [8];
      assume ~((s:real->bool) = {}) [9];
      (!(c:real).
           (real_lt:real->real->bool) (m:real) (c:real)
           ==> (?(x:real).
                    (x:real) IN (t:real->bool) /\
                    (real_lt:real->real->bool) (x:real) (c:real)))
      ==> (!(x:real).
               (x:real) IN (t:real->bool)
               ==> (real_le:real->real->bool) (m:real) (x:real))
      ==> ~((t:real->bool) = {})
      ==> (real_le:real->real->bool) (l:real) (m:real) [10]
      proof
        assume !(c:real).
                   (real_lt:real->real->bool) (m:real) (c:real)
                   ==> (?(x:real).
                            (x:real) IN (t:real->bool) /\
                            (real_lt:real->real->bool) (x:real)
                            (c:real)) [11];
        assume !(x:real).
                   (x:real) IN (t:real->bool)
                   ==> (real_le:real->real->bool) (m:real) (x:real) [12];
        assume ~((t:real->bool) = {}) [13];
        (real_lt:real->real->bool) (m:real) (l:real) ==> (F:bool) [14]
        proof
          assume (real_lt:real->real->bool) (m:real) (l:real) [15];
          (real_lt:real->real->bool) (m:real)
          ((real_div:real->real->real)
           ((real_add:real->real->real) (l:real) (m:real))
          ((real_of_num:num->real)2)) /\
          (real_lt:real->real->bool)
          ((real_div:real->real->real)
           ((real_add:real->real->real) (l:real) (m:real))
          ((real_of_num:num->real)2))
          (l:real) [16]
            by MIZ3_HOL_CONTEXT ["le"; "s"; "l1"; "l2"; "t"; "m1"; "m2"; "lt"] (ASM_REAL_ARITH_TAC),3,9,8,7,13,12,11,15;
          ?(c:real).
              (real_lt:real->real->bool) (m:real) (c:real) /\
              (real_lt:real->real->bool) (c:real) (l:real) [17]
            by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "m2"; "lt"] 1 (EXISTS_TAC (parse_term "(l + m) / &2")),3,9,8,7,13,12,11,15,16;
          !(c:real).
              (real_lt:real->real->bool) (c:real) (l:real)
              ==> (real_lt:real->real->bool) (m:real) (c:real)
              ==> (F:bool) [18]
          proof
            let c be real;
            assume (real_lt:real->real->bool) (c:real) (l:real) [19];
            assume (real_lt:real->real->bool) (m:real) (c:real) [20];
            !(x:real).
                (real_lt:real->real->bool) (x:real) (c:real)
                ==> (x:real) IN (t:real->bool)
                ==> (F:bool) [21]
            proof
              let x be real;
              assume (real_lt:real->real->bool) (x:real) (c:real) [22];
              assume (x:real) IN (t:real->bool) [23];
              ?(y:real).
                  (y:real) IN (s:real->bool) /\
                  (real_le:real->real->bool) (y:real) (x:real) [24]
                by MIZ3_HOL_CONTEXT ["le"; "s"; "l1"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"; "x"; "xc"] (HYP MESON_TAC "le x" []),3,9,8,7,13,12,15,20,19,23,22;
              !(y:real).
                  (real_le:real->real->bool) (y:real) (x:real)
                  ==> (y:real) IN (s:real->bool)
                  ==> (F:bool) [25]
              proof
                let y be real;
                assume (real_le:real->real->bool) (y:real) (x:real) [26];
                assume (y:real) IN (s:real->bool) [27];
                ~(real_le:real->real->bool) (l:real) (y:real) [28]
                  by MIZ3_HOL_CONTEXT ["le"; "s"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"; "x"; "xc"; "y"; "yx"] (ASM_REAL_ARITH_TAC),3,9,7,13,12,15,20,19,23,22,27,26;
                ((y:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (l:real) (y:real))
                ==> (F:bool) [29]
                  by MIZ3_HOL_BRANCHES ["le"; "s"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"; "x"; "xc"; "y"; "yx"] 1 (ASM_REWRITE_TAC []),3,9,7,13,12,15,20,19,23,22,27,26,28;
                (F:bool) [30]
                  by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"; "x"; "xc"; "y"; "yx"] 1 (HYP_TAC "l1: +" (SPEC (parse_term "y:real"))),3,9,8,7,13,12,15,20,19,23,22,27,26,29;
              qed
                by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"; "x"; "xc"; "y"; "yx"] 1 (ALL_TAC),3,9,8,7,13,12,15,20,19,23,22,27,26,30;
            qed
              by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"; "x"; "xc"] 2 (CLAIM_TAC "@y. y yx" (parse_term "?y:real. y IN s /\\ y <= x")),3,9,8,7,13,12,15,20,19,23,22,24,25;
            !(x:real).
                ~((x:real) IN (t:real->bool) /\
                  (real_lt:real->real->bool) (x:real) (c:real)) [31]
              by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"] 1 (INTRO_TAC "!x; x xc"),3,9,8,7,13,12,15,20,19,21;
            ((real_lt:real->real->bool) (m:real) (c:real)
             ==> (?(x:real).
                      (x:real) IN (t:real->bool) /\
                      (real_lt:real->real->bool) (x:real) (c:real)))
            ==> (F:bool) [32]
              by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"] 1 (ASM_REWRITE_TAC [NOT_EXISTS_THM]),3,9,8,7,13,12,15,20,19,31;
            (F:bool) [33]
              by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "m2"; "lt"; "c1"; "c2"] 1 (HYP_TAC "m2: +" (SPEC (parse_term "c:real"))),3,9,8,7,13,12,11,15,20,19,32;
          qed
            by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "m2"; "lt"; "c1"; "c2"] 1 (ALL_TAC),3,9,8,7,13,12,11,15,20,19,33;
        qed
          by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "m2"; "lt"] 2 (CLAIM_TAC "@c. c1 c2" (parse_term "?c:real. m < c /\\ c < l")),3,9,8,7,13,12,11,15,17,18;
      qed
        by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "m2"] 1 (REFUTE_THEN ((o) (LABEL_TAC "lt") (REWRITE_RULE [REAL_NOT_LE]))),3,9,8,7,13,12,11,14;
    qed
      by MIZ3_HOL_BRANCHES ["m"; "le"; "s"; "l1"; "l2"] 1 (HYP_TAC "m: t m1 m2" (REWRITE_RULE [HAS_INF])),4,3,9,8,7,10;
  qed
    by MIZ3_HOL_BRANCHES ["l"; "m"; "le"] 1 (HYP_TAC "l: s l1 l2" (REWRITE_RULE [HAS_INF])),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!s t l m; l m le"),2;
|miz}));;

let HAS_SUP_LE = Miz3_inline.prove
 (`!s t l m. s has_sup l /\ t has_sup m /\
             (!y. y IN t ==> ?x. x IN s /\ y <= x)
             ==> m <= l`,
  ("@binding:sets.ml:5165:4:HAS_SUP_LE:0", {miz|!(s:real->bool) (t:real->bool) (l:real) (m:real).
    (s:real->bool) has_sup (l:real) /\
    (t:real->bool) has_sup (m:real) /\
    (!(y:real).
         (y:real) IN (t:real->bool)
         ==> (?(x:real).
                  (x:real) IN (s:real->bool) /\
                  (real_le:real->real->bool) (y:real) (x:real)))
    ==> (real_le:real->real->bool) (m:real) (l:real) [1]
proof
  !(t:real->bool) (s:real->bool) (m:real) (l:real).
      (!(y:real).
           (y:real) IN (t:real->bool)
           ==> (?(x:real).
                    (x:real) IN (s:real->bool) /\
                    (real_le:real->real->bool) (y:real) (x:real)))
      ==> (t:real->bool) has_sup (m:real)
      ==> (s:real->bool) has_sup (l:real)
      ==> (real_le:real->real->bool) (m:real) (l:real) [2]
  proof
    let t s be real->bool;
    let m l be real;
    assume !(y:real).
               (y:real) IN (t:real->bool)
               ==> (?(x:real).
                        (x:real) IN (s:real->bool) /\
                        (real_le:real->real->bool) (y:real) (x:real)) [3];
    assume (t:real->bool) has_sup (m:real) [4];
    assume (s:real->bool) has_sup (l:real) [5];
    (!(c:real).
         (real_lt:real->real->bool) (c:real) (l:real)
         ==> (?(x:real).
                  (x:real) IN (s:real->bool) /\
                  (real_lt:real->real->bool) (c:real) (x:real)))
    ==> (!(x:real).
             (x:real) IN (s:real->bool)
             ==> (real_le:real->real->bool) (x:real) (l:real))
    ==> ~((s:real->bool) = {})
    ==> (real_le:real->real->bool) (m:real) (l:real) [6]
    proof
      assume !(c:real).
                 (real_lt:real->real->bool) (c:real) (l:real)
                 ==> (?(x:real).
                          (x:real) IN (s:real->bool) /\
                          (real_lt:real->real->bool) (c:real) (x:real)) [7];
      assume !(x:real).
                 (x:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (x:real) (l:real) [8];
      assume ~((s:real->bool) = {}) [9];
      (!(c:real).
           (real_lt:real->real->bool) (c:real) (m:real)
           ==> (?(x:real).
                    (x:real) IN (t:real->bool) /\
                    (real_lt:real->real->bool) (c:real) (x:real)))
      ==> (!(x:real).
               (x:real) IN (t:real->bool)
               ==> (real_le:real->real->bool) (x:real) (m:real))
      ==> ~((t:real->bool) = {})
      ==> (real_le:real->real->bool) (m:real) (l:real) [10]
      proof
        assume !(c:real).
                   (real_lt:real->real->bool) (c:real) (m:real)
                   ==> (?(x:real).
                            (x:real) IN (t:real->bool) /\
                            (real_lt:real->real->bool) (c:real)
                            (x:real)) [11];
        assume !(x:real).
                   (x:real) IN (t:real->bool)
                   ==> (real_le:real->real->bool) (x:real) (m:real) [12];
        assume ~((t:real->bool) = {}) [13];
        (real_lt:real->real->bool) (l:real) (m:real) ==> (F:bool) [14]
        proof
          assume (real_lt:real->real->bool) (l:real) (m:real) [15];
          (real_lt:real->real->bool) (l:real)
          ((real_div:real->real->real)
           ((real_add:real->real->real) (l:real) (m:real))
          ((real_of_num:num->real)2)) /\
          (real_lt:real->real->bool)
          ((real_div:real->real->real)
           ((real_add:real->real->real) (l:real) (m:real))
          ((real_of_num:num->real)2))
          (m:real) [16]
            by MIZ3_HOL_CONTEXT ["le"; "s"; "l1"; "l2"; "t"; "m1"; "m2"; "lt"] (ASM_REAL_ARITH_TAC),3,9,8,7,13,12,11,15;
          ?(c:real).
              (real_lt:real->real->bool) (l:real) (c:real) /\
              (real_lt:real->real->bool) (c:real) (m:real) [17]
            by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "m2"; "lt"] 1 (EXISTS_TAC (parse_term "(l + m) / &2")),3,9,8,7,13,12,11,15,16;
          !(c:real).
              (real_lt:real->real->bool) (c:real) (m:real)
              ==> (real_lt:real->real->bool) (l:real) (c:real)
              ==> (F:bool) [18]
          proof
            let c be real;
            assume (real_lt:real->real->bool) (c:real) (m:real) [19];
            assume (real_lt:real->real->bool) (l:real) (c:real) [20];
            !(x:real).
                (real_lt:real->real->bool) (c:real) (x:real)
                ==> (x:real) IN (t:real->bool)
                ==> (F:bool) [21]
            proof
              let x be real;
              assume (real_lt:real->real->bool) (c:real) (x:real) [22];
              assume (x:real) IN (t:real->bool) [23];
              ?(y:real).
                  (y:real) IN (s:real->bool) /\
                  (real_le:real->real->bool) (x:real) (y:real) [24]
                by MIZ3_HOL_CONTEXT ["le"; "s"; "l1"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"; "x"; "xc"] (HYP MESON_TAC "le x" []),3,9,8,7,13,12,15,20,19,23,22;
              !(y:real).
                  (real_le:real->real->bool) (x:real) (y:real)
                  ==> (y:real) IN (s:real->bool)
                  ==> (F:bool) [25]
              proof
                let y be real;
                assume (real_le:real->real->bool) (x:real) (y:real) [26];
                assume (y:real) IN (s:real->bool) [27];
                ~(real_le:real->real->bool) (y:real) (l:real) [28]
                  by MIZ3_HOL_CONTEXT ["le"; "s"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"; "x"; "xc"; "y"; "yx"] (ASM_REAL_ARITH_TAC),3,9,7,13,12,15,20,19,23,22,27,26;
                ((y:real) IN (s:real->bool)
                 ==> (real_le:real->real->bool) (y:real) (l:real))
                ==> (F:bool) [29]
                  by MIZ3_HOL_BRANCHES ["le"; "s"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"; "x"; "xc"; "y"; "yx"] 1 (ASM_REWRITE_TAC []),3,9,7,13,12,15,20,19,23,22,27,26,28;
                (F:bool) [30]
                  by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"; "x"; "xc"; "y"; "yx"] 1 (HYP_TAC "l1: +" (SPEC (parse_term "y:real"))),3,9,8,7,13,12,15,20,19,23,22,27,26,29;
              qed
                by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"; "x"; "xc"; "y"; "yx"] 1 (ALL_TAC),3,9,8,7,13,12,15,20,19,23,22,27,26,30;
            qed
              by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"; "x"; "xc"] 2 (CLAIM_TAC "@y. y yx" (parse_term "?y:real. y IN s /\\ x <= y")),3,9,8,7,13,12,15,20,19,23,22,24,25;
            !(x:real).
                ~((x:real) IN (t:real->bool) /\
                  (real_lt:real->real->bool) (c:real) (x:real)) [31]
              by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"] 1 (INTRO_TAC "!x; x xc"),3,9,8,7,13,12,15,20,19,21;
            ((real_lt:real->real->bool) (c:real) (m:real)
             ==> (?(x:real).
                      (x:real) IN (t:real->bool) /\
                      (real_lt:real->real->bool) (c:real) (x:real)))
            ==> (F:bool) [32]
              by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "lt"; "c1"; "c2"] 1 (ASM_REWRITE_TAC [NOT_EXISTS_THM]),3,9,8,7,13,12,15,20,19,31;
            (F:bool) [33]
              by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "m2"; "lt"; "c1"; "c2"] 1 (HYP_TAC "m2: +" (SPEC (parse_term "c:real"))),3,9,8,7,13,12,11,15,20,19,32;
          qed
            by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "m2"; "lt"; "c1"; "c2"] 1 (ALL_TAC),3,9,8,7,13,12,11,15,20,19,33;
        qed
          by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "m2"; "lt"] 2 (CLAIM_TAC "@c. c1 c2" (parse_term "?c:real. l < c /\\ c < m")),3,9,8,7,13,12,11,15,17,18;
      qed
        by MIZ3_HOL_BRANCHES ["le"; "s"; "l1"; "l2"; "t"; "m1"; "m2"] 1 (REFUTE_THEN ((o) (LABEL_TAC "lt") (REWRITE_RULE [REAL_NOT_LE]))),3,9,8,7,13,12,11,14;
    qed
      by MIZ3_HOL_BRANCHES ["m"; "le"; "s"; "l1"; "l2"] 1 (HYP_TAC "m: t m1 m2" (REWRITE_RULE [HAS_SUP])),4,3,9,8,7,10;
  qed
    by MIZ3_HOL_BRANCHES ["l"; "m"; "le"] 1 (HYP_TAC "l: s l1 l2" (REWRITE_RULE [HAS_SUP])),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!s t l m; l m le"),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Inductive definition of sets, by reducing them to inductive relations.    *)
(* ------------------------------------------------------------------------- *)

let new_inductive_set =
  let const_of_var v = mk_mconst(name_of v,type_of v) in
  let comb_all =
    let rec f (n:int) (tm:term) : hol_type list -> term = function
      | [] -> tm
      | ty::tys ->
          let v = variant (variables tm) (mk_var("x"^string_of_int n,ty)) in
          f (n+1) (mk_comb(tm,v)) tys in
    fun tm -> let tys = fst (splitlist dest_fun_ty (type_of tm)) in
              f 0 tm tys in
  let mk_eqin = REWR_CONV (GSYM IN) o comb_all in
  let transf conv = rhs o concl o conv in
  let remove_in_conv ptm : conv =
    let rconv = REWR_CONV(SYM(mk_eqin ptm)) in
    fun tm -> let htm = fst(strip_comb(snd(dest_binary "IN" tm))) in
              if htm = ptm then rconv tm else fail() in
  let remove_in_transf =
    transf o ONCE_DEPTH_CONV o FIRST_CONV o map remove_in_conv in
  let rule_head tm =
    let tm = snd(strip_forall tm) in
    let tm = snd(splitlist(dest_binop `(==>)`) tm) in
    let tm = snd(dest_binary "IN" tm) in
    fst(strip_comb tm) in
  let find_pvars = setify o map rule_head o binops `(/\)` in
  fun tm ->
    let pvars = find_pvars tm in
    let dtm = remove_in_transf pvars tm in
    let th_rules, th_induct, th_cases = new_inductive_definition dtm in
    let insert_in_rule = REWRITE_RULE(map (mk_eqin o const_of_var) pvars) in
    insert_in_rule th_rules,
    insert_in_rule th_induct,
    insert_in_rule th_cases;;

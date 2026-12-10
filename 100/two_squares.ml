(* ========================================================================= *)
(* Representation of primes == 1 (mod 4) as sum of 2 squares.                *)
(* ========================================================================= *)

needs "Library/prime.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Definition of involution and various basic lemmas.                        *)
(* ------------------------------------------------------------------------- *)

let involution = new_definition
  `involution f s = !x. x IN s ==> f(x) IN s /\ (f(f(x)) = x)`;;

let INVOLUTION_IMAGE = Miz3_inline.prove
 (`!f s. involution f s ==> (IMAGE f s = s)`,
  ("@binding:100/two_squares.ml:16:4:INVOLUTION_IMAGE:0", {miz|!(f:?156939->?156939) (s:?156939->bool).
    (involution:(?156939->?156939)->(?156939->bool)->bool)
    (f:?156939->?156939)
    (s:?156939->bool)
    ==> (IMAGE:(?156939->?156939)->(?156939->bool)->?156939->bool)
        (f:?156939->?156939)
        (s:?156939->bool) =
        (s:?156939->bool) [1]
proof
  !(f:?156939->?156939) (s:?156939->bool).
      (!(x:?156939).
           (x:?156939) IN (s:?156939->bool)
           ==> (f:?156939->?156939) (x:?156939) IN (s:?156939->bool) /\
               (f:?156939->?156939) ((f:?156939->?156939) (x:?156939)) =
               (x:?156939))
      ==> (!(x:?156939).
               (?(x':?156939).
                    (x:?156939) = (f:?156939->?156939) (x':?156939) /\
                    (x':?156939) IN (s:?156939->bool)) =
               ((x:?156939) IN (s:?156939->bool))) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [involution; EXTENSION; IN_IMAGE]),2;
|miz}));;

let INVOLUTION_DELETE = Miz3_inline.prove
 (`involution f s /\ a IN s /\ (f a = a) ==> involution f (s DELETE a)`,
  ("@binding:100/two_squares.ml:20:4:INVOLUTION_DELETE:0", {miz|parameter f be ?156967->?156967;
parameter s be ?156967->bool;
parameter a be ?156967;
(involution:(?156967->?156967)->(?156967->bool)->bool)
(f:?156967->?156967)
(s:?156967->bool) /\
(a:?156967) IN (s:?156967->bool) /\
(f:?156967->?156967) (a:?156967) = (a:?156967)
==> (involution:(?156967->?156967)->(?156967->bool)->bool)
    (f:?156967->?156967)
    ((s:?156967->bool) DELETE (a:?156967)) [1]
proof
  (!(x:?156967).
       (x:?156967) IN (s:?156967->bool)
       ==> (f:?156967->?156967) (x:?156967) IN (s:?156967->bool) /\
           (f:?156967->?156967) ((f:?156967->?156967) (x:?156967)) =
           (x:?156967)) /\
  (a:?156967) IN (s:?156967->bool) /\
  (f:?156967->?156967) (a:?156967) = (a:?156967)
  ==> (!(x:?156967).
           (x:?156967) IN (s:?156967->bool) /\
           ~((x:?156967) = (a:?156967))
           ==> ((f:?156967->?156967) (x:?156967) IN (s:?156967->bool) /\
                ~((f:?156967->?156967) (x:?156967) = (a:?156967))) /\
               (f:?156967->?156967) ((f:?156967->?156967) (x:?156967)) =
               (x:?156967)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [involution; IN_DELETE]),2;
|miz}));;

let INVOLUTION_STEPDOWN = Miz3_inline.prove
 (`involution f s /\ a IN s ==> involution f (s DIFF {a, (f a)})`,
  ("@binding:100/two_squares.ml:24:4:INVOLUTION_STEPDOWN:0", {miz|parameter s be ?156994->bool;
parameter f be ?156994->?156994;
parameter a be ?156994;
(involution:(?156994->?156994)->(?156994->bool)->bool)
(f:?156994->?156994)
(s:?156994->bool) /\
(a:?156994) IN (s:?156994->bool)
==> (involution:(?156994->?156994)->(?156994->bool)->bool)
    (f:?156994->?156994)
    ((s:?156994->bool) DIFF
     {(a:?156994), (f:?156994->?156994) (a:?156994)}) [1]
proof
  (!(x:?156994).
       (x:?156994) IN (s:?156994->bool)
       ==> (f:?156994->?156994) (x:?156994) IN (s:?156994->bool) /\
           (f:?156994->?156994) ((f:?156994->?156994) (x:?156994)) =
           (x:?156994)) /\
  (a:?156994) IN (s:?156994->bool)
  ==> (!(x:?156994).
           (x:?156994) IN (s:?156994->bool) /\
           ~((x:?156994) = (a:?156994) \/
             (x:?156994) = (f:?156994->?156994) (a:?156994))
           ==> ((f:?156994->?156994) (x:?156994) IN (s:?156994->bool) /\
                ~((f:?156994->?156994) (x:?156994) = (a:?156994) \/
                  (f:?156994->?156994) (x:?156994) =
                  (f:?156994->?156994) (a:?156994))) /\
               (f:?156994->?156994) ((f:?156994->?156994) (x:?156994)) =
               (x:?156994)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [involution; IN_DIFF; IN_INSERT; NOT_IN_EMPTY]),2;
|miz}));;

let INVOLUTION_NOFIXES = Miz3_inline.prove
 (`involution f s ==> involution f {x | x IN s /\ ~(f x = x)}`,
  ("@binding:100/two_squares.ml:28:4:INVOLUTION_NOFIXES:0", {miz|parameter s be ?157022->bool;
parameter f be ?157022->?157022;
(involution:(?157022->?157022)->(?157022->bool)->bool)
(f:?157022->?157022)
(s:?157022->bool)
==> (involution:(?157022->?157022)->(?157022->bool)->bool)
    (f:?157022->?157022)
    {(x:?157022) | (x:?157022) IN (s:?157022->bool) /\
                   ~((f:?157022->?157022) (x:?157022) = (x:?157022))} [1]
proof
  (!(x:?157022).
       (x:?157022) IN (s:?157022->bool)
       ==> (f:?157022->?157022) (x:?157022) IN (s:?157022->bool) /\
           (f:?157022->?157022) ((f:?157022->?157022) (x:?157022)) =
           (x:?157022))
  ==> (!(x:?157022).
           (x:?157022) IN (s:?157022->bool) /\
           ~((f:?157022->?157022) (x:?157022) = (x:?157022))
           ==> ((f:?157022->?157022) (x:?157022) IN (s:?157022->bool) /\
                ~((f:?157022->?157022)
                  ((f:?157022->?157022) (x:?157022)) =
                  (f:?157022->?157022) (x:?157022))) /\
               (f:?157022->?157022) ((f:?157022->?157022) (x:?157022)) =
               (x:?157022)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [involution; IN_ELIM_THM]),2;
|miz}));;

let INVOLUTION_SUBSET = Miz3_inline.prove
 (`!f s t. involution f s /\ (!x. x IN t ==> f(x) IN t) /\ t SUBSET s
           ==> involution f t`,
  ("@binding:100/two_squares.ml:32:4:INVOLUTION_SUBSET:0", {miz|!(f:?157058->?157058) (s:?157058->bool) (t:?157058->bool).
    (involution:(?157058->?157058)->(?157058->bool)->bool)
    (f:?157058->?157058)
    (s:?157058->bool) /\
    (!(x:?157058).
         (x:?157058) IN (t:?157058->bool)
         ==> (f:?157058->?157058) (x:?157058) IN (t:?157058->bool)) /\
    (t:?157058->bool) SUBSET (s:?157058->bool)
    ==> (involution:(?157058->?157058)->(?157058->bool)->bool)
        (f:?157058->?157058)
        (t:?157058->bool) [1]
proof
  !(f:?157058->?157058) (s:?157058->bool) (t:?157058->bool).
      (!(x:?157058).
           (x:?157058) IN (s:?157058->bool)
           ==> (f:?157058->?157058) (x:?157058) IN (s:?157058->bool) /\
               (f:?157058->?157058) ((f:?157058->?157058) (x:?157058)) =
               (x:?157058)) /\
      (!(x:?157058).
           (x:?157058) IN (t:?157058->bool)
           ==> (f:?157058->?157058) (x:?157058) IN (t:?157058->bool)) /\
      (!(x:?157058).
           (x:?157058) IN (t:?157058->bool)
           ==> (x:?157058) IN (s:?157058->bool))
      ==> (!(x:?157058).
               (x:?157058) IN (t:?157058->bool)
               ==> (f:?157058->?157058) (x:?157058) IN
                   (t:?157058->bool) /\
                   (f:?157058->?157058)
                   ((f:?157058->?157058) (x:?157058)) =
                   (x:?157058)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [involution; SUBSET]),2;
|miz}));;

let INVOLUTION_EVEN = Miz3_inline.prove
 (`!s. FINITE(s) /\ involution f s /\ (!x:A. x IN s ==> ~(f x = x))
       ==> EVEN(CARD s)`,
  ("@binding:100/two_squares.ml:37:4:INVOLUTION_EVEN:0", {miz|parameter f be A->A;
!(s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (involution:(A->A)->(A->bool)->bool) (f:A->A) (s:A->bool) /\
    (!(x:A). (x:A) IN (s:A->bool) ==> ~((f:A->A) (x:A) = (x:A)))
    ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [1]
proof
  !(s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool) /\
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (f:A->A) (x:A) IN (s:A->bool) /\
               (f:A->A) ((f:A->A) (x:A)) = (x:A)) /\
      (!(x:A). (x:A) IN (s:A->bool) ==> ~((f:A->A) (x:A) = (x:A)))
      ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [2]
    by MESON_TAC [INVOLUTION_EVEN_NOFIXPOINTS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [involution]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* So an involution with exactly one fixpoint has odd card domain.           *)
(* ------------------------------------------------------------------------- *)

let INVOLUTION_FIX_ODD = Miz3_inline.prove
 (`FINITE(s) /\ involution f s /\ (?!a:A. a IN s /\ (f a = a))
   ==> ODD(CARD s)`,
  ("@binding:100/two_squares.ml:46:4:INVOLUTION_FIX_ODD:0", {miz|parameter f be A->A;
parameter s be A->bool;
(FINITE:(A->bool)->bool) (s:A->bool) /\
(involution:(A->A)->(A->bool)->bool) (f:A->A) (s:A->bool) /\
(?!(a:A). (a:A) IN (s:A->bool) /\ (f:A->A) (a:A) = (a:A))
==> (ODD:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [1]
proof
  !(a:A).
      (!(x:A) (y:A).
           ((x:A) IN (s:A->bool) /\ (f:A->A) (x:A) = (x:A)) /\
           (y:A) IN (s:A->bool) /\
           (f:A->A) (y:A) = (y:A)
           ==> (x:A) = (y:A))
      ==> (f:A->A) (a:A) = (a:A)
      ==> (a:A) IN (s:A->bool)
      ==> (involution:(A->A)->(A->bool)->bool) (f:A->A) (s:A->bool)
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (ODD:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [2]
  proof
    let a be A;
    assume !(x:A) (y:A).
               ((x:A) IN (s:A->bool) /\ (f:A->A) (x:A) = (x:A)) /\
               (y:A) IN (s:A->bool) /\
               (f:A->A) (y:A) = (y:A)
               ==> (x:A) = (y:A) [3];
    assume (f:A->A) (a:A) = (a:A) [4];
    assume (a:A) IN (s:A->bool) [5];
    assume (involution:(A->A)->(A->bool)->bool) (f:A->A) (s:A->bool) [6];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [7];
    !(x:A).
        ((x:A) IN (s:A->bool)) =
        ((x:A) = (a:A) \/ (x:A) IN (s:A->bool) /\ ~((x:A) = (a:A))) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,3;
    (s:A->bool) = (a:A) INSERT ((s:A->bool) DELETE (a:A)) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INSERT; IN_DELETE]),7,6,5,4,3,8;
    !(x:A).
        (x:A) IN (s:A->bool) /\ ~((x:A) = (a:A))
        ==> ~((f:A->A) (x:A) = (x:A)) [10]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,3;
    (FINITE:(A->bool)->bool) ((s:A->bool) DELETE (a:A)) /\
    (involution:(A->A)->(A->bool)->bool) (f:A->A)
    ((s:A->bool) DELETE (a:A)) /\
    (!(x:A).
         (x:A) IN (s:A->bool) DELETE (a:A)
         ==> ~((f:A->A) (x:A) = (x:A))) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INVOLUTION_DELETE; FINITE_DELETE; IN_DELETE]),7,6,5,4,3,10;
    (EVEN:num->bool) ((CARD:(A->bool)->num) ((s:A->bool) DELETE (a:A))) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INVOLUTION_EVEN),7,6,5,4,3,11;
    (ODD:num->bool)
    ((CARD:(A->bool)->num) ((a:A) INSERT ((s:A->bool) DELETE (a:A)))) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_DELETE; IN_DELETE; ODD; NOT_ODD]),7,6,5,4,3,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "s = (a:A) INSERT (s DELETE a)") SUBST1_TAC),7,6,5,4,3,9,13;
  (FINITE:(A->bool)->bool) (s:A->bool) /\
  (involution:(A->A)->(A->bool)->bool) (f:A->A) (s:A->bool) /\
  (?(a:A). (a:A) IN (s:A->bool) /\ (f:A->A) (a:A) = (a:A)) /\
  (!(x:A) (y:A).
       ((x:A) IN (s:A->bool) /\ (f:A->A) (x:A) = (x:A)) /\
       (y:A) IN (s:A->bool) /\
       (f:A->A) (y:A) = (y:A)
       ==> (x:A) = (y:A))
  ==> (ODD:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_UNIQUE_DEF]),14;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And an involution on a set of odd finite card must have a fixpoint.       *)
(* ------------------------------------------------------------------------- *)

let INVOLUTION_ODD = Miz3_inline.prove
 (`!n s. FINITE(s) /\ involution f s /\ ODD(CARD s)
         ==> ?a. a IN s /\ (f a = a)`,
  ("@binding:100/two_squares.ml:62:4:INVOLUTION_ODD:0", {miz|parameter f be ?157170->?157170;
!(n:?157142) (s:?157170->bool).
    (FINITE:(?157170->bool)->bool) (s:?157170->bool) /\
    (involution:(?157170->?157170)->(?157170->bool)->bool)
    (f:?157170->?157170)
    (s:?157170->bool) /\
    (ODD:num->bool) ((CARD:(?157170->bool)->num) (s:?157170->bool))
    ==> (?(a:?157170).
             (a:?157170) IN (s:?157170->bool) /\
             (f:?157170->?157170) (a:?157170) = (a:?157170)) [1]
proof
  !(s:?157170->bool).
      (FINITE:(?157170->bool)->bool) (s:?157170->bool) /\
      (involution:(?157170->?157170)->(?157170->bool)->bool)
      (f:?157170->?157170)
      (s:?157170->bool) /\
      ~(EVEN:num->bool) ((CARD:(?157170->bool)->num) (s:?157170->bool))
      ==> (?(a:?157170).
               (a:?157170) IN (s:?157170->bool) /\
               (f:?157170->?157170) (a:?157170) = (a:?157170)) [2]
    by MESON_TAC [INVOLUTION_EVEN];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NOT_EVEN]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Consequently, if one involution has a unique fixpoint, other has one.     *)
(* ------------------------------------------------------------------------- *)

let INVOLUTION_FIX_FIX = Miz3_inline.prove
 (`!f g s. FINITE(s) /\ involution f s /\ involution g s /\
           (?!x. x IN s /\ (f x = x)) ==> ?x. x IN s /\ (g x = x)`,
  ("@binding:100/two_squares.ml:71:4:INVOLUTION_FIX_FIX:0", {miz|!(f:?157225->?157225) (g:?157225->?157225) (s:?157225->bool).
    (FINITE:(?157225->bool)->bool) (s:?157225->bool) /\
    (involution:(?157225->?157225)->(?157225->bool)->bool)
    (f:?157225->?157225)
    (s:?157225->bool) /\
    (involution:(?157225->?157225)->(?157225->bool)->bool)
    (g:?157225->?157225)
    (s:?157225->bool) /\
    (?!(x:?157225).
         (x:?157225) IN (s:?157225->bool) /\
         (f:?157225->?157225) (x:?157225) = (x:?157225))
    ==> (?(x:?157225).
             (x:?157225) IN (s:?157225->bool) /\
             (g:?157225->?157225) (x:?157225) = (x:?157225)) [1]
proof
  !(f:?157225->?157225) (g:?157225->?157225) (s:?157225->bool).
      (?!(x:?157225).
           (x:?157225) IN (s:?157225->bool) /\
           (f:?157225->?157225) (x:?157225) = (x:?157225))
      ==> (involution:(?157225->?157225)->(?157225->bool)->bool)
          (g:?157225->?157225)
          (s:?157225->bool)
      ==> (involution:(?157225->?157225)->(?157225->bool)->bool)
          (f:?157225->?157225)
          (s:?157225->bool)
      ==> (FINITE:(?157225->bool)->bool) (s:?157225->bool)
      ==> (?(x:?157225).
               (x:?157225) IN (s:?157225->bool) /\
               (g:?157225->?157225) (x:?157225) = (x:?157225)) [2]
  proof
    let f g be ?157225->?157225;
    let s be ?157225->bool;
    assume ?!(x:?157225).
               (x:?157225) IN (s:?157225->bool) /\
               (f:?157225->?157225) (x:?157225) = (x:?157225) [3];
    assume (involution:(?157225->?157225)->(?157225->bool)->bool)
           (g:?157225->?157225)
           (s:?157225->bool) [4];
    assume (involution:(?157225->?157225)->(?157225->bool)->bool)
           (f:?157225->?157225)
           (s:?157225->bool) [5];
    assume (FINITE:(?157225->bool)->bool) (s:?157225->bool) [6];
    (FINITE:(?157225->bool)->bool) (s:?157225->bool) /\
    (involution:(?157225->?157225)->(?157225->bool)->bool)
    (f:?157225->?157225)
    (s:?157225->bool) /\
    (?!(a:?157225).
         (a:?157225) IN (s:?157225->bool) /\
         (f:?157225->?157225) (a:?157225) = (a:?157225)) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3;
    (ODD:num->bool) ((CARD:(?157225->bool)->num) (s:?157225->bool)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC INVOLUTION_FIX_ODD),6,5,4,3,7;
    (FINITE:(?157225->bool)->bool) (s:?157225->bool) /\
    (involution:(?157225->?157225)->(?157225->bool)->bool)
    (g:?157225->?157225)
    (s:?157225->bool) /\
    (ODD:num->bool) ((CARD:(?157225->bool)->num) (s:?157225->bool)) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC INVOLUTION_ODD),6,5,4,3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Formalization of Zagier's "one-sentence" proof over the natural numbers.  *)
(* ------------------------------------------------------------------------- *)

let zset = new_definition
  `zset(a) = {(x,y,z) | x EXP 2 + 4 * y * z = a}`;;

let zag = new_definition
  `zag(x,y,z) =
        if x + z < y then (x + 2 * z,z,y - (x + z))
        else if x < 2 * y then (2 * y - x, y, (x + z) - y)
        else (x - 2 * y,(x + z) - y, y)`;;

let tag = new_definition
  `tag((x,y,z):num#num#num) = (x,z,y)`;;

let ZAG_INVOLUTION_GENERAL = Miz3_inline.prove
 (`0 < x /\ 0 < y /\ 0 < z ==> (zag(zag(x,y,z)) = (x,y,z))`,
  ("@binding:100/two_squares.ml:94:4:ZAG_INVOLUTION_GENERAL:0", {miz|parameter x y z be num;
0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
==> (zag:num#num#num->num#num#num)
    ((zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num))) =
    (x:num),(y:num),(z:num) [1]
proof
  (x:num) + (z:num) < (y:num)
  ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
  ==> (zag:num#num#num->num#num#num)
      ((x:num) + 2 * (z:num),(z:num),(y:num) - ((x:num) + (z:num))) =
      (x:num),(y:num),(z:num) [2]
  proof
    assume (x:num) + (z:num) < (y:num) [3];
    ((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num)) < (z:num)
    ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
    ==> ((x:num) + 2 * (z:num)) + 2 * ((y:num) - ((x:num) + (z:num))),
        (y:num) - ((x:num) + (z:num)),
        (z:num) -
        (((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num))) =
        (x:num),(y:num),(z:num) [4]
    proof
      assume ((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num)) <
             (z:num) [5];
      ((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num)) < (z:num) /\
      (x:num) + (z:num) < (y:num)
      ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> ((x:num) + 2 * (z:num)) + 2 * ((y:num) - ((x:num) + (z:num))) =
          (x:num) /\
          (y:num) - ((x:num) + (z:num)) = (y:num) /\
          (z:num) -
          (((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num))) =
          (z:num) [6] by ARITH_TAC;
      0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> ((x:num) + 2 * (z:num)) + 2 * ((y:num) - ((x:num) + (z:num))) =
          (x:num) /\
          (y:num) - ((x:num) + (z:num)) = (y:num) /\
          (z:num) -
          (((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num))) =
          (z:num) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,5,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PAIR_EQ]),3,5,7;
    (x:num) + 2 * (z:num) < 2 * (z:num)
    ==> ~(((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num)) <
          (z:num))
    ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
    ==> 2 * (z:num) - ((x:num) + 2 * (z:num)),
        (z:num),
        (((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num))) -
        (z:num) =
        (x:num),(y:num),(z:num) [8]
    proof
      assume (x:num) + 2 * (z:num) < 2 * (z:num) [9];
      assume ~(((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num)) <
               (z:num)) [10];
      (x:num) + 2 * (z:num) < 2 * (z:num) /\
      ~(((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num)) <
        (z:num)) /\
      (x:num) + (z:num) < (y:num)
      ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> 2 * (z:num) - ((x:num) + 2 * (z:num)) = (x:num) /\
          (z:num) = (y:num) /\
          (((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num))) -
          (z:num) =
          (z:num) [11] by ARITH_TAC;
      0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> 2 * (z:num) - ((x:num) + 2 * (z:num)) = (x:num) /\
          (z:num) = (y:num) /\
          (((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num))) -
          (z:num) =
          (z:num) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,10,9,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),3,10,9,12;
    ~((x:num) + 2 * (z:num) < 2 * (z:num))
    ==> ~(((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num)) <
          (z:num))
    ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
    ==> ((x:num) + 2 * (z:num)) - 2 * (z:num),
        (((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num))) -
        (z:num),
        (z:num) =
        (x:num),(y:num),(z:num) [13]
    proof
      assume ~((x:num) + 2 * (z:num) < 2 * (z:num)) [14];
      assume ~(((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num)) <
               (z:num)) [15];
      ~((x:num) + 2 * (z:num) < 2 * (z:num)) /\
      ~(((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num)) <
        (z:num)) /\
      (x:num) + (z:num) < (y:num)
      ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> ((x:num) + 2 * (z:num)) - 2 * (z:num) = (x:num) /\
          (((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num))) -
          (z:num) =
          (y:num) [16] by ARITH_TAC;
      0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> ((x:num) + 2 * (z:num)) - 2 * (z:num) = (x:num) /\
          (((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num))) -
          (z:num) =
          (y:num) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,15,14,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),3,15,14,17;
    0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
    ==> (if ((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num)) <
            (z:num)
         then ((x:num) + 2 * (z:num)) +
              2 * ((y:num) - ((x:num) + (z:num))),
              (y:num) - ((x:num) + (z:num)),
              (z:num) -
              (((x:num) + 2 * (z:num)) + (y:num) - ((x:num) + (z:num)))
         else if (x:num) + 2 * (z:num) < 2 * (z:num)
              then 2 * (z:num) - ((x:num) + 2 * (z:num)),
                   (z:num),
                   (((x:num) + 2 * (z:num)) +
                    (y:num) - ((x:num) + (z:num))) -
                   (z:num)
              else ((x:num) + 2 * (z:num)) - 2 * (z:num),
                   (((x:num) + 2 * (z:num)) +
                    (y:num) - ((x:num) + (z:num))) -
                   (z:num),
                   (z:num)) =
        (x:num),(y:num),(z:num) [18]
      by MIZ3_HOL_BRANCHES [""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),3,4,8,13;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [zag]),3,18;
  (x:num) < 2 * (y:num)
  ==> ~((x:num) + (z:num) < (y:num))
  ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
  ==> (zag:num#num#num->num#num#num)
      (2 * (y:num) - (x:num),(y:num),((x:num) + (z:num)) - (y:num)) =
      (x:num),(y:num),(z:num) [19]
  proof
    assume (x:num) < 2 * (y:num) [20];
    assume ~((x:num) + (z:num) < (y:num)) [21];
    2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num) < (y:num)
    ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
    ==> 2 * (y:num) - (x:num) + 2 * (((x:num) + (z:num)) - (y:num)),
        ((x:num) + (z:num)) - (y:num),
        (y:num) -
        (2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num)) =
        (x:num),(y:num),(z:num) [22]
    proof
      assume 2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num) <
             (y:num) [23];
      2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num) < (y:num) /\
      (x:num) < 2 * (y:num) /\
      ~((x:num) + (z:num) < (y:num))
      ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> 2 * (y:num) - (x:num) + 2 * (((x:num) + (z:num)) - (y:num)) =
          (x:num) /\
          ((x:num) + (z:num)) - (y:num) = (y:num) /\
          (y:num) -
          (2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num)) =
          (z:num) [24] by ARITH_TAC;
      0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> 2 * (y:num) - (x:num) + 2 * (((x:num) + (z:num)) - (y:num)) =
          (x:num) /\
          ((x:num) + (z:num)) - (y:num) = (y:num) /\
          (y:num) -
          (2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num)) =
          (z:num) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),21,20,23,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),21,20,23,25;
    2 * (y:num) - (x:num) < 2 * (y:num)
    ==> ~(2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num) <
          (y:num))
    ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
    ==> 2 * (y:num) - (2 * (y:num) - (x:num)),
        (y:num),
        (2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num)) -
        (y:num) =
        (x:num),(y:num),(z:num) [26]
    proof
      assume 2 * (y:num) - (x:num) < 2 * (y:num) [27];
      assume ~(2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num) <
               (y:num)) [28];
      2 * (y:num) - (x:num) < 2 * (y:num) /\
      ~(2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num) <
        (y:num)) /\
      (x:num) < 2 * (y:num) /\
      ~((x:num) + (z:num) < (y:num))
      ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> 2 * (y:num) - (2 * (y:num) - (x:num)) = (x:num) /\
          (2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num)) -
          (y:num) =
          (z:num) [29] by ARITH_TAC;
      0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> 2 * (y:num) - (2 * (y:num) - (x:num)) = (x:num) /\
          (2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num)) -
          (y:num) =
          (z:num) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),21,20,28,27,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),21,20,28,27,30;
    ~(2 * (y:num) - (x:num) < 2 * (y:num))
    ==> ~(2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num) <
          (y:num))
    ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
    ==> 2 * (y:num) - (x:num) - 2 * (y:num),
        (2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num)) -
        (y:num),
        (y:num) =
        (x:num),(y:num),(z:num) [31]
    proof
      assume ~(2 * (y:num) - (x:num) < 2 * (y:num)) [32];
      assume ~(2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num) <
               (y:num)) [33];
      ~(2 * (y:num) - (x:num) < 2 * (y:num)) /\
      ~(2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num) <
        (y:num)) /\
      (x:num) < 2 * (y:num) /\
      ~((x:num) + (z:num) < (y:num))
      ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> 2 * (y:num) - (x:num) - 2 * (y:num) = (x:num) /\
          (2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num)) -
          (y:num) =
          (y:num) /\
          (y:num) = (z:num) [34] by ARITH_TAC;
      0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> 2 * (y:num) - (x:num) - 2 * (y:num) = (x:num) /\
          (2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num)) -
          (y:num) =
          (y:num) /\
          (y:num) = (z:num) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),21,20,33,32,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),21,20,33,32,35;
    0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
    ==> (if 2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num) <
            (y:num)
         then 2 * (y:num) - (x:num) +
              2 * (((x:num) + (z:num)) - (y:num)),
              ((x:num) + (z:num)) - (y:num),
              (y:num) -
              (2 * (y:num) - (x:num) + ((x:num) + (z:num)) - (y:num))
         else if 2 * (y:num) - (x:num) < 2 * (y:num)
              then 2 * (y:num) - (2 * (y:num) - (x:num)),
                   (y:num),
                   (2 * (y:num) - (x:num) +
                    ((x:num) + (z:num)) - (y:num)) -
                   (y:num)
              else 2 * (y:num) - (x:num) - 2 * (y:num),
                   (2 * (y:num) - (x:num) +
                    ((x:num) + (z:num)) - (y:num)) -
                   (y:num),
                   (y:num)) =
        (x:num),(y:num),(z:num) [36]
      by MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),21,20,22,26,31;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [zag]),21,20,36;
  ~((x:num) < 2 * (y:num))
  ==> ~((x:num) + (z:num) < (y:num))
  ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
  ==> (zag:num#num#num->num#num#num)
      ((x:num) - 2 * (y:num),((x:num) + (z:num)) - (y:num),(y:num)) =
      (x:num),(y:num),(z:num) [37]
  proof
    assume ~((x:num) < 2 * (y:num)) [38];
    assume ~((x:num) + (z:num) < (y:num)) [39];
    (x:num) - 2 * (y:num) + (y:num) < ((x:num) + (z:num)) - (y:num)
    ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
    ==> (x:num) - 2 * (y:num) + 2 * (y:num),
        (y:num),
        ((x:num) + (z:num)) -
        (y:num) -
        ((x:num) - 2 * (y:num) + (y:num)) =
        (x:num),(y:num),(z:num) [40]
    proof
      assume (x:num) - 2 * (y:num) + (y:num) <
             ((x:num) + (z:num)) - (y:num) [41];
      (x:num) - 2 * (y:num) + (y:num) < ((x:num) + (z:num)) - (y:num) /\
      ~((x:num) < 2 * (y:num)) /\
      ~((x:num) + (z:num) < (y:num))
      ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> (x:num) - 2 * (y:num) + 2 * (y:num) = (x:num) /\
          ((x:num) + (z:num)) -
          (y:num) -
          ((x:num) - 2 * (y:num) + (y:num)) =
          (z:num) [42] by ARITH_TAC;
      0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> (x:num) - 2 * (y:num) + 2 * (y:num) = (x:num) /\
          ((x:num) + (z:num)) -
          (y:num) -
          ((x:num) - 2 * (y:num) + (y:num)) =
          (z:num) [43]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),39,38,41,42;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),39,38,41,43;
    (x:num) - 2 * (y:num) < 2 * (((x:num) + (z:num)) - (y:num))
    ==> ~((x:num) - 2 * (y:num) + (y:num) <
          ((x:num) + (z:num)) - (y:num))
    ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
    ==> 2 * (((x:num) + (z:num)) - (y:num)) - ((x:num) - 2 * (y:num)),
        ((x:num) + (z:num)) - (y:num),
        ((x:num) - 2 * (y:num) + (y:num)) -
        (((x:num) + (z:num)) - (y:num)) =
        (x:num),(y:num),(z:num) [44]
    proof
      assume (x:num) - 2 * (y:num) <
             2 * (((x:num) + (z:num)) - (y:num)) [45];
      assume ~((x:num) - 2 * (y:num) + (y:num) <
               ((x:num) + (z:num)) - (y:num)) [46];
      (x:num) - 2 * (y:num) < 2 * (((x:num) + (z:num)) - (y:num)) /\
      ~((x:num) - 2 * (y:num) + (y:num) <
        ((x:num) + (z:num)) - (y:num)) /\
      ~((x:num) < 2 * (y:num)) /\
      ~((x:num) + (z:num) < (y:num))
      ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> 2 * (((x:num) + (z:num)) - (y:num)) - ((x:num) - 2 * (y:num)) =
          (x:num) /\
          ((x:num) + (z:num)) - (y:num) = (y:num) /\
          ((x:num) - 2 * (y:num) + (y:num)) -
          (((x:num) + (z:num)) - (y:num)) =
          (z:num) [47] by ARITH_TAC;
      0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> 2 * (((x:num) + (z:num)) - (y:num)) - ((x:num) - 2 * (y:num)) =
          (x:num) /\
          ((x:num) + (z:num)) - (y:num) = (y:num) /\
          ((x:num) - 2 * (y:num) + (y:num)) -
          (((x:num) + (z:num)) - (y:num)) =
          (z:num) [48]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),39,38,46,45,47;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),39,38,46,45,48;
    ~((x:num) - 2 * (y:num) < 2 * (((x:num) + (z:num)) - (y:num)))
    ==> ~((x:num) - 2 * (y:num) + (y:num) <
          ((x:num) + (z:num)) - (y:num))
    ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
    ==> (x:num) - 2 * (y:num) - 2 * (((x:num) + (z:num)) - (y:num)),
        ((x:num) - 2 * (y:num) + (y:num)) -
        (((x:num) + (z:num)) - (y:num)),
        ((x:num) + (z:num)) - (y:num) =
        (x:num),(y:num),(z:num) [49]
    proof
      assume ~((x:num) - 2 * (y:num) <
               2 * (((x:num) + (z:num)) - (y:num))) [50];
      assume ~((x:num) - 2 * (y:num) + (y:num) <
               ((x:num) + (z:num)) - (y:num)) [51];
      ~((x:num) - 2 * (y:num) < 2 * (((x:num) + (z:num)) - (y:num))) /\
      ~((x:num) - 2 * (y:num) + (y:num) <
        ((x:num) + (z:num)) - (y:num)) /\
      ~((x:num) < 2 * (y:num)) /\
      ~((x:num) + (z:num) < (y:num))
      ==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> (x:num) - 2 * (y:num) - 2 * (((x:num) + (z:num)) - (y:num)) =
          (x:num) /\
          ((x:num) - 2 * (y:num) + (y:num)) -
          (((x:num) + (z:num)) - (y:num)) =
          (y:num) /\
          ((x:num) + (z:num)) - (y:num) = (z:num) [52] by ARITH_TAC;
      0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
      ==> (x:num) - 2 * (y:num) - 2 * (((x:num) + (z:num)) - (y:num)) =
          (x:num) /\
          ((x:num) - 2 * (y:num) + (y:num)) -
          (((x:num) + (z:num)) - (y:num)) =
          (y:num) /\
          ((x:num) + (z:num)) - (y:num) = (z:num) [53]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),39,38,51,50,52;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),39,38,51,50,53;
    0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
    ==> (if (x:num) - 2 * (y:num) + (y:num) <
            ((x:num) + (z:num)) - (y:num)
         then (x:num) - 2 * (y:num) + 2 * (y:num),
              (y:num),
              ((x:num) + (z:num)) -
              (y:num) -
              ((x:num) - 2 * (y:num) + (y:num))
         else if (x:num) - 2 * (y:num) <
                 2 * (((x:num) + (z:num)) - (y:num))
              then 2 * (((x:num) + (z:num)) - (y:num)) -
                   ((x:num) - 2 * (y:num)),
                   ((x:num) + (z:num)) - (y:num),
                   ((x:num) - 2 * (y:num) + (y:num)) -
                   (((x:num) + (z:num)) - (y:num))
              else (x:num) -
                   2 * (y:num) -
                   2 * (((x:num) + (z:num)) - (y:num)),
                   ((x:num) - 2 * (y:num) + (y:num)) -
                   (((x:num) + (z:num)) - (y:num)),
                   ((x:num) + (z:num)) - (y:num)) =
        (x:num),(y:num),(z:num) [54]
      by MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),39,38,40,44,49;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [zag]),39,38,54;
  0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num)
  ==> (zag:num#num#num->num#num#num)
      (if (x:num) + (z:num) < (y:num)
       then (x:num) + 2 * (z:num),(z:num),(y:num) - ((x:num) + (z:num))
       else if (x:num) < 2 * (y:num)
            then 2 * (y:num) - (x:num),
                 (y:num),
                 ((x:num) + (z:num)) - (y:num)
            else (x:num) - 2 * (y:num),
                 ((x:num) + (z:num)) - (y:num),
                 (y:num)) =
      (x:num),(y:num),(z:num) [55]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),2,19,37;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [zag]),55;
|miz}));;

let IN_TRIPLE = Miz3_inline.prove
 (`(a,b,c) IN {(x,y,z) | P x y z} <=> P a b c`,
  ("@binding:100/two_squares.ml:101:4:IN_TRIPLE:0", {miz|parameter P be ?157474->?157473->?157472->bool;
parameter a be ?157474;
parameter b be ?157473;
parameter c be ?157472;
((a:?157474),(b:?157473),(c:?157472) IN
 {(x:?157474),(y:?157473),(z:?157472) | (P:?157474->?157473->?157472->bool)
                                        (x:?157474)
                                        (y:?157473)
                                        (z:?157472)}) =
(P:?157474->?157473->?157472->bool) (a:?157474) (b:?157473) (c:?157472) [1]
proof
  (?(x:?157474) (y:?157473) (z:?157472).
       (P:?157474->?157473->?157472->bool) (x:?157474) (y:?157473)
       (z:?157472) /\
       (a:?157474) = (x:?157474) /\
       (b:?157473) = (y:?157473) /\
       (c:?157472) = (z:?157472)) =
  (P:?157474->?157473->?157472->bool) (a:?157474) (b:?157473)
  (c:?157472) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; PAIR_EQ]),2;
|miz}));;

let PRIME_SQUARE = Miz3_inline.prove
 (`!n. ~prime(n * n)`,
  ("@binding:100/two_squares.ml:105:4:PRIME_SQUARE:0", {miz|!(n:num). ~(prime:num->bool) ((n:num) * (n:num)) [1]
proof
  let n be num;
  (n:num) = 0 ==> ~(prime:num->bool) ((n:num) * (n:num)) [2]
  proof
    assume (n:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRIME_0; MULT_CLAUSES]),3;
  ~((n:num) = 0) ==> ~(prime:num->bool) ((n:num) * (n:num)) [4]
  proof
    assume ~((n:num) = 0) [5];
    (n:num) = 1
    ==> (n:num) * (n:num) = 1 \/
        (?(x:num).
             ~((num_divides:num->num->bool) (x:num) ((n:num) * (n:num))
               ==> (x:num) = 1 \/ (x:num) = (n:num) * (n:num))) [6]
    proof
      assume (n:num) = 1 [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ARITH]),5,7;
    ~((n:num) = 1)
    ==> (n:num) * (n:num) = 1 \/
        (?(x:num).
             ~((num_divides:num->num->bool) (x:num) ((n:num) * (n:num))
               ==> (x:num) = 1 \/ (x:num) = (n:num) * (n:num))) [8]
    proof
      assume ~((n:num) = 1) [9];
      ~((n:num) * 1 = (n:num) * (n:num)) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [EQ_MULT_LCANCEL]),5,9;
      ~((n:num) = (n:num) * (n:num)) [11] by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV)
  [ARITH_RULE (parse_term "n = n * 1")]),5,9,10;
      ~((num_divides:num->num->bool) (n:num) ((n:num) * (n:num))
        ==> (n:num) = 1 \/ (n:num) = (n:num) * (n:num)) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [DIVIDES_LMUL; DIVIDES_REFL]),5,9,11;
      ?(x:num).
          ~((num_divides:num->num->bool) (x:num) ((n:num) * (n:num))
            ==> (x:num) = 1 \/ (x:num) = (n:num) * (n:num)) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "n:num")),5,9,12;
      (n:num) * (n:num) = 1 \/
      (?(x:num).
           ~((num_divides:num->num->bool) (x:num) ((n:num) * (n:num))
             ==> (x:num) = 1 \/ (x:num) = (n:num) * (n:num))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),5,9,13;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH]),5,9,14;
    (n:num) * (n:num) = 1 \/
    (?(x:num).
         ~((num_divides:num->num->bool) (x:num) ((n:num) * (n:num))
           ==> (x:num) = 1 \/ (x:num) = (n:num) * (n:num))) [15]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 1")),5,6,8;
    ~(prime:num->bool) ((n:num) * (n:num)) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [prime; NOT_FORALL_THM; DE_MORGAN_THM]),5,15;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [PRIME_0; MULT_CLAUSES]),5,16;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let PRIME_4X = Miz3_inline.prove
 (`!n. ~prime(4 * n)`,
  ("@binding:100/two_squares.ml:116:4:PRIME_4X:0", {miz|!(n:num). ~(prime:num->bool) (4 * (n:num)) [1]
proof
  let n be num;
  (n:num) = 0 ==> ~(2 = 2 * 2 * (n:num)) [2]
  proof
    assume (n:num) = 0 [3];
    (n:num) = 0 ==> ~(2 = 2 * 2 * (n:num)) [4] by ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,4;
  ~((n:num) = 0) ==> ~(2 = 2 * 2 * (n:num)) [5]
  proof
    assume ~((n:num) = 0) [6];
    ~((n:num) = 0) ==> ~(2 = 2 * 2 * (n:num)) [7] by ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,7;
  ~(2 = 2 * 2 * (n:num)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,5;
  ~((num_divides:num->num->bool) 2 ((2 * 2) * (n:num))
    ==> 2 = 1 \/ 2 = (2 * 2) * (n:num)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_SIMP_TAC [GSYM MULT_ASSOC; DIVIDES_RMUL; DIVIDES_REFL; ARITH_EQ]),8;
  ~((num_divides:num->num->bool) 2 (4 * (n:num))
    ==> 2 = 1 \/ 2 = 4 * (n:num)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (SUBST1_TAC (SYM (NUM_REDUCE_CONV (parse_term "2 * 2")))),9;
  ?(x:num).
      ~((num_divides:num->num->bool) (x:num) (4 * (n:num))
        ==> (x:num) = 1 \/ (x:num) = 4 * (n:num)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "2")),10;
  4 * (n:num) = 1 \/
  (?(x:num).
       ~((num_divides:num->num->bool) (x:num) (4 * (n:num))
         ==> (x:num) = 1 \/ (x:num) = 4 * (n:num))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (DISJ2_TAC),11;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [prime; NOT_FORALL_THM; DE_MORGAN_THM]),12;
|miz}));;

let PRIME_XYZ_NONZERO = Miz3_inline.prove
 (`prime(x EXP 2 + 4 * y * z) ==> 0 < x /\ 0 < y /\ 0 < z`,
  ("@binding:100/two_squares.ml:124:4:PRIME_XYZ_NONZERO:0", {miz|parameter x y z be num;
(prime:num->bool) ((x:num) EXP 2 + 4 * (y:num) * (z:num))
==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num) [1]
proof
  ~(prime:num->bool) (0 EXP 2 + 4 * (y:num) * (z:num)) [2]
    by REWRITE_TAC [EXP_2; MULT_CLAUSES; ADD_CLAUSES; PRIME_SQUARE; PRIME_4X];
  ~(prime:num->bool) ((x:num) EXP 2 + 4 * 0 * (z:num)) [3]
    by REWRITE_TAC [EXP_2; MULT_CLAUSES; ADD_CLAUSES; PRIME_SQUARE; PRIME_4X];
  ~(prime:num->bool) ((x:num) EXP 2 + 4 * (y:num) * 0) [4]
    by REWRITE_TAC [EXP_2; MULT_CLAUSES; ADD_CLAUSES; PRIME_SQUARE; PRIME_4X];
  (x:num) = 0 \/ (y:num) = 0 \/ (z:num) = 0
  ==> ~(prime:num->bool) ((x:num) EXP 2 + 4 * (y:num) * (z:num)) [5]
    by MIZ3_HOL_BRANCHES [] 3 (DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)),2,3,4;
  ~(0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num))
  ==> ~(prime:num->bool) ((x:num) EXP 2 + 4 * (y:num) * (z:num)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DE_MORGAN_THM; ARITH_RULE (parse_term "~(0 < x) = (x = 0)")]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC CONTRAPOS_CONV),6;
|miz}));;

let ZAG_INVOLUTION = Miz3_inline.prove
 (`!p. prime(p) ==> involution zag (zset(p))`,
  ("@binding:100/two_squares.ml:131:4:ZAG_INVOLUTION:0", {miz|!(p:num).
    (prime:num->bool) (p:num)
    ==> (involution:(num#num#num->num#num#num)->(num#num#num->bool)->bool)
        (zag:num#num#num->num#num#num)
        ((zset:num->num#num#num->bool) (p:num)) [1]
proof
  let p be num;
  assume (prime:num->bool) (p:num) [2];
  !(x:num) (y:num) (z:num).
      (x:num),(y:num),(z:num) IN (zset:num->num#num#num->bool) (p:num)
      ==> (zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num)) IN
          (zset:num->num#num#num->bool) (p:num) /\
          (zag:num#num#num->num#num#num)
          ((zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num))) =
          (x:num),(y:num),(z:num) [3]
  proof
    let x y z be num;
    (prime:num->bool) ((x:num) EXP 2 + 4 * (y:num) * (z:num))
    ==> (zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num)) IN
        {(x':num),(y':num),(z':num) | (x':num) EXP 2 +
                                      4 * (y':num) * (z':num) =
                                      (x:num) EXP 2 +
                                      4 * (y:num) * (z:num)} /\
        (zag:num#num#num->num#num#num)
        ((zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num))) =
        (x:num),(y:num),(z:num) [4]
    proof
      assume (prime:num->bool) ((x:num) EXP 2 + 4 * (y:num) * (z:num)) [5];
      (x:num) + (z:num) < (y:num)
      ==> (x:num) + 2 * (z:num),(z:num),(y:num) - ((x:num) + (z:num)) IN
          {(x':num),(y':num),(z':num) | (x':num) EXP 2 +
                                        4 * (y':num) * (z':num) =
                                        (x:num) EXP 2 +
                                        4 * (y:num) * (z:num)} [6]
      proof
        assume (x:num) + (z:num) < (y:num) [7];
        (int_add:int->int->int)
        ((int_mul:int->int->int)
         ((int_add:int->int->int) ((int_of_num:num->int)(x:num))
         ((int_mul:int->int->int) ((int_of_num:num->int)2)
         ((int_of_num:num->int)(z:num))))
        ((int_add:int->int->int) ((int_of_num:num->int)(x:num))
        ((int_mul:int->int->int) ((int_of_num:num->int)2)
        ((int_of_num:num->int)(z:num)))))
        ((int_mul:int->int->int) ((int_of_num:num->int)4)
        ((int_mul:int->int->int) ((int_of_num:num->int)(z:num))
        ((int_sub:int->int->int) ((int_of_num:num->int)(y:num))
        ((int_add:int->int->int) ((int_of_num:num->int)(x:num))
        ((int_of_num:num->int)(z:num)))))) =
        (int_add:int->int->int)
        ((int_mul:int->int->int) ((int_of_num:num->int)(x:num))
        ((int_of_num:num->int)(x:num)))
        ((int_mul:int->int->int) ((int_of_num:num->int)4)
        ((int_mul:int->int->int) ((int_of_num:num->int)(y:num))
        ((int_of_num:num->int)(z:num)))) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (INT_ARITH_TAC),5,7;
        ((x:num) + 2 * (z:num)) EXP 2 +
        4 * (z:num) * ((y:num) - ((x:num) + (z:num))) =
        (x:num) EXP 2 + 4 * (y:num) * (z:num) [9] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [GSYM INT_OF_NUM_EQ;
  GSYM INT_OF_NUM_ADD;
  EXP_2;
  GSYM INT_OF_NUM_MUL;
  GSYM INT_OF_NUM_SUB;
  LT_IMP_LE]),5,7,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [IN_TRIPLE]),5,7,9;
      (x:num) < 2 * (y:num)
      ==> ~((x:num) + (z:num) < (y:num))
      ==> 2 * (y:num) - (x:num),(y:num),((x:num) + (z:num)) - (y:num) IN
          {(x':num),(y':num),(z':num) | (x':num) EXP 2 +
                                        4 * (y':num) * (z':num) =
                                        (x:num) EXP 2 +
                                        4 * (y:num) * (z:num)} [10]
      proof
        assume (x:num) < 2 * (y:num) [11];
        assume ~((x:num) + (z:num) < (y:num)) [12];
        (x:num) < 2 * (y:num)
        ==> (y:num) <= (x:num) + (z:num)
        ==> (2 * (y:num) - (x:num)) EXP 2 +
            4 * (y:num) * (((x:num) + (z:num)) - (y:num)) =
            (x:num) EXP 2 + 4 * (y:num) * (z:num) [13]
        proof
          assume (x:num) < 2 * (y:num) [14];
          assume (y:num) <= (x:num) + (z:num) [15];
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_sub:int->int->int)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_of_num:num->int)(y:num)))
           ((int_of_num:num->int)(x:num)))
          ((int_sub:int->int->int)
           ((int_mul:int->int->int) ((int_of_num:num->int)2)
           ((int_of_num:num->int)(y:num)))
          ((int_of_num:num->int)(x:num))))
          ((int_mul:int->int->int) ((int_of_num:num->int)4)
          ((int_mul:int->int->int) ((int_of_num:num->int)(y:num))
          ((int_sub:int->int->int)
           ((int_add:int->int->int) ((int_of_num:num->int)(x:num))
           ((int_of_num:num->int)(z:num)))
          ((int_of_num:num->int)(y:num))))) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)(x:num))
          ((int_of_num:num->int)(x:num)))
          ((int_mul:int->int->int) ((int_of_num:num->int)4)
          ((int_mul:int->int->int) ((int_of_num:num->int)(y:num))
          ((int_of_num:num->int)(z:num)))) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),5,15,14;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM INT_OF_NUM_EQ;
  GSYM INT_OF_NUM_ADD;
  EXP_2;
  GSYM INT_OF_NUM_MUL;
  GSYM INT_OF_NUM_SUB;
  LT_IMP_LE]),5,15,14,16;
        (2 * (y:num) - (x:num)) EXP 2 +
        4 * (y:num) * (((x:num) + (z:num)) - (y:num)) =
        (x:num) EXP 2 + 4 * (y:num) * (z:num) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_LT])),5,12,11,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [IN_TRIPLE]),5,12,11,17;
      ~((x:num) < 2 * (y:num))
      ==> ~((x:num) + (z:num) < (y:num))
      ==> (x:num) - 2 * (y:num),((x:num) + (z:num)) - (y:num),(y:num) IN
          {(x':num),(y':num),(z':num) | (x':num) EXP 2 +
                                        4 * (y':num) * (z':num) =
                                        (x:num) EXP 2 +
                                        4 * (y:num) * (z:num)} [18]
      proof
        assume ~((x:num) < 2 * (y:num)) [19];
        assume ~((x:num) + (z:num) < (y:num)) [20];
        2 * (y:num) <= (x:num)
        ==> (y:num) <= (x:num) + (z:num)
        ==> ((x:num) - 2 * (y:num)) EXP 2 +
            4 * (((x:num) + (z:num)) - (y:num)) * (y:num) =
            (x:num) EXP 2 + 4 * (y:num) * (z:num) [21]
        proof
          assume 2 * (y:num) <= (x:num) [22];
          assume (y:num) <= (x:num) + (z:num) [23];
          (int_add:int->int->int)
          ((int_mul:int->int->int)
           ((int_sub:int->int->int) ((int_of_num:num->int)(x:num))
           ((int_mul:int->int->int) ((int_of_num:num->int)2)
           ((int_of_num:num->int)(y:num))))
          ((int_sub:int->int->int) ((int_of_num:num->int)(x:num))
          ((int_mul:int->int->int) ((int_of_num:num->int)2)
          ((int_of_num:num->int)(y:num)))))
          ((int_mul:int->int->int) ((int_of_num:num->int)4)
          ((int_mul:int->int->int)
           ((int_sub:int->int->int)
            ((int_add:int->int->int) ((int_of_num:num->int)(x:num))
            ((int_of_num:num->int)(z:num)))
           ((int_of_num:num->int)(y:num)))
          ((int_of_num:num->int)(y:num)))) =
          (int_add:int->int->int)
          ((int_mul:int->int->int) ((int_of_num:num->int)(x:num))
          ((int_of_num:num->int)(x:num)))
          ((int_mul:int->int->int) ((int_of_num:num->int)4)
          ((int_mul:int->int->int) ((int_of_num:num->int)(y:num))
          ((int_of_num:num->int)(z:num)))) [24]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (INT_ARITH_TAC),5,23,22;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM INT_OF_NUM_EQ;
  GSYM INT_OF_NUM_ADD;
  EXP_2;
  GSYM INT_OF_NUM_MUL;
  GSYM INT_OF_NUM_SUB;
  LT_IMP_LE]),5,23,22,24;
        ((x:num) - 2 * (y:num)) EXP 2 +
        4 * (((x:num) + (z:num)) - (y:num)) * (y:num) =
        (x:num) EXP 2 + 4 * (y:num) * (z:num) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_LT])),5,20,19,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [IN_TRIPLE]),5,20,19,25;
      (if (x:num) + (z:num) < (y:num)
       then (x:num) + 2 * (z:num),(z:num),(y:num) - ((x:num) + (z:num))
       else if (x:num) < 2 * (y:num)
            then 2 * (y:num) - (x:num),
                 (y:num),
                 ((x:num) + (z:num)) - (y:num)
            else (x:num) - 2 * (y:num),
                 ((x:num) + (z:num)) - (y:num),
                 (y:num)) IN
      {(x':num),(y':num),(z':num) | (x':num) EXP 2 +
                                    4 * (y':num) * (z':num) =
                                    (x:num) EXP 2 +
                                    4 * (y:num) * (z:num)} [26]
        by MIZ3_HOL_BRANCHES [""] 3 (REPEAT COND_CASES_TAC),5,6,10,18;
      (zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num)) IN
      {(x':num),(y':num),(z':num) | (x':num) EXP 2 +
                                    4 * (y':num) * (z':num) =
                                    (x:num) EXP 2 +
                                    4 * (y:num) * (z:num)} [27]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [zag]),5,26;
      0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num) [28]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [PRIME_XYZ_NONZERO]),5;
      (zag:num#num#num->num#num#num)
      ((zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num))) =
      (x:num),(y:num),(z:num) [29]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC ZAG_INVOLUTION_GENERAL),5,28;
    qed by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),5,27,29;
    (x:num) EXP 2 + 4 * (y:num) * (z:num) = (p:num)
    ==> (zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num)) IN
        {(x:num),(y:num),(z:num) | (x:num) EXP 2 +
                                   4 * (y:num) * (z:num) =
                                   (p:num)} /\
        (zag:num#num#num->num#num#num)
        ((zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num))) =
        (x:num),(y:num),(z:num) [30]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),2,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [zset; IN_TRIPLE]),2,30;
  !(p1:num) (p1':num) (p2:num).
      (p1:num),(p1':num),(p2:num) IN
      (zset:num->num#num#num->bool) (p:num)
      ==> (zag:num#num#num->num#num#num) ((p1:num),(p1':num),(p2:num)) IN
          (zset:num->num#num#num->bool) (p:num) /\
          (zag:num#num#num->num#num#num)
          ((zag:num#num#num->num#num#num)
          ((p1:num),(p1':num),(p2:num))) =
          (p1:num),(p1':num),(p2:num) [31] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:num"; parse_term "y:num"; parse_term "z:num"]),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [involution; FORALL_PAIR_THM]),2,31;
|miz}));;

let TAG_INVOLUTION = Miz3_inline.prove
 (`!a. involution tag (zset a)`,
  ("@binding:100/two_squares.ml:146:4:TAG_INVOLUTION:0", {miz|!(a:num).
    (involution:(num#num#num->num#num#num)->(num#num#num->bool)->bool)
    (tag:num#num#num->num#num#num)
    ((zset:num->num#num#num->bool) (a:num)) [1]
proof
  !(a:num) (p1:num) (p1':num) (p2:num).
      (p1:num) EXP 2 + 4 * (p1':num) * (p2:num) = (a:num)
      ==> (p1:num) EXP 2 + 4 * (p2:num) * (p1':num) = (a:num) [2]
    by REWRITE_TAC [MULT_AC];
  (((!) :(num->bool)->bool)
   (\(a :num).
    (((!) :(num->bool)->bool)
     (\(p1 :num).
      (((!) :(num->bool)->bool)
       (\(p1' :num).
        (((!) :(num->bool)->bool)
         (\(p2 :num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num#num#num->(num#num#num->bool)->bool)
              ((((,) :num->num#num->num#num#num) (p1 :num))
               ((((,) :num->num->num#num) (p1' :num)) (p2 :num))))
             ((GSPEC :(num#num#num->bool)->num#num#num->bool)
              (\(v :num#num#num).
               (((?) :(num->bool)->bool)
                (\(x :num).
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   (((?) :(num->bool)->bool)
                    (\(z :num).
                     ((((SETSPEC :num#num#num->bool->num#num#num->bool)
                        (v :num#num#num))
                       ((((=) :num->num->bool)
                         ((((+) :num->num->num)
                           ((((EXP) :num->num->num) (x :num))
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((*) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((*) :num->num->num) (y :num)) (z :num)))))
                        (a :num)))
                      ((((,) :num->num#num->num#num#num) (x :num))
                       ((((,) :num->num->num#num) (y :num)) (z :num))))))))))))))
           ((((IN) :num#num#num->(num#num#num->bool)->bool)
             ((((,) :num->num#num->num#num#num) (p1 :num))
              ((((,) :num->num->num#num) (p2 :num)) (p1' :num))))
            ((GSPEC :(num#num#num->bool)->num#num#num->bool)
             (\(v :num#num#num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  (((?) :(num->bool)->bool)
                   (\(z :num).
                    ((((SETSPEC :num#num#num->bool->num#num#num->bool)
                       (v :num#num#num))
                      ((((=) :num->num->bool)
                        ((((+) :num->num->num)
                          ((((EXP) :num->num->num) (x :num))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((((*) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((*) :num->num->num) (y :num)) (z :num)))))
                       (a :num)))
                     ((((,) :num->num#num->num#num#num) (x :num))
                      ((((,) :num->num->num#num) (y :num)) (z :num)))))))))))))))))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_TRIPLE]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [involution; tag; zset; FORALL_PAIR_THM]),3;
|miz}));;

let ZAG_LEMMA = Miz3_inline.prove
 (`(zag(x,y,z) = (x,y,z)) ==> (y = x)`,
  ("@binding:100/two_squares.ml:151:4:ZAG_LEMMA:0", {miz|parameter z y x be num;
(zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num)) =
(x:num),(y:num),(z:num)
==> (y:num) = (x:num) [1]
proof
  (x:num) + (z:num) < (y:num)
  ==> (x:num) + 2 * (z:num) = (x:num) /\
      (z:num) = (y:num) /\
      (y:num) - ((x:num) + (z:num)) = (z:num)
  ==> (y:num) = (x:num) [2]
  proof
    assume (x:num) + (z:num) < (y:num) [3];
    (x:num) + (z:num) < (y:num)
    ==> (x:num) + 2 * (z:num) = (x:num) /\
        (z:num) = (y:num) /\
        (y:num) - ((x:num) + (z:num)) = (z:num)
    ==> (y:num) = (x:num) [4] by ARITH_TAC;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,4;
  (x:num) < 2 * (y:num)
  ==> ~((x:num) + (z:num) < (y:num))
  ==> 2 * (y:num) - (x:num) = (x:num) /\
      ((x:num) + (z:num)) - (y:num) = (z:num)
  ==> (y:num) = (x:num) [5]
  proof
    assume (x:num) < 2 * (y:num) [6];
    assume ~((x:num) + (z:num) < (y:num)) [7];
    (x:num) < 2 * (y:num) /\ ~((x:num) + (z:num) < (y:num))
    ==> 2 * (y:num) - (x:num) = (x:num) /\
        ((x:num) + (z:num)) - (y:num) = (z:num)
    ==> (y:num) = (x:num) [8] by ARITH_TAC;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),7,6,8;
  ~((x:num) < 2 * (y:num))
  ==> ~((x:num) + (z:num) < (y:num))
  ==> (x:num) - 2 * (y:num) = (x:num) /\
      ((x:num) + (z:num)) - (y:num) = (y:num) /\
      (y:num) = (z:num)
  ==> (z:num) = (x:num) [9]
  proof
    assume ~((x:num) < 2 * (y:num)) [10];
    assume ~((x:num) + (z:num) < (y:num)) [11];
    ~((x:num) < 2 * (y:num)) /\ ~((x:num) + (z:num) < (y:num))
    ==> (x:num) - 2 * (y:num) = (x:num) /\
        ((x:num) + (z:num)) - (y:num) = (y:num) /\
        (y:num) = (z:num)
    ==> (z:num) = (x:num) [12] by ARITH_TAC;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),11,10,12;
  (if (x:num) + (z:num) < (y:num)
   then (x:num) + 2 * (z:num),(z:num),(y:num) - ((x:num) + (z:num))
   else if (x:num) < 2 * (y:num)
        then 2 * (y:num) - (x:num),
             (y:num),
             ((x:num) + (z:num)) - (y:num)
        else (x:num) - 2 * (y:num),
             ((x:num) + (z:num)) - (y:num),
             (y:num)) =
  (x:num),(y:num),(z:num)
  ==> (y:num) = (x:num) [13]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT (then_ COND_CASES_TAC (ASM_SIMP_TAC [PAIR_EQ]))),2,5,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [zag; INT_POW_2]),13;
|miz}));;

let ZSET_BOUND = Miz3_inline.prove
 (`0 < y /\ 0 < z /\ (x EXP 2 + 4 * y * z = p)
   ==> x <= p /\ y <= p /\ z <= p`,
  ("@binding:100/two_squares.ml:157:4:ZSET_BOUND:0", {miz|parameter x y z p be num;
0 < (y:num) /\
0 < (z:num) /\
(x:num) EXP 2 + 4 * (y:num) * (z:num) = (p:num)
==> (x:num) <= (p:num) /\ (y:num) <= (p:num) /\ (z:num) <= (p:num) [1]
proof
  (x:num) EXP 2 + 4 * (y:num) * (z:num) = (p:num)
  ==> 0 < (z:num)
  ==> 0 < (y:num)
  ==> (x:num) <= (p:num) /\ (y:num) <= (p:num) /\ (z:num) <= (p:num) [2]
  proof
    assume (x:num) EXP 2 + 4 * (y:num) * (z:num) = (p:num) [3];
    assume 0 < (z:num) [4];
    assume 0 < (y:num) [5];
    (x:num) <= (x:num) EXP 2 + 4 * (y:num) * (z:num) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC
  [EXP_2; LE_SQUARE_REFL; ARITH_RULE (parse_term "(a <= b ==> a <= b + c)")]),5,4;
    1 <= 4 * (z:num) \/ (y:num) = 0 [7]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "0 < a ==> 1 <= 4 * a")]),5,4;
    1 * (y:num) <= (4 * (z:num)) * (y:num) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_MULT_RCANCEL]),5,4,7;
    (y:num) <= 4 * (z:num) * (y:num) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "y <= 4 * a * y <=> 1 * y <= (4 * a) * y")]),5,4,8;
    (y:num) <= 4 * (y:num) * (z:num) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [MULT_SYM]),5,4,9;
    (y:num) <= (x:num) EXP 2 + 4 * (y:num) * (z:num) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "y <= z ==> y <= x + z"))),5,4,10;
    1 <= 4 * (y:num) \/ (z:num) = 0 [12]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "0 < a ==> 1 <= 4 * a")]),5,4;
    1 * (z:num) <= (4 * (y:num)) * (z:num) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_MULT_RCANCEL]),5,4,12;
    (z:num) <= 4 * (y:num) * (z:num) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "y <= 4 * a * y <=> 1 * y <= (4 * a) * y")]),5,4,13;
    (z:num) <= (x:num) EXP 2 + 4 * (y:num) * (z:num) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "y <= z ==> y <= x + z"))),5,4,14;
    (y:num) <= (x:num) EXP 2 + 4 * (y:num) * (z:num) /\
    (z:num) <= (x:num) EXP 2 + 4 * (y:num) * (z:num) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,4,11,15;
    (x:num) <= (x:num) EXP 2 + 4 * (y:num) * (z:num) /\
    (y:num) <= (x:num) EXP 2 + 4 * (y:num) * (z:num) /\
    (z:num) <= (x:num) EXP 2 + 4 * (y:num) * (z:num) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,4,6,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),5,4,3,17;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let ZSET_FINITE = Miz3_inline.prove
 (`!p. prime(p) ==> FINITE(zset p)`,
  ("@binding:100/two_squares.ml:169:4:ZSET_FINITE:0", {miz|!(p:num).
    (prime:num->bool) (p:num)
    ==> (FINITE:(num#num#num->bool)->bool)
        ((zset:num->num#num#num->bool) (p:num)) [1]
proof
  let p be num;
  (prime:num->bool) (p:num)
  ==> (FINITE:(num#num#num->bool)->bool)
      ((zset:num->num#num#num->bool) (p:num)) [2]
  proof
    assume (prime:num->bool) (p:num) [3];
    (((!) :(num->bool)->bool)
    (\(x :num).
    (((!) :(num->bool)->bool)
    (\(y :num).
    (((!) :(num->bool)->bool)
    (\(z :num).
    ((((==>) :bool->bool->bool)
    ((((=) :num->num->bool)
    ((((+) :num->num->num)
      ((((EXP) :num->num->num) (x :num))
       ((NUMERAL :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
     ((((*) :num->num->num)
       ((NUMERAL :num->num)
        ((BIT0 :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((*) :num->num->num) (y :num)) (z :num))))) (p :num)))
    ((((IN) :num#num#num->(num#num#num->bool)->bool)
    ((((,) :num->num#num->num#num#num) (x :num))
    ((((,) :num->num->num#num) (y :num)) (z :num))))
    ((GSPEC :(num#num#num->bool)->num#num#num->bool)
    (\(v :num#num#num).
    (((?) :(num->bool)->bool)
     (\(x :num).
      (((?) :(num#num->bool)->bool)
       (\(y :num#num).
        ((((SETSPEC :num#num#num->bool->num#num#num->bool)
           (v :num#num#num))
          ((((/\) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (x :num))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(m :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((<) :num->num->bool) (m :num))
                    ((((+) :num->num->num) (p :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (m :num))))))))
           ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((SETSPEC :num#num->bool->num#num->bool)
                     (v :num#num))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(m :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((<) :num->num->bool) (m :num))
                              ((((+) :num->num->num) (p :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (m :num))))))))
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(m :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((<) :num->num->bool) (m :num))
                             ((((+) :num->num->num) (p :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (m :num)))))))))
                   ((((,) :num->num->num#num) (x :num)) (y :num))))))))))))
         ((((,) :num->num#num->num#num#num) (x :num)) (y :num#num))))))))))))))))) [4]
    proof
      let x y z be num;
      (x:num) EXP 2 + 4 * (y:num) * (z:num) = (p:num)
      ==> (?(x':num) (p1:num) (p2:num).
               ((x':num) <= (p:num) /\
                (?(x:num) (y:num).
                     ((x:num) <= (p:num) /\ (y:num) <= (p:num)) /\
                     (p1:num) = (x:num) /\
                     (p2:num) = (y:num))) /\
               (x:num) = (x':num) /\
               (y:num) = (p1:num) /\
               (z:num) = (p2:num)) [5]
      proof
        assume (x:num) EXP 2 + 4 * (y:num) * (z:num) = (p:num) [6];
        (x:num) <= (p:num) /\ (y:num) <= (p:num) /\ (z:num) <= (p:num) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ZSET_BOUND; PRIME_XYZ_NONZERO]),3,6;
        (x:num) <= (p:num) /\
        ((y:num) <= (p:num) /\ (z:num) <= (p:num)) /\
        (y:num) = (y:num) /\
        (z:num) = (z:num) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),3,6,7;
        ?(x':num) (y':num).
            (x:num) <= (p:num) /\
            ((x':num) <= (p:num) /\ (y':num) <= (p:num)) /\
            (y:num) = (x':num) /\
            (z:num) = (y':num) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "y:num"; parse_term "z:num"]),3,6,8;
        (x:num) <= (p:num) /\
        (?(x:num) (y':num).
             ((x:num) <= (p:num) /\ (y':num) <= (p:num)) /\
             (y:num) = (x:num) /\
             (z:num) = (y':num)) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM]),3,6,9;
        ((x:num) <= (p:num) /\
         (?(x:num) (y':num).
              ((x:num) <= (p:num) /\ (y':num) <= (p:num)) /\
              (y:num) = (x:num) /\
              (z:num) = (y':num))) /\
        (x:num) = (x:num) /\
        (y:num) = (y:num) /\
        (z:num) = (z:num) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,6,10;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "x:num"; parse_term "y:num"; parse_term "z:num"]),3,6,11;
      (x:num) EXP 2 + 4 * (y:num) * (z:num) = (p:num)
      ==> (?(x':num) (p1:num) (p2:num).
               ((x':num) < (p:num) + 1 /\
                (?(x:num) (y:num).
                     ((x:num) < (p:num) + 1 /\ (y:num) < (p:num) + 1) /\
                     (p1:num) = (x:num) /\
                     (p2:num) = (y:num))) /\
               (x:num) = (x':num) /\
               (y:num) = (p1:num) /\
               (z:num) = (p2:num)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x < p + 1 <=> x <= p"); PAIR_EQ]),3,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM; EXISTS_PAIR_THM; PAIR_EQ]),3,12;
    (((!) :(num->bool)->bool)
     (\(p1 :num).
      (((!) :(num->bool)->bool)
       (\(p1' :num).
        (((!) :(num->bool)->bool)
         (\(p2 :num).
          ((((==>) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((((+) :num->num->num)
                ((((EXP) :num->num->num) (p1 :num))
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((*) :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((((*) :num->num->num) (p1' :num)) (p2 :num)))))
             (p :num)))
           ((((IN) :num#num#num->(num#num#num->bool)->bool)
             ((((,) :num->num#num->num#num#num) (p1 :num))
              ((((,) :num->num->num#num) (p1' :num)) (p2 :num))))
            ((GSPEC :(num#num#num->bool)->num#num#num->bool)
             (\(v :num#num#num).
              (((?) :(num->bool)->bool)
               (\(x :num).
                (((?) :(num#num->bool)->bool)
                 (\(y :num#num).
                  ((((SETSPEC :num#num#num->bool->num#num#num->bool)
                     (v :num#num#num))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(m :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((<) :num->num->bool) (m :num))
                              ((((+) :num->num->num) (p :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (m :num))))))))
                     ((((IN) :num#num->(num#num->bool)->bool)
                       (y :num#num))
                      ((GSPEC :(num#num->bool)->num#num->bool)
                       (\(v :num#num).
                        (((?) :(num->bool)->bool)
                         (\(x :num).
                          (((?) :(num->bool)->bool)
                           (\(y :num).
                            ((((SETSPEC :num#num->bool->num#num->bool)
                               (v :num#num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(m :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       ((((<) :num->num->bool)
                                         (m :num))
                                        ((((+) :num->num->num)
                                          (p :num))
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num))))))
                                      (m :num))))))))
                               ((((IN) :num->(num->bool)->bool)
                                 (y :num))
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(m :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      ((((<) :num->num->bool) (m :num))
                                       ((((+) :num->num->num) (p :num))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num))))))
                                     (m :num)))))))))
                             ((((,) :num->num->num#num) (x :num))
                              (y :num))))))))))))
                   ((((,) :num->num#num->num#num#num) (x :num))
                    (y :num#num))))))))))))))))) [13] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:num"; parse_term "y:num"; parse_term "z:num"]),3,4;
    ((((SUBSET) :(num#num#num->bool)->(num#num#num->bool)->bool)
      ((zset :num->num#num#num->bool) (p :num)))
     ((GSPEC :(num#num#num->bool)->num#num#num->bool)
      (\(v :num#num#num).
       (((?) :(num->bool)->bool)
        (\(x :num).
         (((?) :(num#num->bool)->bool)
          (\(y :num#num).
           ((((SETSPEC :num#num#num->bool->num#num#num->bool)
              (v :num#num#num))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(m :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((<) :num->num->bool) (m :num))
                       ((((+) :num->num->num) (p :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))) (m :num))))))))
              ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
               ((GSPEC :(num#num->bool)->num#num->bool)
                (\(v :num#num).
                 (((?) :(num->bool)->bool)
                  (\(x :num).
                   (((?) :(num->bool)->bool)
                    (\(y :num).
                     ((((SETSPEC :num#num->bool->num#num->bool)
                        (v :num#num))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(m :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((<) :num->num->bool) (m :num))
                                 ((((+) :num->num->num) (p :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               (m :num))))))))
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(m :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((<) :num->num->bool) (m :num))
                                ((((+) :num->num->num) (p :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              (m :num)))))))))
                      ((((,) :num->num->num#num) (x :num)) (y :num))))))))))))
            ((((,) :num->num#num->num#num#num) (x :num)) (y :num#num)))))))))) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [zset; SUBSET; FORALL_PAIR_THM; IN_TRIPLE]),3,13;
    ((((==>) :bool->bool->bool)
      ((FINITE :(num#num#num->bool)->bool)
       ((GSPEC :(num#num#num->bool)->num#num#num->bool)
        (\(v :num#num#num).
         (((?) :(num->bool)->bool)
          (\(x :num).
           (((?) :(num#num->bool)->bool)
            (\(y :num#num).
             ((((SETSPEC :num#num#num->bool->num#num#num->bool)
                (v :num#num#num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(m :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((<) :num->num->bool) (m :num))
                         ((((+) :num->num->num) (p :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))) (m :num))))))))
                ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
                 ((GSPEC :(num#num->bool)->num#num->bool)
                  (\(v :num#num).
                   (((?) :(num->bool)->bool)
                    (\(x :num).
                     (((?) :(num->bool)->bool)
                      (\(y :num).
                       ((((SETSPEC :num#num->bool->num#num->bool)
                          (v :num#num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(m :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((<) :num->num->bool) (m :num))
                                   ((((+) :num->num->num) (p :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (m :num))))))))
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(m :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((<) :num->num->bool) (m :num))
                                  ((((+) :num->num->num) (p :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (m :num)))))))))
                        ((((,) :num->num->num#num) (x :num)) (y :num))))))))))))
              ((((,) :num->num#num->num#num#num) (x :num))
               (y :num#num)))))))))))
     ((FINITE :(num#num#num->bool)->bool)
      ((zset :num->num#num#num->bool) (p :num)))) [15] by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REWRITE_RULE [TAUT (parse_term "a /\\ b ==> c <=> b ==> a ==> c")]
     FINITE_SUBSET)),3,14;
    (FINITE:(num->bool)->bool) {(m:num) | (m:num) < (p:num) + 1}
    ==> (FINITE:(num#num#num->bool)->bool)
        ((zset:num->num#num#num->bool) (p:num)) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (fun th -> MP_TAC (funpow 2 ((o) (MATCH_MP FINITE_PRODUCT) (CONJ th)) th))),3,15;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "p + 1") FINITE_NUMSEG_LT)),3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let SUM_OF_TWO_SQUARES = Miz3_inline.prove
 (`!p k. prime(p) /\ (p = 4 * k + 1) ==> ?x y. p = x EXP 2 + y EXP 2`,
  ("@binding:100/two_squares.ml:186:4:SUM_OF_TWO_SQUARES:0", {miz|!(p:num) (k:num).
    (prime:num->bool) (p:num) /\ (p:num) = 4 * (k:num) + 1
    ==> (?(x:num) (y:num). (p:num) = (x:num) EXP 2 + (y:num) EXP 2) [1]
proof
  !(p:num) (k:num).
      (p:num) = 4 * (k:num) + 1
      ==> (prime:num->bool) (p:num)
      ==> (?(x:num) (y:num).
               4 * (k:num) + 1 = (x:num) EXP 2 + (y:num) EXP 2) [2]
  proof
    let p k be num;
    assume (p:num) = 4 * (k:num) + 1 [3];
    assume (prime:num->bool) (p:num) [4];
    !(x:num) (y:num) (z:num).
        ((x:num),(y:num),(z:num) IN
         (zset:num->num#num#num->bool) (4 * (k:num) + 1) /\
         (zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num)) =
         (x:num),(y:num),(z:num)) =
        1,1,(k:num) =
        (x:num),(y:num),(z:num) [5]
    proof
      let x y z be num;
      (zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num)) =
      (x:num),(y:num),(z:num)
      ==> (x:num) EXP 2 + 4 * (y:num) * (z:num) = 4 * (k:num) + 1
      ==> 1,1,(k:num) = (x:num),(y:num),(z:num) [6]
      proof
        assume (zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num)) =
               (x:num),(y:num),(z:num) [7];
        assume (x:num) EXP 2 + 4 * (y:num) * (z:num) = 4 * (k:num) + 1 [8];
        (zag:num#num#num->num#num#num) ((x:num),(x:num),(z:num)) =
        (x:num),(x:num),(z:num)
        ==> (x:num) EXP 2 + 4 * (x:num) * (z:num) = 4 * (k:num) + 1
        ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [9]
        proof
          assume (zag:num#num#num->num#num#num)
                 ((x:num),(x:num),(z:num)) =
                 (x:num),(x:num),(z:num) [10];
          assume (x:num) EXP 2 + 4 * (x:num) * (z:num) =
                 4 * (k:num) + 1 [11];
          4 * (k:num) + 1 = (x:num) * (4 * (z:num) + (x:num))
          ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [12]
          proof
            assume 4 * (k:num) + 1 = (x:num) * (4 * (z:num) + (x:num)) [13];
            ~((x:num) * (4 * (z:num) + (x:num)) = 1)
            ==> ((num_divides:num->num->bool) (x:num)
                 ((x:num) * (4 * (z:num) + (x:num)))
                 ==> (x:num) = 1 \/
                     (x:num) = (x:num) * (4 * (z:num) + (x:num)))
            ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [14]
            proof
              assume ~((x:num) * (4 * (z:num) + (x:num)) = 1) [15];
              ~(1 * (4 * (z:num) + 1) = 1)
              ==> 4 * (k:num) + 1 = 1 * (4 * (z:num) + 1)
              ==> (zag:num#num#num->num#num#num) (1,1,(z:num)) =
                  1,1,(z:num)
              ==> 1,1,(k:num) = 1,1,(z:num) [16]
              proof
                assume ~(1 * (4 * (z:num) + 1) = 1) [17];
                assume 4 * (k:num) + 1 = 1 * (4 * (z:num) + 1) [18];
                assume (zag:num#num#num->num#num#num) (1,1,(z:num)) =
                       1,1,(z:num) [19];
                4 * (k:num) + 1 = 4 * (z:num) + 1 ==> (k:num) = (z:num) [20]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),3,19,17;
                4 * (k:num) + 1 = 1 * (4 * (z:num) + 1)
                ==> 1,1,(k:num) = 1,1,(z:num) [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; PAIR_EQ]),3,19,17,20;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "4 * k + 1 = 1 * (4 * z + 1)")),3,19,18,17,21;
              (x:num) = 0 ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [22]
              proof
                assume (x:num) = 0 [23];
                4 * (k:num) + 1 = (x:num) * (4 * (z:num) + (x:num))
                ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [24]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_EQ_0; ARITH_EQ]),3,10,15,23;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "4 * k + 1 = x * (4 * z + x)")),3,10,13,15,23,24;
              4 * (z:num) + (x:num) = 1
              ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [25]
              proof
                assume 4 * (z:num) + (x:num) = 1 [26];
                (z:num) = 0
                ==> 4 * (z:num) + (x:num) = 1
                ==> 1 = (x:num) /\ 1 = (x:num) /\ (k:num) = (z:num) [27]
                proof
                  assume (z:num) = 0 [28];
                  (x:num) = 1
                  ==> 4 * (k:num) + 1 = (x:num) * (x:num)
                  ==> (x:num) = 1
                  ==> 1 = (x:num) /\ 1 = (x:num) /\ (k:num) = 0 [29]
                  proof
                    assume (x:num) = 1 [30];
                    4 * (k:num) + 1 = 1 ==> (k:num) = 0 [31]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),3,10,15,28,30;
                    4 * (k:num) + 1 = 1 * 1 ==> (k:num) = 0 [32]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES]),3,10,15,28,30,31;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,10,15,28,30,32;
                  ~((x:num) = 1)
                  ==> 4 * (k:num) + 1 = (x:num) * (x:num)
                  ==> (x:num) = 1
                  ==> 1 = (x:num) /\ 1 = (x:num) /\ (k:num) = 0 [33]
                  proof
                    assume ~((x:num) = 1) [34];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,10,15,28,34;
                  4 * (k:num) + 1 = (x:num) * (x:num)
                  ==> (x:num) = 1
                  ==> 1 = (x:num) /\ 1 = (x:num) /\ (k:num) = 0 [35]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x = 1")),3,10,15,28,29,33;
                  4 * (k:num) + 1 = (x:num) * (4 * (z:num) + (x:num))
                  ==> 4 * (z:num) + (x:num) = 1
                  ==> 1 = (x:num) /\ 1 = (x:num) /\ (k:num) = (z:num) [36]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),3,10,15,28,35;
                  4 * (z:num) + (x:num) = 1
                  ==> 1 = (x:num) /\ 1 = (x:num) /\ (k:num) = (z:num) [37]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "4 * k + 1 = x * (4 * z + x)")),3,10,13,15,28,36;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),3,10,13,15,28,37;
                ~((z:num) = 0)
                ==> 4 * (z:num) + (x:num) = 1
                ==> 1 = (x:num) /\ 1 = (x:num) /\ (k:num) = (z:num) [38]
                proof
                  assume ~((z:num) = 0) [39];
                  ~((z:num) = 0)
                  ==> 4 * (z:num) + (x:num) = 1
                  ==> 1 = (x:num) /\ 1 = (x:num) /\ (k:num) = (z:num) [40]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),3,10,13,15;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(z = 0)")),3,10,13,15,39,40;
                4 * (z:num) + (x:num) = 1
                ==> 1 = (x:num) /\ 1 = (x:num) /\ (k:num) = (z:num) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z = 0")),3,10,13,15,27,38;
                4 * (z:num) + (x:num) = 1
                ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ]),3,10,13,15,41;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "4 * z + x = 1")),3,10,13,15,26,42;
              (x:num) = 0 \/ 4 * (z:num) + (x:num) = 1
              ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (STRIP_TAC),3,10,13,15,22,25;
              (x:num) * (4 * (z:num) + (x:num)) = (x:num) * 1
              ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [EQ_MULT_LCANCEL]),3,10,13,15,43;
              (x:num) = (x:num) * (4 * (z:num) + (x:num))
              ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "(a = a * b) = (a * b = a * 1)")]),3,10,13,15,44;
              (x:num) = 1 \/
              (x:num) = (x:num) * (4 * (z:num) + (x:num))
              ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC)),3,10,13,15,16,45;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [DIVIDES_RMUL; DIVIDES_REFL]),3,10,13,15,46;
            ~((x:num) * (4 * (z:num) + (x:num)) = 1) /\
            (!(x':num).
                 (num_divides:num->num->bool) (x':num)
                 ((x:num) * (4 * (z:num) + (x:num)))
                 ==> (x':num) = 1 \/
                     (x':num) = (x:num) * (4 * (z:num) + (x:num)))
            ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC (parse_term "x:num"))))),3,10,13,14;
            (prime:num->bool) ((x:num) * (4 * (z:num) + (x:num)))
            ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [prime]),3,10,13,47;
            (prime:num->bool) (p:num)
            ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,10,13,48;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "prime p")),4,3,10,13,49;
          (x:num) * (4 * (z:num) + (x:num)) = 4 * (k:num) + 1
          ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),4,3,10,12;
          (x:num) EXP 2 + 4 * (x:num) * (z:num) = 4 * (k:num) + 1
          ==> 1,1,(k:num) = (x:num),(x:num),(z:num) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [EXP_2; ARITH_RULE (parse_term "x * x + 4 * x * z = x * (4 * z + x)")]),4,3,10,50;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "x EXP 2 + 4 * x * z = 4 * k + 1")),4,3,11,10,51;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST_ALL_TAC (MATCH_MP ZAG_LEMMA))),4,3,8,7,9;
      (x:num) EXP 2 + 4 * (y:num) * (z:num) = 4 * (k:num) + 1 /\
      (zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num)) =
      (x:num),(y:num),(z:num)
      ==> 1,1,(k:num) = (x:num),(y:num),(z:num) [52]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
      (x:num),(y:num),(z:num) IN
      (zset:num->num#num#num->bool) (4 * (k:num) + 1) /\
      (zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num)) =
      (x:num),(y:num),(z:num)
      ==> 1,1,(k:num) = (x:num),(y:num),(z:num) [53]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [zset; IN_TRIPLE]),4,3,52;
      1 + 4 * (k:num) = 4 * (k:num) + 1 /\ (1 + (k:num)) - 1 = (k:num) [54]
        by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,3;
      1 + 4 * 1 * (k:num) = 4 * (k:num) + 1 /\
      (if 1 + (k:num) < 1
       then 1 + 2 * (k:num),(k:num),1 - (1 + (k:num))
       else 1,1,(1 + (k:num)) - 1) =
      1,1,(k:num) [55]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; ARITH_RULE (parse_term "~(1 + k < 1)"); PAIR_EQ]),4,3,54;
      1,1,(k:num) IN (zset:num->num#num#num->bool) (4 * (k:num) + 1) /\
      (zag:num#num#num->num#num#num) (1,1,(k:num)) = 1,1,(k:num) [56]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [zset; zag; IN_TRIPLE; ARITH]),4,3,55;
      1,1,(k:num) = (x:num),(y:num),(z:num)
      ==> (x:num),(y:num),(z:num) IN
          (zset:num->num#num#num->bool) (4 * (k:num) + 1) /\
          (zag:num#num#num->num#num#num) ((x:num),(y:num),(z:num)) =
          (x:num),(y:num),(z:num) [57]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,3,56;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,53,57;
    !(p1:num) (p1':num) (p2:num).
        ((p1:num),(p1':num),(p2:num) IN
         (zset:num->num#num#num->bool) (4 * (k:num) + 1) /\
         (zag:num#num#num->num#num#num) ((p1:num),(p1':num),(p2:num)) =
         (p1:num),(p1':num),(p2:num)) =
        1,1,(k:num) =
        (p1:num),(p1':num),(p2:num) [58] by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:num"; parse_term "y:num"; parse_term "z:num"]),4,3,5;
    !(y:num#num#num).
        ((y:num#num#num) IN
         (zset:num->num#num#num->bool) (4 * (k:num) + 1) /\
         (zag:num#num#num->num#num#num) (y:num#num#num) =
         (y:num#num#num)) =
        1,1,(k:num) =
        (y:num#num#num) [59]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM]),4,3,58;
    ?(t:num#num#num).
        !(y:num#num#num).
            ((y:num#num#num) IN
             (zset:num->num#num#num->bool) (4 * (k:num) + 1) /\
             (zag:num#num#num->num#num#num) (y:num#num#num) =
             (y:num#num#num)) =
            (t:num#num#num) =
            (y:num#num#num) [60]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "1,1,k:num")),4,3,59;
    ?!(t:num#num#num).
        (t:num#num#num) IN
        (zset:num->num#num#num->bool) (4 * (k:num) + 1) /\
        (zag:num#num#num->num#num#num) (t:num#num#num) =
        (t:num#num#num) [61]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_ALT]),4,3,60;
    (FINITE:(num#num#num->bool)->bool)
    ((zset:num->num#num#num->bool) (p:num)) /\
    (involution:(num#num#num->num#num#num)->(num#num#num->bool)->bool)
    (zag:num#num#num->num#num#num)
    ((zset:num->num#num#num->bool) (p:num)) /\
    (involution:(num#num#num->num#num#num)->(num#num#num->bool)->bool)
    (tag:num#num#num->num#num#num)
    ((zset:num->num#num#num->bool) (p:num)) /\
    (?!(t:num#num#num).
         (t:num#num#num) IN (zset:num->num#num#num->bool) (p:num) /\
         (zag:num#num#num->num#num#num) (t:num#num#num) =
         (t:num#num#num)) [62]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ZAG_INVOLUTION; TAG_INVOLUTION; ZSET_FINITE]),4,3,61;
    ?(f:num#num#num->num#num#num).
        (FINITE:(num#num#num->bool)->bool)
        ((zset:num->num#num#num->bool) (p:num)) /\
        (involution:(num#num#num->num#num#num)->(num#num#num->bool)->bool)
        (f:num#num#num->num#num#num)
        ((zset:num->num#num#num->bool) (p:num)) /\
        (involution:(num#num#num->num#num#num)->(num#num#num->bool)->bool)
        (tag:num#num#num->num#num#num)
        ((zset:num->num#num#num->bool) (p:num)) /\
        (?!(t:num#num#num).
             (t:num#num#num) IN (zset:num->num#num#num->bool) (p:num) /\
             (f:num#num#num->num#num#num) (t:num#num#num) =
             (t:num#num#num)) [63]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "zag")),4,3,62;
    ?(t:num#num#num).
        (t:num#num#num) IN (zset:num->num#num#num->bool) (p:num) /\
        (tag:num#num#num->num#num#num) (t:num#num#num) =
        (t:num#num#num) [64]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INVOLUTION_FIX_FIX),4,3,63;
    !(p1:num) (p1':num) (p2:num).
        (p1:num) * (p1:num) + 4 * (p1':num) * (p2:num) = (p:num) /\
        (p2:num) = (p1':num) /\
        (p1':num) = (p2:num)
        ==> (?(x:num) (y:num).
                 4 * (k:num) + 1 =
                 (x:num) * (x:num) + (y:num) * (y:num)) [65]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "4 * x * y = (2 * x) * (2 * y)")]),4,3;
    !(p1:num) (p1':num) (p2:num).
        (p1:num),(p1':num),(p2:num) IN
        (zset:num->num#num#num->bool) (p:num) /\
        (p2:num) = (p1':num) /\
        (p1':num) = (p2:num)
        ==> (?(x:num) (y:num).
                 4 * (k:num) + 1 = (x:num) EXP 2 + (y:num) EXP 2) [66]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [zset; IN_TRIPLE; EXP_2]),4,3,65;
    (?(t:num#num#num).
         (t:num#num#num) IN (zset:num->num#num#num->bool) (p:num) /\
         (tag:num#num#num->num#num#num) (t:num#num#num) =
         (t:num#num#num))
    ==> (?(x:num) (y:num).
             4 * (k:num) + 1 = (x:num) EXP 2 + (y:num) EXP 2) [67]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM; tag; PAIR_EQ]),4,3,66;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?t. t IN zset(p) /\\ (tag(t) = t)") MP_TAC),4,3,64,67;
  !(p:num) (k:num).
      (prime:num->bool) (p:num) /\ (p:num) = 4 * (k:num) + 1
      ==> (?(x:num) (y:num).
               4 * (k:num) + 1 = (x:num) EXP 2 + (y:num) EXP 2) [68]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),68;
|miz}));;

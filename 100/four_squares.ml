(* ========================================================================= *)
(* Theorems about representations as sums of 2 and 4 squares.                *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Library/analysis.ml";; (*** only for REAL_ARCH_LEAST! ***)

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Definition of involution and various basic lemmas.                        *)
(* ------------------------------------------------------------------------- *)

let involution = new_definition
  `involution f s = !x. x IN s ==> f(x) IN s /\ (f(f(x)) = x)`;;

let INVOLUTION_IMAGE = Miz3_inline.prove
 (`!f s. involution f s ==> (IMAGE f s = s)`,
  ("@binding:100/four_squares.ml:17:4:INVOLUTION_IMAGE:0", {miz|!(f:?183482->?183482) (s:?183482->bool). ((involution:(?183482->?183482)->(?183482->bool)->bool)
(f:?183482->?183482)
(s:?183482->bool)
==> (IMAGE:(?183482->?183482)->(?183482->bool)->?183482->bool)
    (f:?183482->?183482)
    (s:?183482->bool) =
    (s:?183482->bool)) by (REWRITE_TAC [involution; EXTENSION; IN_IMAGE] THEN MESON_TAC []);
|miz}));;

let INVOLUTION_DELETE = Miz3_inline.prove
 (`involution f s /\ a IN s /\ (f a = a) ==> involution f (s DELETE a)`,
  ("@binding:100/four_squares.ml:21:4:INVOLUTION_DELETE:0", {miz|parameter f be ?183510->?183510;
parameter s be ?183510->bool;
parameter a be ?183510;
(involution:(?183510->?183510)->(?183510->bool)->bool)
(f:?183510->?183510)
(s:?183510->bool) /\
(a:?183510) IN (s:?183510->bool) /\
(f:?183510->?183510) (a:?183510) = (a:?183510)
==> (involution:(?183510->?183510)->(?183510->bool)->bool)
    (f:?183510->?183510)
    ((s:?183510->bool) DELETE (a:?183510)) by (REWRITE_TAC [involution; IN_DELETE] THEN MESON_TAC []);
|miz}));;

let INVOLUTION_STEPDOWN = Miz3_inline.prove
 (`involution f s /\ a IN s ==> involution f (s DIFF {a, (f a)})`,
  ("@binding:100/four_squares.ml:25:4:INVOLUTION_STEPDOWN:0", {miz|parameter s be ?183537->bool;
parameter f be ?183537->?183537;
parameter a be ?183537;
(involution:(?183537->?183537)->(?183537->bool)->bool)
(f:?183537->?183537)
(s:?183537->bool) /\
(a:?183537) IN (s:?183537->bool)
==> (involution:(?183537->?183537)->(?183537->bool)->bool)
    (f:?183537->?183537)
    ((s:?183537->bool) DIFF
     {(a:?183537), (f:?183537->?183537) (a:?183537)}) by (REWRITE_TAC [involution; IN_DIFF; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC []);
|miz}));;

let INVOLUTION_NOFIXES = Miz3_inline.prove
 (`involution f s ==> involution f {x | x IN s /\ ~(f x = x)}`,
  ("@binding:100/four_squares.ml:29:4:INVOLUTION_NOFIXES:0", {miz|parameter s be ?183565->bool;
parameter f be ?183565->?183565;
(involution:(?183565->?183565)->(?183565->bool)->bool)
(f:?183565->?183565)
(s:?183565->bool)
==> (involution:(?183565->?183565)->(?183565->bool)->bool)
    (f:?183565->?183565)
    {(x:?183565) | (x:?183565) IN (s:?183565->bool) /\
                   ~((f:?183565->?183565) (x:?183565) = (x:?183565))} by (REWRITE_TAC [involution; IN_ELIM_THM] THEN MESON_TAC []);
|miz}));;

let INVOLUTION_SUBSET = Miz3_inline.prove
 (`!f s t. involution f s /\ (!x. x IN t ==> f(x) IN t) /\ t SUBSET s
           ==> involution f t`,
  ("@binding:100/four_squares.ml:33:4:INVOLUTION_SUBSET:0", {miz|!(f:?183601->?183601) (s:?183601->bool) (t:?183601->bool). ((involution:(?183601->?183601)->(?183601->bool)->bool)
(f:?183601->?183601)
(s:?183601->bool) /\
(forall (x:?183601).
     (x:?183601) IN (t:?183601->bool)
     ==> (f:?183601->?183601) (x:?183601) IN (t:?183601->bool)) /\
(t:?183601->bool) SUBSET (s:?183601->bool)
==> (involution:(?183601->?183601)->(?183601->bool)->bool)
    (f:?183601->?183601)
    (t:?183601->bool)) by (REWRITE_TAC [involution; SUBSET] THEN MESON_TAC []);
|miz}));;

let INVOLUTION_EVEN = Miz3_inline.prove
 (`!s. FINITE(s) /\ involution f s /\ (!x:A. x IN s ==> ~(f x = x))
       ==> EVEN(CARD s)`,
  ("@binding:100/four_squares.ml:38:4:INVOLUTION_EVEN:0", {miz|parameter f be A->A;
!(s:A->bool). (FINITE s /\ involution f s /\ (forall x. x IN s ==> ~(f x = x))
==> EVEN (CARD s)) by (REWRITE_TAC [involution] THEN MESON_TAC [INVOLUTION_EVEN_NOFIXPOINTS]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* So an involution with exactly one fixpoint has odd card domain.           *)
(* ------------------------------------------------------------------------- *)

let INVOLUTION_FIX_ODD = Miz3_inline.prove
 (`FINITE(s) /\ involution f s /\ (?!a:A. a IN s /\ (f a = a))
   ==> ODD(CARD s)`,
  ("@binding:100/four_squares.ml:47:4:INVOLUTION_FIX_ODD:0", {miz|parameter f be A->A;
parameter s be A->bool;
FINITE s /\ involution f s /\ (existsunique a. a IN s /\ f a = a)
==> ODD (CARD s)
proof
  FINITE s /\
  involution f s /\
  (exists a. a IN s /\ f a = a) /\
  (forall x y. (x IN s /\ f x = x) /\ y IN s /\ f y = y ==> x = y)
  ==> ODD (CARD s) [sufficient]
  proof
    now [sufficient2]
      let a be A;
      assume FINITE s [hyp];
      assume involution f s [hyp2];
      assume a IN s [hyp3];
      assume f a = a [hyp4];
      assume forall x y. (x IN s /\ f x = x) /\ y IN s /\ f y = y ==> x = y [hyp5];
      thus ODD (CARD s)
      proof
        s = a INSERT (s DELETE a) [first] by (REWRITE_TAC [EXTENSION; IN_INSERT; IN_DELETE] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5;
        ODD (CARD (a INSERT (s DELETE a))) [second]
        proof
          EVEN (CARD (s DELETE a)) [sufficient3]
          proof
            FINITE (s DELETE a) /\
            involution f (s DELETE a) /\
            (forall x. x IN s DELETE a ==> ~(f x = x)) [sufficient4] by (ASM_SIMP_TAC [INVOLUTION_DELETE; FINITE_DELETE; IN_DELETE] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5;
          qed by MATCH_MP_TAC INVOLUTION_EVEN, sufficient4;
        qed by ASM_SIMP_TAC [CARD_CLAUSES; FINITE_DELETE; IN_DELETE; ODD; NOT_ODD], hyp, hyp2, hyp3, hyp4, hyp5, sufficient3;
      qed by SUBGOAL_THEN (parse_term "s = (a:A) INSERT (s DELETE a)") SUBST1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, first, second;
    end;
  qed by STRIP_TAC, sufficient2;
qed by REWRITE_TAC [EXISTS_UNIQUE_DEF], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And an involution on a set of odd finite card must have a fixpoint.       *)
(* ------------------------------------------------------------------------- *)

let INVOLUTION_ODD = Miz3_inline.prove
 (`!n s. FINITE(s) /\ involution f s /\ ODD(CARD s)
         ==> ?a. a IN s /\ (f a = a)`,
  ("@binding:100/four_squares.ml:63:4:INVOLUTION_ODD:0", {miz|parameter f be ?183713->?183713;
!(n:?183685) (s:?183713->bool). ((FINITE:(?183713->bool)->bool) (s:?183713->bool) /\
(involution:(?183713->?183713)->(?183713->bool)->bool)
(f:?183713->?183713)
(s:?183713->bool) /\
ODD ((CARD:(?183713->bool)->num) (s:?183713->bool))
==> (exists (a:?183713).
         (a:?183713) IN (s:?183713->bool) /\
         (f:?183713->?183713) (a:?183713) = (a:?183713))) by (REWRITE_TAC [GSYM NOT_EVEN] THEN MESON_TAC [INVOLUTION_EVEN]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Consequently, if one involution has a unique fixpoint, other has one.     *)
(* ------------------------------------------------------------------------- *)

let INVOLUTION_FIX_FIX = Miz3_inline.prove
 (`!f g s. FINITE(s) /\ involution f s /\ involution g s /\
           (?!x. x IN s /\ (f x = x)) ==> ?x. x IN s /\ (g x = x)`,
  ("@binding:100/four_squares.ml:72:4:INVOLUTION_FIX_FIX:0", {miz|!(f:?183768->?183768) (g:?183768->?183768) (s:?183768->bool). ((FINITE:(?183768->bool)->bool) (s:?183768->bool) /\
(involution:(?183768->?183768)->(?183768->bool)->bool)
(f:?183768->?183768)
(s:?183768->bool) /\
(involution:(?183768->?183768)->(?183768->bool)->bool)
(g:?183768->?183768)
(s:?183768->bool) /\
(existsunique (x:?183768).
     (x:?183768) IN (s:?183768->bool) /\
     (f:?183768->?183768) (x:?183768) = (x:?183768))
==> (exists (x:?183768).
         (x:?183768) IN (s:?183768->bool) /\
         (g:?183768->?183768) (x:?183768) = (x:?183768)))
proof
  let f g be ?183768->?183768;
  let s be ?183768->bool;
  assume (FINITE:(?183768->bool)->bool) (s:?183768->bool) /\
  (involution:(?183768->?183768)->(?183768->bool)->bool)
  (f:?183768->?183768)
  (s:?183768->bool) /\
  (involution:(?183768->?183768)->(?183768->bool)->bool)
  (g:?183768->?183768)
  (s:?183768->bool) /\
  (existsunique (x:?183768).
       (x:?183768) IN (s:?183768->bool) /\
       (f:?183768->?183768) (x:?183768) = (x:?183768)) [hyp];
  (FINITE:(?183768->bool)->bool) (s:?183768->bool) [part] by MESON_TAC, hyp;
  (involution:(?183768->?183768)->(?183768->bool)->bool)
  (f:?183768->?183768)
  (s:?183768->bool) [part2] by MESON_TAC, hyp;
  (involution:(?183768->?183768)->(?183768->bool)->bool)
  (g:?183768->?183768)
  (s:?183768->bool) [part3] by MESON_TAC, hyp;
  existsunique (x:?183768).
      (x:?183768) IN (s:?183768->bool) /\
      (f:?183768->?183768) (x:?183768) = (x:?183768) [part4] by MESON_TAC, hyp;
  (FINITE:(?183768->bool)->bool) (s:?183768->bool) /\
  (involution:(?183768->?183768)->(?183768->bool)->bool)
  (g:?183768->?183768)
  (s:?183768->bool) /\
  ODD ((CARD:(?183768->bool)->num) (s:?183768->bool)) [sufficient]
  proof
    ODD ((CARD:(?183768->bool)->num) (s:?183768->bool)) [sufficient2]
    proof
      (FINITE:(?183768->bool)->bool) (s:?183768->bool) /\
      (involution:(?183768->?183768)->(?183768->bool)->bool)
      (f:?183768->?183768)
      (s:?183768->bool) /\
      (existsunique (a:?183768).
           (a:?183768) IN (s:?183768->bool) /\
           (f:?183768->?183768) (a:?183768) = (a:?183768)) [sufficient3] by ASM_REWRITE_TAC [], part, part2, part3, part4;
    qed by MATCH_MP_TAC INVOLUTION_FIX_ODD, sufficient3;
  qed by ASM_REWRITE_TAC [], part, part2, part3, part4, sufficient2;
qed by MATCH_MP_TAC INVOLUTION_ODD, sufficient;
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
  ("@binding:100/four_squares.ml:95:4:ZAG_INVOLUTION_GENERAL:0", {miz|parameter x y z be num;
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
          (z:num) [6] from ARITH_TAC;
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
          (z:num) [11] from ARITH_TAC;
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
          (y:num) [16] from ARITH_TAC;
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
          (z:num) [24] from ARITH_TAC;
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
          (z:num) [29] from ARITH_TAC;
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
          (y:num) = (z:num) [34] from ARITH_TAC;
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
          (z:num) [42] from ARITH_TAC;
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
          (z:num) [47] from ARITH_TAC;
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
          ((x:num) + (z:num)) - (y:num) = (z:num) [52] from ARITH_TAC;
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
  ("@binding:100/four_squares.ml:102:4:IN_TRIPLE:0", {miz|parameter P be ?184017->?184016->?184015->bool;
parameter a be ?184017;
parameter b be ?184016;
parameter c be ?184015;
(a:?184017),(b:?184016),(c:?184015) IN
{(x:?184017),(y:?184016),(z:?184015) | (P:?184017->?184016->?184015->bool)
                                       (x:?184017)
                                       (y:?184016)
                                       (z:?184015)} <=>
(P:?184017->?184016->?184015->bool) (a:?184017) (b:?184016) (c:?184015) by (REWRITE_TAC [IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC []);
|miz}));;

let PRIME_SQUARE = Miz3_inline.prove
 (`!n. ~prime(n * n)`,
  ("@binding:100/four_squares.ml:106:4:PRIME_SQUARE:0", {miz|!(n:num). (~prime (n * n))
proof
  let n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [PRIME_0; MULT_CLAUSES], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    n * n = 1 \/ (exists x. ~(x divides n * n ==> x = 1 \/ x = n * n)) [sufficient]
    proof
      cases;
      suppose n = 1 [case_hyp3];
      qed by ASM_REWRITE_TAC [ARITH], case_hyp2, case_hyp3;
      suppose ~(n = 1) [case_hyp4];
        exists x. ~(x divides n * n ==> x = 1 \/ x = n * n) [sufficient2]
        proof
          take n;
          ~(n = n * n) [sufficient3] by (GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV)
            [ARITH_RULE (parse_term "n = n * 1")] THEN ASM_SIMP_TAC [EQ_MULT_LCANCEL]), case_hyp2, case_hyp4;
        qed by ASM_SIMP_TAC [DIVIDES_LMUL; DIVIDES_REFL], case_hyp2, case_hyp4, sufficient3;
      qed by DISJ2_TAC, case_hyp2, case_hyp4, sufficient2;
    end;
  qed by REWRITE_TAC [prime; NOT_FORALL_THM; DE_MORGAN_THM], sufficient;
end;
|miz}));;

let PRIME_4X = Miz3_inline.prove
 (`!n. ~prime(4 * n)`,
  ("@binding:100/four_squares.ml:117:4:PRIME_4X:0", {miz|!(n:num). ~(prime:num->bool) (4 * (n:num)) [1]
proof
  let n be num;
  (n:num) = 0 ==> ~(2 = 2 * 2 * (n:num)) [2]
  proof
    assume (n:num) = 0 [3];
    (n:num) = 0 ==> ~(2 = 2 * 2 * (n:num)) [4] from ARITH_TAC;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,4;
  ~((n:num) = 0) ==> ~(2 = 2 * 2 * (n:num)) [5]
  proof
    assume ~((n:num) = 0) [6];
    ~((n:num) = 0) ==> ~(2 = 2 * 2 * (n:num)) [7] from ARITH_TAC;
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
  ("@binding:100/four_squares.ml:125:4:PRIME_XYZ_NONZERO:0", {miz|parameter x y z be num;
(prime:num->bool) ((x:num) EXP 2 + 4 * (y:num) * (z:num))
==> 0 < (x:num) /\ 0 < (y:num) /\ 0 < (z:num) [1]
proof
  ~(prime:num->bool) (0 EXP 2 + 4 * (y:num) * (z:num)) [2]
    by REWRITE_TAC [EXP_2; MULT_CLAUSES; ADD_CLAUSES; PRIME_SQUARE; PRIME_4X];
  ~(prime:num->bool) ((x:num) EXP 2 + 4 * 0 * (z:num)) [3]
    from REWRITE_TAC [EXP_2; MULT_CLAUSES; ADD_CLAUSES; PRIME_SQUARE; PRIME_4X];
  ~(prime:num->bool) ((x:num) EXP 2 + 4 * (y:num) * 0) [4]
    from REWRITE_TAC [EXP_2; MULT_CLAUSES; ADD_CLAUSES; PRIME_SQUARE; PRIME_4X];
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
  ("@binding:100/four_squares.ml:132:4:ZAG_INVOLUTION:0", {miz|!(p:num).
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
  ("@binding:100/four_squares.ml:147:4:TAG_INVOLUTION:0", {miz|!(a:num). (involution tag (zset a))
proof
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
                      ((((,) :num->num->num#num) (y :num)) (z :num)))))))))))))))))))))) [sufficient] by (REWRITE_TAC [IN_TRIPLE] THEN REWRITE_TAC [MULT_AC]);
qed by REWRITE_TAC [involution; tag; zset; FORALL_PAIR_THM], sufficient;
|miz}));;

let ZAG_LEMMA = Miz3_inline.prove
 (`(zag(x,y,z) = (x,y,z)) ==> (y = x)`,
  ("@binding:100/four_squares.ml:152:4:ZAG_LEMMA:0", {miz|parameter z y x be num;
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
    ==> (y:num) = (x:num) [4] from ARITH_TAC;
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
    ==> (y:num) = (x:num) [8] from ARITH_TAC;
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
    ==> (z:num) = (x:num) [12] from ARITH_TAC;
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
  ("@binding:100/four_squares.ml:158:4:ZSET_BOUND:0", {miz|parameter x y z p be num;
0 < y /\ 0 < z /\ x EXP 2 + 4 * y * z = p
==> x <= p /\ y <= p /\ z <= p
proof
  assume 0 < y /\ 0 < z /\ x EXP 2 + 4 * y * z = p [hyp];
  0 < y [part] by MESON_TAC, hyp;
  0 < z [part2] by MESON_TAC, hyp;
  x EXP 2 + 4 * y * z = p [part3] by MESON_TAC, hyp;
  x <= x EXP 2 + 4 * y * z /\
  y <= x EXP 2 + 4 * y * z /\
  z <= x EXP 2 + 4 * y * z [sufficient]
  proof
    thus x <= x EXP 2 + 4 * y * z by MESON_TAC
      [EXP_2; LE_SQUARE_REFL; ARITH_RULE (parse_term "(a <= b ==> a <= b + c)")], part, part2;
    thus y <= x EXP 2 + 4 * y * z /\ z <= x EXP 2 + 4 * y * z
    proof
      thus y <= x EXP 2 + 4 * y * z
      proof
        y <= 4 * y * z [sufficient4]
        proof
          y <= 4 * z * y [sufficient5]
          proof
            1 * y <= (4 * z) * y [sufficient6] by (ASM_REWRITE_TAC [LE_MULT_RCANCEL] THEN ASM_SIMP_TAC [ARITH_RULE (parse_term "0 < a ==> 1 <= 4 * a")]), part, part2;
          qed by REWRITE_TAC
            [ARITH_RULE (parse_term "y <= 4 * a * y <=> 1 * y <= (4 * a) * y")], part, part2, sufficient6;
        qed by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [MULT_SYM], part, part2, sufficient5;
      qed by MATCH_MP_TAC (ARITH_RULE (parse_term "y <= z ==> y <= x + z")), sufficient4;
      thus z <= x EXP 2 + 4 * y * z
      proof
        z <= 4 * y * z [sufficient2]
        proof
          1 * z <= (4 * y) * z [sufficient3] by (ASM_REWRITE_TAC [LE_MULT_RCANCEL] THEN ASM_SIMP_TAC [ARITH_RULE (parse_term "0 < a ==> 1 <= 4 * a")]), part, part2;
        qed by REWRITE_TAC
          [ARITH_RULE (parse_term "y <= 4 * a * y <=> 1 * y <= (4 * a) * y")], part, part2, sufficient3;
      qed by MATCH_MP_TAC (ARITH_RULE (parse_term "y <= z ==> y <= x + z")), sufficient2;
    end;
  end;
qed by FIRST_X_ASSUM ((o) SUBST1_TAC SYM), part, part2, part3, sufficient;
|miz}));;

let ZSET_FINITE = Miz3_inline.prove
 (`!p. prime(p) ==> FINITE(zset p)`,
  ("@binding:100/four_squares.ml:170:4:ZSET_FINITE:0", {miz|!(p:num). (prime p ==> FINITE (zset p))
proof
  let p be num;
  assume prime p [hyp];
  FINITE {m | m < p + 1} ==> FINITE (zset p) [sufficient]
  proof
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
                               ((((SETSPEC :num->bool->num->bool) (v :num))
                                 ((((<) :num->num->bool) (m :num))
                                  ((((+) :num->num->num) (p :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (m :num)))))))))
                        ((((,) :num->num->num#num) (x :num)) (y :num))))))))))))
              ((((,) :num->num#num->num#num#num) (x :num)) (y :num#num)))))))))))
     ((FINITE :(num#num#num->bool)->bool)
      ((zset :num->num#num#num->bool) (p :num)))) [sufficient2]
    proof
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
              ((((,) :num->num#num->num#num#num) (x :num)) (y :num#num)))))))))) [sufficient3]
      proof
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
                    ((((*) :num->num->num) (p1' :num)) (p2 :num))))) (p :num)))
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
                        (y :num#num))))))))))))))))) [sufficient4]
        proof
          now [sufficient5]
            let x y z be num;
            thus ((((==>) :bool->bool->bool)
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
                     ((((,) :num->num#num->num#num#num) (x :num)) (y :num#num)))))))))))
            proof
              x EXP 2 + 4 * y * z = p
              ==> (exists x' p1 p2.
                       (x' < p + 1 /\
                        (exists x y. (x < p + 1 /\ y < p + 1) /\ p1 = x /\ p2 = y)) /\
                       x = x' /\
                       y = p1 /\
                       z = p2) [sufficient6]
              proof
                x EXP 2 + 4 * y * z = p
                ==> (exists x' p1 p2.
                         (x' <= p /\
                          (exists x y. (x <= p /\ y <= p) /\ p1 = x /\ p2 = y)) /\
                         x = x' /\
                         y = p1 /\
                         z = p2) [sufficient7]
                proof
                  assume x EXP 2 + 4 * y * z = p [hyp2];
                  (x <= p /\ (exists x y'. (x <= p /\ y' <= p) /\ y = x /\ z = y')) /\
                  x = x /\
                  y = y /\
                  z = z [sufficient8]
                  proof
                    x <= p /\ (exists x y'. (x <= p /\ y' <= p) /\ y = x /\ z = y') [sufficient9]
                    proof
                      exists x' y'. x <= p /\ (x' <= p /\ y' <= p) /\ y = x' /\ z = y' [sufficient10]
                      proof
                        x <= p /\ (y <= p /\ z <= p) /\ y = y /\ z = z [sufficient11] by (REWRITE_TAC [] THEN ASM_MESON_TAC [ZSET_BOUND; PRIME_XYZ_NONZERO]), hyp, hyp2;
                      qed by MAP_EVERY EXISTS_TAC [parse_term "y:num"; parse_term "z:num"], hyp, hyp2, sufficient11;
                    qed by REWRITE_TAC [RIGHT_AND_EXISTS_THM], sufficient10;
                  qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient9;
                qed by MAP_EVERY EXISTS_TAC
                  [parse_term "x:num"; parse_term "y:num"; parse_term "z:num"], hyp, hyp2, sufficient8;
              qed by REWRITE_TAC [ARITH_RULE (parse_term "x < p + 1 <=> x <= p"); PAIR_EQ], sufficient7;
            qed by REWRITE_TAC [IN_ELIM_THM; EXISTS_PAIR_THM; PAIR_EQ], sufficient6;
          end;
        qed by MAP_EVERY X_GEN_TAC
          [parse_term "x:num"; parse_term "y:num"; parse_term "z:num"], hyp, sufficient5;
      qed by REWRITE_TAC [zset; SUBSET; FORALL_PAIR_THM; IN_TRIPLE], sufficient4;
    qed by MATCH_MP_TAC
      (REWRITE_RULE [TAUT (parse_term "a /\\ b ==> c <=> b ==> a ==> c")]
         FINITE_SUBSET), hyp, sufficient3;
  qed by DISCH_THEN
    (fun th -> MP_TAC (funpow 2 ((o) (MATCH_MP FINITE_PRODUCT) (CONJ th)) th)), hyp, sufficient2;
qed by MP_TAC (SPEC (parse_term "p + 1") FINITE_NUMSEG_LT), hyp, sufficient;
|miz}));;

let SUM_OF_TWO_SQUARES = Miz3_inline.prove
 (`!p k. prime(p) /\ (p = 4 * k + 1) ==> ?x y. p = x EXP 2 + y EXP 2`,
  ("@binding:100/four_squares.ml:187:4:SUM_OF_TWO_SQUARES:0", {miz|!(p:num) (k:num).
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

(* ------------------------------------------------------------------------- *)
(* General pigeonhole lemma.                                                 *)
(* ------------------------------------------------------------------------- *)

let PIGEONHOLE_LEMMA = Miz3_inline.prove
 (`!f:A->B g s t.
        FINITE(s) /\ FINITE(t) /\
        (!x. x IN s ==> f(x) IN t) /\
        (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)) /\
        (!x. x IN s ==> g(x) IN t) /\
        (!x y. x IN s /\ y IN s /\ (g x = g y) ==> (x = y)) /\
        CARD(t) < 2 * CARD(s)
        ==> ?x y. x IN s /\ y IN s /\ (f x = g y)`,
  ("@binding:100/four_squares.ml:232:4:PIGEONHOLE_LEMMA:0", {miz|!(f:A->B) (g:A->B) (s:A->bool) (t:B->bool). (FINITE s /\
FINITE t /\
(forall x. x IN s ==> f x IN t) /\
(forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
(forall x. x IN s ==> g x IN t) /\
(forall x y. x IN s /\ y IN s /\ g x = g y ==> x = y) /\
CARD t < 2 * CARD s
==> (exists x y. x IN s /\ y IN s /\ f x = g y))
proof
  let f g be A->B;
  let s be A->bool;
  let t be B->bool;
  assume FINITE s /\
  FINITE t /\
  (forall x. x IN s ==> f x IN t) /\
  (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
  (forall x. x IN s ==> g x IN t) /\
  (forall x y. x IN s /\ y IN s /\ g x = g y ==> x = y) /\
  CARD t < 2 * CARD s [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  FINITE t [part2] by MESON_TAC, hyp;
  forall x. x IN s ==> f x IN t [part3] by MESON_TAC, hyp;
  forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y [part4] by MESON_TAC, hyp;
  forall x. x IN s ==> g x IN t [part5] by MESON_TAC, hyp;
  forall x y. x IN s /\ y IN s /\ g x = g y ==> x = y [part6] by MESON_TAC, hyp;
  CARD t < 2 * CARD s [part7] by MESON_TAC, hyp;
  (FINITE (IMAGE f s) /\
   FINITE (IMAGE g s) /\
   IMAGE f s INTER IMAGE g s = {}
   ==> CARD (IMAGE f s UNION IMAGE g s) =
       CARD (IMAGE f s) + CARD (IMAGE g s))
  ==> (exists x y. x IN s /\ y IN s /\ f x = g y) [sufficient]
  proof
    CARD (IMAGE f s) = CARD s /\ CARD (IMAGE g s) = CARD s [first] by ASM_MESON_TAC [CARD_IMAGE_INJ], part, part2, part3, part4, part5, part6, part7;
    now [second]
      assume CARD (IMAGE f s) = CARD s [hyp2];
      assume CARD (IMAGE g s) = CARD s [hyp3];
      thus (FINITE (IMAGE f s) /\
       FINITE (IMAGE g s) /\
       IMAGE f s INTER IMAGE g s = {}
       ==> CARD (IMAGE f s UNION IMAGE g s) =
           CARD (IMAGE f s) + CARD (IMAGE g s))
      ==> (exists x y. x IN s /\ y IN s /\ f x = g y)
      proof
        (IMAGE f s INTER IMAGE g s = {}
         ==> CARD (IMAGE f s UNION IMAGE g s) = CARD s + CARD s)
        ==> (exists x y. x IN s /\ y IN s /\ f x = g y) [sufficient2]
        proof
          (~(IMAGE f s INTER IMAGE g s = {})
           ==> (exists x y. x IN s /\ y IN s /\ f x = g y)) /\
          ~(CARD (IMAGE f s UNION IMAGE g s) = CARD s + CARD s) [sufficient3]
          proof
            thus ~(IMAGE f s INTER IMAGE g s = {})
            ==> (exists x y. x IN s /\ y IN s /\ f x = g y) by (REWRITE_TAC [EXTENSION; IN_INSERT; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN MESON_TAC []), part, part2, part3, part4, part5, part6, part7, hyp2, hyp3;
            thus ~(CARD (IMAGE f s UNION IMAGE g s) = CARD s + CARD s)
            proof
              exists t. t < 2 * CARD s /\ CARD (IMAGE f s UNION IMAGE g s) <= t [sufficient4]
              proof
                take CARD t;
                CARD (IMAGE f s UNION IMAGE g s) <= CARD t [sufficient5]
                proof
                  IMAGE f s UNION IMAGE g s SUBSET t /\ FINITE t [sufficient6] by (REWRITE_TAC [SUBSET; IN_UNION; IN_IMAGE] THEN ASM_MESON_TAC []), part, part2, part3, part4, part5, part6, part7, hyp2, hyp3;
                qed by MATCH_MP_TAC CARD_SUBSET, sufficient6;
              qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, hyp2, hyp3, sufficient5;
            qed by MATCH_MP_TAC
              (ARITH_RULE (parse_term "!t. t < 2 * s /\\ p <= t ==> ~(p = s + s)")), part, part2, part3, part4, part5, part6, part7, hyp2, hyp3, sufficient4;
          end;
        qed by MATCH_MP_TAC (TAUT (parse_term "(~a ==> c) /\\ ~b ==> (a ==> b) ==> c")), sufficient3;
      qed by ASM_SIMP_TAC [FINITE_IMAGE], part, part2, part3, part4, part5, part6, part7, hyp2, hyp3, sufficient2;
    end;
  qed by SUBGOAL_THEN
    (parse_term
       "(CARD(IMAGE (f:A->B) s) = CARD s) /\\\n                (CARD(IMAGE (g:A->B) s) = CARD s)")
    STRIP_ASSUME_TAC, part, part2, part3, part4, part5, part6, part7, first, second;
qed by MP_TAC
  (ISPECL [parse_term "IMAGE (f:A->B) s"; parse_term "IMAGE (g:A->B) s"]
     CARD_UNION), part, part2, part3, part4, part5, part6, part7, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* In particular, consider functions out of 0...(p-1)/2, mod p.              *)
(* ------------------------------------------------------------------------- *)

let PIGEONHOLE_LEMMA_P12 = Miz3_inline.prove
 (`!f g p.
        ODD(p) /\
        (!x. 2 * x < p ==> f(x) < p) /\
        (!x y. 2 * x < p /\ 2 * y < p /\ (f x = f y) ==> (x = y)) /\
        (!x. 2 * x < p ==> g(x) < p) /\
        (!x y. 2 * x < p /\ 2 * y < p /\ (g x = g y) ==> (x = y))
        ==> ?x y. 2 * x < p /\ 2 * y < p /\ (f x = g y)`,
  ("@binding:100/four_squares.ml:259:4:PIGEONHOLE_LEMMA_P12:0", {miz|!f g p. (ODD p /\
(forall x. 2 * x < p ==> f x < p) /\
(forall x y. 2 * x < p /\ 2 * y < p /\ f x = f y ==> x = y) /\
(forall x. 2 * x < p ==> g x < p) /\
(forall x y. 2 * x < p /\ 2 * y < p /\ g x = g y ==> x = y)
==> (exists x y. 2 * x < p /\ 2 * y < p /\ f x = g y))
proof
  let f g be num->num;
  let p be num;
  now [sufficient2]
    assume exists m. p = SUC (2 * m) [hyp];
    thus (forall x. 2 * x < p ==> f x < p) /\
    (forall x y. 2 * x < p /\ 2 * y < p /\ f x = f y ==> x = y) /\
    (forall x. 2 * x < p ==> g x < p) /\
    (forall x y. 2 * x < p /\ 2 * y < p /\ g x = g y ==> x = y)
    ==> (exists x y. 2 * x < p /\ 2 * y < p /\ f x = g y)
    proof
      now [sufficient3]
        let k be num;
        thus (forall x. 2 * x < SUC (2 * k) ==> f x < SUC (2 * k)) /\
        (forall x y.
             2 * x < SUC (2 * k) /\ 2 * y < SUC (2 * k) /\ f x = f y ==> x = y) /\
        (forall x. 2 * x < SUC (2 * k) ==> g x < SUC (2 * k)) /\
        (forall x y.
             2 * x < SUC (2 * k) /\ 2 * y < SUC (2 * k) /\ g x = g y ==> x = y)
        ==> (exists x y.
                 2 * x < SUC (2 * k) /\ 2 * y < SUC (2 * k) /\ f x = g y)
        proof
          (FINITE {x | x < k + 1} /\
           FINITE {x | x < 2 * k + 1} /\
           (forall x. x IN {x | x < k + 1} ==> f x IN {x | x < 2 * k + 1}) /\
           (forall x y.
                x IN {x | x < k + 1} /\ y IN {x | x < k + 1} /\ f x = f y
                ==> x = y) /\
           (forall x. x IN {x | x < k + 1} ==> g x IN {x | x < 2 * k + 1}) /\
           (forall x y.
                x IN {x | x < k + 1} /\ y IN {x | x < k + 1} /\ g x = g y
                ==> x = y) /\
           CARD {x | x < 2 * k + 1} < 2 * CARD {x | x < k + 1}
           ==> (exists x y.
                    x IN {x | x < k + 1} /\ y IN {x | x < k + 1} /\ f x = g y))
          ==> (forall x. x < k + 1 ==> f x < 2 * k + 1) /\
              (forall x y. x < k + 1 /\ y < k + 1 /\ f x = f y ==> x = y) /\
              (forall x. x < k + 1 ==> g x < 2 * k + 1) /\
              (forall x y. x < k + 1 /\ y < k + 1 /\ g x = g y ==> x = y)
          ==> (exists x y. x < k + 1 /\ y < k + 1 /\ f x = g y) [sufficient5] by REWRITE_TAC [FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM; ARITH_RULE `2 * k + 1 < 2 * (k + 1)`];
          (FINITE {x | 2 * x < 2 * k + 1} /\
           FINITE {x | x < 2 * k + 1} /\
           (forall x.
                x IN {x | 2 * x < 2 * k + 1} ==> f x IN {x | x < 2 * k + 1}) /\
           (forall x y.
                x IN {x | 2 * x < 2 * k + 1} /\
                y IN {x | 2 * x < 2 * k + 1} /\
                f x = f y
                ==> x = y) /\
           (forall x.
                x IN {x | 2 * x < 2 * k + 1} ==> g x IN {x | x < 2 * k + 1}) /\
           (forall x y.
                x IN {x | 2 * x < 2 * k + 1} /\
                y IN {x | 2 * x < 2 * k + 1} /\
                g x = g y
                ==> x = y) /\
           CARD {x | x < 2 * k + 1} < 2 * CARD {x | 2 * x < 2 * k + 1}
           ==> (exists x y.
                    x IN {x | 2 * x < 2 * k + 1} /\
                    y IN {x | 2 * x < 2 * k + 1} /\
                    f x = g y))
          ==> (forall x. 2 * x < SUC (2 * k) ==> f x < SUC (2 * k)) /\
              (forall x y.
                   2 * x < SUC (2 * k) /\ 2 * y < SUC (2 * k) /\ f x = f y
                   ==> x = y) /\
              (forall x. 2 * x < SUC (2 * k) ==> g x < SUC (2 * k)) /\
              (forall x y.
                   2 * x < SUC (2 * k) /\ 2 * y < SUC (2 * k) /\ g x = g y
                   ==> x = y)
          ==> (exists x y.
                   2 * x < SUC (2 * k) /\ 2 * y < SUC (2 * k) /\ f x = g y) [sufficient4] by REWRITE_TAC [ADD1; ARITH_RULE `2 * x < 2 * k + 1 <=> x < k + 1`], sufficient5;
        qed by MP_TAC
          (ISPECL
             [`f:num->num`;
             `g:num->num`;
             `{x:num | 2 * x < 2 * k + 1}`;
             `{x:num | x < 2 * k + 1}`] PIGEONHOLE_LEMMA), sufficient4;
      end;
    qed by FIRST_X_ASSUM (X_CHOOSE_THEN `k:num` SUBST1_TAC), hyp, sufficient3;
  end;
  (exists m. p = SUC (2 * m)) /\
  (forall x. 2 * x < p ==> f x < p) /\
  (forall x y. 2 * x < p /\ 2 * y < p /\ f x = f y ==> x = y) /\
  (forall x. 2 * x < p ==> g x < p) /\
  (forall x y. 2 * x < p /\ 2 * y < p /\ g x = g y ==> x = y)
  ==> (exists x y. 2 * x < p /\ 2 * y < p /\ f x = g y) [sufficient] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient2;
qed by REWRITE_TAC [ODD_EXISTS], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that \x. x^2 + a (mod p) satisfies the conditions.                   *)
(* ------------------------------------------------------------------------- *)

let SQUAREMOD_INJ_LEMMA = Miz3_inline.prove
 (`!p x d. prime(p) /\ 2 * (x + d) < p /\
           ((x + d) * (x + d) + m * p = x * x + n * p)
           ==> (d = 0)`,
  ("@binding:100/four_squares.ml:281:4:SQUAREMOD_INJ_LEMMA:0", {miz|parameter m n be num;
!(p:num) (x:num) (d:num). (prime p /\ 2 * (x + d) < p /\ (x + d) * (x + d) + m * p = x * x + n * p
==> d = 0)
proof
  let p x d be num;
  assume prime p /\ 2 * (x + d) < p /\ (x + d) * (x + d) + m * p = x * x + n * p [hyp];
  prime p [part] by MESON_TAC, hyp;
  2 * (x + d) < p [part2] by MESON_TAC, hyp;
  (x + d) * (x + d) + m * p = x * x + n * p [part3] by MESON_TAC, hyp;
  p divides d \/ p divides 2 * x + d [first]
  proof
    prime p /\ p divides d * (2 * x + d) [sufficient]
    proof
      exists x'. d * (2 * x + d) = p * x' [sufficient2]
      proof
        take n - m;
        d * (2 * x + d) = p * n - p * m [sufficient3]
        proof
          exists a. a + d * (2 * x + d) + p * m = a + p * n [sufficient4]
          proof
            take x * x;
            x * x + (2 * x + d) * d + m * p = x * x + n * p [sufficient5] by (FIRST_ASSUM ((o) SUBST1_TAC SYM) THEN ARITH_TAC), part, part2, part3;
          qed by ONCE_REWRITE_TAC [MULT_SYM], part, part2, part3, sufficient5;
        qed by MATCH_MP_TAC
          (ARITH_RULE (parse_term "!a:num. (a + b + d = a + c) ==> (b = c - d)")), part, part2, part3, sufficient4;
      qed by REWRITE_TAC [LEFT_SUB_DISTRIB], sufficient3;
    qed by ASM_REWRITE_TAC [divides], part, part2, part3, sufficient2;
  qed by MATCH_MP_TAC PRIME_DIVPROD, sufficient;
  p divides d \/ p divides 2 * x + d ==> d = 0 [second]
  proof
    p <= d \/ d = 0 ==> d = 0 [first2]
    proof
      2 * (x + d) < p ==> p <= d \/ d = 0 ==> d = 0 [sufficient6] by ARITH_TAC, part, part3;
    qed by UNDISCH_TAC (parse_term "2 * (x + d) < p"), part, part2, part3, sufficient6;
    p <= 2 * x + d \/ 2 * x + d = 0 ==> d = 0 [second2]
    proof
      p <= 2 * x + d \/ 2 * x = 0 /\ d = 0 ==> d = 0 [sufficient7]
      proof
        2 * (x + d) < p ==> p <= 2 * x + d \/ 2 * x = 0 /\ d = 0 ==> d = 0 [sufficient8] by ARITH_TAC, part, part3;
      qed by UNDISCH_TAC (parse_term "2 * (x + d) < p"), part, part2, part3, sufficient8;
    qed by SIMP_TAC [ADD_EQ_0], part, part2, part3, sufficient7;
  qed by DISCH_THEN (DISJ_CASES_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))), part, part2, part3, first2, second2;
qed by SUBGOAL_THEN (parse_term "p divides d \\/ p divides (2 * x + d)") MP_TAC, part, part2, part3, first, second;
|miz}));;

let SQUAREMOD_INJ = Miz3_inline.prove
 (`!p. prime(p)
   ==> (!x. 2 * x < p ==> (x EXP 2 + a) MOD p < p) /\
       (!x y. 2 * x < p /\ 2 * y < p /\
              ((x EXP 2 + a) MOD p = (y EXP 2 + a) MOD p)
              ==> (x = y))`,
  ("@binding:100/four_squares.ml:295:4:SQUAREMOD_INJ:0", {miz|parameter a be num;
!(p:num).
    (prime:num->bool) (p:num)
    ==> (!(x:num).
             2 * (x:num) < (p:num)
             ==> ((x:num) EXP 2 + (a:num)) MOD (p:num) < (p:num)) /\
        (!(x:num) (y:num).
             2 * (x:num) < (p:num) /\
             2 * (y:num) < (p:num) /\
             ((x:num) EXP 2 + (a:num)) MOD (p:num) =
             ((y:num) EXP 2 + (a:num)) MOD (p:num)
             ==> (x:num) = (y:num)) [1]
proof
  !(x:num) (p:num).
      2 * (x:num) < (p:num)
      ==> (prime:num->bool) (p:num)
      ==> ((x:num) EXP 2 + (a:num)) MOD (p:num) < (p:num) [2]
  proof
    let x p be num;
    assume 2 * (x:num) < (p:num) [3];
    assume (prime:num->bool) (p:num) [4];
    ~((p:num) = 0) ==> ((x:num) EXP 2 + (a:num)) MOD (p:num) < (p:num) [5]
    proof
      assume ~((p:num) = 0) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [DIVISION]),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE (parse_term "x < a ==> ~(a = 0)"))))),4,3,5;
  !(p:num) (x:num) (y:num).
      ((x:num) EXP 2 + (a:num)) MOD (p:num) =
      ((y:num) EXP 2 + (a:num)) MOD (p:num)
      ==> 2 * (y:num) < (p:num)
      ==> 2 * (x:num) < (p:num)
      ==> (prime:num->bool) (p:num)
      ==> (x:num) = (y:num) [7]
  proof
    let p x y be num;
    assume ((x:num) EXP 2 + (a:num)) MOD (p:num) =
           ((y:num) EXP 2 + (a:num)) MOD (p:num) [8];
    assume 2 * (y:num) < (p:num) [9];
    assume 2 * (x:num) < (p:num) [10];
    assume (prime:num->bool) (p:num) [11];
    ~((p:num) = 0) ==> (x:num) = (y:num) [12]
    proof
      assume ~((p:num) = 0) [13];
      (x:num) EXP 2 + (a:num) =
      ((x:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) +
      ((x:num) EXP 2 + (a:num)) MOD (p:num) /\
      (y:num) EXP 2 + (a:num) =
      ((y:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) +
      ((y:num) EXP 2 + (a:num)) MOD (p:num) [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVISION]),11,10,9,8,13;
      !(d:num).
          ~((p:num) = 0)
          ==> ((x:num) EXP 2 + (a:num)) MOD (p:num) =
              (((x:num) + (d:num)) EXP 2 + (a:num)) MOD (p:num)
          ==> 2 * ((x:num) + (d:num)) < (p:num)
          ==> (x:num) EXP 2 +
              (((x:num) + (d:num)) EXP 2 + (a:num)) DIV (p:num) *
              (p:num) =
              ((x:num) + (d:num)) EXP 2 +
              ((x:num) EXP 2 + (a:num)) DIV (p:num) * (p:num)
          ==> (x:num) = (x:num) + (d:num) [15]
      proof
        let d be num;
        assume ~((p:num) = 0) [16];
        assume ((x:num) EXP 2 + (a:num)) MOD (p:num) =
               (((x:num) + (d:num)) EXP 2 + (a:num)) MOD (p:num) [17];
        assume 2 * ((x:num) + (d:num)) < (p:num) [18];
        ((x:num) + (d:num)) * ((x:num) + (d:num)) +
        ((x:num) * (x:num) + (a:num)) DIV (p:num) * (p:num) =
        (x:num) * (x:num) +
        (((x:num) + (d:num)) * ((x:num) + (d:num)) + (a:num)) DIV
        (p:num) *
        (p:num)
        ==> (d:num) = 0 [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [SQUAREMOD_INJ_LEMMA]),11,10,18,17,16;
        ((x:num) + (d:num)) EXP 2 +
        ((x:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) =
        (x:num) EXP 2 +
        (((x:num) + (d:num)) EXP 2 + (a:num)) DIV (p:num) * (p:num)
        ==> (x:num) + (d:num) = (x:num) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_2; ARITH_RULE (parse_term "(x + d = x) = (d = 0)")]),11,10,18,17,16,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),11,10,18,17,16,20;
      (x:num) <= (y:num)
      ==> (x:num) EXP 2 +
          ((y:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) =
          (y:num) EXP 2 +
          ((x:num) EXP 2 + (a:num)) DIV (p:num) * (p:num)
      ==> (x:num) = (y:num) [21] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST_ALL_TAC)
     (REWRITE_RULE [LE_EXISTS]))),11,10,9,8,13,15;
      !(d:num).
          ~((p:num) = 0)
          ==> (((y:num) + (d:num)) EXP 2 + (a:num)) MOD (p:num) =
              ((y:num) EXP 2 + (a:num)) MOD (p:num)
          ==> 2 * (y:num) < (p:num)
          ==> 2 * ((y:num) + (d:num)) < (p:num)
          ==> ((y:num) + (d:num)) EXP 2 +
              ((y:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) =
              (y:num) EXP 2 +
              (((y:num) + (d:num)) EXP 2 + (a:num)) DIV (p:num) *
              (p:num)
          ==> (y:num) + (d:num) = (y:num) [22]
      proof
        let d be num;
        assume ~((p:num) = 0) [23];
        assume (((y:num) + (d:num)) EXP 2 + (a:num)) MOD (p:num) =
               ((y:num) EXP 2 + (a:num)) MOD (p:num) [24];
        assume 2 * (y:num) < (p:num) [25];
        assume 2 * ((y:num) + (d:num)) < (p:num) [26];
        ((y:num) + (d:num)) * ((y:num) + (d:num)) +
        ((y:num) * (y:num) + (a:num)) DIV (p:num) * (p:num) =
        (y:num) * (y:num) +
        (((y:num) + (d:num)) * ((y:num) + (d:num)) + (a:num)) DIV
        (p:num) *
        (p:num)
        ==> (d:num) = 0 [27]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [SQUAREMOD_INJ_LEMMA]),11,26,25,24,23;
        ((y:num) + (d:num)) EXP 2 +
        ((y:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) =
        (y:num) EXP 2 +
        (((y:num) + (d:num)) EXP 2 + (a:num)) DIV (p:num) * (p:num)
        ==> (y:num) + (d:num) = (y:num) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_2; ARITH_RULE (parse_term "(x + d = x) = (d = 0)")]),11,26,25,24,23,27;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),11,26,25,24,23,28;
      (y:num) <= (x:num)
      ==> (x:num) EXP 2 +
          ((y:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) =
          (y:num) EXP 2 +
          ((x:num) EXP 2 + (a:num)) DIV (p:num) * (p:num)
      ==> (x:num) = (y:num) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST_ALL_TAC)
     (REWRITE_RULE [LE_EXISTS]))),11,10,9,8,13,22;
      (x:num) EXP 2 + ((y:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) =
      (y:num) EXP 2 + ((x:num) EXP 2 + (a:num)) DIV (p:num) * (p:num)
      ==> (x:num) = (y:num) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISJ_CASES_THEN MP_TAC
  (SPECL [parse_term "x:num"; parse_term "y:num"] LE_CASES)),11,10,9,8,13,21,29;
      (x:num) EXP 2 + (a:num) =
      ((x:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) +
      ((y:num) EXP 2 + (a:num)) MOD (p:num) /\
      (y:num) EXP 2 + (a:num) =
      ((y:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) +
      ((y:num) EXP 2 + (a:num)) MOD (p:num)
      ==> (x:num) = (y:num) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term
              "(x2 + a = xp + b:num) /\\ (y2 + a = yp + b)\n    ==> (x2 + yp = y2 + xp)"))))),11,10,9,8,13,30;
      (x:num) EXP 2 + (a:num) =
      ((x:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) +
      ((x:num) EXP 2 + (a:num)) MOD (p:num) /\
      (y:num) EXP 2 + (a:num) =
      ((y:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) +
      ((y:num) EXP 2 + (a:num)) MOD (p:num)
      ==> (x:num) = (y:num) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,8,13,31;
      (x:num) = (y:num) [33] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(x EXP 2 + a = (x EXP 2 + a) DIV p * p + (x EXP 2 + a) MOD p) /\\\n    (y EXP 2 + a = (y EXP 2 + a) DIV p * p + (y EXP 2 + a) MOD p)")
  MP_TAC),11,10,9,8,13,14,32;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVISION]),11,10,9,8,13,33;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE (parse_term "x < a ==> ~(a = 0)"))))),11,10,9,8,12;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that also a reflection mod p retains this property.                  *)
(* ------------------------------------------------------------------------- *)

let REFLECT_INJ = Miz3_inline.prove
 (`(!x. 2 * x < p ==> f(x) < p) /\
   (!x y. 2 * x < p /\ 2 * y < p /\ (f x = f y) ==> (x = y))
   ==> (!x. 2 * x < p ==> p - 1 - f(x) < p) /\
       (!x y. 2 * x < p /\ 2 * y < p /\ (p - 1 - f(x) = p - 1 - f(y))
              ==> (x = y))`,
  ("@binding:100/four_squares.ml:322:4:REFLECT_INJ:0", {miz|parameter p be num;
parameter f be num->num;
(forall x. 2 * x < p ==> f x < p) /\
(forall x y. 2 * x < p /\ 2 * y < p /\ f x = f y ==> x = y)
==> (forall x. 2 * x < p ==> p - 1 - f x < p) /\
    (forall x y.
         2 * x < p /\ 2 * y < p /\ p - 1 - f x = p - 1 - f y ==> x = y)
proof
  assume (forall x. 2 * x < p ==> f x < p) /\
  (forall x y. 2 * x < p /\ 2 * y < p /\ f x = f y ==> x = y) [hyp];
  forall x. 2 * x < p ==> f x < p [part] by MESON_TAC, hyp;
  forall x y. 2 * x < p /\ 2 * y < p /\ f x = f y ==> x = y [part2] by MESON_TAC, hyp;
  forall x y.
      2 * x < p /\ 2 * y < p /\ p - 1 - f x = p - 1 - f y ==> x = y [sufficient]
  proof
    let x y be num;
    assume 2 * x < p /\ 2 * y < p /\ p - 1 - f x = p - 1 - f y [hyp2];
    2 * x < p [part3] by MESON_TAC, hyp2;
    2 * y < p [part4] by MESON_TAC, hyp2;
    p - 1 - f x = p - 1 - f y [part5] by MESON_TAC, hyp2;
    2 * x < p /\ 2 * y < p /\ f x = f y [sufficient2]
    proof
      f x = f y [sufficient3] by (MATCH_MP_TAC
        (ARITH_RULE
           (parse_term "x < p /\\ y < p /\\ (p - 1 - x = p - 1 - y) ==> (x = y)")) THEN ASM_MESON_TAC []), part, part2, part3, part4, part5;
    qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, sufficient3;
  qed by FIRST_ASSUM MATCH_MP_TAC, part, part2, part3, part4, part5, sufficient2;
qed by REWRITE_TAC [ARITH_RULE (parse_term "2 * x < p ==> p - 1 - y < p")], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the main result.                                                    *)
(* ------------------------------------------------------------------------- *)

let LAGRANGE_LEMMA_ODD = Miz3_inline.prove
 (`!a p. prime(p) /\ ODD(p)
         ==> ?n x y. 2 * x < p /\ 2 * y < p /\
                     (n * p = x EXP 2 + y EXP 2 + a + 1)`,
  ("@binding:100/four_squares.ml:339:4:LAGRANGE_LEMMA_ODD:0", {miz|!(a:num) (p:num).
    (prime:num->bool) (p:num) /\ (ODD:num->bool) (p:num)
    ==> (?(n:num) (x:num) (y:num).
             2 * (x:num) < (p:num) /\
             2 * (y:num) < (p:num) /\
             (n:num) * (p:num) =
             (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) [1]
proof
  !(p:num) (a:num).
      (ODD:num->bool) (p:num)
      ==> (prime:num->bool) (p:num)
      ==> (?(n:num) (x:num) (y:num).
               2 * (x:num) < (p:num) /\
               2 * (y:num) < (p:num) /\
               (n:num) * (p:num) =
               (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) [2]
  proof
    let p a be num;
    assume (ODD:num->bool) (p:num) [3];
    assume (prime:num->bool) (p:num) [4];
    ~((p:num) = 0) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ODD]),4,3;
    ~((p:num) = 0)
    ==> (?(n:num) (x:num) (y:num).
             2 * (x:num) < (p:num) /\
             2 * (y:num) < (p:num) /\
             (n:num) * (p:num) =
             (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) [6]
    proof
      assume ~((p:num) = 0) [7];
      (!(x:num).
           2 * (x:num) < (p:num)
           ==> ((x:num) EXP 2 + (a:num)) MOD (p:num) < (p:num)) /\
      (!(x:num) (y:num).
           2 * (x:num) < (p:num) /\
           2 * (y:num) < (p:num) /\
           ((x:num) EXP 2 + (a:num)) MOD (p:num) =
           ((y:num) EXP 2 + (a:num)) MOD (p:num)
           ==> (x:num) = (y:num)) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SQUAREMOD_INJ]),4,3,7;
      (!(x:num).
           2 * (x:num) < (p:num)
           ==> ((x:num) EXP 2 + 0) MOD (p:num) < (p:num)) /\
      (!(x:num) (y:num).
           2 * (x:num) < (p:num) /\
           2 * (y:num) < (p:num) /\
           ((x:num) EXP 2 + 0) MOD (p:num) =
           ((y:num) EXP 2 + 0) MOD (p:num)
           ==> (x:num) = (y:num)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SQUAREMOD_INJ]),4,3,7;
      (!(x:num).
           2 * (x:num) < (p:num)
           ==> (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num) < (p:num)) /\
      (!(x:num) (y:num).
           2 * (x:num) < (p:num) /\
           2 * (y:num) < (p:num) /\
           (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num) =
           (p:num) - 1 - ((y:num) EXP 2 + 0) MOD (p:num)
           ==> (x:num) = (y:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REFLECT_INJ),4,3,7,9;
      ((!(x:num).
            2 * (x:num) < (p:num)
            ==> ((x:num) EXP 2 + (a:num)) MOD (p:num) < (p:num)) /\
       (!(x:num) (y:num).
            2 * (x:num) < (p:num) /\
            2 * (y:num) < (p:num) /\
            ((x:num) EXP 2 + (a:num)) MOD (p:num) =
            ((y:num) EXP 2 + (a:num)) MOD (p:num)
            ==> (x:num) = (y:num))) /\
      (!(x:num).
           2 * (x:num) < (p:num)
           ==> (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num) < (p:num)) /\
      (!(x:num) (y:num).
           2 * (x:num) < (p:num) /\
           2 * (y:num) < (p:num) /\
           (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num) =
           (p:num) - 1 - ((y:num) EXP 2 + 0) MOD (p:num)
           ==> (x:num) = (y:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,7,8,10;
      (!(x:num).
           2 * (x:num) < (p:num)
           ==> ((x:num) EXP 2 + (a:num)) MOD (p:num) < (p:num)) /\
      (!(x:num) (y:num).
           2 * (x:num) < (p:num) /\
           2 * (y:num) < (p:num) /\
           ((x:num) EXP 2 + (a:num)) MOD (p:num) =
           ((y:num) EXP 2 + (a:num)) MOD (p:num)
           ==> (x:num) = (y:num)) /\
      (!(x:num).
           2 * (x:num) < (p:num)
           ==> (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num) < (p:num)) /\
      (!(x:num) (y:num).
           2 * (x:num) < (p:num) /\
           2 * (y:num) < (p:num) /\
           (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num) =
           (p:num) - 1 - ((y:num) EXP 2 + 0) MOD (p:num)
           ==> (x:num) = (y:num)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a /\\ b) /\\ (c /\\ d) ==> a /\\ b /\\ c /\\ d"))),4,3,7,11;
      (ODD:num->bool) (p:num) /\
      (!(x:num).
           2 * (x:num) < (p:num)
           ==> ((x:num) EXP 2 + (a:num)) MOD (p:num) < (p:num)) /\
      (!(x:num) (y:num).
           2 * (x:num) < (p:num) /\
           2 * (y:num) < (p:num) /\
           ((x:num) EXP 2 + (a:num)) MOD (p:num) =
           ((y:num) EXP 2 + (a:num)) MOD (p:num)
           ==> (x:num) = (y:num)) /\
      (!(x:num).
           2 * (x:num) < (p:num)
           ==> (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num) < (p:num)) /\
      (!(x:num) (y:num).
           2 * (x:num) < (p:num) /\
           2 * (y:num) < (p:num) /\
           (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num) =
           (p:num) - 1 - ((y:num) EXP 2 + 0) MOD (p:num)
           ==> (x:num) = (y:num)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,12;
      !(y:num) (x:num).
          ((x:num) EXP 2 + (a:num)) MOD (p:num) =
          (p:num) - 1 - ((y:num) EXP 2 + 0) MOD (p:num)
          ==> 2 * (y:num) < (p:num)
          ==> 2 * (x:num) < (p:num)
          ==> (?(n:num) (x:num) (y:num).
                   2 * (x:num) < (p:num) /\
                   2 * (y:num) < (p:num) /\
                   (n:num) * (p:num) =
                   (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) [14]
      proof
        let y x be num;
        assume ((x:num) EXP 2 + (a:num)) MOD (p:num) =
               (p:num) - 1 - ((y:num) EXP 2 + 0) MOD (p:num) [15];
        assume 2 * (y:num) < (p:num) [16];
        assume 2 * (x:num) < (p:num) [17];
        ((y:num) EXP 2 + 0) MOD (p:num) < (p:num) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVISION]),4,3,7,17,16,15;
        (x:num) EXP 2 + (a:num) =
        ((x:num) EXP 2 + (a:num)) DIV (p:num) * (p:num) +
        ((x:num) EXP 2 + (a:num)) MOD (p:num) /\
        (y:num) EXP 2 =
        (y:num) EXP 2 DIV (p:num) * (p:num) + (y:num) EXP 2 MOD (p:num) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVISION]),4,3,7,17,16,15;
        (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1 =
        (((x:num) EXP 2 + (a:num)) MOD (p:num) +
         (y:num) EXP 2 MOD (p:num) +
         1) +
        (((x:num) EXP 2 + (a:num)) DIV (p:num) +
         (y:num) EXP 2 DIV (p:num)) *
        (p:num) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "(x2 + a = xd * p + xm) /\\ (y2 = yd * p + ym)\n       ==> (x2 + y2 + a + 1 = (xm + ym + 1) + (xd + yd) * p)"))),4,3,7,17,16,15,19;
        (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1 =
        (((x:num) EXP 2 + (a:num)) MOD (p:num) +
         ((y:num) EXP 2 + 0) MOD (p:num) +
         1) +
        (((x:num) EXP 2 + (a:num)) DIV (p:num) +
         (y:num) EXP 2 DIV (p:num)) *
        (p:num) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),4,3,7,17,16,15,20;
        ?(q:num).
            (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1 =
            (((x:num) EXP 2 + (a:num)) MOD (p:num) +
             ((y:num) EXP 2 + 0) MOD (p:num) +
             1) +
            (q:num) * (p:num) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(x EXP 2 + a) DIV p + (y EXP 2) DIV p")),4,3,7,17,16,15,21;
        ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) MOD (p:num) =
        (((x:num) EXP 2 + (a:num)) MOD (p:num) +
         ((y:num) EXP 2 + 0) MOD (p:num) +
         1) MOD
        (p:num) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_EQ),4,3,7,17,16,15,22;
        (((x:num) EXP 2 + (a:num)) MOD (p:num) +
         ((y:num) EXP 2 + 0) MOD (p:num) +
         1) MOD
        (p:num) =
        ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) MOD (p:num) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),4,3,7,17,16,15,23;
        ~((p:num) = 0) ==> (p:num) = 1 * (p:num) + 0 /\ 0 < (p:num) [25]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),4,3,17,16,15;
        (p:num) = 1 * (p:num) + 0 /\ 0 < (p:num) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(p = 0)")),4,3,7,17,16,15,25;
        ?(q:num). (p:num) = (q:num) * (p:num) + 0 /\ 0 < (p:num) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "1")),4,3,7,17,16,15,26;
        (p:num) MOD (p:num) = 0 [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),4,3,7,17,16,15,27;
        ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) MOD (p:num) = 0
        ==> (?(n:num) (x:num) (y:num).
                 2 * (x:num) < (p:num) /\
                 2 * (y:num) < (p:num) /\
                 (n:num) * (p:num) =
                 (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) [29]
        proof
          assume ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) MOD
                 (p:num) =
                 0 [30];
          (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1 =
          ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) DIV (p:num) *
          (p:num) /\
          0 < (p:num)
          ==> ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) DIV (p:num) *
              (p:num) =
              (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1 [31]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),4,3,7,17,16,15,30;
          (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1 =
          ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) DIV (p:num) *
          (p:num) +
          ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) MOD (p:num) /\
          ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) MOD (p:num) <
          (p:num)
          ==> ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) DIV (p:num) *
              (p:num) =
              (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1 [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]),4,3,7,17,16,15,30,31;
          ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) DIV (p:num) *
          (p:num) =
          (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1 [33] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "x EXP 2 + y EXP 2 + a + 1")))
     (MATCH_MP DIVISION))),4,3,7,17,16,15,30,32;
          2 * (x:num) < (p:num) /\
          2 * (y:num) < (p:num) /\
          ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) DIV (p:num) *
          (p:num) =
          (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1 [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,17,16,15,30,33;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(x EXP 2 + y EXP 2 + a + 1) DIV p";
  parse_term "x:num";
  parse_term "y:num"]),4,3,7,17,16,15,30,34;
        ((x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) MOD (p:num) =
        (p:num) MOD (p:num)
        ==> (?(n:num) (x:num) (y:num).
                 2 * (x:num) < (p:num) /\
                 2 * (y:num) < (p:num) /\
                 (n:num) * (p:num) =
                 (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p MOD p = 0") SUBST1_TAC),4,3,7,17,16,15,28,29;
        (((x:num) EXP 2 + (a:num)) MOD (p:num) +
         ((y:num) EXP 2 + 0) MOD (p:num) +
         1) MOD
        (p:num) =
        (p:num) MOD (p:num)
        ==> (?(n:num) (x:num) (y:num).
                 2 * (x:num) < (p:num) /\
                 2 * (y:num) < (p:num) /\
                 (n:num) * (p:num) =
                 (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) [36] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "((x EXP 2 + a) MOD p + (y EXP 2 + 0) MOD p + 1) MOD p =\n    (x EXP 2 + y EXP 2 + a + 1) MOD p")
  SUBST1_TAC),4,3,7,17,16,15,24,35;
        ((x:num) EXP 2 + (a:num)) MOD (p:num) +
        ((y:num) EXP 2 + 0) MOD (p:num) +
        1 =
        (p:num)
        ==> (?(n:num) (x:num) (y:num).
                 2 * (x:num) < (p:num) /\
                 2 * (y:num) < (p:num) /\
                 (n:num) * (p:num) =
                 (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) [37] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (C AP_THM (parse_term "p:num")))
     (AP_TERM (parse_term "(MOD)")))),4,3,7,17,16,15,36;
        (((y:num) EXP 2 + 0) MOD (p:num) < (p:num)
         ==> ((x:num) EXP 2 + (a:num)) MOD (p:num) +
             ((y:num) EXP 2 + 0) MOD (p:num) +
             1 =
             (p:num))
        ==> (?(n:num) (x:num) (y:num).
                 2 * (x:num) < (p:num) /\
                 2 * (y:num) < (p:num) /\
                 (n:num) * (p:num) =
                 (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,7,17,16,15,18,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term "(x = p - 1 - y) ==> y < p ==> (x + y + 1 = p)"))))),4,3,7,17,16,15,38;
      (?(x:num) (y:num).
           2 * (x:num) < (p:num) /\
           2 * (y:num) < (p:num) /\
           ((x:num) EXP 2 + (a:num)) MOD (p:num) =
           (p:num) - 1 - ((y:num) EXP 2 + 0) MOD (p:num))
      ==> (?(n:num) (x:num) (y:num).
               2 * (x:num) < (p:num) /\
               2 * (y:num) < (p:num) /\
               (n:num) * (p:num) =
               (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,3,7,14;
      ((ODD:num->bool) (p:num) /\
       (!(x:num).
            2 * (x:num) < (p:num)
            ==> ((x:num) EXP 2 + (a:num)) MOD (p:num) < (p:num)) /\
       (!(x:num) (y:num).
            2 * (x:num) < (p:num) /\
            2 * (y:num) < (p:num) /\
            ((x:num) EXP 2 + (a:num)) MOD (p:num) =
            ((y:num) EXP 2 + (a:num)) MOD (p:num)
            ==> (x:num) = (y:num)) /\
       (!(x:num).
            2 * (x:num) < (p:num)
            ==> (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num) < (p:num)) /\
       (!(x:num) (y:num).
            2 * (x:num) < (p:num) /\
            2 * (y:num) < (p:num) /\
            (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num) =
            (p:num) - 1 - ((y:num) EXP 2 + 0) MOD (p:num)
            ==> (x:num) = (y:num))
       ==> (?(x:num) (y:num).
                2 * (x:num) < (p:num) /\
                2 * (y:num) < (p:num) /\
                ((x:num) EXP 2 + (a:num)) MOD (p:num) =
                (p:num) - 1 - ((y:num) EXP 2 + 0) MOD (p:num)))
      ==> (?(n:num) (x:num) (y:num).
               2 * (x:num) < (p:num) /\
               2 * (y:num) < (p:num) /\
               (n:num) * (p:num) =
               (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),4,3,7,13,39;
      ((ODD:num->bool) (p:num) /\
       (!(x:num).
            2 * (x:num) < (p:num)
            ==> (\(x:num). ((x:num) EXP 2 + (a:num)) MOD (p:num))
                (x:num) <
                (p:num)) /\
       (!(x:num) (y:num).
            2 * (x:num) < (p:num) /\
            2 * (y:num) < (p:num) /\
            (\(x:num). ((x:num) EXP 2 + (a:num)) MOD (p:num)) (x:num) =
            (\(x:num). ((x:num) EXP 2 + (a:num)) MOD (p:num)) (y:num)
            ==> (x:num) = (y:num)) /\
       (!(x:num).
            2 * (x:num) < (p:num)
            ==> (\(x:num).
                     (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num))
                (x:num) <
                (p:num)) /\
       (!(x:num) (y:num).
            2 * (x:num) < (p:num) /\
            2 * (y:num) < (p:num) /\
            (\(x:num). (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num))
            (x:num) =
            (\(x:num). (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num))
            (y:num)
            ==> (x:num) = (y:num))
       ==> (?(x:num) (y:num).
                2 * (x:num) < (p:num) /\
                2 * (y:num) < (p:num) /\
                (\(x:num). ((x:num) EXP 2 + (a:num)) MOD (p:num))
                (x:num) =
                (\(x:num).
                     (p:num) - 1 - ((x:num) EXP 2 + 0) MOD (p:num))
                (y:num)))
      ==> (?(n:num) (x:num) (y:num).
               2 * (x:num) < (p:num) /\
               2 * (y:num) < (p:num) /\
               (n:num) * (p:num) =
               (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1) [41]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),4,3,7,40;
      ?(n:num) (x:num) (y:num).
          2 * (x:num) < (p:num) /\
          2 * (y:num) < (p:num) /\
          (n:num) * (p:num) =
          (x:num) EXP 2 + (y:num) EXP 2 + (a:num) + 1 [42] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\x. (x EXP 2 + a) MOD p";
     parse_term "\\x. p - 1 - (x EXP 2 + 0) MOD p";
     parse_term "p:num"] PIGEONHOLE_LEMMA_P12)),4,3,7,41;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,3,7,42;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "~(p = 0)") ASSUME_TAC),4,3,5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Avoid the additional conditions.                                          *)
(* ------------------------------------------------------------------------- *)

let LAGRANGE_LEMMA = Miz3_inline.prove
 (`!a p. prime(p)
         ==> ?n x y. 2 * x <= p /\ 2 * y <= p /\
                     (n * p = x EXP 2 + y EXP 2 + a)`,
  ("@binding:100/four_squares.ml:384:4:LAGRANGE_LEMMA:0", {miz|!(a:num) (p:num). (prime p
==> (exists n x y.
         2 * x <= p /\ 2 * y <= p /\ n * p = x EXP 2 + y EXP 2 + a))
proof
  let a p be num;
  assume prime p [hyp];
  cases;
  suppose EVEN p [case_hyp];
    ~(p = 1) /\ (forall x. x divides p ==> x = 1 \/ x = p)
    ==> (exists n x y.
             2 * x <= p /\ 2 * y <= p /\ n * p = x EXP 2 + y EXP 2 + a) [sufficient]
    proof
      (2 divides p ==> 2 = 1 \/ 2 = p)
      ==> (exists n x y.
               2 * x <= p /\ 2 * y <= p /\ n * p = x EXP 2 + y EXP 2 + a) [sufficient2]
      proof
        2 divides p [first] by ASM_MESON_TAC [EVEN_EXISTS; divides], hyp, case_hyp;
        2 = 1 \/ 2 = p
        ==> (exists n x y.
                 2 * x <= p /\ 2 * y <= p /\ n * p = x EXP 2 + y EXP 2 + a) [second]
        proof
          2 = p
          ==> (exists n x y.
                   2 * x <= p /\ 2 * y <= p /\ n * p = x EXP 2 + y EXP 2 + a) [sufficient3]
          proof
            now [sufficient4]
              assume prime 2 [hyp2];
              assume EVEN 2 [hyp3];
              thus exists n x y. 2 * x <= 2 /\ 2 * y <= 2 /\ n * 2 = x EXP 2 + y EXP 2 + a
              proof
                cases;
                suppose EVEN a [case_hyp2];
                  EVEN a
                  ==> (exists n x y.
                           2 * x <= 2 /\ 2 * y <= 2 /\ n * 2 = x EXP 2 + y EXP 2 + a) [sufficient5]
                  proof
                    (exists m. a = 2 * m)
                    ==> (exists n x y.
                             2 * x <= 2 /\ 2 * y <= 2 /\ n * 2 = x EXP 2 + y EXP 2 + a) [sufficient6]
                    proof
                      now [sufficient7]
                        let k be num;
                        thus exists n x y.
                            2 * x <= 2 /\ 2 * y <= 2 /\ n * 2 = x EXP 2 + y EXP 2 + 2 * k
                        proof
                          2 * 0 <= 2 /\ 2 * 0 <= 2 /\ k * 2 = 0 EXP 2 + 0 EXP 2 + 2 * k [sufficient8] by (REWRITE_TAC [ARITH; ADD_CLAUSES] THEN ARITH_TAC), hyp2, hyp3;
                        qed by MAP_EVERY EXISTS_TAC [parse_term "k:num"; parse_term "0"; parse_term "0"], hyp2, hyp3, sufficient8;
                      end;
                    qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") SUBST_ALL_TAC), hyp2, hyp3, sufficient7;
                  qed by REWRITE_TAC [EVEN_EXISTS], sufficient6;
                qed by UNDISCH_TAC (parse_term "EVEN a"), hyp2, hyp3, case_hyp2, sufficient5;
                suppose ~EVEN a [case_hyp3];
                  ~EVEN a
                  ==> (exists n x y.
                           2 * x <= 2 /\ 2 * y <= 2 /\ n * 2 = x EXP 2 + y EXP 2 + a) [sufficient9]
                  proof
                    (exists m. a = SUC (2 * m))
                    ==> (exists n x y.
                             2 * x <= 2 /\ 2 * y <= 2 /\ n * 2 = x EXP 2 + y EXP 2 + a) [sufficient10]
                    proof
                      now [sufficient11]
                        let k be num;
                        thus exists n x y.
                            2 * x <= 2 /\ 2 * y <= 2 /\ n * 2 = x EXP 2 + y EXP 2 + SUC (2 * k)
                        proof
                          2 * 1 <= 2 /\
                          2 * 0 <= 2 /\
                          (k + 1) * 2 = 1 EXP 2 + 0 EXP 2 + SUC (2 * k) [sufficient12] by (REWRITE_TAC [ARITH; ADD_CLAUSES] THEN ARITH_TAC), hyp2, hyp3;
                        qed by MAP_EVERY EXISTS_TAC [parse_term "k + 1"; parse_term "1"; parse_term "0"], hyp2, hyp3, sufficient12;
                      end;
                    qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") SUBST_ALL_TAC), hyp2, hyp3, sufficient11;
                  qed by REWRITE_TAC [NOT_EVEN; ODD_EXISTS], sufficient10;
                qed by UNDISCH_TAC (parse_term "~(EVEN(a))"), hyp2, hyp3, case_hyp3, sufficient9;
              end;
            end;
          qed by DISCH_THEN ((o) SUBST_ALL_TAC SYM), hyp, case_hyp, sufficient4;
        qed by REWRITE_TAC [ARITH_EQ], sufficient3;
      qed by ANTS_TAC, hyp, case_hyp, first, second;
    qed by DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "2"))) CONJUNCT2), hyp, case_hyp, sufficient2;
  qed by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [prime])), hyp, case_hyp, sufficient;
  suppose ~EVEN p [case_hyp4];
    cases;
    suppose a = 0 [case_hyp5];
    qed by (MAP_EVERY EXISTS_TAC [parse_term "0"; parse_term "0"; parse_term "0"] THEN ASM_REWRITE_TAC [LE_0; ADD_CLAUSES; MULT_CLAUSES; EXP_2]), hyp, case_hyp4, case_hyp5;
    suppose ~(a = 0) [case_hyp6];
      exists n x y.
          2 * x <= p /\ 2 * y <= p /\ n * p = x EXP 2 + y EXP 2 + a - 1 + 1 [sufficient13]
      proof
        (prime p /\ ODD p
         ==> (exists n x y.
                  2 * x < p /\
                  2 * y < p /\
                  n * p = x EXP 2 + y EXP 2 + a - 1 + 1))
        ==> (exists n x y.
                 2 * x <= p /\
                 2 * y <= p /\
                 n * p = x EXP 2 + y EXP 2 + a - 1 + 1) [sufficient14] by (ASM_REWRITE_TAC [GSYM NOT_EVEN] THEN MESON_TAC [LT_IMP_LE]), hyp, case_hyp4, case_hyp6;
      qed by MP_TAC (SPECL [parse_term "a - 1"; parse_term "p:num"] LAGRANGE_LEMMA_ODD), hyp, case_hyp4, case_hyp6, sufficient14;
    qed by FIRST_ASSUM
      ((o) SUBST1_TAC
         (MATCH_MP (ARITH_RULE (parse_term "~(a = 0) ==> (a = (a - 1) + 1)")))), hyp, case_hyp4, case_hyp6, sufficient13;
  end;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Aubrey's lemma showing that rationals suffice for sums of 4 squares.      *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

let REAL_INTEGER_CLOSURES = Miz3_inline.prove
 (`(!n. ?p. abs(&n) = &p) /\
   (!x y. (?m. abs(x) = &m) /\ (?n. abs(y) = &n) ==> ?p. abs(x + y) = &p) /\
   (!x y. (?m. abs(x) = &m) /\ (?n. abs(y) = &n) ==> ?p. abs(x - y) = &p) /\
   (!x y. (?m. abs(x) = &m) /\ (?n. abs(y) = &n) ==> ?p. abs(x * y) = &p) /\
   (!x r. (?n. abs(x) = &n) ==> ?p. abs(x pow r) = &p) /\
   (!x. (?n. abs(x) = &n) ==> ?p. abs(--x) = &p) /\
   (!x. (?n. abs(x) = &n) ==> ?p. abs(abs x) = &p)`,
  ("@binding:100/four_squares.ml:416:4:REAL_INTEGER_CLOSURES:0", {miz|(!(n:num).
     ?(p:num).
         (real_abs:real->real) ((real_of_num:num->real)(n:num)) =
         (real_of_num:num->real)(p:num)) /\
(!(x:real) (y:real).
     (?(m:num).
          (real_abs:real->real) (x:real) =
          (real_of_num:num->real)(m:num)) /\
     (?(n:num).
          (real_abs:real->real) (y:real) =
          (real_of_num:num->real)(n:num))
     ==> (?(p:num).
              (real_abs:real->real)
              ((real_add:real->real->real) (x:real) (y:real)) =
              (real_of_num:num->real)(p:num))) /\
(!(x:real) (y:real).
     (?(m:num).
          (real_abs:real->real) (x:real) =
          (real_of_num:num->real)(m:num)) /\
     (?(n:num).
          (real_abs:real->real) (y:real) =
          (real_of_num:num->real)(n:num))
     ==> (?(p:num).
              (real_abs:real->real)
              ((real_sub:real->real->real) (x:real) (y:real)) =
              (real_of_num:num->real)(p:num))) /\
(!(x:real) (y:real).
     (?(m:num).
          (real_abs:real->real) (x:real) =
          (real_of_num:num->real)(m:num)) /\
     (?(n:num).
          (real_abs:real->real) (y:real) =
          (real_of_num:num->real)(n:num))
     ==> (?(p:num).
              (real_abs:real->real)
              ((real_mul:real->real->real) (x:real) (y:real)) =
              (real_of_num:num->real)(p:num))) /\
(!(x:real) (r:num).
     (?(n:num).
          (real_abs:real->real) (x:real) =
          (real_of_num:num->real)(n:num))
     ==> (?(p:num).
              (real_abs:real->real)
              ((real_pow:real->num->real) (x:real) (r:num)) =
              (real_of_num:num->real)(p:num))) /\
(!(x:real).
     (?(n:num).
          (real_abs:real->real) (x:real) =
          (real_of_num:num->real)(n:num))
     ==> (?(p:num).
              (real_abs:real->real) ((real_neg:real->real) (x:real)) =
              (real_of_num:num->real)(p:num))) /\
(!(x:real).
     (?(n:num).
          (real_abs:real->real) (x:real) =
          (real_of_num:num->real)(n:num))
     ==> (?(p:num).
              (real_abs:real->real) ((real_abs:real->real) (x:real)) =
              (real_of_num:num->real)(p:num))) [1]
proof
  !(n:num).
      ?(p:num).
          (real_of_num:num->real)(n:num) =
          (real_of_num:num->real)(p:num) [2] by MESON_TAC [];
  !(n:num).
      ?(p:num).
          (real_abs:real->real) ((real_of_num:num->real)(n:num)) =
          (real_of_num:num->real)(p:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ABS_NUM]),2;
  !(x:real) (y:real).
      (?(m:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(m:num)) /\
      (?(n:num).
           (real_abs:real->real) (y:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(p:num).
               (real_mul:real->real->real)
               ((real_abs:real->real) (x:real))
               ((real_abs:real->real) (y:real)) =
               (real_of_num:num->real)(p:num)) [4]
    from MESON_TAC [REAL_OF_NUM_MUL];
  !(x:real) (y:real).
      (?(m:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(m:num)) /\
      (?(n:num).
           (real_abs:real->real) (y:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(p:num).
               (real_abs:real->real)
               ((real_mul:real->real->real) (x:real) (y:real)) =
               (real_of_num:num->real)(p:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ABS_MUL]),4;
  !(x:real) (r:num).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(p:num).
               (real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
               (r:num) =
               (real_of_num:num->real)(p:num)) [6]
    from MESON_TAC [REAL_OF_NUM_POW];
  !(x:real) (r:num).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(p:num).
               (real_abs:real->real)
               ((real_pow:real->num->real) (x:real) (r:num)) =
               (real_of_num:num->real)(p:num)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ABS_POW]),6;
  !(x:real).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(p:num).
               (real_abs:real->real) ((real_neg:real->real) (x:real)) =
               (real_of_num:num->real)(p:num)) [8]
    from REWRITE_TAC [REAL_ABS_NEG];
  !(x:real).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(p:num).
               (real_abs:real->real) ((real_abs:real->real) (x:real)) =
               (real_of_num:num->real)(p:num)) [9]
    from REWRITE_TAC [REAL_ABS_ABS];
  (!(x:real) (y:real).
       (?(m:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(m:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(p:num).
                (real_abs:real->real)
                ((real_add:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(p:num))) /\
  (!(x:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(p:num).
                (real_abs:real->real) ((real_neg:real->real) (x:real)) =
                (real_of_num:num->real)(p:num)))
  ==> (!(x:real) (y:real).
           (?(m:num).
                (real_abs:real->real) (x:real) =
                (real_of_num:num->real)(m:num)) /\
           (?(n:num).
                (real_abs:real->real) (y:real) =
                (real_of_num:num->real)(n:num))
           ==> (?(p:num).
                    (real_abs:real->real)
                    ((real_add:real->real->real) (x:real)
                    ((real_neg:real->real) (y:real))) =
                    (real_of_num:num->real)(p:num))) [10]
    from MESON_TAC [];
  (!(x:real) (y:real).
       (?(m:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(m:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(p:num).
                (real_abs:real->real)
                ((real_add:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(p:num))) /\
  (!(x:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(p:num).
                (real_abs:real->real) ((real_neg:real->real) (x:real)) =
                (real_of_num:num->real)(p:num)))
  ==> (!(x:real) (y:real).
           (?(m:num).
                (real_abs:real->real) (x:real) =
                (real_of_num:num->real)(m:num)) /\
           (?(n:num).
                (real_abs:real->real) (y:real) =
                (real_of_num:num->real)(n:num))
           ==> (?(p:num).
                    (real_abs:real->real)
                    ((real_sub:real->real->real) (x:real) (y:real)) =
                    (real_of_num:num->real)(p:num))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sub]),10;
  !(n:num) (m:num) (x:real) (y:real).
      (y:real) = (real_of_num:num->real)(n:num)
      ==> (x:real) = (real_of_num:num->real)(m:num)
      ==> (?(p:num).
               (real_add:real->real->real) (x:real) (y:real) =
               (real_of_num:num->real)(p:num) \/
               (real_add:real->real->real) (x:real) (y:real) =
               (real_neg:real->real) ((real_of_num:num->real)(p:num))) [12]
  proof
    let n m be num;
    let x y be real;
    assume (y:real) = (real_of_num:num->real)(n:num) [13];
    assume (x:real) = (real_of_num:num->real)(m:num) [14];
    ?(p:num).
        (real_of_num:num->real)((m:num) + (n:num)) =
        (real_of_num:num->real)(p:num) \/
        (real_of_num:num->real)((m:num) + (n:num)) =
        (real_neg:real->real) ((real_of_num:num->real)(p:num)) [15]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),14,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_NEG_ADD; REAL_OF_NUM_ADD]),14,13,15;
  !(n:num) (m:num) (x:real) (y:real).
      (y:real) = (real_neg:real->real) ((real_of_num:num->real)(n:num))
      ==> (x:real) = (real_of_num:num->real)(m:num)
      ==> (?(p:num).
               (real_add:real->real->real) (x:real) (y:real) =
               (real_of_num:num->real)(p:num) \/
               (real_add:real->real->real) (x:real) (y:real) =
               (real_neg:real->real) ((real_of_num:num->real)(p:num))) [16]
  proof
    let n m be num;
    let x y be real;
    assume (y:real) =
           (real_neg:real->real) ((real_of_num:num->real)(n:num)) [17];
    assume (x:real) = (real_of_num:num->real)(m:num) [18];
    ?(p:num).
        (n:num) + (p:num) = (m:num) \/ (p:num) + (m:num) = (n:num) [19]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [LE_EXISTS; ADD_SYM; LE_CASES]),18,17;
    ?(p:num).
        (real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)(p:num)) =
        (real_of_num:num->real)(m:num) \/
        (real_add:real->real->real) ((real_of_num:num->real)(p:num))
        ((real_of_num:num->real)(m:num)) =
        (real_of_num:num->real)(n:num) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]),18,17,19;
    ?(p:num).
        (real_add:real->real->real) ((real_of_num:num->real)(m:num))
        ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
        (real_of_num:num->real)(p:num) \/
        (real_add:real->real->real) ((real_of_num:num->real)(m:num))
        ((real_neg:real->real) ((real_of_num:num->real)(n:num))) =
        (real_neg:real->real) ((real_of_num:num->real)(p:num)) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "((real_add:real->real->real) ((real_neg:real->real) (a:real)) (b:real) =\n (c:real)) =\n(real_add:real->real->real) (a:real) (c:real) =\n(b:real)");
  REAL_ARITH
    (parse_term
       "((real_add:real->real->real) (a:real) ((real_neg:real->real) (b:real)) =\n (c:real)) =\n(real_add:real->real->real) (b:real) (c:real) =\n(a:real)")]),18,17,20;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_NEG_ADD; REAL_OF_NUM_ADD]),18,17,21;
  !(n:num) (m:num) (x:real) (y:real).
      (y:real) = (real_of_num:num->real)(n:num)
      ==> (x:real) =
          (real_neg:real->real) ((real_of_num:num->real)(m:num))
      ==> (?(p:num).
               (real_add:real->real->real) (x:real) (y:real) =
               (real_of_num:num->real)(p:num) \/
               (real_add:real->real->real) (x:real) (y:real) =
               (real_neg:real->real) ((real_of_num:num->real)(p:num))) [22]
  proof
    let n m be num;
    let x y be real;
    assume (y:real) = (real_of_num:num->real)(n:num) [23];
    assume (x:real) =
           (real_neg:real->real) ((real_of_num:num->real)(m:num)) [24];
    ?(p:num).
        (m:num) + (p:num) = (n:num) \/ (p:num) + (n:num) = (m:num) [25]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [LE_EXISTS; ADD_SYM; LE_CASES]),24,23;
    ?(p:num).
        (real_add:real->real->real) ((real_of_num:num->real)(m:num))
        ((real_of_num:num->real)(p:num)) =
        (real_of_num:num->real)(n:num) \/
        (real_add:real->real->real) ((real_of_num:num->real)(p:num))
        ((real_of_num:num->real)(n:num)) =
        (real_of_num:num->real)(m:num) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]),24,23,25;
    ?(p:num).
        (real_add:real->real->real)
        ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
        ((real_of_num:num->real)(n:num)) =
        (real_of_num:num->real)(p:num) \/
        (real_add:real->real->real)
        ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
        ((real_of_num:num->real)(n:num)) =
        (real_neg:real->real) ((real_of_num:num->real)(p:num)) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "((real_add:real->real->real) ((real_neg:real->real) (a:real)) (b:real) =\n (c:real)) =\n(real_add:real->real->real) (a:real) (c:real) =\n(b:real)");
  REAL_ARITH
    (parse_term
       "((real_add:real->real->real) (a:real) ((real_neg:real->real) (b:real)) =\n (c:real)) =\n(real_add:real->real->real) (b:real) (c:real) =\n(a:real)")]),24,23,26;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_NEG_ADD; REAL_OF_NUM_ADD]),24,23,27;
  !(n:num) (m:num) (x:real) (y:real).
      (y:real) = (real_neg:real->real) ((real_of_num:num->real)(n:num))
      ==> (x:real) =
          (real_neg:real->real) ((real_of_num:num->real)(m:num))
      ==> (?(p:num).
               (real_add:real->real->real) (x:real) (y:real) =
               (real_of_num:num->real)(p:num) \/
               (real_add:real->real->real) (x:real) (y:real) =
               (real_neg:real->real) ((real_of_num:num->real)(p:num))) [28]
  proof
    let n m be num;
    let x y be real;
    assume (y:real) =
           (real_neg:real->real) ((real_of_num:num->real)(n:num)) [29];
    assume (x:real) =
           (real_neg:real->real) ((real_of_num:num->real)(m:num)) [30];
    ?(p:num).
        (real_neg:real->real)
        ((real_of_num:num->real)((m:num) + (n:num))) =
        (real_of_num:num->real)(p:num) \/
        (real_neg:real->real)
        ((real_of_num:num->real)((m:num) + (n:num))) =
        (real_neg:real->real) ((real_of_num:num->real)(p:num)) [31]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),30,29;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_NEG_ADD; REAL_OF_NUM_ADD]),30,29,31;
  !(x:real) (y:real).
      (?(m:num).
           (x:real) = (real_of_num:num->real)(m:num) \/
           (x:real) =
           (real_neg:real->real) ((real_of_num:num->real)(m:num))) /\
      (?(n:num).
           (y:real) = (real_of_num:num->real)(n:num) \/
           (y:real) =
           (real_neg:real->real) ((real_of_num:num->real)(n:num)))
      ==> (?(p:num).
               (real_add:real->real->real) (x:real) (y:real) =
               (real_of_num:num->real)(p:num) \/
               (real_add:real->real->real) (x:real) (y:real) =
               (real_neg:real->real) ((real_of_num:num->real)(p:num))) [32]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),12,16,22,28;
  !(x:real) (y:real).
      (?(m:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(m:num)) /\
      (?(n:num).
           (real_abs:real->real) (y:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(p:num).
               (real_abs:real->real)
               ((real_add:real->real->real) (x:real) (y:real)) =
               (real_of_num:num->real)(p:num)) [33] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [REAL_ARITH
     (parse_term
        "(real_le:real->real->bool) ((real_of_num:num->real)0) (a:real)\n==> ((real_abs:real->real) (x:real) = (a:real)) =\n    ((x:real) = (a:real) \\/ (x:real) = (real_neg:real->real) (a:real))");
  REAL_POS]),32;
  (!(n:num).
       ?(p:num).
           (real_abs:real->real) ((real_of_num:num->real)(n:num)) =
           (real_of_num:num->real)(p:num)) /\
  (!(x:real) (y:real).
       (?(m:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(m:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(p:num).
                (real_abs:real->real)
                ((real_mul:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(p:num))) /\
  (!(x:real) (r:num).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(p:num).
                (real_abs:real->real)
                ((real_pow:real->num->real) (x:real) (r:num)) =
                (real_of_num:num->real)(p:num))) /\
  (!(x:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(p:num).
                (real_abs:real->real) ((real_neg:real->real) (x:real)) =
                (real_of_num:num->real)(p:num))) /\
  (!(x:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(p:num).
                (real_abs:real->real) ((real_abs:real->real) (x:real)) =
                (real_of_num:num->real)(p:num))) /\
  ((!(x:real) (y:real).
        (?(m:num).
             (real_abs:real->real) (x:real) =
             (real_of_num:num->real)(m:num)) /\
        (?(n:num).
             (real_abs:real->real) (y:real) =
             (real_of_num:num->real)(n:num))
        ==> (?(p:num).
                 (real_abs:real->real)
                 ((real_add:real->real->real) (x:real) (y:real)) =
                 (real_of_num:num->real)(p:num))) /\
   (!(x:real).
        (?(n:num).
             (real_abs:real->real) (x:real) =
             (real_of_num:num->real)(n:num))
        ==> (?(p:num).
                 (real_abs:real->real) ((real_neg:real->real) (x:real)) =
                 (real_of_num:num->real)(p:num)))
   ==> (!(x:real) (y:real).
            (?(m:num).
                 (real_abs:real->real) (x:real) =
                 (real_of_num:num->real)(m:num)) /\
            (?(n:num).
                 (real_abs:real->real) (y:real) =
                 (real_of_num:num->real)(n:num))
            ==> (?(p:num).
                     (real_abs:real->real)
                     ((real_sub:real->real->real) (x:real) (y:real)) =
                     (real_of_num:num->real)(p:num)))) /\
  (!(x:real) (y:real).
       (?(m:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(m:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(p:num).
                (real_abs:real->real)
                ((real_add:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(p:num))) [34]
    by MIZ3_HOL_BRANCHES [] 7 (REPEAT CONJ_TAC),3,5,7,8,9,11,33;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "x /\\ c /\\ d /\\ e /\\ f /\\ (a /\\ e ==> b) /\\ a\n    ==> x /\\ a /\\ b /\\ c /\\ d /\\ e /\\ f"))),34;
|miz}));;

let REAL_NUM_ROUND = Miz3_inline.prove
 (`!x. &0 <= x ==> ?n. abs(x - &n) <= &1 / &2`,
  ("@binding:100/four_squares.ml:443:4:REAL_NUM_ROUND:0", {miz|!(x:real). (&0 <= x ==> (exists n. abs (x - &n) <= &1 / &2))
proof
  let x be real;
  assume &0 <= x [hyp];
  (exists n. &n * &1 <= x /\ x < &(SUC n) * &1)
  ==> (exists n. abs (x - &n) <= &1 / &2) [sufficient]
  proof
    (exists n. &n <= x /\ x < &n + &1)
    ==> (exists n. abs (x - &n) <= &1 / &2) [sufficient2]
    proof
      now [sufficient3]
        let n be num;
        thus &n <= x /\ x < &n + &1 ==> (exists n. abs (x - &n) <= &1 / &2)
        proof
          abs (x - &n) * &2 <= &1 \/ abs (x - (&n + &1)) * &2 <= &1
          ==> (exists n. abs (x - &n) <= &1 / &2) [sufficient4] by (SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH] THEN MESON_TAC [REAL_OF_NUM_ADD]), hyp;
        qed by DISCH_THEN
          ((o) MP_TAC
             (MATCH_MP
                (REAL_ARITH
                   (parse_term
                      "(real_le:real->real->bool) (a:real) (x:real) /\\\n(real_lt:real->real->bool) (x:real)\n((real_add:real->real->real) (a:real) ((real_of_num:num->real)1))\n==> (real_le:real->real->bool)\n    ((real_mul:real->real->real)\n     ((real_abs:real->real) ((real_sub:real->real->real) (x:real) (a:real)))\n    ((real_of_num:num->real)2))\n    ((real_of_num:num->real)1) \\/\n    (real_le:real->real->bool)\n    ((real_mul:real->real->real)\n     ((real_abs:real->real)\n     ((real_sub:real->real->real) (x:real)\n     ((real_add:real->real->real) (a:real) ((real_of_num:num->real)1))))\n    ((real_of_num:num->real)2))\n    ((real_of_num:num->real)1)")))), hyp, sufficient4;
      end;
    qed by DISCH_THEN (CHOOSE_THEN MP_TAC), hyp, sufficient3;
  qed by REWRITE_TAC [GSYM REAL_OF_NUM_SUC; REAL_MUL_RID], sufficient2;
qed by FIRST_ASSUM ((o) MP_TAC (MATCH_MP (MATCH_MP REAL_ARCH_LEAST REAL_LT_01))), hyp, sufficient;
|miz}));;

let REAL_POS_ABS_MIDDLE = Miz3_inline.prove
 (`!x n. &0 <= x /\ (abs(x - &n) = &1 / &2)
         ==> (x = &(n - 1) + &1 / &2) \/ (x = &n + &1 / &2)`,
  ("@binding:100/four_squares.ml:455:4:REAL_POS_ABS_MIDDLE:0", {miz|!(x:real) (n:num).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_abs:real->real)
    ((real_sub:real->real->real) (x:real)
    ((real_of_num:num->real)(n:num))) =
    (real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)
    ==> (x:real) =
        (real_add:real->real->real)
        ((real_of_num:num->real)((n:num) - 1))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) \/
        (x:real) =
        (real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) [1]
proof
  let x be real;
  let n be num;
  (n:num) = 0
  ==> (1 <= (n:num)
       ==> (real_sub:real->real->real) ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1) =
           (real_of_num:num->real)((n:num) - 1))
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_abs:real->real)
      ((real_sub:real->real->real) (x:real)
      ((real_of_num:num->real)(n:num))) =
      (real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)
  ==> (x:real) =
      (real_add:real->real->real)
      ((real_of_num:num->real)((n:num) - 1))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) \/
      (x:real) =
      (real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) [2]
  proof
    assume (n:num) = 0 [3];
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)) =
    (T:bool)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_abs:real->real)
        ((real_sub:real->real->real) (x:real)
        ((real_of_num:num->real)0)) =
        (real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)
    ==> (x:real) =
        (real_add:real->real->real) ((real_of_num:num->real)0)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) [4]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),3;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_abs:real->real)
    ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)0)) =
    (real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)
    ==> (x:real) =
        (real_add:real->real->real) ((real_of_num:num->real)0)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (REAL_RAT_REDUCE_CONV (parse_term "&0 <= &1 / &2"))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH]),3,5;
  1 <= (n:num)
  ==> (1 <= (n:num)
       ==> (real_sub:real->real->real) ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1) =
           (real_of_num:num->real)((n:num) - 1))
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_abs:real->real)
      ((real_sub:real->real->real) (x:real)
      ((real_of_num:num->real)(n:num))) =
      (real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)
  ==> (x:real) =
      (real_add:real->real->real)
      ((real_of_num:num->real)((n:num) - 1))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) \/
      (x:real) =
      (real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) [6]
  proof
    assume 1 <= (n:num) [7];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_abs:real->real)
    ((real_sub:real->real->real) (x:real)
    ((real_of_num:num->real)(n:num))) =
    (real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)
    ==> (x:real) =
        (real_sub:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) \/
        (x:real) =
        (real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) [8]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),7;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_abs:real->real)
    ((real_sub:real->real->real) (x:real)
    ((real_of_num:num->real)(n:num))) =
    (real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)
    ==> (x:real) =
        (real_sub:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2))) \/
        (x:real) =
        (real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),7,8;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_abs:real->real)
    ((real_sub:real->real->real) (x:real)
    ((real_of_num:num->real)(n:num))) =
    (real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)
    ==> (x:real) =
        (real_add:real->real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) \/
        (x:real) =
        (real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(real_add:real->real->real)\n((real_sub:real->real->real) (n:real) ((real_of_num:num->real)1))\n(a:real) =\n(real_sub:real->real->real) (n:real)\n((real_sub:real->real->real) ((real_of_num:num->real)1) (a:real))")]),7,9;
    (real_sub:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1) =
    (real_of_num:num->real)((n:num) - 1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_abs:real->real)
        ((real_sub:real->real->real) (x:real)
        ((real_of_num:num->real)(n:num))) =
        (real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)
    ==> (x:real) =
        (real_add:real->real->real)
        ((real_of_num:num->real)((n:num) - 1))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) \/
        (x:real) =
        (real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),7,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH]),7,11;
  (1 <= (n:num)
   ==> (real_sub:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1) =
       (real_of_num:num->real)((n:num) - 1))
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_abs:real->real)
      ((real_sub:real->real->real) (x:real)
      ((real_of_num:num->real)(n:num))) =
      (real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)
  ==> (x:real) =
      (real_add:real->real->real)
      ((real_of_num:num->real)((n:num) - 1))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) \/
      (x:real) =
      (real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) [12]
    by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (ARITH_RULE (parse_term "(n = 0) \\/ 1 <= n"))),2,6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "1"; parse_term "n:num"] REAL_OF_NUM_SUB)),12;
|miz}));;

let REAL_RAT_ABS_MIDDLE = Miz3_inline.prove
 (`!m n p. (abs(&m / &p - &n) = &1 / &2)
         ==> (&m / &p = &(n - 1) + &1 / &2) \/ (&m / &p = &n + &1 / &2)`,
  ("@binding:100/four_squares.ml:467:4:REAL_RAT_ABS_MIDDLE:0", {miz|!(m:num) (n:num) (p:num). (abs (&m / &p - &n) = &1 / &2
==> &m / &p = &(n - 1) + &1 / &2 \/ &m / &p = &n + &1 / &2)
proof
  let m n p be num;
  assume abs (&m / &p - &n) = &1 / &2 [hyp];
  &0 <= &m / &p /\ abs (&m / &p - &n) = &1 / &2 [sufficient] by ASM_SIMP_TAC [REAL_LE_DIV; REAL_POS], hyp;
qed by MATCH_MP_TAC REAL_POS_ABS_MIDDLE, sufficient;
|miz}));;

let AUBREY_LEMMA_4 = Miz3_inline.prove
 (`!m n p q r.
        ~(m = 0) /\ ~(m = 1) /\
        ((&n / &m) pow 2 + (&p / &m) pow 2 +
         (&q / &m) pow 2 + (&r / &m) pow 2 = &N)
        ==> ?m' n' p' q' r'.
               ~(m' = 0) /\ m' < m /\
               ((&n' / &m') pow 2 + (&p' / &m') pow 2 +
                (&q' / &m') pow 2 + (&r' / &m') pow 2 = &N)`,
  ("@binding:100/four_squares.ml:473:4:AUBREY_LEMMA_4:0", {miz|parameter N be num;
!m n p q r.
    ~(m = 0) /\
    ~(m = 1) /\
    real_add (real_pow (real_div (real_of_num n) (real_of_num m)) 2)
    (real_add (real_pow (real_div (real_of_num p) (real_of_num m)) 2)
    (real_add (real_pow (real_div (real_of_num q) (real_of_num m)) 2)
    (real_pow (real_div (real_of_num r) (real_of_num m)) 2))) =
    (real_of_num N)
    ==> (?m' n' p' q' r'.
             ~(m' = 0) /\
             m' < m /\
             real_add
             (real_pow (real_div (real_of_num n') (real_of_num m')) 2)
             (real_add
              (real_pow (real_div (real_of_num p') (real_of_num m')) 2)
             (real_add
              (real_pow (real_div (real_of_num q') (real_of_num m')) 2)
             (real_pow (real_div (real_of_num r') (real_of_num m')) 2))) =
             (real_of_num N)) [1]
proof
  !n p q r m.
      real_add (real_pow (real_div (real_of_num n) (real_of_num m)) 2)
      (real_add (real_pow (real_div (real_of_num p) (real_of_num m)) 2)
      (real_add (real_pow (real_div (real_of_num q) (real_of_num m)) 2)
      (real_pow (real_div (real_of_num r) (real_of_num m)) 2))) =
      (real_of_num N)
      ==> ~(m = 1)
      ==> ~(m = 0)
      ==> (?m' n' p' q' r'.
               ~(m' = 0) /\
               m' < m /\
               real_add
               (real_pow (real_div (real_of_num n') (real_of_num m'))
               2)
               (real_add
                (real_pow (real_div (real_of_num p') (real_of_num m'))
                2)
               (real_add
                (real_pow (real_div (real_of_num q') (real_of_num m'))
                2)
               (real_pow (real_div (real_of_num r') (real_of_num m'))
               2))) =
               (real_of_num N)) [2]
  proof
    let n p q r m be num;
    assume real_add
           (real_pow (real_div (real_of_num n) (real_of_num m)) 2)
           (real_add
            (real_pow (real_div (real_of_num p) (real_of_num m)) 2)
           (real_add
            (real_pow (real_div (real_of_num q) (real_of_num m)) 2)
           (real_pow (real_div (real_of_num r) (real_of_num m)) 2))) =
           (real_of_num N) [3];
    assume ~(m = 1) [4];
    assume ~(m = 0) [5];
    (!m' n' p' q' r'.
    ~(~(m' = 0) /\
    m' < m /\
    real_add (real_pow (real_div (real_of_num n') (real_of_num m')) 2)
    (real_add (real_pow (real_div (real_of_num p') (real_of_num m')) 2)
    (real_add (real_pow (real_div (real_of_num q') (real_of_num m')) 2)
    (real_pow (real_div (real_of_num r') (real_of_num m')) 2))) =
    (real_of_num N)))
    ==> (?m' n' p' q' r'.
    ~(m' = 0) /\
    m' < m /\
    real_add (real_pow (real_div (real_of_num n') (real_of_num m')) 2)
    (real_add (real_pow (real_div (real_of_num p') (real_of_num m')) 2)
    (real_add (real_pow (real_div (real_of_num q') (real_of_num m')) 2)
    (real_pow (real_div (real_of_num r') (real_of_num m')) 2))) =
    (real_of_num N)) [6]
    proof
      assume !m' n' p' q' r'.
                 ~(~(m' = 0) /\
                   m' < m /\
                   real_add
                   (real_pow
                    (real_div (real_of_num n') (real_of_num m'))
                   2)
                   (real_add
                    (real_pow
                     (real_div (real_of_num p') (real_of_num m'))
                    2)
                   (real_add
                    (real_pow
                     (real_div (real_of_num q') (real_of_num m'))
                    2)
                   (real_pow
                    (real_div (real_of_num r') (real_of_num m'))
                   2))) =
                   (real_of_num N)) [7];
      (?n' p' q' r'.
           real_div (real_of_num n) (real_of_num m) =
           real_add (real_of_num n')
           (real_div (real_of_num 1) (real_of_num 2)) /\
           real_div (real_of_num p) (real_of_num m) =
           real_add (real_of_num p')
           (real_div (real_of_num 1) (real_of_num 2)) /\
           real_div (real_of_num q) (real_of_num m) =
           real_add (real_of_num q')
           (real_div (real_of_num 1) (real_of_num 2)) /\
           real_div (real_of_num r) (real_of_num m) =
           real_add (real_of_num r')
           (real_div (real_of_num 1) (real_of_num 2)))
      ==> (?n' p' q' r'.
               real_lt
               (real_add
                (real_pow
                 (real_sub (real_div (real_of_num n) (real_of_num m))
                 (real_of_num n'))
                2)
               (real_add
                (real_pow
                 (real_sub (real_div (real_of_num p) (real_of_num m))
                 (real_of_num p'))
                2)
               (real_add
                (real_pow
                 (real_sub (real_div (real_of_num q) (real_of_num m))
                 (real_of_num q'))
                2)
               (real_pow
                (real_sub (real_div (real_of_num r) (real_of_num m))
                (real_of_num r'))
               2))))
               (real_of_num 1) \/
               real_add
               (real_pow
                (real_sub (real_div (real_of_num n) (real_of_num m))
                (real_of_num n'))
               2)
               (real_add
                (real_pow
                 (real_sub (real_div (real_of_num p) (real_of_num m))
                 (real_of_num p'))
                2)
               (real_add
                (real_pow
                 (real_sub (real_div (real_of_num q) (real_of_num m))
                 (real_of_num q'))
                2)
               (real_pow
                (real_sub (real_div (real_of_num r) (real_of_num m))
                (real_of_num r'))
               2))) =
               (real_of_num 1) /\
               m = 2 /\
               EVEN (n' + p' + q' + r') = EVEN N) [8]
      proof
        assume ?n' p' q' r'.
                   real_div (real_of_num n) (real_of_num m) =
                   real_add (real_of_num n')
                   (real_div (real_of_num 1) (real_of_num 2)) /\
                   real_div (real_of_num p) (real_of_num m) =
                   real_add (real_of_num p')
                   (real_div (real_of_num 1) (real_of_num 2)) /\
                   real_div (real_of_num q) (real_of_num m) =
                   real_add (real_of_num q')
                   (real_div (real_of_num 1) (real_of_num 2)) /\
                   real_div (real_of_num r) (real_of_num m) =
                   real_add (real_of_num r')
                   (real_div (real_of_num 1) (real_of_num 2)) [9];
        !r' q' p' n'.
            real_div (real_of_num r) (real_of_num m) =
            real_add (real_of_num r')
            (real_div (real_of_num 1) (real_of_num 2))
            ==> real_div (real_of_num q) (real_of_num m) =
                real_add (real_of_num q')
                (real_div (real_of_num 1) (real_of_num 2))
            ==> real_div (real_of_num p) (real_of_num m) =
                real_add (real_of_num p')
                (real_div (real_of_num 1) (real_of_num 2))
            ==> real_div (real_of_num n) (real_of_num m) =
                real_add (real_of_num n')
                (real_div (real_of_num 1) (real_of_num 2))
            ==> (?n' p' q' r'.
                     real_lt
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num n) (real_of_num m))
                       (real_of_num n'))
                      2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num p) (real_of_num m))
                       (real_of_num p'))
                      2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num q) (real_of_num m))
                       (real_of_num q'))
                      2)
                     (real_pow
                      (real_sub
                       (real_div (real_of_num r) (real_of_num m))
                      (real_of_num r'))
                     2))))
                     (real_of_num 1) \/
                     real_add
                     (real_pow
                      (real_sub
                       (real_div (real_of_num n) (real_of_num m))
                      (real_of_num n'))
                     2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num p) (real_of_num m))
                       (real_of_num p'))
                      2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num q) (real_of_num m))
                       (real_of_num q'))
                      2)
                     (real_pow
                      (real_sub
                       (real_div (real_of_num r) (real_of_num m))
                      (real_of_num r'))
                     2))) =
                     (real_of_num 1) /\
                     m = 2 /\
                     EVEN (n' + p' + q' + r') = EVEN N) [10]
        proof
          let r' q' p' n' be num;
          assume real_div (real_of_num r) (real_of_num m) =
                 real_add (real_of_num r')
                 (real_div (real_of_num 1) (real_of_num 2)) [11];
          assume real_div (real_of_num q) (real_of_num m) =
                 real_add (real_of_num q')
                 (real_div (real_of_num 1) (real_of_num 2)) [12];
          assume real_div (real_of_num p) (real_of_num m) =
                 real_add (real_of_num p')
                 (real_div (real_of_num 1) (real_of_num 2)) [13];
          assume real_div (real_of_num n) (real_of_num m) =
                 real_add (real_of_num n')
                 (real_div (real_of_num 1) (real_of_num 2)) [14];
          ~(m = 1) /\ ~(m = 0) ==> ~(2 < m) ==> m = 2 [15]
            from ARITH_TAC;
          ~(2 < m) ==> m = 2 [16]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),5,4,15;
          ~(2 < m /\
            real_add
            (real_pow (real_div (real_of_num n) (real_of_num m)) 2)
            (real_add
             (real_pow (real_div (real_of_num p) (real_of_num m)) 2)
            (real_add
             (real_pow (real_div (real_of_num q) (real_of_num m)) 2)
            (real_pow (real_div (real_of_num r) (real_of_num m)) 2))) =
            real_add
            (real_pow (real_div (real_of_num n) (real_of_num m)) 2)
            (real_add
             (real_pow (real_div (real_of_num p) (real_of_num m)) 2)
            (real_add
             (real_pow (real_div (real_of_num q) (real_of_num m)) 2)
            (real_pow (real_div (real_of_num r) (real_of_num m)) 2))))
          ==> m = 2 [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),5,4,16;
          ~(2 < m /\
            real_add
            (real_pow
             (real_add (real_of_num n')
             (real_div (real_of_num 1) (real_of_num 2)))
            2)
            (real_add
             (real_pow
              (real_add (real_of_num p')
              (real_div (real_of_num 1) (real_of_num 2)))
             2)
            (real_add
             (real_pow
              (real_add (real_of_num q')
              (real_div (real_of_num 1) (real_of_num 2)))
             2)
            (real_pow
             (real_add (real_of_num r')
             (real_div (real_of_num 1) (real_of_num 2)))
            2))) =
            (real_of_num N))
          ==> m = 2 [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) SUBST1_TAC SYM))),5,4,3,14,13,12,11,17;
          ~(2 < m /\
            real_add
            (real_pow
             (real_add
              (real_mul (real_of_num 2)
              (real_div (real_of_num n') (real_of_num 2)))
             (real_div (real_of_num 1) (real_of_num 2)))
            2)
            (real_add
             (real_pow
              (real_add
               (real_mul (real_of_num 2)
               (real_div (real_of_num p') (real_of_num 2)))
              (real_div (real_of_num 1) (real_of_num 2)))
             2)
            (real_add
             (real_pow
              (real_add
               (real_mul (real_of_num 2)
               (real_div (real_of_num q') (real_of_num 2)))
              (real_div (real_of_num 1) (real_of_num 2)))
             2)
            (real_pow
             (real_add
              (real_mul (real_of_num 2)
              (real_div (real_of_num r') (real_of_num 2)))
             (real_div (real_of_num 1) (real_of_num 2)))
            2))) =
            (real_of_num N))
          ==> m = 2 [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_DIV_LMUL; REAL_OF_NUM_EQ; ARITH_EQ]),5,4,3,14,13,12,11,18;
          ~(2 < m /\
            real_add
            (real_pow
             (real_add
              (real_mul (real_of_num 2)
              (real_mul (real_of_num n') (real_inv (real_of_num 2))))
             (real_mul (real_of_num 1) (real_inv (real_of_num 2))))
            2)
            (real_add
             (real_pow
              (real_add
               (real_mul (real_of_num 2)
               (real_mul (real_of_num p') (real_inv (real_of_num 2))))
              (real_mul (real_of_num 1) (real_inv (real_of_num 2))))
             2)
            (real_add
             (real_pow
              (real_add
               (real_mul (real_of_num 2)
               (real_mul (real_of_num q') (real_inv (real_of_num 2))))
              (real_mul (real_of_num 1) (real_inv (real_of_num 2))))
             2)
            (real_pow
             (real_add
              (real_mul (real_of_num 2)
              (real_mul (real_of_num r') (real_inv (real_of_num 2))))
             (real_mul (real_of_num 1) (real_inv (real_of_num 2))))
            2))) =
            (real_of_num N))
          ==> m = 2 [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_div]),5,4,3,14,13,12,11,19;
          ~(2 < m /\
            real_add
            (real_pow
             (real_div
              (real_add (real_mul (real_of_num 2) (real_of_num n'))
              (real_of_num 1))
             (real_of_num 2))
            2)
            (real_add
             (real_pow
              (real_div
               (real_add (real_mul (real_of_num 2) (real_of_num p'))
               (real_of_num 1))
              (real_of_num 2))
             2)
            (real_add
             (real_pow
              (real_div
               (real_add (real_mul (real_of_num 2) (real_of_num q'))
               (real_of_num 1))
              (real_of_num 2))
             2)
            (real_pow
             (real_div
              (real_add (real_mul (real_of_num 2) (real_of_num r'))
              (real_of_num 1))
             (real_of_num 2))
            2))) =
            (real_of_num N))
          ==> m = 2 [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_ADD_RDISTRIB; GSYM REAL_MUL_ASSOC]),5,4,3,14,13,12,11,20;
          ~(~(2 = 0) /\
            2 < m /\
            real_add
            (real_pow
             (real_div (real_of_num (2 * n' + 1)) (real_of_num 2))
            2)
            (real_add
             (real_pow
              (real_div (real_of_num (2 * p' + 1)) (real_of_num 2))
             2)
            (real_add
             (real_pow
              (real_div (real_of_num (2 * q' + 1)) (real_of_num 2))
             2)
            (real_pow
             (real_div (real_of_num (2 * r' + 1)) (real_of_num 2))
            2))) =
            (real_of_num N))
          ==> m = 2 [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_EQ; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL]),5,4,3,14,13,12,11,21;
          m = 2 [23] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "2";
        parse_term "2 * n' + 1";
        parse_term "2 * p' + 1";
        parse_term "2 * q' + 1";
        parse_term "2 * r' + 1"]))),5,4,3,7,14,13,12,11,22;
          real_div (real_of_num r) (real_of_num 2) =
          real_add (real_of_num r')
          (real_div (real_of_num 1) (real_of_num 2))
          ==> real_div (real_of_num q) (real_of_num 2) =
              real_add (real_of_num q')
              (real_div (real_of_num 1) (real_of_num 2))
          ==> real_div (real_of_num p) (real_of_num 2) =
              real_add (real_of_num p')
              (real_div (real_of_num 1) (real_of_num 2))
          ==> real_div (real_of_num n) (real_of_num 2) =
              real_add (real_of_num n')
              (real_div (real_of_num 1) (real_of_num 2))
          ==> (!m' n' p' q' r'.
                   ~(~(m' = 0) /\
                     m' < 2 /\
                     real_add
                     (real_pow
                      (real_div (real_of_num n') (real_of_num m'))
                     2)
                     (real_add
                      (real_pow
                       (real_div (real_of_num p') (real_of_num m'))
                      2)
                     (real_add
                      (real_pow
                       (real_div (real_of_num q') (real_of_num m'))
                      2)
                     (real_pow
                      (real_div (real_of_num r') (real_of_num m'))
                     2))) =
                     (real_of_num N)))
          ==> real_add
              (real_pow (real_div (real_of_num n) (real_of_num 2)) 2)
              (real_add
               (real_pow (real_div (real_of_num p) (real_of_num 2)) 2)
              (real_add
               (real_pow (real_div (real_of_num q) (real_of_num 2)) 2)
              (real_pow (real_div (real_of_num r) (real_of_num 2)) 2))) =
              (real_of_num N)
          ==> ~(2 = 1)
          ==> ~(2 = 0)
          ==> (?r'.
                   real_lt
                   (real_add
                    (real_pow
                     (real_sub
                      (real_div (real_of_num n) (real_of_num 2))
                     (real_of_num n'))
                    2)
                   (real_add
                    (real_pow
                     (real_sub
                      (real_div (real_of_num p) (real_of_num 2))
                     (real_of_num p'))
                    2)
                   (real_add
                    (real_pow
                     (real_sub
                      (real_div (real_of_num q) (real_of_num 2))
                     (real_of_num q'))
                    2)
                   (real_pow
                    (real_sub
                     (real_div (real_of_num r) (real_of_num 2))
                    (real_of_num r'))
                   2))))
                   (real_of_num 1) \/
                   real_add
                   (real_pow
                    (real_sub
                     (real_div (real_of_num n) (real_of_num 2))
                    (real_of_num n'))
                   2)
                   (real_add
                    (real_pow
                     (real_sub
                      (real_div (real_of_num p) (real_of_num 2))
                     (real_of_num p'))
                    2)
                   (real_add
                    (real_pow
                     (real_sub
                      (real_div (real_of_num q) (real_of_num 2))
                     (real_of_num q'))
                    2)
                   (real_pow
                    (real_sub
                     (real_div (real_of_num r) (real_of_num 2))
                    (real_of_num r'))
                   2))) =
                   (real_of_num 1) /\
                   2 = 2 /\
                   EVEN (n' + p' + q' + r') = EVEN N) [24]
          proof
            assume real_div (real_of_num r) (real_of_num 2) =
                   real_add (real_of_num r')
                   (real_div (real_of_num 1) (real_of_num 2)) [25];
            assume real_div (real_of_num q) (real_of_num 2) =
                   real_add (real_of_num q')
                   (real_div (real_of_num 1) (real_of_num 2)) [26];
            assume real_div (real_of_num p) (real_of_num 2) =
                   real_add (real_of_num p')
                   (real_div (real_of_num 1) (real_of_num 2)) [27];
            assume real_div (real_of_num n) (real_of_num 2) =
                   real_add (real_of_num n')
                   (real_div (real_of_num 1) (real_of_num 2)) [28];
            assume !m' n' p' q' r'.
                       ~(~(m' = 0) /\
                         m' < 2 /\
                         real_add
                         (real_pow
                          (real_div (real_of_num n') (real_of_num m'))
                         2)
                         (real_add
                          (real_pow
                           (real_div (real_of_num p') (real_of_num m'))
                          2)
                         (real_add
                          (real_pow
                           (real_div (real_of_num q') (real_of_num m'))
                          2)
                         (real_pow
                          (real_div (real_of_num r') (real_of_num m'))
                         2))) =
                         (real_of_num N)) [29];
            assume real_add
                   (real_pow (real_div (real_of_num n) (real_of_num 2))
                   2)
                   (real_add
                    (real_pow
                     (real_div (real_of_num p) (real_of_num 2))
                    2)
                   (real_add
                    (real_pow
                     (real_div (real_of_num q) (real_of_num 2))
                    2)
                   (real_pow (real_div (real_of_num r) (real_of_num 2))
                   2))) =
                   (real_of_num N) [30];
            assume ~(2 = 1) [31];
            assume ~(2 = 0) [32];
            (EVEN n' = EVEN p' = EVEN q' = EVEN r') = EVEN N \/
            (EVEN n' = EVEN p' = EVEN q' = ~EVEN r') = EVEN N [33]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC TAUT),32,31,30,29,28,27,26,25;
            EVEN (n' + p' + q' + r') = EVEN N \/
            EVEN (n' + p' + q' + r' + 1) = EVEN N [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EVEN_ADD; ARITH_EVEN]),32,31,30,29,28,27,26,25,33;
            EVEN (n' + p' + q' + r') = EVEN N
            ==> (?r'.
                     real_lt
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num n) (real_of_num 2))
                       (real_of_num n'))
                      2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num p) (real_of_num 2))
                       (real_of_num p'))
                      2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num q) (real_of_num 2))
                       (real_of_num q'))
                      2)
                     (real_pow
                      (real_sub
                       (real_div (real_of_num r) (real_of_num 2))
                      (real_of_num r'))
                     2))))
                     (real_of_num 1) \/
                     real_add
                     (real_pow
                      (real_sub
                       (real_div (real_of_num n) (real_of_num 2))
                      (real_of_num n'))
                     2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num p) (real_of_num 2))
                       (real_of_num p'))
                      2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num q) (real_of_num 2))
                       (real_of_num q'))
                      2)
                     (real_pow
                      (real_sub
                       (real_div (real_of_num r) (real_of_num 2))
                      (real_of_num r'))
                     2))) =
                     (real_of_num 1) /\
                     2 = 2 /\
                     EVEN (n' + p' + q' + r') = EVEN N) [35]
            proof
              assume EVEN (n' + p' + q' + r') = EVEN N [36];
              real_add
              (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
              (real_add
               (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
              (real_add
               (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
              (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2))) =
              (real_of_num 1) [37]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),32,31,30,29,28,27,26,25,36;
              real_add
              (real_pow
               (real_sub
                (real_add (real_of_num n')
                (real_div (real_of_num 1) (real_of_num 2)))
               (real_of_num n'))
              2)
              (real_add
               (real_pow
                (real_sub
                 (real_add (real_of_num p')
                 (real_div (real_of_num 1) (real_of_num 2)))
                (real_of_num p'))
               2)
              (real_add
               (real_pow
                (real_sub
                 (real_add (real_of_num q')
                 (real_div (real_of_num 1) (real_of_num 2)))
                (real_of_num q'))
               2)
              (real_pow
               (real_sub
                (real_add (real_of_num r')
                (real_div (real_of_num 1) (real_of_num 2)))
               (real_of_num r'))
              2))) =
              (real_of_num 1) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(real_sub:real->real->real) ((real_add:real->real->real) (a:real) (b:real))\n(a:real) =\n(b:real)")]),32,31,30,29,28,27,26,25,36,37;
              real_add
              (real_pow
               (real_sub (real_div (real_of_num n) (real_of_num 2))
               (real_of_num n'))
              2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num p) (real_of_num 2))
                (real_of_num p'))
               2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num q) (real_of_num 2))
                (real_of_num q'))
               2)
              (real_pow
               (real_sub (real_div (real_of_num r) (real_of_num 2))
               (real_of_num r'))
              2))) =
              (real_of_num 1) /\
              2 = 2 /\
              EVEN (n' + p' + q' + r') = EVEN N [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),32,31,30,29,28,27,26,25,36,38;
              real_lt
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num n) (real_of_num 2))
                (real_of_num n'))
               2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num p) (real_of_num 2))
                (real_of_num p'))
               2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num q) (real_of_num 2))
                (real_of_num q'))
               2)
              (real_pow
               (real_sub (real_div (real_of_num r) (real_of_num 2))
               (real_of_num r'))
              2))))
              (real_of_num 1) \/
              real_add
              (real_pow
               (real_sub (real_div (real_of_num n) (real_of_num 2))
               (real_of_num n'))
              2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num p) (real_of_num 2))
                (real_of_num p'))
               2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num q) (real_of_num 2))
                (real_of_num q'))
               2)
              (real_pow
               (real_sub (real_div (real_of_num r) (real_of_num 2))
               (real_of_num r'))
              2))) =
              (real_of_num 1) /\
              2 = 2 /\
              EVEN (n' + p' + q' + r') = EVEN N [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),32,31,30,29,28,27,26,25,36,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "r':num")),32,31,30,29,28,27,26,25,36,40;
            EVEN (n' + p' + q' + r' + 1) = EVEN N
            ==> (?r'.
                     real_lt
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num n) (real_of_num 2))
                       (real_of_num n'))
                      2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num p) (real_of_num 2))
                       (real_of_num p'))
                      2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num q) (real_of_num 2))
                       (real_of_num q'))
                      2)
                     (real_pow
                      (real_sub
                       (real_div (real_of_num r) (real_of_num 2))
                      (real_of_num r'))
                     2))))
                     (real_of_num 1) \/
                     real_add
                     (real_pow
                      (real_sub
                       (real_div (real_of_num n) (real_of_num 2))
                      (real_of_num n'))
                     2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num p) (real_of_num 2))
                       (real_of_num p'))
                      2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num q) (real_of_num 2))
                       (real_of_num q'))
                      2)
                     (real_pow
                      (real_sub
                       (real_div (real_of_num r) (real_of_num 2))
                      (real_of_num r'))
                     2))) =
                     (real_of_num 1) /\
                     2 = 2 /\
                     EVEN (n' + p' + q' + r') = EVEN N) [41]
            proof
              assume EVEN (n' + p' + q' + r' + 1) = EVEN N [42];
              real_add
              (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
              (real_add
               (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
              (real_add
               (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
              (real_pow
               (real_sub (real_div (real_of_num 1) (real_of_num 2))
               (real_of_num 1))
              2))) =
              (real_of_num 1) [43]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),32,31,30,29,28,27,26,25,42;
              real_add
              (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
              (real_add
               (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
              (real_add
               (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
              (real_pow
               (real_sub
                (real_add (real_of_num r')
                (real_div (real_of_num 1) (real_of_num 2)))
               (real_add (real_of_num r') (real_of_num 1)))
              2))) =
              (real_of_num 1) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(real_sub:real->real->real) ((real_add:real->real->real) (a:real) (b:real))\n((real_add:real->real->real) (a:real) (c:real)) =\n(real_sub:real->real->real) (b:real) (c:real)")]),32,31,30,29,28,27,26,25,42,43;
              real_add
              (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
              (real_add
               (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
              (real_add
               (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
              (real_pow
               (real_sub
                (real_add (real_of_num r')
                (real_div (real_of_num 1) (real_of_num 2)))
               (real_of_num (r' + 1)))
              2))) =
              (real_of_num 1) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD]),32,31,30,29,28,27,26,25,42,44;
              real_add
              (real_pow
               (real_sub
                (real_add (real_of_num n')
                (real_div (real_of_num 1) (real_of_num 2)))
               (real_of_num n'))
              2)
              (real_add
               (real_pow
                (real_sub
                 (real_add (real_of_num p')
                 (real_div (real_of_num 1) (real_of_num 2)))
                (real_of_num p'))
               2)
              (real_add
               (real_pow
                (real_sub
                 (real_add (real_of_num q')
                 (real_div (real_of_num 1) (real_of_num 2)))
                (real_of_num q'))
               2)
              (real_pow
               (real_sub
                (real_add (real_of_num r')
                (real_div (real_of_num 1) (real_of_num 2)))
               (real_of_num (r' + 1)))
              2))) =
              (real_of_num 1) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(real_sub:real->real->real) ((real_add:real->real->real) (a:real) (b:real))\n(a:real) =\n(b:real)")]),32,31,30,29,28,27,26,25,42,45;
              real_add
              (real_pow
               (real_sub (real_div (real_of_num n) (real_of_num 2))
               (real_of_num n'))
              2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num p) (real_of_num 2))
                (real_of_num p'))
               2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num q) (real_of_num 2))
                (real_of_num q'))
               2)
              (real_pow
               (real_sub (real_div (real_of_num r) (real_of_num 2))
               (real_of_num (r' + 1)))
              2))) =
              (real_of_num 1) /\
              2 = 2 /\
              EVEN (n' + p' + q' + r' + 1) = EVEN N [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),32,31,30,29,28,27,26,25,42,46;
              real_lt
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num n) (real_of_num 2))
                (real_of_num n'))
               2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num p) (real_of_num 2))
                (real_of_num p'))
               2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num q) (real_of_num 2))
                (real_of_num q'))
               2)
              (real_pow
               (real_sub (real_div (real_of_num r) (real_of_num 2))
               (real_of_num (r' + 1)))
              2))))
              (real_of_num 1) \/
              real_add
              (real_pow
               (real_sub (real_div (real_of_num n) (real_of_num 2))
               (real_of_num n'))
              2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num p) (real_of_num 2))
                (real_of_num p'))
               2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num q) (real_of_num 2))
                (real_of_num q'))
               2)
              (real_pow
               (real_sub (real_div (real_of_num r) (real_of_num 2))
               (real_of_num (r' + 1)))
              2))) =
              (real_of_num 1) /\
              2 = 2 /\
              EVEN (n' + p' + q' + r' + 1) = EVEN N [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),32,31,30,29,28,27,26,25,42,47;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "r' + 1")),32,31,30,29,28,27,26,25,42,48;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (SUBGOAL_THEN
  (parse_term
     "(EVEN(n' + p' + q' + r') <=> EVEN(N)) \\/\n                    (EVEN(n' + p' + q' + r' + 1) <=> EVEN(N))")
  DISJ_CASES_TAC),32,31,30,29,28,27,26,25,34,35,41;
          ?r'.
              real_lt
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num n) (real_of_num m))
                (real_of_num n'))
               2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num p) (real_of_num m))
                (real_of_num p'))
               2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num q) (real_of_num m))
                (real_of_num q'))
               2)
              (real_pow
               (real_sub (real_div (real_of_num r) (real_of_num m))
               (real_of_num r'))
              2))))
              (real_of_num 1) \/
              real_add
              (real_pow
               (real_sub (real_div (real_of_num n) (real_of_num m))
               (real_of_num n'))
              2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num p) (real_of_num m))
                (real_of_num p'))
               2)
              (real_add
               (real_pow
                (real_sub (real_div (real_of_num q) (real_of_num m))
                (real_of_num q'))
               2)
              (real_pow
               (real_sub (real_div (real_of_num r) (real_of_num m))
               (real_of_num r'))
              2))) =
              (real_of_num 1) /\
              m = 2 /\
              EVEN (n' + p' + q' + r') = EVEN N [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m = 2") SUBST_ALL_TAC),5,4,3,7,14,13,12,11,23,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "n':num"; parse_term "p':num"; parse_term "q':num"]),5,4,3,7,14,13,12,11,49;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (CHOOSE_THEN STRIP_ASSUME_TAC)),5,4,3,7,9,10;
      ~(?n' p' q' r'.
            real_div (real_of_num n) (real_of_num m) =
            real_add (real_of_num n')
            (real_div (real_of_num 1) (real_of_num 2)) /\
            real_div (real_of_num p) (real_of_num m) =
            real_add (real_of_num p')
            (real_div (real_of_num 1) (real_of_num 2)) /\
            real_div (real_of_num q) (real_of_num m) =
            real_add (real_of_num q')
            (real_div (real_of_num 1) (real_of_num 2)) /\
            real_div (real_of_num r) (real_of_num m) =
            real_add (real_of_num r')
            (real_div (real_of_num 1) (real_of_num 2)))
      ==> (?n' p' q' r'.
               real_lt
               (real_add
                (real_pow
                 (real_sub (real_div (real_of_num n) (real_of_num m))
                 (real_of_num n'))
                2)
               (real_add
                (real_pow
                 (real_sub (real_div (real_of_num p) (real_of_num m))
                 (real_of_num p'))
                2)
               (real_add
                (real_pow
                 (real_sub (real_div (real_of_num q) (real_of_num m))
                 (real_of_num q'))
                2)
               (real_pow
                (real_sub (real_div (real_of_num r) (real_of_num m))
                (real_of_num r'))
               2))))
               (real_of_num 1) \/
               real_add
               (real_pow
                (real_sub (real_div (real_of_num n) (real_of_num m))
                (real_of_num n'))
               2)
               (real_add
                (real_pow
                 (real_sub (real_div (real_of_num p) (real_of_num m))
                 (real_of_num p'))
                2)
               (real_add
                (real_pow
                 (real_sub (real_div (real_of_num q) (real_of_num m))
                 (real_of_num q'))
                2)
               (real_pow
                (real_sub (real_div (real_of_num r) (real_of_num m))
                (real_of_num r'))
               2))) =
               (real_of_num 1) /\
               m = 2 /\
               EVEN (n' + p' + q' + r') = EVEN N) [50]
      proof
        assume ~(?n' p' q' r'.
                     real_div (real_of_num n) (real_of_num m) =
                     real_add (real_of_num n')
                     (real_div (real_of_num 1) (real_of_num 2)) /\
                     real_div (real_of_num p) (real_of_num m) =
                     real_add (real_of_num p')
                     (real_div (real_of_num 1) (real_of_num 2)) /\
                     real_div (real_of_num q) (real_of_num m) =
                     real_add (real_of_num q')
                     (real_div (real_of_num 1) (real_of_num 2)) /\
                     real_div (real_of_num r) (real_of_num m) =
                     real_add (real_of_num r')
                     (real_div (real_of_num 1) (real_of_num 2))) [51];
        !n' p' q' r'.
            real_le
            (real_abs
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n')))
            (real_div (real_of_num 1) (real_of_num 2))
            ==> real_le
                (real_abs
                (real_sub (real_div (real_of_num p) (real_of_num m))
                (real_of_num p')))
                (real_div (real_of_num 1) (real_of_num 2))
            ==> real_le
                (real_abs
                (real_sub (real_div (real_of_num q) (real_of_num m))
                (real_of_num q')))
                (real_div (real_of_num 1) (real_of_num 2))
            ==> real_le
                (real_abs
                (real_sub (real_div (real_of_num r) (real_of_num m))
                (real_of_num r')))
                (real_div (real_of_num 1) (real_of_num 2))
            ==> (?n' p' q' r'.
                     real_lt
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num n) (real_of_num m))
                       (real_of_num n'))
                      2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num p) (real_of_num m))
                       (real_of_num p'))
                      2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num q) (real_of_num m))
                       (real_of_num q'))
                      2)
                     (real_pow
                      (real_sub
                       (real_div (real_of_num r) (real_of_num m))
                      (real_of_num r'))
                     2))))
                     (real_of_num 1) \/
                     real_add
                     (real_pow
                      (real_sub
                       (real_div (real_of_num n) (real_of_num m))
                      (real_of_num n'))
                     2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num p) (real_of_num m))
                       (real_of_num p'))
                      2)
                     (real_add
                      (real_pow
                       (real_sub
                        (real_div (real_of_num q) (real_of_num m))
                       (real_of_num q'))
                      2)
                     (real_pow
                      (real_sub
                       (real_div (real_of_num r) (real_of_num m))
                      (real_of_num r'))
                     2))) =
                     (real_of_num 1) /\
                     m = 2 /\
                     EVEN (n' + p' + q' + r') = EVEN N) [52]
        proof
          let n' p' q' r' be num;
          assume real_le
                 (real_abs
                 (real_sub (real_div (real_of_num n) (real_of_num m))
                 (real_of_num n')))
                 (real_div (real_of_num 1) (real_of_num 2)) [53];
          assume real_le
                 (real_abs
                 (real_sub (real_div (real_of_num p) (real_of_num m))
                 (real_of_num p')))
                 (real_div (real_of_num 1) (real_of_num 2)) [54];
          assume real_le
                 (real_abs
                 (real_sub (real_div (real_of_num q) (real_of_num m))
                 (real_of_num q')))
                 (real_div (real_of_num 1) (real_of_num 2)) [55];
          assume real_le
                 (real_abs
                 (real_sub (real_div (real_of_num r) (real_of_num m))
                 (real_of_num r')))
                 (real_div (real_of_num 1) (real_of_num 2)) [56];
          real_div (real_of_num r) (real_of_num m) =
          real_add (real_of_num (r' - 1))
          (real_div (real_of_num 1) (real_of_num 2)) \/
          real_div (real_of_num r) (real_of_num m) =
          real_add (real_of_num r')
          (real_div (real_of_num 1) (real_of_num 2))
          ==> real_div (real_of_num q) (real_of_num m) =
              real_add (real_of_num (q' - 1))
              (real_div (real_of_num 1) (real_of_num 2)) \/
              real_div (real_of_num q) (real_of_num m) =
              real_add (real_of_num q')
              (real_div (real_of_num 1) (real_of_num 2))
          ==> real_div (real_of_num p) (real_of_num m) =
              real_add (real_of_num (p' - 1))
              (real_div (real_of_num 1) (real_of_num 2)) \/
              real_div (real_of_num p) (real_of_num m) =
              real_add (real_of_num p')
              (real_div (real_of_num 1) (real_of_num 2))
          ==> real_div (real_of_num n) (real_of_num m) =
              real_add (real_of_num (n' - 1))
              (real_div (real_of_num 1) (real_of_num 2)) \/
              real_div (real_of_num n) (real_of_num m) =
              real_add (real_of_num n')
              (real_div (real_of_num 1) (real_of_num 2))
          ==> (?n' p' q' r'.
                   real_div (real_of_num n) (real_of_num m) =
                   real_add (real_of_num n')
                   (real_div (real_of_num 1) (real_of_num 2)) /\
                   real_div (real_of_num p) (real_of_num m) =
                   real_add (real_of_num p')
                   (real_div (real_of_num 1) (real_of_num 2)) /\
                   real_div (real_of_num q) (real_of_num m) =
                   real_add (real_of_num q')
                   (real_div (real_of_num 1) (real_of_num 2)) /\
                   real_div (real_of_num r) (real_of_num m) =
                   real_add (real_of_num r')
                   (real_div (real_of_num 1) (real_of_num 2))) [57]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),5,4,3,7,51,56,55,54,53;
          real_abs
          (real_sub (real_div (real_of_num n) (real_of_num m))
          (real_of_num n')) =
          real_div (real_of_num 1) (real_of_num 2) /\
          real_abs
          (real_sub (real_div (real_of_num p) (real_of_num m))
          (real_of_num p')) =
          real_div (real_of_num 1) (real_of_num 2) /\
          real_abs
          (real_sub (real_div (real_of_num q) (real_of_num m))
          (real_of_num q')) =
          real_div (real_of_num 1) (real_of_num 2) /\
          real_abs
          (real_sub (real_div (real_of_num r) (real_of_num m))
          (real_of_num r')) =
          real_div (real_of_num 1) (real_of_num 2)
          ==> (?n' p' q' r'.
                   real_div (real_of_num n) (real_of_num m) =
                   real_add (real_of_num n')
                   (real_div (real_of_num 1) (real_of_num 2)) /\
                   real_div (real_of_num p) (real_of_num m) =
                   real_add (real_of_num p')
                   (real_div (real_of_num 1) (real_of_num 2)) /\
                   real_div (real_of_num q) (real_of_num m) =
                   real_add (real_of_num q')
                   (real_div (real_of_num 1) (real_of_num 2)) /\
                   real_div (real_of_num r) (real_of_num m) =
                   real_add (real_of_num r')
                   (real_div (real_of_num 1) (real_of_num 2))) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (REPEAT_TCL CONJUNCTS_THEN ((o) MP_TAC (MATCH_MP REAL_RAT_ABS_MIDDLE)))),5,4,3,7,51,56,55,54,53,57;
          ~(?n' p' q' r'.
                real_div (real_of_num n) (real_of_num m) =
                real_add (real_of_num n')
                (real_div (real_of_num 1) (real_of_num 2)) /\
                real_div (real_of_num p) (real_of_num m) =
                real_add (real_of_num p')
                (real_div (real_of_num 1) (real_of_num 2)) /\
                real_div (real_of_num q) (real_of_num m) =
                real_add (real_of_num q')
                (real_div (real_of_num 1) (real_of_num 2)) /\
                real_div (real_of_num r) (real_of_num m) =
                real_add (real_of_num r')
                (real_div (real_of_num 1) (real_of_num 2)))
          ==> ~(real_abs
                (real_sub (real_div (real_of_num n) (real_of_num m))
                (real_of_num n')) =
                real_div (real_of_num 1) (real_of_num 2) /\
                real_abs
                (real_sub (real_div (real_of_num p) (real_of_num m))
                (real_of_num p')) =
                real_div (real_of_num 1) (real_of_num 2) /\
                real_abs
                (real_sub (real_div (real_of_num q) (real_of_num m))
                (real_of_num q')) =
                real_div (real_of_num 1) (real_of_num 2) /\
                real_abs
                (real_sub (real_div (real_of_num r) (real_of_num m))
                (real_of_num r')) =
                real_div (real_of_num 1) (real_of_num 2)) [59]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~b ==> ~a <=> a ==> b")]),5,4,3,7,51,56,55,54,53,58;
          ~(real_abs
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n')) =
            real_div (real_of_num 1) (real_of_num 2) /\
            real_abs
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p')) =
            real_div (real_of_num 1) (real_of_num 2) /\
            real_abs
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q')) =
            real_div (real_of_num 1) (real_of_num 2) /\
            real_abs
            (real_sub (real_div (real_of_num r) (real_of_num m))
            (real_of_num r')) =
            real_div (real_of_num 1) (real_of_num 2)) [60]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (check ((o) is_neg concl)))),5,4,3,7,51,56,55,54,53,59;
          ~(real_sub
            (real_abs
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n')))
            (real_div (real_of_num 1) (real_of_num 2)) =
            (real_of_num 0) /\
            real_sub
            (real_abs
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p')))
            (real_div (real_of_num 1) (real_of_num 2)) =
            (real_of_num 0) /\
            real_sub
            (real_abs
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q')))
            (real_div (real_of_num 1) (real_of_num 2)) =
            (real_of_num 0) /\
            real_sub
            (real_abs
            (real_sub (real_div (real_of_num r) (real_of_num m))
            (real_of_num r')))
            (real_div (real_of_num 1) (real_of_num 2)) =
            (real_of_num 0)) [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_0]),5,4,3,7,51,56,55,54,53,60;
          ~((real_add
             (real_abs
             (real_sub (real_div (real_of_num n) (real_of_num m))
             (real_of_num n')))
             (real_div (real_of_num 1) (real_of_num 2)) =
             (real_of_num 0) \/
             real_sub
             (real_abs
             (real_sub (real_div (real_of_num n) (real_of_num m))
             (real_of_num n')))
             (real_div (real_of_num 1) (real_of_num 2)) =
             (real_of_num 0)) /\
            (real_add
             (real_abs
             (real_sub (real_div (real_of_num p) (real_of_num m))
             (real_of_num p')))
             (real_div (real_of_num 1) (real_of_num 2)) =
             (real_of_num 0) \/
             real_sub
             (real_abs
             (real_sub (real_div (real_of_num p) (real_of_num m))
             (real_of_num p')))
             (real_div (real_of_num 1) (real_of_num 2)) =
             (real_of_num 0)) /\
            (real_add
             (real_abs
             (real_sub (real_div (real_of_num q) (real_of_num m))
             (real_of_num q')))
             (real_div (real_of_num 1) (real_of_num 2)) =
             (real_of_num 0) \/
             real_sub
             (real_abs
             (real_sub (real_div (real_of_num q) (real_of_num m))
             (real_of_num q')))
             (real_div (real_of_num 1) (real_of_num 2)) =
             (real_of_num 0)) /\
            (real_add
             (real_abs
             (real_sub (real_div (real_of_num r) (real_of_num m))
             (real_of_num r')))
             (real_div (real_of_num 1) (real_of_num 2)) =
             (real_of_num 0) \/
             real_sub
             (real_abs
             (real_sub (real_div (real_of_num r) (real_of_num m))
             (real_of_num r')))
             (real_div (real_of_num 1) (real_of_num 2)) =
             (real_of_num 0))) [62] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [REAL_ARITH
     (parse_term
        "(real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\\\n(real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)\n==> ~((real_add:real->real->real) (x:real) (y:real) =\n      (real_of_num:num->real)0)");
  REAL_ABS_POS;
  REAL_LT_DIV;
  REAL_OF_NUM_LT;
  ARITH]),5,4,3,7,51,56,55,54,53,61;
          ~(real_mul
            (real_add
             (real_abs
             (real_sub (real_div (real_of_num n) (real_of_num m))
             (real_of_num n')))
            (real_div (real_of_num 1) (real_of_num 2)))
            (real_sub
             (real_abs
             (real_sub (real_div (real_of_num n) (real_of_num m))
             (real_of_num n')))
            (real_div (real_of_num 1) (real_of_num 2))) =
            (real_of_num 0) /\
            real_mul
            (real_add
             (real_abs
             (real_sub (real_div (real_of_num p) (real_of_num m))
             (real_of_num p')))
            (real_div (real_of_num 1) (real_of_num 2)))
            (real_sub
             (real_abs
             (real_sub (real_div (real_of_num p) (real_of_num m))
             (real_of_num p')))
            (real_div (real_of_num 1) (real_of_num 2))) =
            (real_of_num 0) /\
            real_mul
            (real_add
             (real_abs
             (real_sub (real_div (real_of_num q) (real_of_num m))
             (real_of_num q')))
            (real_div (real_of_num 1) (real_of_num 2)))
            (real_sub
             (real_abs
             (real_sub (real_div (real_of_num q) (real_of_num m))
             (real_of_num q')))
            (real_div (real_of_num 1) (real_of_num 2))) =
            (real_of_num 0) /\
            real_mul
            (real_add
             (real_abs
             (real_sub (real_div (real_of_num r) (real_of_num m))
             (real_of_num r')))
            (real_div (real_of_num 1) (real_of_num 2)))
            (real_sub
             (real_abs
             (real_sub (real_div (real_of_num r) (real_of_num m))
             (real_of_num r')))
            (real_div (real_of_num 1) (real_of_num 2))) =
            (real_of_num 0)) [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ENTIRE]),5,4,3,7,51,56,55,54,53,62;
          ~(real_pow
            (real_abs
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_abs
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_abs
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_abs
            (real_sub (real_div (real_of_num r) (real_of_num m))
            (real_of_num r')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) [64]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_POW_2;
  REAL_ARITH
    (parse_term
       "((real_mul:real->real->real) (a:real) (a:real) =\n (real_mul:real->real->real) (b:real) (b:real)) =\n(real_mul:real->real->real) ((real_add:real->real->real) (a:real) (b:real))\n((real_sub:real->real->real) (a:real) (b:real)) =\n(real_of_num:num->real)0")]),5,4,3,7,51,56,55,54,53,63;
          ~(real_pow
            (real_abs
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_abs
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_abs
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_abs
            (real_sub (real_div (real_of_num r) (real_of_num m))
            (real_of_num r')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) /\
          T [65]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),5,4,3,7,51,56,55,54,53,64;
          ~(real_pow
            (real_abs
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_abs
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_abs
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_abs
            (real_sub (real_div (real_of_num r) (real_of_num m))
            (real_of_num r')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) /\
          real_le
          (real_mul (real_of_num 4)
          (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2))
          (real_of_num 1) [66]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (RAND_CONV REAL_RAT_REDUCE_CONV)),5,4,3,7,51,56,55,54,53,65;
          real_le
          (real_pow
           (real_abs
           (real_sub (real_div (real_of_num n) (real_of_num m))
           (real_of_num n')))
          2)
          (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) /\
          real_le
          (real_pow
           (real_abs
           (real_sub (real_div (real_of_num p) (real_of_num m))
           (real_of_num p')))
          2)
          (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) /\
          real_le
          (real_pow
           (real_abs
           (real_sub (real_div (real_of_num q) (real_of_num m))
           (real_of_num q')))
          2)
          (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) /\
          real_le
          (real_pow
           (real_abs
           (real_sub (real_div (real_of_num r) (real_of_num m))
           (real_of_num r')))
          2)
          (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) /\
          ~(real_pow
            (real_abs
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_abs
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_abs
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_abs
            (real_sub (real_div (real_of_num r) (real_of_num m))
            (real_of_num r')))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) /\
          real_le
          (real_mul (real_of_num 4)
          (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2))
          (real_of_num 1) [67]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_LE2; REAL_ABS_POS; REAL_LE_DIV; REAL_POS]),5,4,3,7,51,56,55,54,53,66;
          real_le
          (real_pow
           (real_sub (real_div (real_of_num n) (real_of_num m))
           (real_of_num n'))
          2)
          (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) /\
          real_le
          (real_pow
           (real_sub (real_div (real_of_num p) (real_of_num m))
           (real_of_num p'))
          2)
          (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) /\
          real_le
          (real_pow
           (real_sub (real_div (real_of_num q) (real_of_num m))
           (real_of_num q'))
          2)
          (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) /\
          real_le
          (real_pow
           (real_sub (real_div (real_of_num r) (real_of_num m))
           (real_of_num r'))
          2)
          (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) /\
          ~(real_pow
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n'))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p'))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q'))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2 /\
            real_pow
            (real_sub (real_div (real_of_num r) (real_of_num m))
            (real_of_num r'))
            2 =
            real_pow (real_div (real_of_num 1) (real_of_num 2)) 2) /\
          real_le
          (real_mul (real_of_num 4)
          (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2))
          (real_of_num 1) [68] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SYM
     (SPEC (parse_term "(real_sub:real->real->real) (a:real) (b:real)")
        REAL_POW2_ABS)]),5,4,3,7,51,56,55,54,53,67;
          ?m'.
              real_le
              (real_pow
               (real_sub (real_div (real_of_num n) (real_of_num m))
               (real_of_num n'))
              2)
              m' /\
              real_le
              (real_pow
               (real_sub (real_div (real_of_num p) (real_of_num m))
               (real_of_num p'))
              2)
              m' /\
              real_le
              (real_pow
               (real_sub (real_div (real_of_num q) (real_of_num m))
               (real_of_num q'))
              2)
              m' /\
              real_le
              (real_pow
               (real_sub (real_div (real_of_num r) (real_of_num m))
               (real_of_num r'))
              2)
              m' /\
              ~(real_pow
                (real_sub (real_div (real_of_num n) (real_of_num m))
                (real_of_num n'))
                2 =
                m' /\
                real_pow
                (real_sub (real_div (real_of_num p) (real_of_num m))
                (real_of_num p'))
                2 =
                m' /\
                real_pow
                (real_sub (real_div (real_of_num q) (real_of_num m))
                (real_of_num q'))
                2 =
                m' /\
                real_pow
                (real_sub (real_div (real_of_num r) (real_of_num m))
                (real_of_num r'))
                2 =
                m') /\
              real_le (real_mul (real_of_num 4) m') (real_of_num 1) [69]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(&1 / &2) pow 2")),5,4,3,7,51,56,55,54,53,68;
          real_lt
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n'))
           2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p'))
           2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q'))
           2)
          (real_pow
           (real_sub (real_div (real_of_num r) (real_of_num m))
           (real_of_num r'))
          2))))
          (real_of_num 1) [70]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "!(m:real).\n    (real_le:real->real->bool) (a:real) (m:real) /\\\n    (real_le:real->real->bool) (b:real) (m:real) /\\\n    (real_le:real->real->bool) (c:real) (m:real) /\\\n    (real_le:real->real->bool) (d:real) (m:real) /\\\n    ~((a:real) = (m:real) /\\\n      (b:real) = (m:real) /\\\n      (c:real) = (m:real) /\\\n      (d:real) = (m:real)) /\\\n    (real_le:real->real->bool)\n    ((real_mul:real->real->real) ((real_of_num:num->real)4) (m:real))\n    ((real_of_num:num->real)1)\n    ==> (real_lt:real->real->bool)\n        ((real_add:real->real->real) (a:real)\n        ((real_add:real->real->real) (b:real)\n        ((real_add:real->real->real) (c:real) (d:real))))\n        ((real_of_num:num->real)1)"))),5,4,3,7,51,56,55,54,53,69;
          real_lt
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n'))
           2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p'))
           2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q'))
           2)
          (real_pow
           (real_sub (real_div (real_of_num r) (real_of_num m))
           (real_of_num r'))
          2))))
          (real_of_num 1) \/
          real_add
          (real_pow
           (real_sub (real_div (real_of_num n) (real_of_num m))
           (real_of_num n'))
          2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p'))
           2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q'))
           2)
          (real_pow
           (real_sub (real_div (real_of_num r) (real_of_num m))
           (real_of_num r'))
          2))) =
          (real_of_num 1) /\
          m = 2 /\
          EVEN (n' + p' + q' + r') = EVEN N [71]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),5,4,3,7,51,56,55,54,53,70;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "n':num";
  parse_term "p':num";
  parse_term "q':num";
  parse_term "r':num"]),5,4,3,7,51,56,55,54,53,71;
        (?n.
             real_le
             (real_abs
             (real_sub (real_div (real_of_num r) (real_of_num m))
             (real_of_num n)))
             (real_div (real_of_num 1) (real_of_num 2)))
        ==> (?n.
                 real_le
                 (real_abs
                 (real_sub (real_div (real_of_num q) (real_of_num m))
                 (real_of_num n)))
                 (real_div (real_of_num 1) (real_of_num 2)))
        ==> (?n.
                 real_le
                 (real_abs
                 (real_sub (real_div (real_of_num p) (real_of_num m))
                 (real_of_num n)))
                 (real_div (real_of_num 1) (real_of_num 2)))
        ==> (?n'.
                 real_le
                 (real_abs
                 (real_sub (real_div (real_of_num n) (real_of_num m))
                 (real_of_num n')))
                 (real_div (real_of_num 1) (real_of_num 2)))
        ==> (?n' p' q' r'.
                 real_lt
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num n) (real_of_num m))
                   (real_of_num n'))
                  2)
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num p) (real_of_num m))
                   (real_of_num p'))
                  2)
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num q) (real_of_num m))
                   (real_of_num q'))
                  2)
                 (real_pow
                  (real_sub (real_div (real_of_num r) (real_of_num m))
                  (real_of_num r'))
                 2))))
                 (real_of_num 1) \/
                 real_add
                 (real_pow
                  (real_sub (real_div (real_of_num n) (real_of_num m))
                  (real_of_num n'))
                 2)
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num p) (real_of_num m))
                   (real_of_num p'))
                  2)
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num q) (real_of_num m))
                   (real_of_num q'))
                  2)
                 (real_pow
                  (real_sub (real_div (real_of_num r) (real_of_num m))
                  (real_of_num r'))
                 2))) =
                 (real_of_num 1) /\
                 m = 2 /\
                 EVEN (n' + p' + q' + r') = EVEN N) [72] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY (fun t -> DISCH_THEN (X_CHOOSE_TAC t))
  [parse_term "r':num";
  parse_term "q':num";
  parse_term "p':num";
  parse_term "n':num"]),5,4,3,7,51,52;
        (real_le (real_of_num 0)
         (real_div (real_of_num r) (real_of_num m))
         ==> (?n.
                  real_le
                  (real_abs
                  (real_sub (real_div (real_of_num r) (real_of_num m))
                  (real_of_num n)))
                  (real_div (real_of_num 1) (real_of_num 2))))
        ==> (real_le (real_of_num 0)
             (real_div (real_of_num q) (real_of_num m))
             ==> (?n.
                      real_le
                      (real_abs
                      (real_sub
                       (real_div (real_of_num q) (real_of_num m))
                      (real_of_num n)))
                      (real_div (real_of_num 1) (real_of_num 2))))
        ==> (real_le (real_of_num 0)
             (real_div (real_of_num p) (real_of_num m))
             ==> (?n.
                      real_le
                      (real_abs
                      (real_sub
                       (real_div (real_of_num p) (real_of_num m))
                      (real_of_num n)))
                      (real_div (real_of_num 1) (real_of_num 2))))
        ==> (real_le (real_of_num 0)
             (real_div (real_of_num n) (real_of_num m))
             ==> (?n'.
                      real_le
                      (real_abs
                      (real_sub
                       (real_div (real_of_num n) (real_of_num m))
                      (real_of_num n')))
                      (real_div (real_of_num 1) (real_of_num 2))))
        ==> (?n' p' q' r'.
                 real_lt
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num n) (real_of_num m))
                   (real_of_num n'))
                  2)
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num p) (real_of_num m))
                   (real_of_num p'))
                  2)
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num q) (real_of_num m))
                   (real_of_num q'))
                  2)
                 (real_pow
                  (real_sub (real_div (real_of_num r) (real_of_num m))
                  (real_of_num r'))
                 2))))
                 (real_of_num 1) \/
                 real_add
                 (real_pow
                  (real_sub (real_div (real_of_num n) (real_of_num m))
                  (real_of_num n'))
                 2)
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num p) (real_of_num m))
                   (real_of_num p'))
                  2)
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num q) (real_of_num m))
                   (real_of_num q'))
                  2)
                 (real_pow
                  (real_sub (real_div (real_of_num r) (real_of_num m))
                  (real_of_num r'))
                 2))) =
                 (real_of_num 1) /\
                 m = 2 /\
                 EVEN (n' + p' + q' + r') = EVEN N) [73]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_LE_DIV; REAL_POS]),5,4,3,7,51,72;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY (fun t -> MP_TAC (SPEC t REAL_NUM_ROUND))
  [parse_term "&n / &m";
  parse_term "&p / &m";
  parse_term "&q / &m";
  parse_term "&r / &m"]),5,4,3,7,51,73;
      ?n' p' q' r'.
          real_lt
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n'))
           2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p'))
           2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q'))
           2)
          (real_pow
           (real_sub (real_div (real_of_num r) (real_of_num m))
           (real_of_num r'))
          2))))
          (real_of_num 1) \/
          real_add
          (real_pow
           (real_sub (real_div (real_of_num n) (real_of_num m))
           (real_of_num n'))
          2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p'))
           2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q'))
           2)
          (real_pow
           (real_sub (real_div (real_of_num r) (real_of_num m))
           (real_of_num r'))
          2))) =
          (real_of_num 1) /\
          m = 2 /\
          EVEN (n' + p' + q' + r') = EVEN N [74]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term
     "?n' p' q' r'. (&n / &m = &n' + &1 / &2) /\\\n                    (&p / &m = &p' + &1 / &2) /\\\n                    (&q / &m = &q' + &1 / &2) /\\\n                    (&r / &m = &r' + &1 / &2)")),5,4,3,7,8,50;
      !n' p' q' r'.
          real_lt
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n'))
           2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p'))
           2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q'))
           2)
          (real_pow
           (real_sub (real_div (real_of_num r) (real_of_num m))
           (real_of_num r'))
          2))))
          (real_of_num 1) \/
          real_add
          (real_pow
           (real_sub (real_div (real_of_num n) (real_of_num m))
           (real_of_num n'))
          2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num p) (real_of_num m))
            (real_of_num p'))
           2)
          (real_add
           (real_pow
            (real_sub (real_div (real_of_num q) (real_of_num m))
            (real_of_num q'))
           2)
          (real_pow
           (real_sub (real_div (real_of_num r) (real_of_num m))
           (real_of_num r'))
          2))) =
          (real_of_num 1) /\
          m = 2 /\
          EVEN (n' + p' + q' + r') = EVEN N
          ==> (?m' n' p' q' r'.
                   ~(m' = 0) /\
                   m' < m /\
                   real_add
                   (real_pow
                    (real_div (real_of_num n') (real_of_num m'))
                   2)
                   (real_add
                    (real_pow
                     (real_div (real_of_num p') (real_of_num m'))
                    2)
                   (real_add
                    (real_pow
                     (real_div (real_of_num q') (real_of_num m'))
                    2)
                   (real_pow
                    (real_div (real_of_num r') (real_of_num m'))
                   2))) =
                   (real_of_num N)) [75]
      proof
        let n' p' q' r' be num;
        real_lt
        (real_add
         (real_pow
          (real_sub (real_div (real_of_num n) (real_of_num m))
          (real_of_num n'))
         2)
        (real_add
         (real_pow
          (real_sub (real_div (real_of_num p) (real_of_num m))
          (real_of_num p'))
         2)
        (real_add
         (real_pow
          (real_sub (real_div (real_of_num q) (real_of_num m))
          (real_of_num q'))
         2)
        (real_pow
         (real_sub (real_div (real_of_num r) (real_of_num m))
         (real_of_num r'))
        2))))
        (real_of_num 1) \/
        real_add
        (real_pow
         (real_sub (real_div (real_of_num n) (real_of_num m))
         (real_of_num n'))
        2)
        (real_add
         (real_pow
          (real_sub (real_div (real_of_num p) (real_of_num m))
          (real_of_num p'))
         2)
        (real_add
         (real_pow
          (real_sub (real_div (real_of_num q) (real_of_num m))
          (real_of_num q'))
         2)
        (real_pow
         (real_sub (real_div (real_of_num r) (real_of_num m))
         (real_of_num r'))
        2))) =
        (real_of_num 1) /\
        m = 2 /\
        EVEN (n' + p' + q' + r') = EVEN N
        ==> (?m' n' p' q' r'.
                 ~(m' = 0) /\
                 m' < m /\
                 real_add
                 (real_pow (real_div (real_of_num n') (real_of_num m'))
                 2)
                 (real_add
                  (real_pow
                   (real_div (real_of_num p') (real_of_num m'))
                  2)
                 (real_add
                  (real_pow
                   (real_div (real_of_num q') (real_of_num m'))
                  2)
                 (real_pow (real_div (real_of_num r') (real_of_num m'))
                 2))) =
                 (real_of_num N)) [76]
        proof
          assume real_lt
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num n) (real_of_num m))
                   (real_of_num n'))
                  2)
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num p) (real_of_num m))
                   (real_of_num p'))
                  2)
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num q) (real_of_num m))
                   (real_of_num q'))
                  2)
                 (real_pow
                  (real_sub (real_div (real_of_num r) (real_of_num m))
                  (real_of_num r'))
                 2))))
                 (real_of_num 1) \/
                 real_add
                 (real_pow
                  (real_sub (real_div (real_of_num n) (real_of_num m))
                  (real_of_num n'))
                 2)
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num p) (real_of_num m))
                   (real_of_num p'))
                  2)
                 (real_add
                  (real_pow
                   (real_sub (real_div (real_of_num q) (real_of_num m))
                   (real_of_num q'))
                  2)
                 (real_pow
                  (real_sub (real_div (real_of_num r) (real_of_num m))
                  (real_of_num r'))
                 2))) =
                 (real_of_num 1) /\
                 m = 2 /\
                 EVEN (n' + p' + q' + r') = EVEN N [77];
          !s.
              real_sub (real_of_num n)
              (real_mul (real_of_num m) (real_of_num n')) =
              s
              ==> (?m' n' p' q' r'.
                       ~(m' = 0) /\
                       m' < m /\
                       real_add
                       (real_pow
                        (real_div (real_of_num n') (real_of_num m'))
                       2)
                       (real_add
                        (real_pow
                         (real_div (real_of_num p') (real_of_num m'))
                        2)
                       (real_add
                        (real_pow
                         (real_div (real_of_num q') (real_of_num m'))
                        2)
                       (real_pow
                        (real_div (real_of_num r') (real_of_num m'))
                       2))) =
                       (real_of_num N)) [78]
          proof
            let s be real;
            assume real_sub (real_of_num n)
                   (real_mul (real_of_num m) (real_of_num n')) =
                   s [79];
            !t.
                real_sub (real_of_num p)
                (real_mul (real_of_num m) (real_of_num p')) =
                t
                ==> (?m' n' p' q' r'.
                         ~(m' = 0) /\
                         m' < m /\
                         real_add
                         (real_pow
                          (real_div (real_of_num n') (real_of_num m'))
                         2)
                         (real_add
                          (real_pow
                           (real_div (real_of_num p') (real_of_num m'))
                          2)
                         (real_add
                          (real_pow
                           (real_div (real_of_num q') (real_of_num m'))
                          2)
                         (real_pow
                          (real_div (real_of_num r') (real_of_num m'))
                         2))) =
                         (real_of_num N)) [80]
            proof
              let t be real;
              assume real_sub (real_of_num p)
                     (real_mul (real_of_num m) (real_of_num p')) =
                     t [81];
              !u.
                  real_sub (real_of_num q)
                  (real_mul (real_of_num m) (real_of_num q')) =
                  u
                  ==> (?m' n' p' q' r'.
                           ~(m' = 0) /\
                           m' < m /\
                           real_add
                           (real_pow
                            (real_div (real_of_num n')
                            (real_of_num m'))
                           2)
                           (real_add
                            (real_pow
                             (real_div (real_of_num p')
                             (real_of_num m'))
                            2)
                           (real_add
                            (real_pow
                             (real_div (real_of_num q')
                             (real_of_num m'))
                            2)
                           (real_pow
                            (real_div (real_of_num r')
                            (real_of_num m'))
                           2))) =
                           (real_of_num N)) [82]
              proof
                let u be real;
                assume real_sub (real_of_num q)
                       (real_mul (real_of_num m) (real_of_num q')) =
                       u [83];
                !v.
                    real_sub (real_of_num r)
                    (real_mul (real_of_num m) (real_of_num r')) =
                    v
                    ==> (?m' n' p' q' r'.
                             ~(m' = 0) /\
                             m' < m /\
                             real_add
                             (real_pow
                              (real_div (real_of_num n')
                              (real_of_num m'))
                             2)
                             (real_add
                              (real_pow
                               (real_div (real_of_num p')
                               (real_of_num m'))
                              2)
                             (real_add
                              (real_pow
                               (real_div (real_of_num q')
                               (real_of_num m'))
                              2)
                             (real_pow
                              (real_div (real_of_num r')
                              (real_of_num m'))
                             2))) =
                             (real_of_num N)) [84]
                proof
                  let v be real;
                  assume real_sub (real_of_num r)
                         (real_mul (real_of_num m) (real_of_num r')) =
                         v [85];
                  !N'.
                      n' EXP 2 + p' EXP 2 + q' EXP 2 + r' EXP 2 = N'
                      ==> (?m' n' p' q' r'.
                               ~(m' = 0) /\
                               m' < m /\
                               real_add
                               (real_pow
                                (real_div (real_of_num n')
                                (real_of_num m'))
                               2)
                               (real_add
                                (real_pow
                                 (real_div (real_of_num p')
                                 (real_of_num m'))
                                2)
                               (real_add
                                (real_pow
                                 (real_div (real_of_num q')
                                 (real_of_num m'))
                                2)
                               (real_pow
                                (real_div (real_of_num r')
                                (real_of_num m'))
                               2))) =
                               (real_of_num N)) [86]
                  proof
                    let N' be num;
                    assume n' EXP 2 + p' EXP 2 + q' EXP 2 + r' EXP 2 =
                           N' [87];
                    real_add (real_pow (real_of_num n') 2)
                    (real_add (real_pow (real_of_num p') 2)
                    (real_add (real_pow (real_of_num q') 2)
                    (real_pow (real_of_num r') 2))) =
                    (real_of_num N')
                    ==> (?m' n' p' q' r'.
                             ~(m' = 0) /\
                             m' < m /\
                             real_add
                             (real_pow
                              (real_div (real_of_num n')
                              (real_of_num m'))
                             2)
                             (real_add
                              (real_pow
                               (real_div (real_of_num p')
                               (real_of_num m'))
                              2)
                             (real_add
                              (real_pow
                               (real_div (real_of_num q')
                               (real_of_num m'))
                              2)
                             (real_pow
                              (real_div (real_of_num r')
                              (real_of_num m'))
                             2))) =
                             (real_of_num N)) [88]
                    proof
                      assume real_add (real_pow (real_of_num n') 2)
                             (real_add (real_pow (real_of_num p') 2)
                             (real_add (real_pow (real_of_num q') 2)
                             (real_pow (real_of_num r') 2))) =
                             (real_of_num N') [89];
                      !M.
                          2 * (n * n' + p * p' + q * q' + r * r') = M
                          ==> (?m' n' p' q' r'.
                                   ~(m' = 0) /\
                                   m' < m /\
                                   real_add
                                   (real_pow
                                    (real_div (real_of_num n')
                                    (real_of_num m'))
                                   2)
                                   (real_add
                                    (real_pow
                                     (real_div (real_of_num p')
                                     (real_of_num m'))
                                    2)
                                   (real_add
                                    (real_pow
                                     (real_div (real_of_num q')
                                     (real_of_num m'))
                                    2)
                                   (real_pow
                                    (real_div (real_of_num r')
                                    (real_of_num m'))
                                   2))) =
                                   (real_of_num N)) [90]
                      proof
                        let M be num;
                        assume 2 * (n * n' + p * p' + q * q' + r * r') =
                               M [91];
                        real_mul (real_of_num 2)
                        (real_add
                         (real_mul (real_of_num n) (real_of_num n'))
                        (real_add
                         (real_mul (real_of_num p) (real_of_num p'))
                        (real_add
                         (real_mul (real_of_num q) (real_of_num q'))
                        (real_mul (real_of_num r) (real_of_num r'))))) =
                        (real_of_num M)
                        ==> (?m' n' p' q' r'.
                                 ~(m' = 0) /\
                                 m' < m /\
                                 real_add
                                 (real_pow
                                  (real_div (real_of_num n')
                                  (real_of_num m'))
                                 2)
                                 (real_add
                                  (real_pow
                                   (real_div (real_of_num p')
                                   (real_of_num m'))
                                  2)
                                 (real_add
                                  (real_pow
                                   (real_div (real_of_num q')
                                   (real_of_num m'))
                                  2)
                                 (real_pow
                                  (real_div (real_of_num r')
                                  (real_of_num m'))
                                 2))) =
                                 (real_of_num N)) [92]
                        proof
                          assume real_mul (real_of_num 2)
                                 (real_add
                                  (real_mul (real_of_num n)
                                  (real_of_num n'))
                                 (real_add
                                  (real_mul (real_of_num p)
                                  (real_of_num p'))
                                 (real_add
                                  (real_mul (real_of_num q)
                                  (real_of_num q'))
                                 (real_mul (real_of_num r)
                                 (real_of_num r'))))) =
                                 (real_of_num M) [93];
                          real_div (real_of_num n) (real_of_num m) =
                          (real_of_num n') /\
                          real_div (real_of_num p) (real_of_num m) =
                          (real_of_num p') /\
                          real_div (real_of_num q) (real_of_num m) =
                          (real_of_num q') /\
                          real_div (real_of_num r) (real_of_num m) =
                          (real_of_num r')
                          ==> (?m' n' p' q' r'.
                                   ~(m' = 0) /\
                                   m' < m /\
                                   real_add
                                   (real_pow
                                    (real_div (real_of_num n')
                                    (real_of_num m'))
                                   2)
                                   (real_add
                                    (real_pow
                                     (real_div (real_of_num p')
                                     (real_of_num m'))
                                    2)
                                   (real_add
                                    (real_pow
                                     (real_div (real_of_num q')
                                     (real_of_num m'))
                                    2)
                                   (real_pow
                                    (real_div (real_of_num r')
                                    (real_of_num m'))
                                   2))) =
                                   (real_of_num N)) [94]
                          proof
                            assume real_div (real_of_num n)
                                   (real_of_num m) =
                                   (real_of_num n') /\
                                   real_div (real_of_num p)
                                   (real_of_num m) =
                                   (real_of_num p') /\
                                   real_div (real_of_num q)
                                   (real_of_num m) =
                                   (real_of_num q') /\
                                   real_div (real_of_num r)
                                   (real_of_num m) =
                                   (real_of_num r') [95];
                            ~(m = 1) ==> ~(m = 0) ==> 1 < m [96]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),3,77,79,81,83,85,89,93,95;
                            ~(m = 0) ==> 1 < m [97]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(m = 1)")),4,3,77,79,81,83,85,89,93,95,96;
                            1 < m [98]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(m = 0)")),5,4,3,77,79,81,83,85,89,93,95,97;
                            real_add (real_pow (real_of_num n') 2)
                            (real_add (real_pow (real_of_num p') 2)
                            (real_add (real_pow (real_of_num q') 2)
                            (real_pow (real_of_num r') 2))) =
                            real_add
                            (real_pow
                             (real_div (real_of_num n) (real_of_num m))
                            2)
                            (real_add
                             (real_pow
                              (real_div (real_of_num p)
                              (real_of_num m))
                             2)
                            (real_add
                             (real_pow
                              (real_div (real_of_num q)
                              (real_of_num m))
                             2)
                            (real_pow
                             (real_div (real_of_num r) (real_of_num m))
                            2))) [99]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,77,79,81,83,85,89,93,95;
                            real_add (real_pow (real_of_num n') 2)
                            (real_add (real_pow (real_of_num p') 2)
                            (real_add (real_pow (real_of_num q') 2)
                            (real_pow (real_of_num r') 2))) =
                            (real_of_num N) [100] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN
  (parse_term
     "(&n / &m) pow 2 + (&p / &m) pow 2 +\n         (&q / &m) pow 2 + (&r / &m) pow 2 = &N")
  ((o) SUBST1_TAC SYM)),5,4,3,77,79,81,83,85,89,93,95,99;
                            1 < m /\
                            real_add (real_pow (real_of_num n') 2)
                            (real_add (real_pow (real_of_num p') 2)
                            (real_add (real_pow (real_of_num q') 2)
                            (real_pow (real_of_num r') 2))) =
                            (real_of_num N) [101]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,77,79,81,83,85,89,93,95,98,100;
                            ~(1 = 0) /\
                            1 < m /\
                            real_add
                            (real_pow
                             (real_div (real_of_num n')
                             (real_of_num 1))
                            2)
                            (real_add
                             (real_pow
                              (real_div (real_of_num p')
                              (real_of_num 1))
                             2)
                            (real_add
                             (real_pow
                              (real_div (real_of_num q')
                              (real_of_num 1))
                             2)
                            (real_pow
                             (real_div (real_of_num r')
                             (real_of_num 1))
                            2))) =
                            (real_of_num N) [102]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_EQ; REAL_DIV_1]),5,4,3,77,79,81,83,85,89,93,95,101;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "1";
  parse_term "n':num";
  parse_term "p':num";
  parse_term "q':num";
  parse_term "r':num"]),5,4,3,77,79,81,83,85,89,93,95,102;
                          ~(real_div (real_of_num n) (real_of_num m) =
                            (real_of_num n') /\
                            real_div (real_of_num p) (real_of_num m) =
                            (real_of_num p') /\
                            real_div (real_of_num q) (real_of_num m) =
                            (real_of_num q') /\
                            real_div (real_of_num r) (real_of_num m) =
                            (real_of_num r'))
                          ==> (?m' n' p' q' r'.
                                   ~(m' = 0) /\
                                   m' < m /\
                                   real_add
                                   (real_pow
                                    (real_div (real_of_num n')
                                    (real_of_num m'))
                                   2)
                                   (real_add
                                    (real_pow
                                     (real_div (real_of_num p')
                                     (real_of_num m'))
                                    2)
                                   (real_add
                                    (real_pow
                                     (real_div (real_of_num q')
                                     (real_of_num m'))
                                    2)
                                   (real_pow
                                    (real_div (real_of_num r')
                                    (real_of_num m'))
                                   2))) =
                                   (real_of_num N)) [103]
                          proof
                            assume ~(real_div (real_of_num n)
                                     (real_of_num m) =
                                     (real_of_num n') /\
                                     real_div (real_of_num p)
                                     (real_of_num m) =
                                     (real_of_num p') /\
                                     real_div (real_of_num q)
                                     (real_of_num m) =
                                     (real_of_num q') /\
                                     real_div (real_of_num r)
                                     (real_of_num m) =
                                     (real_of_num r')) [104];
                            ~(real_sub
                              (real_div (real_of_num n)
                              (real_of_num m))
                              (real_of_num n') =
                              (real_of_num 0) /\
                              real_sub
                              (real_div (real_of_num p)
                              (real_of_num m))
                              (real_of_num p') =
                              (real_of_num 0) /\
                              real_sub
                              (real_div (real_of_num q)
                              (real_of_num m))
                              (real_of_num q') =
                              (real_of_num 0) /\
                              real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                              (real_of_num r') =
                              (real_of_num 0)) [105]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_SUB_0]),5,4,3,77,79,81,83,85,89,93,104;
                            real_le (real_of_num 0)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num n)
                              (real_of_num m))
                             (real_of_num n'))
                            2) /\
                            real_le (real_of_num 0)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num p)
                              (real_of_num m))
                             (real_of_num p'))
                            2) /\
                            real_le (real_of_num 0)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num q)
                              (real_of_num m))
                             (real_of_num q'))
                            2) /\
                            real_le (real_of_num 0)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2) /\
                            ~(real_pow
                              (real_sub
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num n'))
                              2 =
                              (real_of_num 0) /\
                              real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                              2 =
                              (real_of_num 0) /\
                              real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                              2 =
                              (real_of_num 0) /\
                              real_pow
                              (real_sub
                               (real_div (real_of_num r)
                               (real_of_num m))
                              (real_of_num r'))
                              2 =
                              (real_of_num 0)) [106]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_2; REAL_ENTIRE; REAL_LE_SQUARE]),5,4,3,77,79,81,83,85,89,93,104,105;
                            real_lt (real_of_num 0)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num n'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2)))) [107]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(real_le:real->real->bool) ((real_of_num:num->real)0) (w:real) /\\\n(real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\\\n(real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\\\n(real_le:real->real->bool) ((real_of_num:num->real)0) (z:real) /\\\n~((w:real) = (real_of_num:num->real)0 /\\\n  (x:real) = (real_of_num:num->real)0 /\\\n  (y:real) = (real_of_num:num->real)0 /\\\n  (z:real) = (real_of_num:num->real)0)\n==> (real_lt:real->real->bool) ((real_of_num:num->real)0)\n    ((real_add:real->real->real) (w:real)\n    ((real_add:real->real->real) (x:real)\n    ((real_add:real->real->real) (y:real) (z:real))))"))),5,4,3,77,79,81,83,85,89,93,104,106;
                            real_add
                            (real_pow
                             (real_sub (real_of_num n)
                             (real_mul (real_of_num m)
                             (real_of_num n')))
                            2)
                            (real_add
                             (real_pow
                              (real_sub (real_of_num p)
                              (real_mul (real_of_num m)
                              (real_of_num p')))
                             2)
                            (real_add
                             (real_pow
                              (real_sub (real_of_num q)
                              (real_mul (real_of_num m)
                              (real_of_num q')))
                             2)
                            (real_pow
                             (real_sub (real_of_num r)
                             (real_mul (real_of_num m)
                             (real_of_num r')))
                            2))) =
                            real_add (real_pow s 2)
                            (real_add (real_pow t 2)
                            (real_add (real_pow u 2) (real_pow v 2))) [108]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,79,81,83,85,89,93,104;
                            real_add
                            (real_pow
                             (real_sub (real_of_num n)
                             (real_mul (real_of_num n')
                             (real_of_num m)))
                            2)
                            (real_add
                             (real_pow
                              (real_sub (real_of_num p)
                              (real_mul (real_of_num p')
                              (real_of_num m)))
                             2)
                            (real_add
                             (real_pow
                              (real_sub (real_of_num q)
                              (real_mul (real_of_num q')
                              (real_of_num m)))
                             2)
                            (real_pow
                             (real_sub (real_of_num r)
                             (real_mul (real_of_num r')
                             (real_of_num m)))
                            2))) =
                            real_add (real_pow s 2)
                            (real_add (real_pow t 2)
                            (real_add (real_pow u 2) (real_pow v 2))) [109]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),5,4,3,79,81,83,85,89,93,104,108;
                            real_add
                            (real_pow
                             (real_sub
                              (real_mul
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num m))
                             (real_mul (real_of_num n')
                             (real_of_num m)))
                            2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_mul
                                (real_div (real_of_num p)
                                (real_of_num m))
                               (real_of_num m))
                              (real_mul (real_of_num p')
                              (real_of_num m)))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_mul
                                (real_div (real_of_num q)
                                (real_of_num m))
                               (real_of_num m))
                              (real_mul (real_of_num q')
                              (real_of_num m)))
                             2)
                            (real_pow
                             (real_sub
                              (real_mul
                               (real_div (real_of_num r)
                               (real_of_num m))
                              (real_of_num m))
                             (real_mul (real_of_num r')
                             (real_of_num m)))
                            2))) =
                            real_add (real_pow s 2)
                            (real_add (real_pow t 2)
                            (real_add (real_pow u 2) (real_pow v 2))) [110]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_EQ_0; REAL_DIV_RMUL; REAL_OF_NUM_EQ]),5,4,3,79,81,83,85,89,93,104,109;
                            real_mul
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num n'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2))))
                            (real_pow (real_of_num m) 2) =
                            real_add (real_pow s 2)
                            (real_add (real_pow t 2)
                            (real_add (real_pow u 2) (real_pow v 2))) [111]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_RDISTRIB; GSYM REAL_POW_MUL; REAL_SUB_RDISTRIB]),5,4,3,79,81,83,85,89,93,104,110;
                            ~(real_pow (real_of_num m) 2 =
                              (real_of_num 0)) /\
                            real_mul
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num n'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2))))
                            (real_pow (real_of_num m) 2) =
                            real_mul
                            (real_div
                             (real_add (real_pow s 2)
                             (real_add (real_pow t 2)
                             (real_add (real_pow u 2) (real_pow v 2))))
                            (real_pow (real_of_num m) 2))
                            (real_pow (real_of_num m) 2) [112]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_EQ_0; REAL_DIV_RMUL; REAL_OF_NUM_EQ]),5,4,3,79,81,83,85,89,93,104,111;
                            ?z.
                                ~(z = (real_of_num 0)) /\
                                real_mul
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num n)
                                   (real_of_num m))
                                  (real_of_num n'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num p)
                                   (real_of_num m))
                                  (real_of_num p'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num q)
                                   (real_of_num m))
                                  (real_of_num q'))
                                 2)
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num r)
                                  (real_of_num m))
                                 (real_of_num r'))
                                2))))
                                z =
                                real_mul
                                (real_div
                                 (real_add (real_pow s 2)
                                 (real_add (real_pow t 2)
                                 (real_add (real_pow u 2)
                                 (real_pow v 2))))
                                (real_pow (real_of_num m) 2))
                                z [113]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "(real_pow:real->num->real) ((real_of_num:num->real)(m:num)) 2")),5,4,3,79,81,83,85,89,93,104,112;
                            real_add
                            (real_pow
                             (real_sub
                              (real_div (real_of_num n)
                              (real_of_num m))
                             (real_of_num n'))
                            2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2))) =
                            real_div
                            (real_add (real_pow s 2)
                            (real_add (real_pow t 2)
                            (real_add (real_pow u 2) (real_pow v 2))))
                            (real_pow (real_of_num m) 2) [114]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_EQ_RCANCEL_IMP),5,4,3,79,81,83,85,89,93,104,113;
                            real_add
                            (real_mul
                             (real_sub (real_of_num n)
                             (real_mul (real_of_num n')
                             (real_of_num m)))
                            (real_sub (real_of_num n)
                            (real_mul (real_of_num n') (real_of_num m))))
                            (real_add
                             (real_mul
                              (real_sub (real_of_num p)
                              (real_mul (real_of_num p')
                              (real_of_num m)))
                             (real_sub (real_of_num p)
                             (real_mul (real_of_num p')
                             (real_of_num m))))
                            (real_add
                             (real_mul
                              (real_sub (real_of_num q)
                              (real_mul (real_of_num q')
                              (real_of_num m)))
                             (real_sub (real_of_num q)
                             (real_mul (real_of_num q')
                             (real_of_num m))))
                            (real_mul
                             (real_sub (real_of_num r)
                             (real_mul (real_of_num r')
                             (real_of_num m)))
                            (real_sub (real_of_num r)
                            (real_mul (real_of_num r') (real_of_num m)))))) =
                            real_sub
                            (real_add
                             (real_add
                              (real_mul (real_of_num n)
                              (real_of_num n))
                             (real_add
                              (real_mul (real_of_num p)
                              (real_of_num p))
                             (real_add
                              (real_mul (real_of_num q)
                              (real_of_num q))
                             (real_mul (real_of_num r) (real_of_num r)))))
                            (real_add
                             (real_mul (real_of_num n')
                             (real_mul (real_of_num m)
                             (real_mul (real_of_num n')
                             (real_of_num m))))
                            (real_add
                             (real_mul (real_of_num p')
                             (real_mul (real_of_num m)
                             (real_mul (real_of_num p')
                             (real_of_num m))))
                            (real_add
                             (real_mul (real_of_num q')
                             (real_mul (real_of_num m)
                             (real_mul (real_of_num q')
                             (real_of_num m))))
                            (real_mul (real_of_num r')
                            (real_mul (real_of_num m)
                            (real_mul (real_of_num r') (real_of_num m))))))))
                            (real_mul (real_of_num 2)
                            (real_mul
                             (real_add
                              (real_mul (real_of_num n)
                              (real_of_num n'))
                             (real_add
                              (real_mul (real_of_num p)
                              (real_of_num p'))
                             (real_add
                              (real_mul (real_of_num q)
                              (real_of_num q'))
                             (real_mul (real_of_num r)
                             (real_of_num r')))))
                            (real_of_num m))) [115]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,79,81,83,85,89,93,104;
                            real_add
                            (real_mul
                             (real_sub (real_of_num n)
                             (real_mul (real_of_num n')
                             (real_of_num m)))
                            (real_sub (real_of_num n)
                            (real_mul (real_of_num n') (real_of_num m))))
                            (real_add
                             (real_mul
                              (real_sub (real_of_num p)
                              (real_mul (real_of_num p')
                              (real_of_num m)))
                             (real_sub (real_of_num p)
                             (real_mul (real_of_num p')
                             (real_of_num m))))
                            (real_add
                             (real_mul
                              (real_sub (real_of_num q)
                              (real_mul (real_of_num q')
                              (real_of_num m)))
                             (real_sub (real_of_num q)
                             (real_mul (real_of_num q')
                             (real_of_num m))))
                            (real_mul
                             (real_sub (real_of_num r)
                             (real_mul (real_of_num r')
                             (real_of_num m)))
                            (real_sub (real_of_num r)
                            (real_mul (real_of_num r') (real_of_num m)))))) =
                            real_sub
                            (real_add
                             (real_add
                              (real_mul (real_of_num n)
                              (real_mul
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num m)))
                             (real_add
                              (real_mul (real_of_num p)
                              (real_mul
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num m)))
                             (real_add
                              (real_mul (real_of_num q)
                              (real_mul
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num m)))
                             (real_mul (real_of_num r)
                             (real_mul
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num m))))))
                            (real_add
                             (real_mul (real_of_num n')
                             (real_mul (real_of_num m)
                             (real_mul (real_of_num n')
                             (real_of_num m))))
                            (real_add
                             (real_mul (real_of_num p')
                             (real_mul (real_of_num m)
                             (real_mul (real_of_num p')
                             (real_of_num m))))
                            (real_add
                             (real_mul (real_of_num q')
                             (real_mul (real_of_num m)
                             (real_mul (real_of_num q')
                             (real_of_num m))))
                            (real_mul (real_of_num r')
                            (real_mul (real_of_num m)
                            (real_mul (real_of_num r') (real_of_num m))))))))
                            (real_mul (real_of_num 2)
                            (real_mul
                             (real_add
                              (real_mul (real_of_num n)
                              (real_of_num n'))
                             (real_add
                              (real_mul (real_of_num p)
                              (real_of_num p'))
                             (real_add
                              (real_mul (real_of_num q)
                              (real_of_num q'))
                             (real_mul (real_of_num r)
                             (real_of_num r')))))
                            (real_of_num m))) [116]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_DIV_RMUL; REAL_OF_NUM_EQ; ASSUME (parse_term "~(m = 0)")]),5,4,3,79,81,83,85,89,93,104,115;
                            real_add
                            (real_mul
                             (real_sub (real_of_num n)
                             (real_mul (real_of_num n')
                             (real_of_num m)))
                            (real_sub (real_of_num n)
                            (real_mul (real_of_num n') (real_of_num m))))
                            (real_add
                             (real_mul
                              (real_sub (real_of_num p)
                              (real_mul (real_of_num p')
                              (real_of_num m)))
                             (real_sub (real_of_num p)
                             (real_mul (real_of_num p')
                             (real_of_num m))))
                            (real_add
                             (real_mul
                              (real_sub (real_of_num q)
                              (real_mul (real_of_num q')
                              (real_of_num m)))
                             (real_sub (real_of_num q)
                             (real_mul (real_of_num q')
                             (real_of_num m))))
                            (real_mul
                             (real_sub (real_of_num r)
                             (real_mul (real_of_num r')
                             (real_of_num m)))
                            (real_sub (real_of_num r)
                            (real_mul (real_of_num r') (real_of_num m)))))) =
                            real_sub
                            (real_add
                             (real_add
                              (real_mul
                               (real_mul (real_of_num n)
                               (real_div (real_of_num n)
                               (real_of_num m)))
                              (real_of_num m))
                             (real_add
                              (real_mul
                               (real_mul (real_of_num p)
                               (real_div (real_of_num p)
                               (real_of_num m)))
                              (real_of_num m))
                             (real_add
                              (real_mul
                               (real_mul (real_of_num q)
                               (real_div (real_of_num q)
                               (real_of_num m)))
                              (real_of_num m))
                             (real_mul
                              (real_mul (real_of_num r)
                              (real_div (real_of_num r)
                              (real_of_num m)))
                             (real_of_num m)))))
                            (real_add
                             (real_mul
                              (real_mul
                               (real_mul (real_of_num n')
                               (real_of_num m))
                              (real_of_num n'))
                             (real_of_num m))
                            (real_add
                             (real_mul
                              (real_mul
                               (real_mul (real_of_num p')
                               (real_of_num m))
                              (real_of_num p'))
                             (real_of_num m))
                            (real_add
                             (real_mul
                              (real_mul
                               (real_mul (real_of_num q')
                               (real_of_num m))
                              (real_of_num q'))
                             (real_of_num m))
                            (real_mul
                             (real_mul
                              (real_mul (real_of_num r')
                              (real_of_num m))
                             (real_of_num r'))
                            (real_of_num m))))))
                            (real_mul
                             (real_mul (real_of_num 2)
                             (real_add
                              (real_mul (real_of_num n)
                              (real_of_num n'))
                             (real_add
                              (real_mul (real_of_num p)
                              (real_of_num p'))
                             (real_add
                              (real_mul (real_of_num q)
                              (real_of_num q'))
                             (real_mul (real_of_num r)
                             (real_of_num r'))))))
                            (real_of_num m)) [117]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),5,4,3,79,81,83,85,89,93,104,116;
                            real_add
                            (real_mul
                             (real_sub
                              (real_mul
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num m))
                             (real_mul (real_of_num n')
                             (real_of_num m)))
                            (real_sub
                             (real_mul
                              (real_div (real_of_num n)
                              (real_of_num m))
                             (real_of_num m))
                            (real_mul (real_of_num n') (real_of_num m))))
                            (real_add
                             (real_mul
                              (real_sub
                               (real_mul
                                (real_div (real_of_num p)
                                (real_of_num m))
                               (real_of_num m))
                              (real_mul (real_of_num p')
                              (real_of_num m)))
                             (real_sub
                              (real_mul
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num m))
                             (real_mul (real_of_num p')
                             (real_of_num m))))
                            (real_add
                             (real_mul
                              (real_sub
                               (real_mul
                                (real_div (real_of_num q)
                                (real_of_num m))
                               (real_of_num m))
                              (real_mul (real_of_num q')
                              (real_of_num m)))
                             (real_sub
                              (real_mul
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num m))
                             (real_mul (real_of_num q')
                             (real_of_num m))))
                            (real_mul
                             (real_sub
                              (real_mul
                               (real_div (real_of_num r)
                               (real_of_num m))
                              (real_of_num m))
                             (real_mul (real_of_num r')
                             (real_of_num m)))
                            (real_sub
                             (real_mul
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num m))
                            (real_mul (real_of_num r') (real_of_num m)))))) =
                            real_sub
                            (real_add
                             (real_add
                              (real_mul
                               (real_mul
                                (real_mul
                                 (real_div (real_of_num n)
                                 (real_of_num m))
                                (real_of_num m))
                               (real_div (real_of_num n)
                               (real_of_num m)))
                              (real_of_num m))
                             (real_add
                              (real_mul
                               (real_mul
                                (real_mul
                                 (real_div (real_of_num p)
                                 (real_of_num m))
                                (real_of_num m))
                               (real_div (real_of_num p)
                               (real_of_num m)))
                              (real_of_num m))
                             (real_add
                              (real_mul
                               (real_mul
                                (real_mul
                                 (real_div (real_of_num q)
                                 (real_of_num m))
                                (real_of_num m))
                               (real_div (real_of_num q)
                               (real_of_num m)))
                              (real_of_num m))
                             (real_mul
                              (real_mul
                               (real_mul
                                (real_div (real_of_num r)
                                (real_of_num m))
                               (real_of_num m))
                              (real_div (real_of_num r)
                              (real_of_num m)))
                             (real_of_num m)))))
                            (real_add
                             (real_mul
                              (real_mul
                               (real_mul (real_of_num n')
                               (real_of_num m))
                              (real_of_num n'))
                             (real_of_num m))
                            (real_add
                             (real_mul
                              (real_mul
                               (real_mul (real_of_num p')
                               (real_of_num m))
                              (real_of_num p'))
                             (real_of_num m))
                            (real_add
                             (real_mul
                              (real_mul
                               (real_mul (real_of_num q')
                               (real_of_num m))
                              (real_of_num q'))
                             (real_of_num m))
                            (real_mul
                             (real_mul
                              (real_mul (real_of_num r')
                              (real_of_num m))
                             (real_of_num r'))
                            (real_of_num m))))))
                            (real_mul
                             (real_mul
                              (real_div
                               (real_mul (real_of_num 2)
                               (real_add
                                (real_mul (real_of_num n)
                                (real_of_num n'))
                               (real_add
                                (real_mul (real_of_num p)
                                (real_of_num p'))
                               (real_add
                                (real_mul (real_of_num q)
                                (real_of_num q'))
                               (real_mul (real_of_num r)
                               (real_of_num r'))))))
                              (real_of_num m))
                             (real_of_num m))
                            (real_of_num m)) [118]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_DIV_RMUL; REAL_OF_NUM_EQ; ASSUME (parse_term "~(m = 0)")]),5,4,3,79,81,83,85,89,93,104,117;
                            real_add
                            (real_pow
                             (real_sub
                              (real_mul
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num m))
                             (real_mul (real_of_num n')
                             (real_of_num m)))
                            2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_mul
                                (real_div (real_of_num p)
                                (real_of_num m))
                               (real_of_num m))
                              (real_mul (real_of_num p')
                              (real_of_num m)))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_mul
                                (real_div (real_of_num q)
                                (real_of_num m))
                               (real_of_num m))
                              (real_mul (real_of_num q')
                              (real_of_num m)))
                             2)
                            (real_pow
                             (real_sub
                              (real_mul
                               (real_div (real_of_num r)
                               (real_of_num m))
                              (real_of_num m))
                             (real_mul (real_of_num r')
                             (real_of_num m)))
                            2))) =
                            real_sub
                            (real_add
                             (real_add
                              (real_pow
                               (real_mul
                                (real_div (real_of_num n)
                                (real_of_num m))
                               (real_of_num m))
                              2)
                             (real_add
                              (real_pow
                               (real_mul
                                (real_div (real_of_num p)
                                (real_of_num m))
                               (real_of_num m))
                              2)
                             (real_add
                              (real_pow
                               (real_mul
                                (real_div (real_of_num q)
                                (real_of_num m))
                               (real_of_num m))
                              2)
                             (real_pow
                              (real_mul
                               (real_div (real_of_num r)
                               (real_of_num m))
                              (real_of_num m))
                             2))))
                            (real_add
                             (real_pow
                              (real_mul (real_of_num n')
                              (real_of_num m))
                             2)
                            (real_add
                             (real_pow
                              (real_mul (real_of_num p')
                              (real_of_num m))
                             2)
                            (real_add
                             (real_pow
                              (real_mul (real_of_num q')
                              (real_of_num m))
                             2)
                            (real_pow
                             (real_mul (real_of_num r')
                             (real_of_num m))
                            2)))))
                            (real_mul
                             (real_div
                              (real_mul (real_of_num 2)
                              (real_add
                               (real_mul (real_of_num n)
                               (real_of_num n'))
                              (real_add
                               (real_mul (real_of_num p)
                               (real_of_num p'))
                              (real_add
                               (real_mul (real_of_num q)
                               (real_of_num q'))
                              (real_mul (real_of_num r)
                              (real_of_num r'))))))
                             (real_of_num m))
                            (real_pow (real_of_num m) 2)) [119]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_2; REAL_MUL_ASSOC]),5,4,3,79,81,83,85,89,93,104,118;
                            real_mul
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num n'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2))))
                            (real_pow (real_of_num m) 2) =
                            real_mul
                            (real_sub
                             (real_add
                              (real_add
                               (real_pow
                                (real_div (real_of_num n)
                                (real_of_num m))
                               2)
                              (real_add
                               (real_pow
                                (real_div (real_of_num p)
                                (real_of_num m))
                               2)
                              (real_add
                               (real_pow
                                (real_div (real_of_num q)
                                (real_of_num m))
                               2)
                              (real_pow
                               (real_div (real_of_num r)
                               (real_of_num m))
                              2))))
                             (real_add (real_pow (real_of_num n') 2)
                             (real_add (real_pow (real_of_num p') 2)
                             (real_add (real_pow (real_of_num q') 2)
                             (real_pow (real_of_num r') 2)))))
                            (real_div
                             (real_mul (real_of_num 2)
                             (real_add
                              (real_mul (real_of_num n)
                              (real_of_num n'))
                             (real_add
                              (real_mul (real_of_num p)
                              (real_of_num p'))
                             (real_add
                              (real_mul (real_of_num q)
                              (real_of_num q'))
                             (real_mul (real_of_num r)
                             (real_of_num r'))))))
                            (real_of_num m)))
                            (real_pow (real_of_num m) 2) [120]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_RDISTRIB; GSYM REAL_POW_MUL; REAL_SUB_RDISTRIB]),5,4,3,79,81,83,85,89,93,104,119;
                            real_mul
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num n'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2))))
                            (real_pow (real_of_num m) 2) =
                            real_mul
                            (real_sub
                             (real_add (real_of_num N)
                             (real_of_num N'))
                            (real_div (real_of_num M) (real_of_num m)))
                            (real_pow (real_of_num m) 2) [121]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM
     (ASSUME
        (parse_term
           "(&n / &m) pow 2 + (&p / &m) pow 2 +\n                             (&q / &m) pow 2 + (&r / &m) pow 2 = &N"));
  GSYM
    (ASSUME
       (parse_term
          "(real_add:real->real->real)\n((real_pow:real->num->real) ((real_of_num:num->real)(n':num)) 2)\n((real_add:real->real->real)\n ((real_pow:real->num->real) ((real_of_num:num->real)(p':num)) 2)\n((real_add:real->real->real)\n ((real_pow:real->num->real) ((real_of_num:num->real)(q':num)) 2)\n((real_pow:real->num->real) ((real_of_num:num->real)(r':num)) 2))) =\n(real_of_num:num->real)(N':num)"));
  GSYM
    (ASSUME
       (parse_term
          "(real_mul:real->real->real) ((real_of_num:num->real)2)\n((real_add:real->real->real)\n ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))\n ((real_of_num:num->real)(n':num)))\n((real_add:real->real->real)\n ((real_mul:real->real->real) ((real_of_num:num->real)(p:num))\n ((real_of_num:num->real)(p':num)))\n((real_add:real->real->real)\n ((real_mul:real->real->real) ((real_of_num:num->real)(q:num))\n ((real_of_num:num->real)(q':num)))\n((real_mul:real->real->real) ((real_of_num:num->real)(r:num))\n((real_of_num:num->real)(r':num)))))) =\n(real_of_num:num->real)(M:num)"))]),5,4,3,79,81,83,85,89,93,104,120;
                            ~(real_pow (real_of_num m) 2 =
                              (real_of_num 0)) /\
                            real_mul
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num n'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2))))
                            (real_pow (real_of_num m) 2) =
                            real_mul
                            (real_sub
                             (real_add (real_of_num N)
                             (real_of_num N'))
                            (real_div (real_of_num M) (real_of_num m)))
                            (real_pow (real_of_num m) 2) [122]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_EQ_0; REAL_DIV_RMUL; REAL_OF_NUM_EQ]),5,4,3,79,81,83,85,89,93,104,121;
                            ?z.
                                ~(z = (real_of_num 0)) /\
                                real_mul
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num n)
                                   (real_of_num m))
                                  (real_of_num n'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num p)
                                   (real_of_num m))
                                  (real_of_num p'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num q)
                                   (real_of_num m))
                                  (real_of_num q'))
                                 2)
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num r)
                                  (real_of_num m))
                                 (real_of_num r'))
                                2))))
                                z =
                                real_mul
                                (real_sub
                                 (real_add (real_of_num N)
                                 (real_of_num N'))
                                (real_div (real_of_num M)
                                (real_of_num m)))
                                z [123]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "(real_pow:real->num->real) ((real_of_num:num->real)(m:num)) 2")),5,4,3,79,81,83,85,89,93,104,122;
                            real_add
                            (real_pow
                             (real_sub
                              (real_div (real_of_num n)
                              (real_of_num m))
                             (real_of_num n'))
                            2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2))) =
                            real_sub
                            (real_add (real_of_num N) (real_of_num N'))
                            (real_div (real_of_num M) (real_of_num m)) [124]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_EQ_RCANCEL_IMP),5,4,3,79,81,83,85,89,93,104,123;
                            real_add
                            (real_pow
                             (real_sub
                              (real_div (real_of_num n)
                              (real_of_num m))
                             (real_of_num n'))
                            2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2))) =
                            real_sub
                            (real_add (real_of_num N) (real_of_num N'))
                            (real_div (real_of_num M) (real_of_num m))
                            ==> real_add
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num n)
                                  (real_of_num m))
                                 (real_of_num n'))
                                2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num p)
                                   (real_of_num m))
                                  (real_of_num p'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num q)
                                   (real_of_num m))
                                  (real_of_num q'))
                                 2)
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num r)
                                  (real_of_num m))
                                 (real_of_num r'))
                                2))) =
                                real_div
                                (real_add (real_pow s 2)
                                (real_add (real_pow t 2)
                                (real_add (real_pow u 2)
                                (real_pow v 2))))
                                (real_pow (real_of_num m) 2)
                            ==> real_lt
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num n)
                                   (real_of_num m))
                                  (real_of_num n'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num p)
                                   (real_of_num m))
                                  (real_of_num p'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num q)
                                   (real_of_num m))
                                  (real_of_num q'))
                                 2)
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num r)
                                  (real_of_num m))
                                 (real_of_num r'))
                                2))))
                                (real_of_num 1) \/
                                real_add
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num n)
                                  (real_of_num m))
                                 (real_of_num n'))
                                2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num p)
                                   (real_of_num m))
                                  (real_of_num p'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num q)
                                   (real_of_num m))
                                  (real_of_num q'))
                                 2)
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num r)
                                  (real_of_num m))
                                 (real_of_num r'))
                                2))) =
                                (real_of_num 1) /\
                                m = 2 /\
                                EVEN (n' + p' + q' + r') = EVEN N
                            ==> real_lt (real_of_num 0)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num n)
                                   (real_of_num m))
                                  (real_of_num n'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num p)
                                   (real_of_num m))
                                  (real_of_num p'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num q)
                                   (real_of_num m))
                                  (real_of_num q'))
                                 2)
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num r)
                                  (real_of_num m))
                                 (real_of_num r'))
                                2))))
                            ==> (?m' n' p' q' r'.
                                     ~(m' = 0) /\
                                     m' < m /\
                                     real_add
                                     (real_pow
                                      (real_div (real_of_num n')
                                      (real_of_num m'))
                                     2)
                                     (real_add
                                      (real_pow
                                       (real_div (real_of_num p')
                                       (real_of_num m'))
                                      2)
                                     (real_add
                                      (real_pow
                                       (real_div (real_of_num q')
                                       (real_of_num m'))
                                      2)
                                     (real_pow
                                      (real_div (real_of_num r')
                                      (real_of_num m'))
                                     2))) =
                                     (real_of_num N)) [125]
                            proof
                              assume real_add
                                     (real_pow
                                      (real_sub
                                       (real_div (real_of_num n)
                                       (real_of_num m))
                                      (real_of_num n'))
                                     2)
                                     (real_add
                                      (real_pow
                                       (real_sub
                                        (real_div (real_of_num p)
                                        (real_of_num m))
                                       (real_of_num p'))
                                      2)
                                     (real_add
                                      (real_pow
                                       (real_sub
                                        (real_div (real_of_num q)
                                        (real_of_num m))
                                       (real_of_num q'))
                                      2)
                                     (real_pow
                                      (real_sub
                                       (real_div (real_of_num r)
                                       (real_of_num m))
                                      (real_of_num r'))
                                     2))) =
                                     real_sub
                                     (real_add (real_of_num N)
                                     (real_of_num N'))
                                     (real_div (real_of_num M)
                                     (real_of_num m)) [126];
                              real_lt (real_of_num M)
                              (real_mul
                               (real_add (real_of_num N)
                               (real_of_num N'))
                              (real_of_num m))
                              ==> real_lt
                                  (real_sub
                                   (real_mul
                                    (real_add (real_of_num N)
                                    (real_of_num N'))
                                   (real_of_num m))
                                  (real_of_num M))
                                  (real_of_num m) \/
                                  real_sub
                                  (real_mul
                                   (real_add (real_of_num N)
                                   (real_of_num N'))
                                  (real_of_num m))
                                  (real_of_num M) =
                                  (real_of_num m) /\
                                  m = 2 /\
                                  EVEN (n' + p' + q' + r') = EVEN N
                              ==> real_sub
                                  (real_add (real_of_num N)
                                  (real_of_num N'))
                                  (real_div (real_of_num M)
                                  (real_of_num m)) =
                                  real_div
                                  (real_add (real_pow s 2)
                                  (real_add (real_pow t 2)
                                  (real_add (real_pow u 2)
                                  (real_pow v 2))))
                                  (real_pow (real_of_num m) 2)
                              ==> (?m' n' p' q' r'.
                                       ~(m' = 0) /\
                                       m' < m /\
                                       real_add
                                       (real_pow
                                        (real_div (real_of_num n')
                                        (real_of_num m'))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num p')
                                         (real_of_num m'))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num q')
                                         (real_of_num m'))
                                        2)
                                       (real_pow
                                        (real_div (real_of_num r')
                                        (real_of_num m'))
                                       2))) =
                                       (real_of_num N)) [127]
                              proof
                                assume real_lt (real_of_num M)
                                       (real_mul
                                        (real_add (real_of_num N)
                                        (real_of_num N'))
                                       (real_of_num m)) [128];
                                assume real_lt
                                       (real_sub
                                        (real_mul
                                         (real_add (real_of_num N)
                                         (real_of_num N'))
                                        (real_of_num m))
                                       (real_of_num M))
                                       (real_of_num m) \/
                                       real_sub
                                       (real_mul
                                        (real_add (real_of_num N)
                                        (real_of_num N'))
                                       (real_of_num m))
                                       (real_of_num M) =
                                       (real_of_num m) /\
                                       m = 2 /\
                                       EVEN (n' + p' + q' + r') =
                                       EVEN N [129];
                                assume real_sub
                                       (real_add (real_of_num N)
                                       (real_of_num N'))
                                       (real_div (real_of_num M)
                                       (real_of_num m)) =
                                       real_div
                                       (real_add (real_pow s 2)
                                       (real_add (real_pow t 2)
                                       (real_add (real_pow u 2)
                                       (real_pow v 2))))
                                       (real_pow (real_of_num m) 2) [130];
                                !m'.
                                    (N + N') * m - M = m'
                                    ==> real_sub
                                        (real_mul
                                         (real_mul
                                          (real_add (real_of_num N)
                                          (real_of_num N'))
                                         (real_of_num m))
                                        (real_of_num m))
                                        (real_mul (real_of_num M)
                                        (real_of_num m)) =
                                        real_add (real_pow s 2)
                                        (real_add (real_pow t 2)
                                        (real_add (real_pow u 2)
                                        (real_pow v 2)))
                                    ==> (?m' n' p' q' r'.
                                             ~(m' = 0) /\
                                             m' < m /\
                                             real_add
                                             (real_pow
                                              (real_div
                                               (real_of_num n')
                                              (real_of_num m'))
                                             2)
                                             (real_add
                                              (real_pow
                                               (real_div
                                                (real_of_num p')
                                               (real_of_num m'))
                                              2)
                                             (real_add
                                              (real_pow
                                               (real_div
                                                (real_of_num q')
                                               (real_of_num m'))
                                              2)
                                             (real_pow
                                              (real_div
                                               (real_of_num r')
                                              (real_of_num m'))
                                             2))) =
                                             (real_of_num N)) [131]
                                proof
                                  let m' be num;
                                  assume (N + N') * m - M = m' [132];
                                  real_le (real_of_num M)
                                  (real_mul
                                   (real_add (real_of_num N)
                                   (real_of_num N'))
                                  (real_of_num m)) [133]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LT_IMP_LE]),5,4,3,79,81,83,85,89,93,104,126,129,128,132;
                                  M <= (N + N') * m [134]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL]),5,4,3,79,81,83,85,89,93,104,126,129,128,132,133;
                                  real_sub (real_of_num ((N + N') * m))
                                  (real_of_num M) =
                                  (real_of_num ((N + N') * m - M)) [135]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_OF_NUM_SUB),5,4,3,79,81,83,85,89,93,104,126,129,128,132,134;
                                  real_sub
                                  (real_mul
                                   (real_add (real_of_num N)
                                   (real_of_num N'))
                                  (real_of_num m))
                                  (real_of_num M) =
                                  (real_of_num ((N + N') * m - M)) [136]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_MUL]),5,4,3,79,81,83,85,89,93,104,126,129,128,132,135;
                                  real_sub
                                  (real_mul
                                   (real_add (real_of_num N)
                                   (real_of_num N'))
                                  (real_of_num m))
                                  (real_of_num M) =
                                  (real_of_num m') [137]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "m'"),5,4,3,79,81,83,85,89,93,104,126,129,128,132,136;
                                  real_sub
                                  (real_mul
                                   (real_add (real_of_num N)
                                   (real_of_num N'))
                                  (real_of_num m))
                                  (real_of_num M) =
                                  (real_of_num m')
                                  ==> (N + N') * m - M = m'
                                  ==> real_lt (real_of_num M)
                                      (real_mul
                                       (real_add (real_of_num N)
                                       (real_of_num N'))
                                      (real_of_num m))
                                  ==> real_lt (real_of_num m')
                                      (real_of_num m) \/
                                      (real_of_num m') =
                                      (real_of_num m) /\
                                      m = 2 /\
                                      EVEN (n' + p' + q' + r') = EVEN N
                                  ==> real_sub
                                      (real_mul
                                       (real_mul
                                        (real_add (real_of_num N)
                                        (real_of_num N'))
                                       (real_of_num m))
                                      (real_of_num m))
                                      (real_mul (real_of_num M)
                                      (real_of_num m)) =
                                      real_add (real_pow s 2)
                                      (real_add (real_pow t 2)
                                      (real_add (real_pow u 2)
                                      (real_pow v 2)))
                                  ==> (?m' n' p' q' r'.
                                           ~(m' = 0) /\
                                           m' < m /\
                                           real_add
                                           (real_pow
                                            (real_div (real_of_num n')
                                            (real_of_num m'))
                                           2)
                                           (real_add
                                            (real_pow
                                             (real_div (real_of_num p')
                                             (real_of_num m'))
                                            2)
                                           (real_add
                                            (real_pow
                                             (real_div (real_of_num q')
                                             (real_of_num m'))
                                            2)
                                           (real_pow
                                            (real_div (real_of_num r')
                                            (real_of_num m'))
                                           2))) =
                                           (real_of_num N)) [138]
                                  proof
                                    assume real_sub
                                           (real_mul
                                            (real_add (real_of_num N)
                                            (real_of_num N'))
                                           (real_of_num m))
                                           (real_of_num M) =
                                           (real_of_num m') [139];
                                    assume (N + N') * m - M = m' [140];
                                    assume real_lt (real_of_num M)
                                           (real_mul
                                            (real_add (real_of_num N)
                                            (real_of_num N'))
                                           (real_of_num m)) [141];
                                    assume real_lt (real_of_num m')
                                           (real_of_num m) \/
                                           (real_of_num m') =
                                           (real_of_num m) /\
                                           m = 2 /\
                                           EVEN (n' + p' + q' + r') =
                                           EVEN N [142];
                                    real_add (real_pow s 2)
                                    (real_add (real_pow t 2)
                                    (real_add (real_pow u 2)
                                    (real_pow v 2))) =
                                    real_mul (real_of_num m')
                                    (real_of_num m)
                                    ==> (?m' n' p' q' r'.
                                             ~(m' = 0) /\
                                             m' < m /\
                                             real_add
                                             (real_pow
                                              (real_div
                                               (real_of_num n')
                                              (real_of_num m'))
                                             2)
                                             (real_add
                                              (real_pow
                                               (real_div
                                                (real_of_num p')
                                               (real_of_num m'))
                                              2)
                                             (real_add
                                              (real_pow
                                               (real_div
                                                (real_of_num q')
                                               (real_of_num m'))
                                              2)
                                             (real_pow
                                              (real_div
                                               (real_of_num r')
                                              (real_of_num m'))
                                             2))) =
                                             (real_of_num N)) [143]
                                    proof
                                      assume real_add (real_pow s 2)
                                             (real_add (real_pow t 2)
                                             (real_add (real_pow u 2)
                                             (real_pow v 2))) =
                                             real_mul (real_of_num m')
                                             (real_of_num m) [144];
                                      ~(real_sub
                                        (real_mul
                                         (real_add (real_of_num N)
                                         (real_of_num N'))
                                        (real_of_num m))
                                        (real_of_num M) =
                                        (real_of_num 0)) [145]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(real_lt:real->real->bool) (b:real) (a:real)\n==> ~((real_sub:real->real->real) (a:real) (b:real) =\n      (real_of_num:num->real)0)"))),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,141;
                                      ~((real_of_num m') =
                                        (real_of_num 0)) [146]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM
     (ASSUME
        (parse_term
           "(real_sub:real->real->real)\n((real_mul:real->real->real)\n ((real_add:real->real->real) ((real_of_num:num->real)(N:num))\n ((real_of_num:num->real)(N':num)))\n((real_of_num:num->real)(m:num)))\n((real_of_num:num->real)(M:num)) =\n(real_of_num:num->real)(m':num)"))]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,145;
                                      ~(m' = 0) [147]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_EQ]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,146;
                                      ~(m' = 0)
                                      ==> (?m' n' p' q' r'.
                                               ~(m' = 0) /\
                                               m' < m /\
                                               real_add
                                               (real_pow
                                                (real_div
                                                 (real_of_num n')
                                                (real_of_num m'))
                                               2)
                                               (real_add
                                                (real_pow
                                                 (real_div
                                                  (real_of_num p')
                                                 (real_of_num m'))
                                                2)
                                               (real_add
                                                (real_pow
                                                 (real_div
                                                  (real_of_num q')
                                                 (real_of_num m'))
                                                2)
                                               (real_pow
                                                (real_div
                                                 (real_of_num r')
                                                (real_of_num m'))
                                               2))) =
                                               (real_of_num N)) [148]
                                      proof
                                        assume ~(m' = 0) [149];
                                        !z.
                                            real_add
                                            (real_pow
                                             (real_add (real_of_num n')
                                             (real_mul s z))
                                            2)
                                            (real_add
                                             (real_pow
                                              (real_add
                                               (real_of_num p')
                                              (real_mul t z))
                                             2)
                                            (real_add
                                             (real_pow
                                              (real_add
                                               (real_of_num q')
                                              (real_mul u z))
                                             2)
                                            (real_sub
                                             (real_pow
                                              (real_add
                                               (real_of_num r')
                                              (real_mul v z))
                                             2)
                                            (real_of_num N)))) =
                                            real_mul
                                            (real_sub
                                             (real_mul (real_of_num m)
                                             z)
                                            (real_of_num 1))
                                            (real_add
                                             (real_mul (real_of_num m')
                                             z)
                                            (real_sub (real_of_num N)
                                            (real_of_num N'))) [150]
                                        proof
                                          let z be real;
                                          real_mul
                                          (real_mul (real_of_num m')
                                          (real_of_num m))
                                          (real_pow z 2) =
                                          real_mul (real_of_num m)
                                          (real_mul (real_of_num m')
                                          (real_pow z 2)) [151]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_MUL_AC]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149;
                                          real_mul (real_of_num 2)
                                          (real_add
                                           (real_mul (real_of_num n')
                                           (real_sub (real_of_num n)
                                           (real_mul (real_of_num m)
                                           (real_of_num n'))))
                                          (real_add
                                           (real_mul (real_of_num p')
                                           (real_sub (real_of_num p)
                                           (real_mul (real_of_num m)
                                           (real_of_num p'))))
                                          (real_add
                                           (real_mul (real_of_num q')
                                           (real_sub (real_of_num q)
                                           (real_mul (real_of_num m)
                                           (real_of_num q'))))
                                          (real_mul (real_of_num r')
                                          (real_sub (real_of_num r)
                                          (real_mul (real_of_num m)
                                          (real_of_num r'))))))) =
                                          real_sub
                                          (real_mul (real_of_num 2)
                                          (real_add
                                           (real_mul (real_of_num n)
                                           (real_of_num n'))
                                          (real_add
                                           (real_mul (real_of_num p)
                                           (real_of_num p'))
                                          (real_add
                                           (real_mul (real_of_num q)
                                           (real_of_num q'))
                                          (real_mul (real_of_num r)
                                          (real_of_num r'))))))
                                          (real_mul (real_of_num 2)
                                          (real_mul (real_of_num m)
                                          (real_add
                                           (real_mul (real_of_num n')
                                           (real_of_num n'))
                                          (real_add
                                           (real_mul (real_of_num p')
                                           (real_of_num p'))
                                          (real_add
                                           (real_mul (real_of_num q')
                                           (real_of_num q'))
                                          (real_mul (real_of_num r')
                                          (real_of_num r'))))))) [152]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149;
                                          real_mul (real_of_num 2)
                                          (real_add
                                           (real_mul (real_of_num n')
                                           (real_sub (real_of_num n)
                                           (real_mul (real_of_num m)
                                           (real_of_num n'))))
                                          (real_add
                                           (real_mul (real_of_num p')
                                           (real_sub (real_of_num p)
                                           (real_mul (real_of_num m)
                                           (real_of_num p'))))
                                          (real_add
                                           (real_mul (real_of_num q')
                                           (real_sub (real_of_num q)
                                           (real_mul (real_of_num m)
                                           (real_of_num q'))))
                                          (real_mul (real_of_num r')
                                          (real_sub (real_of_num r)
                                          (real_mul (real_of_num m)
                                          (real_of_num r'))))))) =
                                          real_sub
                                          (real_mul (real_of_num 2)
                                          (real_add
                                           (real_mul (real_of_num n)
                                           (real_of_num n'))
                                          (real_add
                                           (real_mul (real_of_num p)
                                           (real_of_num p'))
                                          (real_add
                                           (real_mul (real_of_num q)
                                           (real_of_num q'))
                                          (real_mul (real_of_num r)
                                          (real_of_num r'))))))
                                          (real_mul (real_of_num 2)
                                          (real_mul (real_of_num m)
                                          (real_add
                                           (real_pow (real_of_num n')
                                           2)
                                          (real_add
                                           (real_pow (real_of_num p')
                                           2)
                                          (real_add
                                           (real_pow (real_of_num q')
                                           2)
                                          (real_pow (real_of_num r') 2)))))) [153]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_2]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,152;
                                          real_mul (real_of_num 2)
                                          (real_add
                                           (real_mul (real_of_num n')
                                           s)
                                          (real_add
                                           (real_mul (real_of_num p')
                                           t)
                                          (real_add
                                           (real_mul (real_of_num q')
                                           u)
                                          (real_mul (real_of_num r') v)))) =
                                          real_sub
                                          (real_mul (real_of_num 2)
                                          (real_add
                                           (real_mul (real_of_num n)
                                           (real_of_num n'))
                                          (real_add
                                           (real_mul (real_of_num p)
                                           (real_of_num p'))
                                          (real_add
                                           (real_mul (real_of_num q)
                                           (real_of_num q'))
                                          (real_mul (real_of_num r)
                                          (real_of_num r'))))))
                                          (real_mul (real_of_num 2)
                                          (real_mul (real_of_num m)
                                          (real_add
                                           (real_pow (real_of_num n')
                                           2)
                                          (real_add
                                           (real_pow (real_of_num p')
                                           2)
                                          (real_add
                                           (real_pow (real_of_num q')
                                           2)
                                          (real_pow (real_of_num r') 2)))))) [154]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["s"; "t"; "u"; "v"]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,153;
                                          real_mul (real_of_num 2)
                                          (real_add
                                           (real_mul (real_of_num n')
                                           s)
                                          (real_add
                                           (real_mul (real_of_num p')
                                           t)
                                          (real_add
                                           (real_mul (real_of_num q')
                                           u)
                                          (real_mul (real_of_num r') v)))) =
                                          real_sub (real_of_num M)
                                          (real_mul (real_of_num 2)
                                          (real_mul (real_of_num m)
                                          (real_of_num N'))) [155]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM
     (ASSUME
        (parse_term
           "(real_add:real->real->real)\n((real_pow:real->num->real) ((real_of_num:num->real)(n':num)) 2)\n((real_add:real->real->real)\n ((real_pow:real->num->real) ((real_of_num:num->real)(p':num)) 2)\n((real_add:real->real->real)\n ((real_pow:real->num->real) ((real_of_num:num->real)(q':num)) 2)\n((real_pow:real->num->real) ((real_of_num:num->real)(r':num)) 2))) =\n(real_of_num:num->real)(N':num)"));
  GSYM
    (ASSUME
       (parse_term
          "(real_mul:real->real->real) ((real_of_num:num->real)2)\n((real_add:real->real->real)\n ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))\n ((real_of_num:num->real)(n':num)))\n((real_add:real->real->real)\n ((real_mul:real->real->real) ((real_of_num:num->real)(p:num))\n ((real_of_num:num->real)(p':num)))\n((real_add:real->real->real)\n ((real_mul:real->real->real) ((real_of_num:num->real)(q:num))\n ((real_of_num:num->real)(q':num)))\n((real_mul:real->real->real) ((real_of_num:num->real)(r:num))\n((real_of_num:num->real)(r':num)))))) =\n(real_of_num:num->real)(M:num)"))]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,154;
                                          real_mul
                                          (real_mul (real_of_num 2)
                                          (real_add
                                           (real_mul (real_of_num n')
                                           s)
                                          (real_add
                                           (real_mul (real_of_num p')
                                           t)
                                          (real_add
                                           (real_mul (real_of_num q')
                                           u)
                                          (real_mul (real_of_num r') v))))) =
                                          real_mul
                                          (real_sub (real_of_num M)
                                          (real_mul (real_of_num 2)
                                          (real_mul (real_of_num m)
                                          (real_of_num N')))) [156]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,155;
                                          real_mul
                                          (real_mul (real_of_num 2)
                                          (real_add
                                           (real_mul (real_of_num n')
                                           s)
                                          (real_add
                                           (real_mul (real_of_num p')
                                           t)
                                          (real_add
                                           (real_mul (real_of_num q')
                                           u)
                                          (real_mul (real_of_num r') v)))))
                                          z =
                                          real_mul
                                          (real_sub (real_of_num M)
                                          (real_mul (real_of_num 2)
                                          (real_mul (real_of_num m)
                                          (real_of_num N'))))
                                          z [157]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,156;
                                          real_mul
                                          (real_mul (real_of_num m')
                                          (real_of_num m))
                                          (real_pow z 2) =
                                          real_mul (real_of_num m)
                                          (real_mul (real_of_num m')
                                          (real_pow z 2)) /\
                                          real_mul
                                          (real_mul (real_of_num 2)
                                          (real_add
                                           (real_mul (real_of_num n')
                                           s)
                                          (real_add
                                           (real_mul (real_of_num p')
                                           t)
                                          (real_add
                                           (real_mul (real_of_num q')
                                           u)
                                          (real_mul (real_of_num r') v)))))
                                          z =
                                          real_mul
                                          (real_sub (real_of_num M)
                                          (real_mul (real_of_num 2)
                                          (real_mul (real_of_num m)
                                          (real_of_num N'))))
                                          z [158]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,151,157;
                                          real_add
                                          (real_mul
                                           (real_mul (real_of_num m')
                                           (real_of_num m))
                                          (real_pow z 2))
                                          (real_add
                                           (real_mul
                                            (real_mul (real_of_num 2)
                                            (real_add
                                             (real_mul (real_of_num n')
                                             s)
                                            (real_add
                                             (real_mul (real_of_num p')
                                             t)
                                            (real_add
                                             (real_mul (real_of_num q')
                                             u)
                                            (real_mul (real_of_num r')
                                            v)))))
                                           z)
                                          (real_sub (real_of_num N')
                                          (real_of_num N))) =
                                          real_add
                                          (real_mul (real_of_num m)
                                          (real_mul (real_of_num m')
                                          (real_pow z 2)))
                                          (real_add
                                           (real_mul
                                            (real_sub (real_of_num M)
                                            (real_mul (real_of_num 2)
                                            (real_mul (real_of_num m)
                                            (real_of_num N'))))
                                           z)
                                          (real_sub (real_of_num N')
                                          (real_of_num N))) [159]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(a:real) = (c:real) /\\ (b:real) = (d:real)\n==> (real_add:real->real->real) (a:real)\n    ((real_add:real->real->real) (b:real)\n    ((real_sub:real->real->real) (n:real) (m:real))) =\n    (real_add:real->real->real) (c:real)\n    ((real_add:real->real->real) (d:real)\n    ((real_sub:real->real->real) (n:real) (m:real)))"))),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,158;
                                          real_add
                                          (real_mul
                                           (real_add (real_mul s s)
                                           (real_add (real_mul t t)
                                           (real_add (real_mul u u)
                                           (real_mul v v))))
                                          (real_mul z z))
                                          (real_add
                                           (real_mul
                                            (real_mul (real_of_num 2)
                                            (real_add
                                             (real_mul (real_of_num n')
                                             s)
                                            (real_add
                                             (real_mul (real_of_num p')
                                             t)
                                            (real_add
                                             (real_mul (real_of_num q')
                                             u)
                                            (real_mul (real_of_num r')
                                            v)))))
                                           z)
                                          (real_sub
                                           (real_add
                                            (real_mul (real_of_num n')
                                            (real_of_num n'))
                                           (real_add
                                            (real_mul (real_of_num p')
                                            (real_of_num p'))
                                           (real_add
                                            (real_mul (real_of_num q')
                                            (real_of_num q'))
                                           (real_mul (real_of_num r')
                                           (real_of_num r')))))
                                          (real_of_num N))) =
                                          real_add
                                          (real_mul (real_of_num m)
                                          (real_mul (real_of_num m')
                                          (real_mul z z)))
                                          (real_add
                                           (real_mul
                                            (real_sub (real_of_num M)
                                            (real_mul (real_of_num 2)
                                            (real_mul (real_of_num m)
                                            (real_of_num N'))))
                                           z)
                                          (real_sub (real_of_num N')
                                          (real_of_num N))) [160]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_POW_2]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,159;
                                          real_add
                                          (real_pow
                                           (real_add (real_of_num n')
                                           (real_mul s z))
                                          2)
                                          (real_add
                                           (real_pow
                                            (real_add (real_of_num p')
                                            (real_mul t z))
                                           2)
                                          (real_add
                                           (real_pow
                                            (real_add (real_of_num q')
                                            (real_mul u z))
                                           2)
                                          (real_sub
                                           (real_pow
                                            (real_add (real_of_num r')
                                            (real_mul v z))
                                           2)
                                          (real_of_num N)))) =
                                          real_add
                                          (real_mul (real_of_num m)
                                          (real_mul (real_of_num m')
                                          (real_pow z 2)))
                                          (real_add
                                           (real_mul
                                            (real_sub (real_of_num M)
                                            (real_mul (real_of_num 2)
                                            (real_mul (real_of_num m)
                                            (real_of_num N'))))
                                           z)
                                          (real_sub (real_of_num N')
                                          (real_of_num N))) [161]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_POW_2;
  REAL_ARITH
    (parse_term
       "(real_add:real->real->real)\n((real_mul:real->real->real)\n ((real_add:real->real->real) (n:real)\n ((real_mul:real->real->real) (s:real) (z:real)))\n((real_add:real->real->real) (n:real)\n((real_mul:real->real->real) (s:real) (z:real))))\n((real_add:real->real->real)\n ((real_mul:real->real->real)\n  ((real_add:real->real->real) (p:real)\n  ((real_mul:real->real->real) (t:real) (z:real)))\n ((real_add:real->real->real) (p:real)\n ((real_mul:real->real->real) (t:real) (z:real))))\n((real_add:real->real->real)\n ((real_mul:real->real->real)\n  ((real_add:real->real->real) (q:real)\n  ((real_mul:real->real->real) (u:real) (z:real)))\n ((real_add:real->real->real) (q:real)\n ((real_mul:real->real->real) (u:real) (z:real))))\n((real_sub:real->real->real)\n ((real_mul:real->real->real)\n  ((real_add:real->real->real) (r:real)\n  ((real_mul:real->real->real) (v:real) (z:real)))\n ((real_add:real->real->real) (r:real)\n ((real_mul:real->real->real) (v:real) (z:real))))\n(N:real)))) =\n(real_add:real->real->real)\n((real_mul:real->real->real)\n ((real_add:real->real->real) ((real_mul:real->real->real) (s:real) (s:real))\n ((real_add:real->real->real) ((real_mul:real->real->real) (t:real) (t:real))\n ((real_add:real->real->real) ((real_mul:real->real->real) (u:real) (u:real))\n ((real_mul:real->real->real) (v:real) (v:real)))))\n((real_mul:real->real->real) (z:real) (z:real)))\n((real_add:real->real->real)\n ((real_mul:real->real->real)\n  ((real_mul:real->real->real) ((real_of_num:num->real)2)\n  ((real_add:real->real->real)\n   ((real_mul:real->real->real) (n:real) (s:real))\n  ((real_add:real->real->real)\n   ((real_mul:real->real->real) (p:real) (t:real))\n  ((real_add:real->real->real)\n   ((real_mul:real->real->real) (q:real) (u:real))\n  ((real_mul:real->real->real) (r:real) (v:real))))))\n (z:real))\n((real_sub:real->real->real)\n ((real_add:real->real->real) ((real_mul:real->real->real) (n:real) (n:real))\n ((real_add:real->real->real) ((real_mul:real->real->real) (p:real) (p:real))\n ((real_add:real->real->real) ((real_mul:real->real->real) (q:real) (q:real))\n ((real_mul:real->real->real) (r:real) (r:real)))))\n(N:real)))")]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,160;
                                          real_sub (real_of_num M)
                                          (real_mul (real_of_num 2)
                                          (real_mul (real_of_num m)
                                          (real_of_num N'))) =
                                          real_sub
                                          (real_mul (real_of_num m)
                                          (real_sub (real_of_num N)
                                          (real_of_num N')))
                                          (real_sub
                                           (real_mul
                                            (real_add (real_of_num N)
                                            (real_of_num N'))
                                           (real_of_num m))
                                          (real_of_num M)) [162]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149;
                                          real_sub (real_of_num M)
                                          (real_mul (real_of_num 2)
                                          (real_mul (real_of_num m)
                                          (real_of_num N'))) =
                                          real_sub
                                          (real_mul (real_of_num m)
                                          (real_sub (real_of_num N)
                                          (real_of_num N')))
                                          (real_of_num m') [163]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM
     (ASSUME
        (parse_term
           "(real_sub:real->real->real)\n((real_mul:real->real->real)\n ((real_add:real->real->real) ((real_of_num:num->real)(N:num))\n ((real_of_num:num->real)(N':num)))\n((real_of_num:num->real)(m:num)))\n((real_of_num:num->real)(M:num)) =\n(real_of_num:num->real)(m':num)"))]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,162;
                                          real_mul
                                          (real_sub (real_of_num M)
                                          (real_mul (real_of_num 2)
                                          (real_mul (real_of_num m)
                                          (real_of_num N')))) =
                                          real_mul
                                          (real_sub
                                           (real_mul (real_of_num m)
                                           (real_sub (real_of_num N)
                                           (real_of_num N')))
                                          (real_of_num m')) [164]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,163;
                                          real_mul
                                          (real_sub (real_of_num M)
                                          (real_mul (real_of_num 2)
                                          (real_mul (real_of_num m)
                                          (real_of_num N'))))
                                          z =
                                          real_mul
                                          (real_sub
                                           (real_mul (real_of_num m)
                                           (real_sub (real_of_num N)
                                           (real_of_num N')))
                                          (real_of_num m'))
                                          z [165]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,164;
                                          real_mul
                                          (real_sub (real_of_num M)
                                          (real_mul (real_of_num 2)
                                          (real_mul (real_of_num m)
                                          (real_of_num N'))))
                                          z =
                                          real_sub
                                          (real_mul (real_of_num m)
                                          (real_mul z
                                          (real_sub (real_of_num N)
                                          (real_of_num N'))))
                                          (real_mul (real_of_num m') z) [166]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(real_sub:real->real->real)\n((real_mul:real->real->real) (a:real)\n((real_mul:real->real->real) (z:real) (b:real)))\n((real_mul:real->real->real) (c:real) (z:real)) =\n(real_mul:real->real->real)\n((real_sub:real->real->real) ((real_mul:real->real->real) (a:real) (b:real))\n(c:real))\n(z:real)")]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,165;
                                          real_add
                                          (real_mul
                                           (real_sub (real_of_num M)
                                           (real_mul (real_of_num 2)
                                           (real_mul (real_of_num m)
                                           (real_of_num N'))))
                                          z)
                                          (real_sub (real_of_num N')
                                          (real_of_num N)) =
                                          real_sub
                                          (real_sub
                                           (real_mul (real_of_num m)
                                           (real_mul z
                                           (real_sub (real_of_num N)
                                           (real_of_num N'))))
                                          (real_mul (real_of_num m') z))
                                          (real_sub (real_of_num N)
                                          (real_of_num N')) [167]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "((real_add:real->real->real) (a:real)\n ((real_sub:real->real->real) (n':real) (n:real)) =\n (real_sub:real->real->real) (b:real)\n ((real_sub:real->real->real) (n:real) (n':real))) =\n(a:real) =\n(b:real)")]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,166;
                                          real_add
                                          (real_mul (real_of_num m)
                                          (real_mul (real_of_num m')
                                          (real_mul z z)))
                                          (real_add
                                           (real_mul
                                            (real_sub (real_of_num M)
                                            (real_mul (real_of_num 2)
                                            (real_mul (real_of_num m)
                                            (real_of_num N'))))
                                           z)
                                          (real_sub (real_of_num N')
                                          (real_of_num N))) =
                                          real_add
                                          (real_mul (real_of_num m)
                                          (real_mul (real_of_num m')
                                          (real_mul z z)))
                                          (real_sub
                                           (real_sub
                                            (real_mul (real_of_num m)
                                            (real_mul z
                                            (real_sub (real_of_num N)
                                            (real_of_num N'))))
                                           (real_mul (real_of_num m')
                                           z))
                                          (real_sub (real_of_num N)
                                          (real_of_num N'))) [168]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_EQ_ADD_LCANCEL]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,167;
                                          real_add
                                          (real_mul (real_of_num m)
                                          (real_mul (real_of_num m')
                                          (real_pow z 2)))
                                          (real_add
                                           (real_mul
                                            (real_sub (real_of_num M)
                                            (real_mul (real_of_num 2)
                                            (real_mul (real_of_num m)
                                            (real_of_num N'))))
                                           z)
                                          (real_sub (real_of_num N')
                                          (real_of_num N))) =
                                          real_mul
                                          (real_sub
                                           (real_mul (real_of_num m) z)
                                          (real_of_num 1))
                                          (real_add
                                           (real_mul (real_of_num m')
                                           z)
                                          (real_sub (real_of_num N)
                                          (real_of_num N'))) [169]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_POW_2;
  REAL_ARITH
    (parse_term
       "(real_mul:real->real->real)\n((real_sub:real->real->real) ((real_mul:real->real->real) (m:real) (z:real))\n((real_of_num:num->real)1))\n((real_add:real->real->real) ((real_mul:real->real->real) (m':real) (z:real))\n(nn:real)) =\n(real_add:real->real->real)\n((real_mul:real->real->real) (m:real)\n((real_mul:real->real->real) (m':real)\n((real_mul:real->real->real) (z:real) (z:real))))\n((real_sub:real->real->real)\n ((real_sub:real->real->real)\n  ((real_mul:real->real->real) (m:real)\n  ((real_mul:real->real->real) (z:real) (nn:real)))\n ((real_mul:real->real->real) (m':real) (z:real)))\n(nn:real))")]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,168;
                                          real_add
                                          (real_pow
                                           (real_add (real_of_num n')
                                           (real_mul s z))
                                          2)
                                          (real_add
                                           (real_pow
                                            (real_add (real_of_num p')
                                            (real_mul t z))
                                           2)
                                          (real_add
                                           (real_pow
                                            (real_add (real_of_num q')
                                            (real_mul u z))
                                           2)
                                          (real_sub
                                           (real_pow
                                            (real_add (real_of_num r')
                                            (real_mul v z))
                                           2)
                                          (real_of_num N)))) =
                                          real_add
                                          (real_mul (real_of_num m)
                                          (real_mul (real_of_num m')
                                          (real_pow z 2)))
                                          (real_add
                                           (real_mul
                                            (real_sub (real_of_num M)
                                            (real_mul (real_of_num 2)
                                            (real_mul (real_of_num m)
                                            (real_of_num N'))))
                                           z)
                                          (real_sub (real_of_num N')
                                          (real_of_num N))) /\
                                          real_add
                                          (real_mul (real_of_num m)
                                          (real_mul (real_of_num m')
                                          (real_pow z 2)))
                                          (real_add
                                           (real_mul
                                            (real_sub (real_of_num M)
                                            (real_mul (real_of_num 2)
                                            (real_mul (real_of_num m)
                                            (real_of_num N'))))
                                           z)
                                          (real_sub (real_of_num N')
                                          (real_of_num N))) =
                                          real_mul
                                          (real_sub
                                           (real_mul (real_of_num m) z)
                                          (real_of_num 1))
                                          (real_add
                                           (real_mul (real_of_num m')
                                           z)
                                          (real_sub (real_of_num N)
                                          (real_of_num N'))) [170]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,161,169;
                                          ?y.
                                              real_add
                                              (real_pow
                                               (real_add
                                                (real_of_num n')
                                               (real_mul s z))
                                              2)
                                              (real_add
                                               (real_pow
                                                (real_add
                                                 (real_of_num p')
                                                (real_mul t z))
                                               2)
                                              (real_add
                                               (real_pow
                                                (real_add
                                                 (real_of_num q')
                                                (real_mul u z))
                                               2)
                                              (real_sub
                                               (real_pow
                                                (real_add
                                                 (real_of_num r')
                                                (real_mul v z))
                                               2)
                                              (real_of_num N)))) =
                                              y /\
                                              y =
                                              real_mul
                                              (real_sub
                                               (real_mul
                                                (real_of_num m)
                                               z)
                                              (real_of_num 1))
                                              (real_add
                                               (real_mul
                                                (real_of_num m')
                                               z)
                                              (real_sub (real_of_num N)
                                              (real_of_num N'))) [171]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(real_add:real->real->real)\n((real_mul:real->real->real) ((real_of_num:num->real)(m:num))\n((real_mul:real->real->real) ((real_of_num:num->real)(m':num))\n((real_pow:real->num->real) (z:real) 2)))\n((real_add:real->real->real)\n ((real_mul:real->real->real)\n  ((real_sub:real->real->real) ((real_of_num:num->real)(M:num))\n  ((real_mul:real->real->real) ((real_of_num:num->real)2)\n  ((real_mul:real->real->real) ((real_of_num:num->real)(m:num))\n  ((real_of_num:num->real)(N':num)))))\n (z:real))\n((real_sub:real->real->real) ((real_of_num:num->real)(N':num))\n((real_of_num:num->real)(N:num))))")),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,170;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,171;
                                        (!z.
                                             real_add
                                             (real_pow
                                              (real_add
                                               (real_of_num n')
                                              (real_mul s z))
                                             2)
                                             (real_add
                                              (real_pow
                                               (real_add
                                                (real_of_num p')
                                               (real_mul t z))
                                              2)
                                             (real_add
                                              (real_pow
                                               (real_add
                                                (real_of_num q')
                                               (real_mul u z))
                                              2)
                                             (real_sub
                                              (real_pow
                                               (real_add
                                                (real_of_num r')
                                               (real_mul v z))
                                              2)
                                             (real_of_num N)))) =
                                             real_mul
                                             (real_sub
                                              (real_mul (real_of_num m)
                                              z)
                                             (real_of_num 1))
                                             (real_add
                                              (real_mul
                                               (real_of_num m')
                                              z)
                                             (real_sub (real_of_num N)
                                             (real_of_num N'))))
                                        ==> (?m' n' p' q' r'.
                                                 ~(m' = 0) /\
                                                 m' < m /\
                                                 real_add
                                                 (real_pow
                                                  (real_div
                                                   (real_of_num n')
                                                  (real_of_num m'))
                                                 2)
                                                 (real_add
                                                  (real_pow
                                                   (real_div
                                                    (real_of_num p')
                                                   (real_of_num m'))
                                                  2)
                                                 (real_add
                                                  (real_pow
                                                   (real_div
                                                    (real_of_num q')
                                                   (real_of_num m'))
                                                  2)
                                                 (real_pow
                                                  (real_div
                                                   (real_of_num r')
                                                  (real_of_num m'))
                                                 2))) =
                                                 (real_of_num N)) [172]
                                        proof
                                          assume !z.
                                                     real_add
                                                     (real_pow
                                                      (real_add
                                                       (real_of_num n')
                                                      (real_mul s z))
                                                     2)
                                                     (real_add
                                                      (real_pow
                                                       (real_add
                                                        (real_of_num p')
                                                       (real_mul t z))
                                                      2)
                                                     (real_add
                                                      (real_pow
                                                       (real_add
                                                        (real_of_num q')
                                                       (real_mul u z))
                                                      2)
                                                     (real_sub
                                                      (real_pow
                                                       (real_add
                                                        (real_of_num r')
                                                       (real_mul v z))
                                                      2)
                                                     (real_of_num N)))) =
                                                     real_mul
                                                     (real_sub
                                                      (real_mul
                                                       (real_of_num m)
                                                      z)
                                                     (real_of_num 1))
                                                     (real_add
                                                      (real_mul
                                                       (real_of_num m')
                                                      z)
                                                     (real_sub
                                                      (real_of_num N)
                                                     (real_of_num N'))) [173];
                                          !w.
                                              real_add (real_of_num n')
                                              (real_mul s
                                              (real_div
                                               (real_sub
                                                (real_of_num N')
                                               (real_of_num N))
                                              (real_of_num m'))) =
                                              w
                                              ==> (?m' n' p' q' r'.
                                                       ~(m' = 0) /\
                                                       m' < m /\
                                                       real_add
                                                       (real_pow
                                                        (real_div
                                                         (real_of_num n')
                                                        (real_of_num m'))
                                                       2)
                                                       (real_add
                                                        (real_pow
                                                         (real_div
                                                          (real_of_num p')
                                                         (real_of_num m'))
                                                        2)
                                                       (real_add
                                                        (real_pow
                                                         (real_div
                                                          (real_of_num q')
                                                         (real_of_num m'))
                                                        2)
                                                       (real_pow
                                                        (real_div
                                                         (real_of_num r')
                                                        (real_of_num m'))
                                                       2))) =
                                                       (real_of_num N)) [174]
                                          proof
                                            let w be real;
                                            assume real_add
                                                   (real_of_num n')
                                                   (real_mul s
                                                   (real_div
                                                    (real_sub
                                                     (real_of_num N')
                                                    (real_of_num N))
                                                   (real_of_num m'))) =
                                                   w [175];
                                            !x.
                                                real_add
                                                (real_of_num p')
                                                (real_mul t
                                                (real_div
                                                 (real_sub
                                                  (real_of_num N')
                                                 (real_of_num N))
                                                (real_of_num m'))) =
                                                x
                                                ==> (?m' n' p' q' r'.
                                                         ~(m' = 0) /\
                                                         m' < m /\
                                                         real_add
                                                         (real_pow
                                                          (real_div
                                                           (real_of_num n')
                                                          (real_of_num m'))
                                                         2)
                                                         (real_add
                                                          (real_pow
                                                           (real_div
                                                            (real_of_num p')
                                                           (real_of_num m'))
                                                          2)
                                                         (real_add
                                                          (real_pow
                                                           (real_div
                                                            (real_of_num q')
                                                           (real_of_num m'))
                                                          2)
                                                         (real_pow
                                                          (real_div
                                                           (real_of_num r')
                                                          (real_of_num m'))
                                                         2))) =
                                                         (real_of_num N)) [176]
                                            proof
                                              let x be real;
                                              assume real_add
                                                     (real_of_num p')
                                                     (real_mul t
                                                     (real_div
                                                      (real_sub
                                                       (real_of_num N')
                                                      (real_of_num N))
                                                     (real_of_num m'))) =
                                                     x [177];
                                              !y.
                                                  real_add
                                                  (real_of_num q')
                                                  (real_mul u
                                                  (real_div
                                                   (real_sub
                                                    (real_of_num N')
                                                   (real_of_num N))
                                                  (real_of_num m'))) =
                                                  y
                                                  ==> (?m' n' p' q' r'.
                                                           ~(m' = 0) /\
                                                           m' < m /\
                                                           real_add
                                                           (real_pow
                                                            (real_div
                                                             (real_of_num n')
                                                            (real_of_num m'))
                                                           2)
                                                           (real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num p')
                                                             (real_of_num m'))
                                                            2)
                                                           (real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num q')
                                                             (real_of_num m'))
                                                            2)
                                                           (real_pow
                                                            (real_div
                                                             (real_of_num r')
                                                            (real_of_num m'))
                                                           2))) =
                                                           (real_of_num N)) [178]
                                              proof
                                                let y be real;
                                                assume real_add
                                                       (real_of_num q')
                                                       (real_mul u
                                                       (real_div
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N))
                                                       (real_of_num m'))) =
                                                       y [179];
                                                !z.
                                                    real_add
                                                    (real_of_num r')
                                                    (real_mul v
                                                    (real_div
                                                     (real_sub
                                                      (real_of_num N')
                                                     (real_of_num N))
                                                    (real_of_num m'))) =
                                                    z
                                                    ==> (?m' n' p' q' r'.
                                                             ~(m' = 0) /\
                                                             m' < m /\
                                                             real_add
                                                             (real_pow
                                                              (
                                                              real_div
                                                              (real_of_num n')
                                                              (real_of_num m'))
                                                             2)
                                                             (real_add
                                                              (
                                                              real_pow
                                                              (
                                                              real_div
                                                              (real_of_num p')
                                                              (real_of_num m'))
                                                              2)
                                                             (real_add
                                                              (
                                                              real_pow
                                                              (
                                                              real_div
                                                              (real_of_num q')
                                                              (real_of_num m'))
                                                              2)
                                                             (real_pow
                                                              (
                                                              real_div
                                                              (real_of_num r')
                                                              (real_of_num m'))
                                                             2))) =
                                                             (real_of_num N)) [180]
                                                proof
                                                  let z be real;
                                                  assume real_add
                                                         (real_of_num r')
                                                         (real_mul v
                                                         (real_div
                                                          (real_sub
                                                           (real_of_num N')
                                                          (real_of_num N))
                                                         (real_of_num m'))) =
                                                         z [181];
                                                  real_add
                                                  (real_sub
                                                   (real_of_num N')
                                                  (real_of_num N))
                                                  (real_sub
                                                   (real_of_num N)
                                                  (real_of_num N')) =
                                                  (real_of_num 0) [182]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,175,177,179,181;
                                                  real_add
                                                  (real_mul
                                                   (real_of_num m')
                                                  (real_div
                                                   (real_sub
                                                    (real_of_num N')
                                                   (real_of_num N))
                                                  (real_of_num m')))
                                                  (real_sub
                                                   (real_of_num N)
                                                  (real_of_num N')) =
                                                  (real_of_num 0) [183]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_DIV_LMUL; REAL_OF_NUM_EQ]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,175,177,179,181,182;
                                                  real_sub
                                                  (real_mul
                                                   (real_of_num m)
                                                  (real_div
                                                   (real_sub
                                                    (real_of_num N')
                                                   (real_of_num N))
                                                  (real_of_num m')))
                                                  (real_of_num 1) =
                                                  (real_of_num 0) \/
                                                  real_add
                                                  (real_mul
                                                   (real_of_num m')
                                                  (real_div
                                                   (real_sub
                                                    (real_of_num N')
                                                   (real_of_num N))
                                                  (real_of_num m')))
                                                  (real_sub
                                                   (real_of_num N)
                                                  (real_of_num N')) =
                                                  (real_of_num 0) [184]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,175,177,179,181,183;
                                                  real_mul
                                                  (real_sub
                                                   (real_mul
                                                    (real_of_num m)
                                                   (real_div
                                                    (real_sub
                                                     (real_of_num N')
                                                    (real_of_num N))
                                                   (real_of_num m')))
                                                  (real_of_num 1))
                                                  (real_add
                                                   (real_mul
                                                    (real_of_num m')
                                                   (real_div
                                                    (real_sub
                                                     (real_of_num N')
                                                    (real_of_num N))
                                                   (real_of_num m')))
                                                  (real_sub
                                                   (real_of_num N)
                                                  (real_of_num N'))) =
                                                  (real_of_num 0) [185]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ENTIRE]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,175,177,179,181,184;
                                                  real_add
                                                  (real_pow
                                                   (real_add
                                                    (real_of_num n')
                                                   (real_mul s
                                                   (real_div
                                                    (real_sub
                                                     (real_of_num N')
                                                    (real_of_num N))
                                                   (real_of_num m'))))
                                                  2)
                                                  (real_add
                                                   (real_pow
                                                    (real_add
                                                     (real_of_num p')
                                                    (real_mul t
                                                    (real_div
                                                     (real_sub
                                                      (real_of_num N')
                                                     (real_of_num N))
                                                    (real_of_num m'))))
                                                   2)
                                                  (real_add
                                                   (real_pow
                                                    (real_add
                                                     (real_of_num q')
                                                    (real_mul u
                                                    (real_div
                                                     (real_sub
                                                      (real_of_num N')
                                                     (real_of_num N))
                                                    (real_of_num m'))))
                                                   2)
                                                  (real_sub
                                                   (real_pow
                                                    (real_add
                                                     (real_of_num r')
                                                    (real_mul v
                                                    (real_div
                                                     (real_sub
                                                      (real_of_num N')
                                                     (real_of_num N))
                                                    (real_of_num m'))))
                                                   2)
                                                  (real_of_num N)))) =
                                                  (real_of_num 0) [186]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (SPEC (parse_term "(&N' - &N) / &m'")))),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,175,177,179,181,185;
                                                  real_add
                                                  (real_pow
                                                   (real_add
                                                    (real_of_num n')
                                                   (real_mul s
                                                   (real_div
                                                    (real_sub
                                                     (real_of_num N')
                                                    (real_of_num N))
                                                   (real_of_num m'))))
                                                  2)
                                                  (real_add
                                                   (real_pow
                                                    (real_add
                                                     (real_of_num p')
                                                    (real_mul t
                                                    (real_div
                                                     (real_sub
                                                      (real_of_num N')
                                                     (real_of_num N))
                                                    (real_of_num m'))))
                                                   2)
                                                  (real_add
                                                   (real_pow
                                                    (real_add
                                                     (real_of_num q')
                                                    (real_mul u
                                                    (real_div
                                                     (real_sub
                                                      (real_of_num N')
                                                     (real_of_num N))
                                                    (real_of_num m'))))
                                                   2)
                                                  (real_pow
                                                   (real_add
                                                    (real_of_num r')
                                                   (real_mul v
                                                   (real_div
                                                    (real_sub
                                                     (real_of_num N')
                                                    (real_of_num N))
                                                   (real_of_num m'))))
                                                  2))) =
                                                  (real_of_num N) [187]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "((real_add:real->real->real) (a:real)\n ((real_add:real->real->real) (b:real)\n ((real_add:real->real->real) (c:real) (d:real))) =\n (e:real)) =\n(real_add:real->real->real) (a:real)\n((real_add:real->real->real) (b:real)\n((real_add:real->real->real) (c:real)\n((real_sub:real->real->real) (d:real) (e:real)))) =\n(real_of_num:num->real)0")]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,175,177,179,181,186;
                                                  real_add
                                                  (real_pow w 2)
                                                  (real_add
                                                   (real_pow x 2)
                                                  (real_add
                                                   (real_pow y 2)
                                                  (real_pow z 2))) =
                                                  (real_of_num N) [188]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["w"; "x"; "y"; "z"]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,175,177,179,181,187;
                                                  real_lt
                                                  (real_of_num m')
                                                  (real_of_num m)
                                                  ==> (?m' n' p' q' r'.
                                                           ~(m' = 0) /\
                                                           m' < m /\
                                                           real_add
                                                           (real_pow
                                                            (real_div
                                                             (real_of_num n')
                                                            (real_of_num m'))
                                                           2)
                                                           (real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num p')
                                                             (real_of_num m'))
                                                            2)
                                                           (real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num q')
                                                             (real_of_num m'))
                                                            2)
                                                           (real_pow
                                                            (real_div
                                                             (real_of_num r')
                                                            (real_of_num m'))
                                                           2))) =
                                                           real_add
                                                           (real_pow w
                                                           2)
                                                           (real_add
                                                            (real_pow x
                                                            2)
                                                           (real_add
                                                            (real_pow y
                                                            2)
                                                           (real_pow z
                                                           2)))) [189]
                                                  proof
                                                    assume real_lt
                                                           (real_of_num m')
                                                           (real_of_num m) [190];
                                                    (?a.
                                                         real_abs
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num n')
                                                          (real_of_num m'))
                                                         (real_mul
                                                          (real_sub
                                                           (real_of_num n)
                                                          (real_mul
                                                           (real_of_num m)
                                                          (real_of_num n')))
                                                         (real_sub
                                                          (real_of_num N')
                                                         (real_of_num N)))) =
                                                         (real_of_num a)) /\
                                                    (?b.
                                                         real_abs
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num p')
                                                          (real_of_num m'))
                                                         (real_mul
                                                          (real_sub
                                                           (real_of_num p)
                                                          (real_mul
                                                           (real_of_num m)
                                                          (real_of_num p')))
                                                         (real_sub
                                                          (real_of_num N')
                                                         (real_of_num N)))) =
                                                         (real_of_num b)) /\
                                                    (?c.
                                                         real_abs
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num q')
                                                          (real_of_num m'))
                                                         (real_mul
                                                          (real_sub
                                                           (real_of_num q)
                                                          (real_mul
                                                           (real_of_num m)
                                                          (real_of_num q')))
                                                         (real_sub
                                                          (real_of_num N')
                                                         (real_of_num N)))) =
                                                         (real_of_num c)) /\
                                                    (?d.
                                                         real_abs
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num r')
                                                          (real_of_num m'))
                                                         (real_mul
                                                          (real_sub
                                                           (real_of_num r)
                                                          (real_mul
                                                           (real_of_num m)
                                                          (real_of_num r')))
                                                         (real_sub
                                                          (real_of_num N')
                                                         (real_of_num N)))) =
                                                         (real_of_num d)) [191]
                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [REAL_INTEGER_CLOSURES]),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,190;
                                                    ?a b c d.
                                                        real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num n')
                                                         (real_of_num m'))
                                                        (real_mul
                                                         (real_sub
                                                          (real_of_num n)
                                                         (real_mul
                                                          (real_of_num m)
                                                         (real_of_num n')))
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))) =
                                                        (real_of_num a) /\
                                                        real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num p')
                                                         (real_of_num m'))
                                                        (real_mul
                                                         (real_sub
                                                          (real_of_num p)
                                                         (real_mul
                                                          (real_of_num m)
                                                         (real_of_num p')))
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))) =
                                                        (real_of_num b) /\
                                                        real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num q')
                                                         (real_of_num m'))
                                                        (real_mul
                                                         (real_sub
                                                          (real_of_num q)
                                                         (real_mul
                                                          (real_of_num m)
                                                         (real_of_num q')))
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))) =
                                                        (real_of_num c) /\
                                                        real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num r')
                                                         (real_of_num m'))
                                                        (real_mul
                                                         (real_sub
                                                          (real_of_num r)
                                                         (real_mul
                                                          (real_of_num m)
                                                         (real_of_num r')))
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))) =
                                                        (real_of_num d) [192]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM]),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,190,191;
                                                    ?a b c d.
                                                        real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num n')
                                                         (real_of_num m'))
                                                        (real_mul s
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))) =
                                                        (real_of_num a) /\
                                                        real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num p')
                                                         (real_of_num m'))
                                                        (real_mul t
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))) =
                                                        (real_of_num b) /\
                                                        real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num q')
                                                         (real_of_num m'))
                                                        (real_mul u
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))) =
                                                        (real_of_num c) /\
                                                        real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num r')
                                                         (real_of_num m'))
                                                        (real_mul v
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))) =
                                                        (real_of_num d) [193]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["s"; "t"; "u"; "v"]),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,190,192;
                                                    !a b c d.
                                                        real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num n')
                                                         (real_of_num m'))
                                                        (real_mul s
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))) =
                                                        (real_of_num a) /\
                                                        real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num p')
                                                         (real_of_num m'))
                                                        (real_mul t
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))) =
                                                        (real_of_num b) /\
                                                        real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num q')
                                                         (real_of_num m'))
                                                        (real_mul u
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))) =
                                                        (real_of_num c) /\
                                                        real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num r')
                                                         (real_of_num m'))
                                                        (real_mul v
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))) =
                                                        (real_of_num d)
                                                        ==> ~(m' = 0) /\
                                                            m' < m /\
                                                            real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num a)
                                                             (real_of_num m'))
                                                            2)
                                                            (real_add
                                                             (real_pow
                                                              (
                                                              real_div
                                                              (real_of_num b)
                                                              (real_of_num m'))
                                                             2)
                                                            (real_add
                                                             (real_pow
                                                              (
                                                              real_div
                                                              (real_of_num c)
                                                              (real_of_num m'))
                                                             2)
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num d)
                                                             (real_of_num m'))
                                                            2))) =
                                                            real_add
                                                            (real_pow w
                                                            2)
                                                            (real_add
                                                             (real_pow
                                                              x
                                                             2)
                                                            (real_add
                                                             (real_pow
                                                              y
                                                             2)
                                                            (real_pow z
                                                            2))) [194]
                                                    proof
                                                      let a b c d be num;
                                                      m' < m
                                                      ==> ~(m' = 0) /\
                                                          m' < m /\
                                                          real_add
                                                          (real_pow
                                                           (real_div
                                                            (real_abs
                                                            (real_add
                                                             (real_mul
                                                              (real_of_num n')
                                                             (real_of_num m'))
                                                            (real_mul s
                                                            (real_sub
                                                             (real_of_num N')
                                                            (real_of_num N)))))
                                                           (real_of_num m'))
                                                          2)
                                                          (real_add
                                                           (real_pow
                                                            (real_div
                                                             (real_abs
                                                             (real_add
                                                              (real_mul
                                                               (real_of_num p')
                                                              (real_of_num m'))
                                                             (real_mul
                                                              t
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N)))))
                                                            (real_of_num m'))
                                                           2)
                                                          (real_add
                                                           (real_pow
                                                            (real_div
                                                             (real_abs
                                                             (real_add
                                                              (real_mul
                                                               (real_of_num q')
                                                              (real_of_num m'))
                                                             (real_mul
                                                              u
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N)))))
                                                            (real_of_num m'))
                                                           2)
                                                          (real_pow
                                                           (real_div
                                                            (real_abs
                                                            (real_add
                                                             (real_mul
                                                              (real_of_num r')
                                                             (real_of_num m'))
                                                            (real_mul v
                                                            (real_sub
                                                             (real_of_num N')
                                                            (real_of_num N)))))
                                                           (real_of_num m'))
                                                          2))) =
                                                          real_add
                                                          (real_pow w
                                                          2)
                                                          (real_add
                                                           (real_pow x
                                                           2)
                                                          (real_add
                                                           (real_pow y
                                                           2)
                                                          (real_pow z
                                                          2))) [195]
                                                      proof
                                                        assume m' < m [196];
                                                        real_add
                                                        (real_pow
                                                         (real_add
                                                          (real_of_num n')
                                                         (real_mul s
                                                         (real_div
                                                          (real_sub
                                                           (real_of_num N')
                                                          (real_of_num N))
                                                         (real_of_num m'))))
                                                        2)
                                                        (real_add
                                                         (real_pow
                                                          (real_add
                                                           (real_of_num p')
                                                          (real_mul t
                                                          (real_div
                                                           (real_sub
                                                            (real_of_num N')
                                                           (real_of_num N))
                                                          (real_of_num m'))))
                                                         2)
                                                        (real_add
                                                         (real_pow
                                                          (real_add
                                                           (real_of_num q')
                                                          (real_mul u
                                                          (real_div
                                                           (real_sub
                                                            (real_of_num N')
                                                           (real_of_num N))
                                                          (real_of_num m'))))
                                                         2)
                                                        (real_pow
                                                         (real_add
                                                          (real_of_num r')
                                                         (real_mul v
                                                         (real_div
                                                          (real_sub
                                                           (real_of_num N')
                                                          (real_of_num N))
                                                         (real_of_num m'))))
                                                        2))) =
                                                        real_add
                                                        (real_pow w 2)
                                                        (real_add
                                                         (real_pow x 2)
                                                        (real_add
                                                         (real_pow y 2)
                                                        (real_pow z 2))) [197]
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,196;
                                                        real_add
                                                        (real_pow
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num n')
                                                          (real_of_num 1))
                                                         (real_mul s
                                                         (real_mul
                                                          (real_sub
                                                           (real_of_num N')
                                                          (real_of_num N))
                                                         (real_inv
                                                         (real_of_num m')))))
                                                        2)
                                                        (real_add
                                                         (real_pow
                                                          (real_add
                                                           (real_mul
                                                            (real_of_num p')
                                                           (real_of_num 1))
                                                          (real_mul t
                                                          (real_mul
                                                           (real_sub
                                                            (real_of_num N')
                                                           (real_of_num N))
                                                          (real_inv
                                                          (real_of_num m')))))
                                                         2)
                                                        (real_add
                                                         (real_pow
                                                          (real_add
                                                           (real_mul
                                                            (real_of_num q')
                                                           (real_of_num 1))
                                                          (real_mul u
                                                          (real_mul
                                                           (real_sub
                                                            (real_of_num N')
                                                           (real_of_num N))
                                                          (real_inv
                                                          (real_of_num m')))))
                                                         2)
                                                        (real_pow
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num r')
                                                          (real_of_num 1))
                                                         (real_mul v
                                                         (real_mul
                                                          (real_sub
                                                           (real_of_num N')
                                                          (real_of_num N))
                                                         (real_inv
                                                         (real_of_num m')))))
                                                        2))) =
                                                        real_add
                                                        (real_pow w 2)
                                                        (real_add
                                                         (real_pow x 2)
                                                        (real_add
                                                         (real_pow y 2)
                                                        (real_pow z 2))) [198]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_div; REAL_MUL_RID]),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,196,197;
                                                        ~(m' = 0) /\
                                                        m' < m /\
                                                        real_add
                                                        (real_pow
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num n')
                                                          (real_mul
                                                           (real_of_num m')
                                                          (real_inv
                                                          (real_of_num m'))))
                                                         (real_mul s
                                                         (real_mul
                                                          (real_sub
                                                           (real_of_num N')
                                                          (real_of_num N))
                                                         (real_inv
                                                         (real_of_num m')))))
                                                        2)
                                                        (real_add
                                                         (real_pow
                                                          (real_add
                                                           (real_mul
                                                            (real_of_num p')
                                                           (real_mul
                                                            (real_of_num m')
                                                           (real_inv
                                                           (real_of_num m'))))
                                                          (real_mul t
                                                          (real_mul
                                                           (real_sub
                                                            (real_of_num N')
                                                           (real_of_num N))
                                                          (real_inv
                                                          (real_of_num m')))))
                                                         2)
                                                        (real_add
                                                         (real_pow
                                                          (real_add
                                                           (real_mul
                                                            (real_of_num q')
                                                           (real_mul
                                                            (real_of_num m')
                                                           (real_inv
                                                           (real_of_num m'))))
                                                          (real_mul u
                                                          (real_mul
                                                           (real_sub
                                                            (real_of_num N')
                                                           (real_of_num N))
                                                          (real_inv
                                                          (real_of_num m')))))
                                                         2)
                                                        (real_pow
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num r')
                                                          (real_mul
                                                           (real_of_num m')
                                                          (real_inv
                                                          (real_of_num m'))))
                                                         (real_mul v
                                                         (real_mul
                                                          (real_sub
                                                           (real_of_num N')
                                                          (real_of_num N))
                                                         (real_inv
                                                         (real_of_num m')))))
                                                        2))) =
                                                        real_add
                                                        (real_pow w 2)
                                                        (real_add
                                                         (real_pow x 2)
                                                        (real_add
                                                         (real_pow y 2)
                                                        (real_pow z 2))) [199]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_MUL_RINV; REAL_OF_NUM_EQ]),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,196,198;
                                                        ~(m' = 0) /\
                                                        m' < m /\
                                                        real_add
                                                        (real_pow
                                                         (real_div
                                                          (real_add
                                                           (real_mul
                                                            (real_of_num n')
                                                           (real_of_num m'))
                                                          (real_mul s
                                                          (real_sub
                                                           (real_of_num N')
                                                          (real_of_num N))))
                                                         (real_of_num m'))
                                                        2)
                                                        (real_add
                                                         (real_pow
                                                          (real_div
                                                           (real_add
                                                            (real_mul
                                                             (real_of_num p')
                                                            (real_of_num m'))
                                                           (real_mul t
                                                           (real_sub
                                                            (real_of_num N')
                                                           (real_of_num N))))
                                                          (real_of_num m'))
                                                         2)
                                                        (real_add
                                                         (real_pow
                                                          (real_div
                                                           (real_add
                                                            (real_mul
                                                             (real_of_num q')
                                                            (real_of_num m'))
                                                           (real_mul u
                                                           (real_sub
                                                            (real_of_num N')
                                                           (real_of_num N))))
                                                          (real_of_num m'))
                                                         2)
                                                        (real_pow
                                                         (real_div
                                                          (real_add
                                                           (real_mul
                                                            (real_of_num r')
                                                           (real_of_num m'))
                                                          (real_mul v
                                                          (real_sub
                                                           (real_of_num N')
                                                          (real_of_num N))))
                                                         (real_of_num m'))
                                                        2))) =
                                                        real_add
                                                        (real_pow w 2)
                                                        (real_add
                                                         (real_pow x 2)
                                                        (real_add
                                                         (real_pow y 2)
                                                        (real_pow z 2))) [200]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_ADD_RDISTRIB; GSYM REAL_MUL_ASSOC]),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,196,199;
                                                        ~(m' = 0) /\
                                                        m' < m /\
                                                        real_add
                                                        (real_div
                                                         (real_pow
                                                          (real_add
                                                           (real_mul
                                                            (real_of_num n')
                                                           (real_of_num m'))
                                                          (real_mul s
                                                          (real_sub
                                                           (real_of_num N')
                                                          (real_of_num N))))
                                                         2)
                                                        (real_pow
                                                         (real_of_num m')
                                                        2))
                                                        (real_add
                                                         (real_div
                                                          (real_pow
                                                           (real_add
                                                            (real_mul
                                                             (real_of_num p')
                                                            (real_of_num m'))
                                                           (real_mul t
                                                           (real_sub
                                                            (real_of_num N')
                                                           (real_of_num N))))
                                                          2)
                                                         (real_pow
                                                          (real_of_num m')
                                                         2))
                                                        (real_add
                                                         (real_div
                                                          (real_pow
                                                           (real_add
                                                            (real_mul
                                                             (real_of_num q')
                                                            (real_of_num m'))
                                                           (real_mul u
                                                           (real_sub
                                                            (real_of_num N')
                                                           (real_of_num N))))
                                                          2)
                                                         (real_pow
                                                          (real_of_num m')
                                                         2))
                                                        (real_div
                                                         (real_pow
                                                          (real_add
                                                           (real_mul
                                                            (real_of_num r')
                                                           (real_of_num m'))
                                                          (real_mul v
                                                          (real_sub
                                                           (real_of_num N')
                                                          (real_of_num N))))
                                                         2)
                                                        (real_pow
                                                         (real_of_num m')
                                                        2)))) =
                                                        real_add
                                                        (real_pow w 2)
                                                        (real_add
                                                         (real_pow x 2)
                                                        (real_add
                                                         (real_pow y 2)
                                                        (real_pow z 2))) [201]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_DIV]),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,196,200;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_DIV; REAL_POW2_ABS]),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,196,201;
                                                      ~(m' = 0) /\
                                                      m' < m /\
                                                      real_add
                                                      (real_pow
                                                       (real_div
                                                        (real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num n')
                                                         (real_of_num m'))
                                                        (real_mul s
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))))
                                                       (real_of_num m'))
                                                      2)
                                                      (real_add
                                                       (real_pow
                                                        (real_div
                                                         (real_abs
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num p')
                                                          (real_of_num m'))
                                                         (real_mul t
                                                         (real_sub
                                                          (real_of_num N')
                                                         (real_of_num N)))))
                                                        (real_of_num m'))
                                                       2)
                                                      (real_add
                                                       (real_pow
                                                        (real_div
                                                         (real_abs
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num q')
                                                          (real_of_num m'))
                                                         (real_mul u
                                                         (real_sub
                                                          (real_of_num N')
                                                         (real_of_num N)))))
                                                        (real_of_num m'))
                                                       2)
                                                      (real_pow
                                                       (real_div
                                                        (real_abs
                                                        (real_add
                                                         (real_mul
                                                          (real_of_num r')
                                                         (real_of_num m'))
                                                        (real_mul v
                                                        (real_sub
                                                         (real_of_num N')
                                                        (real_of_num N)))))
                                                       (real_of_num m'))
                                                      2))) =
                                                      real_add
                                                      (real_pow w 2)
                                                      (real_add
                                                       (real_pow x 2)
                                                      (real_add
                                                       (real_pow y 2)
                                                      (real_pow z 2))) [202]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [REAL_OF_NUM_LT])),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,190,195;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM))),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,190,202;
                                                    (?a b c d.
                                                         real_abs
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num n')
                                                          (real_of_num m'))
                                                         (real_mul s
                                                         (real_sub
                                                          (real_of_num N')
                                                         (real_of_num N)))) =
                                                         (real_of_num a) /\
                                                         real_abs
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num p')
                                                          (real_of_num m'))
                                                         (real_mul t
                                                         (real_sub
                                                          (real_of_num N')
                                                         (real_of_num N)))) =
                                                         (real_of_num b) /\
                                                         real_abs
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num q')
                                                          (real_of_num m'))
                                                         (real_mul u
                                                         (real_sub
                                                          (real_of_num N')
                                                         (real_of_num N)))) =
                                                         (real_of_num c) /\
                                                         real_abs
                                                         (real_add
                                                          (real_mul
                                                           (real_of_num r')
                                                          (real_of_num m'))
                                                         (real_mul v
                                                         (real_sub
                                                          (real_of_num N')
                                                         (real_of_num N)))) =
                                                         (real_of_num d))
                                                    ==> (?n' p' q' r'.
                                                             ~(m' = 0) /\
                                                             m' < m /\
                                                             real_add
                                                             (real_pow
                                                              (
                                                              real_div
                                                              (real_of_num n')
                                                              (real_of_num m'))
                                                             2)
                                                             (real_add
                                                              (
                                                              real_pow
                                                              (
                                                              real_div
                                                              (real_of_num p')
                                                              (real_of_num m'))
                                                              2)
                                                             (real_add
                                                              (
                                                              real_pow
                                                              (
                                                              real_div
                                                              (real_of_num q')
                                                              (real_of_num m'))
                                                              2)
                                                             (real_pow
                                                              (
                                                              real_div
                                                              (real_of_num r')
                                                              (real_of_num m'))
                                                             2))) =
                                                             real_add
                                                             (real_pow
                                                              w
                                                             2)
                                                             (real_add
                                                              (
                                                              real_pow
                                                              x
                                                              2)
                                                             (real_add
                                                              (
                                                              real_pow
                                                              y
                                                              2)
                                                             (real_pow
                                                              z
                                                             2)))) [203]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun t -> then_ (MATCH_MP_TAC MONO_EXISTS) (X_GEN_TAC t))
  [parse_term "a:num";
  parse_term "b:num";
  parse_term "c:num";
  parse_term "d:num"]),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,190,194;
                                                    ?n' p' q' r'.
                                                        ~(m' = 0) /\
                                                        m' < m /\
                                                        real_add
                                                        (real_pow
                                                         (real_div
                                                          (real_of_num n')
                                                         (real_of_num m'))
                                                        2)
                                                        (real_add
                                                         (real_pow
                                                          (real_div
                                                           (real_of_num p')
                                                          (real_of_num m'))
                                                         2)
                                                        (real_add
                                                         (real_pow
                                                          (real_div
                                                           (real_of_num q')
                                                          (real_of_num m'))
                                                         2)
                                                        (real_pow
                                                         (real_div
                                                          (real_of_num r')
                                                         (real_of_num m'))
                                                        2))) =
                                                        real_add
                                                        (real_pow w 2)
                                                        (real_add
                                                         (real_pow x 2)
                                                        (real_add
                                                         (real_pow y 2)
                                                        (real_pow z 2))) [204]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?(a:num) (b:num) (c:num) (d:num).\n    (real_abs:real->real)\n    ((real_add:real->real->real)\n     ((real_mul:real->real->real) ((real_of_num:num->real)(n':num))\n     ((real_of_num:num->real)(m':num)))\n    ((real_mul:real->real->real) (s:real)\n    ((real_sub:real->real->real) ((real_of_num:num->real)(N':num))\n    ((real_of_num:num->real)(N:num))))) =\n    (real_of_num:num->real)(a:num) /\\\n    (real_abs:real->real)\n    ((real_add:real->real->real)\n     ((real_mul:real->real->real) ((real_of_num:num->real)(p':num))\n     ((real_of_num:num->real)(m':num)))\n    ((real_mul:real->real->real) (t:real)\n    ((real_sub:real->real->real) ((real_of_num:num->real)(N':num))\n    ((real_of_num:num->real)(N:num))))) =\n    (real_of_num:num->real)(b:num) /\\\n    (real_abs:real->real)\n    ((real_add:real->real->real)\n     ((real_mul:real->real->real) ((real_of_num:num->real)(q':num))\n     ((real_of_num:num->real)(m':num)))\n    ((real_mul:real->real->real) (u:real)\n    ((real_sub:real->real->real) ((real_of_num:num->real)(N':num))\n    ((real_of_num:num->real)(N:num))))) =\n    (real_of_num:num->real)(c:num) /\\\n    (real_abs:real->real)\n    ((real_add:real->real->real)\n     ((real_mul:real->real->real) ((real_of_num:num->real)(r':num))\n     ((real_of_num:num->real)(m':num)))\n    ((real_mul:real->real->real) (v:real)\n    ((real_sub:real->real->real) ((real_of_num:num->real)(N':num))\n    ((real_of_num:num->real)(N:num))))) =\n    (real_of_num:num->real)(d:num)")
  MP_TAC),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,190,193,203;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m':num")),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,190,204;
                                                  real_add
                                                  (real_of_num r')
                                                  (real_mul v
                                                  (real_div
                                                   (real_sub
                                                    (real_of_num N')
                                                   (real_of_num N))
                                                  (real_of_num 2))) =
                                                  z
                                                  ==> real_add
                                                      (real_of_num q')
                                                      (real_mul u
                                                      (real_div
                                                       (real_sub
                                                        (real_of_num N')
                                                       (real_of_num N))
                                                      (real_of_num 2))) =
                                                      y
                                                  ==> real_add
                                                      (real_of_num p')
                                                      (real_mul t
                                                      (real_div
                                                       (real_sub
                                                        (real_of_num N')
                                                       (real_of_num N))
                                                      (real_of_num 2))) =
                                                      x
                                                  ==> real_add
                                                      (real_of_num n')
                                                      (real_mul s
                                                      (real_div
                                                       (real_sub
                                                        (real_of_num N')
                                                       (real_of_num N))
                                                      (real_of_num 2))) =
                                                      w
                                                  ==> (!z.
                                                           real_add
                                                           (real_pow
                                                            (real_add
                                                             (real_of_num n')
                                                            (real_mul s
                                                            z))
                                                           2)
                                                           (real_add
                                                            (real_pow
                                                             (real_add
                                                              (real_of_num p')
                                                             (real_mul
                                                              t
                                                             z))
                                                            2)
                                                           (real_add
                                                            (real_pow
                                                             (real_add
                                                              (real_of_num q')
                                                             (real_mul
                                                              u
                                                             z))
                                                            2)
                                                           (real_sub
                                                            (real_pow
                                                             (real_add
                                                              (real_of_num r')
                                                             (real_mul
                                                              v
                                                             z))
                                                            2)
                                                           (real_of_num N)))) =
                                                           real_mul
                                                           (real_sub
                                                            (real_mul
                                                             (real_of_num 2)
                                                            z)
                                                           (real_of_num 1))
                                                           (real_add
                                                            (real_mul
                                                             (real_of_num 2)
                                                            z)
                                                           (real_sub
                                                            (real_of_num N)
                                                           (real_of_num N'))))
                                                  ==> ~(2 = 0)
                                                  ==> real_add
                                                      (real_pow s 2)
                                                      (real_add
                                                       (real_pow t 2)
                                                      (real_add
                                                       (real_pow u 2)
                                                      (real_pow v 2))) =
                                                      real_mul
                                                      (real_of_num 2)
                                                      (real_of_num 2)
                                                  ==> real_sub
                                                      (real_mul
                                                       (real_add
                                                        (real_of_num N)
                                                       (real_of_num N'))
                                                      (real_of_num 2))
                                                      (real_of_num M) =
                                                      (real_of_num 2)
                                                  ==> (N + N') * 2 - M =
                                                      2
                                                  ==> real_lt
                                                      (real_of_num M)
                                                      (real_mul
                                                       (real_add
                                                        (real_of_num N)
                                                       (real_of_num N'))
                                                      (real_of_num 2))
                                                  ==> real_add
                                                      (real_pow
                                                       (real_sub
                                                        (real_div
                                                         (real_of_num n)
                                                        (real_of_num 2))
                                                       (real_of_num n'))
                                                      2)
                                                      (real_add
                                                       (real_pow
                                                        (real_sub
                                                         (real_div
                                                          (real_of_num p)
                                                         (real_of_num 2))
                                                        (real_of_num p'))
                                                       2)
                                                      (real_add
                                                       (real_pow
                                                        (real_sub
                                                         (real_div
                                                          (real_of_num q)
                                                         (real_of_num 2))
                                                        (real_of_num q'))
                                                       2)
                                                      (real_pow
                                                       (real_sub
                                                        (real_div
                                                         (real_of_num r)
                                                        (real_of_num 2))
                                                       (real_of_num r'))
                                                      2))) =
                                                      real_sub
                                                      (real_add
                                                       (real_of_num N)
                                                      (real_of_num N'))
                                                      (real_div
                                                       (real_of_num M)
                                                      (real_of_num 2))
                                                  ==> ~(real_div
                                                        (real_of_num n)
                                                        (real_of_num 2) =
                                                        (real_of_num n') /\
                                                        real_div
                                                        (real_of_num p)
                                                        (real_of_num 2) =
                                                        (real_of_num p') /\
                                                        real_div
                                                        (real_of_num q)
                                                        (real_of_num 2) =
                                                        (real_of_num q') /\
                                                        real_div
                                                        (real_of_num r)
                                                        (real_of_num 2) =
                                                        (real_of_num r'))
                                                  ==> real_mul
                                                      (real_of_num 2)
                                                      (real_add
                                                       (real_mul
                                                        (real_of_num n)
                                                       (real_of_num n'))
                                                      (real_add
                                                       (real_mul
                                                        (real_of_num p)
                                                       (real_of_num p'))
                                                      (real_add
                                                       (real_mul
                                                        (real_of_num q)
                                                       (real_of_num q'))
                                                      (real_mul
                                                       (real_of_num r)
                                                      (real_of_num r'))))) =
                                                      (real_of_num M)
                                                  ==> real_add
                                                      (real_pow
                                                       (real_of_num n')
                                                      2)
                                                      (real_add
                                                       (real_pow
                                                        (real_of_num p')
                                                       2)
                                                      (real_add
                                                       (real_pow
                                                        (real_of_num q')
                                                       2)
                                                      (real_pow
                                                       (real_of_num r')
                                                      2))) =
                                                      (real_of_num N')
                                                  ==> real_sub
                                                      (real_of_num r)
                                                      (real_mul
                                                       (real_of_num 2)
                                                      (real_of_num r')) =
                                                      v
                                                  ==> real_sub
                                                      (real_of_num q)
                                                      (real_mul
                                                       (real_of_num 2)
                                                      (real_of_num q')) =
                                                      u
                                                  ==> real_sub
                                                      (real_of_num p)
                                                      (real_mul
                                                       (real_of_num 2)
                                                      (real_of_num p')) =
                                                      t
                                                  ==> real_sub
                                                      (real_of_num n)
                                                      (real_mul
                                                       (real_of_num 2)
                                                      (real_of_num n')) =
                                                      s
                                                  ==> real_add
                                                      (real_pow
                                                       (real_div
                                                        (real_of_num n)
                                                       (real_of_num 2))
                                                      2)
                                                      (real_add
                                                       (real_pow
                                                        (real_div
                                                         (real_of_num p)
                                                        (real_of_num 2))
                                                       2)
                                                      (real_add
                                                       (real_pow
                                                        (real_div
                                                         (real_of_num q)
                                                        (real_of_num 2))
                                                       2)
                                                      (real_pow
                                                       (real_div
                                                        (real_of_num r)
                                                       (real_of_num 2))
                                                      2))) =
                                                      (real_of_num N)
                                                  ==> ~(2 = 1)
                                                  ==> ~(2 = 0)
                                                  ==> EVEN
                                                      (n' +
                                                       p' +
                                                       q' +
                                                       r') =
                                                      EVEN N
                                                  ==> (?m' n' p' q' r'.
                                                           ~(m' = 0) /\
                                                           m' < 2 /\
                                                           real_add
                                                           (real_pow
                                                            (real_div
                                                             (real_of_num n')
                                                            (real_of_num m'))
                                                           2)
                                                           (real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num p')
                                                             (real_of_num m'))
                                                            2)
                                                           (real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num q')
                                                             (real_of_num m'))
                                                            2)
                                                           (real_pow
                                                            (real_div
                                                             (real_of_num r')
                                                            (real_of_num m'))
                                                           2))) =
                                                           real_add
                                                           (real_pow w
                                                           2)
                                                           (real_add
                                                            (real_pow x
                                                            2)
                                                           (real_add
                                                            (real_pow y
                                                            2)
                                                           (real_pow z
                                                           2)))) [205]
                                                  proof
                                                    assume real_add
                                                           (real_of_num r')
                                                           (real_mul v
                                                           (real_div
                                                            (real_sub
                                                             (real_of_num N')
                                                            (real_of_num N))
                                                           (real_of_num 2))) =
                                                           z [206];
                                                    assume real_add
                                                           (real_of_num q')
                                                           (real_mul u
                                                           (real_div
                                                            (real_sub
                                                             (real_of_num N')
                                                            (real_of_num N))
                                                           (real_of_num 2))) =
                                                           y [207];
                                                    assume real_add
                                                           (real_of_num p')
                                                           (real_mul t
                                                           (real_div
                                                            (real_sub
                                                             (real_of_num N')
                                                            (real_of_num N))
                                                           (real_of_num 2))) =
                                                           x [208];
                                                    assume real_add
                                                           (real_of_num n')
                                                           (real_mul s
                                                           (real_div
                                                            (real_sub
                                                             (real_of_num N')
                                                            (real_of_num N))
                                                           (real_of_num 2))) =
                                                           w [209];
                                                    assume !z.
                                                               real_add
                                                               (real_pow
                                                                (real_add
                                                                 (real_of_num n')
                                                                (real_mul
                                                                 s
                                                                z))
                                                               2)
                                                               (real_add
                                                                (real_pow
                                                                 (
                                                                 real_add
                                                                 (real_of_num p')
                                                                 (
                                                                 real_mul
                                                                 t
                                                                 z))
                                                                2)
                                                               (real_add
                                                                (real_pow
                                                                 (
                                                                 real_add
                                                                 (real_of_num q')
                                                                 (
                                                                 real_mul
                                                                 u
                                                                 z))
                                                                2)
                                                               (real_sub
                                                                (real_pow
                                                                 (
                                                                 real_add
                                                                 (real_of_num r')
                                                                 (
                                                                 real_mul
                                                                 v
                                                                 z))
                                                                2)
                                                               (real_of_num N)))) =
                                                               real_mul
                                                               (real_sub
                                                                (real_mul
                                                                 (real_of_num 2)
                                                                z)
                                                               (real_of_num 1))
                                                               (real_add
                                                                (real_mul
                                                                 (real_of_num 2)
                                                                z)
                                                               (real_sub
                                                                (real_of_num N)
                                                               (real_of_num N'))) [210];
                                                    assume ~(2 = 0) [211];
                                                    assume real_add
                                                           (real_pow s
                                                           2)
                                                           (real_add
                                                            (real_pow t
                                                            2)
                                                           (real_add
                                                            (real_pow u
                                                            2)
                                                           (real_pow v
                                                           2))) =
                                                           real_mul
                                                           (real_of_num 2)
                                                           (real_of_num 2) [212];
                                                    assume real_sub
                                                           (real_mul
                                                            (real_add
                                                             (real_of_num N)
                                                            (real_of_num N'))
                                                           (real_of_num 2))
                                                           (real_of_num M) =
                                                           (real_of_num 2) [213];
                                                    assume (N + N') * 2 -
                                                           M =
                                                           2 [214];
                                                    assume real_lt
                                                           (real_of_num M)
                                                           (real_mul
                                                            (real_add
                                                             (real_of_num N)
                                                            (real_of_num N'))
                                                           (real_of_num 2)) [215];
                                                    assume real_add
                                                           (real_pow
                                                            (real_sub
                                                             (real_div
                                                              (real_of_num n)
                                                             (real_of_num 2))
                                                            (real_of_num n'))
                                                           2)
                                                           (real_add
                                                            (real_pow
                                                             (real_sub
                                                              (real_div
                                                               (real_of_num p)
                                                              (real_of_num 2))
                                                             (real_of_num p'))
                                                            2)
                                                           (real_add
                                                            (real_pow
                                                             (real_sub
                                                              (real_div
                                                               (real_of_num q)
                                                              (real_of_num 2))
                                                             (real_of_num q'))
                                                            2)
                                                           (real_pow
                                                            (real_sub
                                                             (real_div
                                                              (real_of_num r)
                                                             (real_of_num 2))
                                                            (real_of_num r'))
                                                           2))) =
                                                           real_sub
                                                           (real_add
                                                            (real_of_num N)
                                                           (real_of_num N'))
                                                           (real_div
                                                            (real_of_num M)
                                                           (real_of_num 2)) [216];
                                                    assume ~(real_div
                                                             (real_of_num n)
                                                             (real_of_num 2) =
                                                             (real_of_num n') /\
                                                             real_div
                                                             (real_of_num p)
                                                             (real_of_num 2) =
                                                             (real_of_num p') /\
                                                             real_div
                                                             (real_of_num q)
                                                             (real_of_num 2) =
                                                             (real_of_num q') /\
                                                             real_div
                                                             (real_of_num r)
                                                             (real_of_num 2) =
                                                             (real_of_num r')) [217];
                                                    assume real_mul
                                                           (real_of_num 2)
                                                           (real_add
                                                            (real_mul
                                                             (real_of_num n)
                                                            (real_of_num n'))
                                                           (real_add
                                                            (real_mul
                                                             (real_of_num p)
                                                            (real_of_num p'))
                                                           (real_add
                                                            (real_mul
                                                             (real_of_num q)
                                                            (real_of_num q'))
                                                           (real_mul
                                                            (real_of_num r)
                                                           (real_of_num r'))))) =
                                                           (real_of_num M) [218];
                                                    assume real_add
                                                           (real_pow
                                                            (real_of_num n')
                                                           2)
                                                           (real_add
                                                            (real_pow
                                                             (real_of_num p')
                                                            2)
                                                           (real_add
                                                            (real_pow
                                                             (real_of_num q')
                                                            2)
                                                           (real_pow
                                                            (real_of_num r')
                                                           2))) =
                                                           (real_of_num N') [219];
                                                    assume real_sub
                                                           (real_of_num r)
                                                           (real_mul
                                                            (real_of_num 2)
                                                           (real_of_num r')) =
                                                           v [220];
                                                    assume real_sub
                                                           (real_of_num q)
                                                           (real_mul
                                                            (real_of_num 2)
                                                           (real_of_num q')) =
                                                           u [221];
                                                    assume real_sub
                                                           (real_of_num p)
                                                           (real_mul
                                                            (real_of_num 2)
                                                           (real_of_num p')) =
                                                           t [222];
                                                    assume real_sub
                                                           (real_of_num n)
                                                           (real_mul
                                                            (real_of_num 2)
                                                           (real_of_num n')) =
                                                           s [223];
                                                    assume real_add
                                                           (real_pow
                                                            (real_div
                                                             (real_of_num n)
                                                            (real_of_num 2))
                                                           2)
                                                           (real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num p)
                                                             (real_of_num 2))
                                                            2)
                                                           (real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num q)
                                                             (real_of_num 2))
                                                            2)
                                                           (real_pow
                                                            (real_div
                                                             (real_of_num r)
                                                            (real_of_num 2))
                                                           2))) =
                                                           (real_of_num N) [224];
                                                    assume ~(2 = 1) [225];
                                                    assume ~(2 = 0) [226];
                                                    EVEN
                                                    (n' + p' + q' + r') =
                                                    EVEN N
                                                    ==> (?m' n' p' q' r'.
                                                             ~(m' = 0) /\
                                                             m' < 2 /\
                                                             real_add
                                                             (real_pow
                                                              (
                                                              real_div
                                                              (real_of_num n')
                                                              (real_of_num m'))
                                                             2)
                                                             (real_add
                                                              (
                                                              real_pow
                                                              (
                                                              real_div
                                                              (real_of_num p')
                                                              (real_of_num m'))
                                                              2)
                                                             (real_add
                                                              (
                                                              real_pow
                                                              (
                                                              real_div
                                                              (real_of_num q')
                                                              (real_of_num m'))
                                                              2)
                                                             (real_pow
                                                              (
                                                              real_div
                                                              (real_of_num r')
                                                              (real_of_num m'))
                                                             2))) =
                                                             real_add
                                                             (real_pow
                                                              w
                                                             2)
                                                             (real_add
                                                              (
                                                              real_pow
                                                              x
                                                              2)
                                                             (real_add
                                                              (
                                                              real_pow
                                                              y
                                                              2)
                                                             (real_pow
                                                              z
                                                             2)))) [227]
                                                    proof
                                                      assume EVEN
                                                             (n' +
                                                              p' +
                                                              q' +
                                                              r') =
                                                             EVEN N [228];
                                                      EVEN
                                                      (n' EXP 2 +
                                                       p' EXP 2 +
                                                       q' EXP 2 +
                                                       r' EXP 2) =
                                                      EVEN
                                                      (n' +
                                                       p' +
                                                       q' +
                                                       r') [229]
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [EVEN_ADD; EVEN_EXP; ARITH_EQ]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228;
                                                      EVEN
                                                      (n' EXP 2 +
                                                       p' EXP 2 +
                                                       q' EXP 2 +
                                                       r' EXP 2) =
                                                      EVEN N [230]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,229;
                                                      !m''' m''.
                                                          ?n.
                                                              real_abs
                                                              (real_div
                                                               (
                                                               real_sub
                                                               (real_of_num (
                                                               2 *
                                                               m'''))
                                                               (real_of_num (
                                                               2 *
                                                               m'')))
                                                              (real_of_num 2)) =
                                                              (real_of_num n) [231]
                                                      proof
                                                        let m''' m'' be num;
                                                        ?n.
                                                            real_abs
                                                            (real_sub
                                                             (real_of_num m''')
                                                            (real_of_num m'')) =
                                                            (real_of_num n) [232]
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [REAL_INTEGER_CLOSURES]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228;
                                                        ?n.
                                                            real_abs
                                                            (real_mul
                                                             (real_sub
                                                              (real_of_num m''')
                                                             (real_of_num m''))
                                                            (real_of_num 1)) =
                                                            (real_of_num n) [233]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RID]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,232;
                                                        ?n.
                                                            real_abs
                                                            (real_mul
                                                             (real_sub
                                                              (real_of_num m''')
                                                             (real_of_num m''))
                                                            (real_mul
                                                             (real_of_num 2)
                                                            (real_inv
                                                            (real_of_num 2)))) =
                                                            (real_of_num n) [234]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,233;
                                                        ?n.
                                                            real_abs
                                                            (real_div
                                                             (real_mul
                                                              (real_sub
                                                               (real_of_num m''')
                                                              (real_of_num m''))
                                                             (real_of_num 2))
                                                            (real_of_num 2)) =
                                                            (real_of_num n) [235]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,234;
                                                        ?n.
                                                            real_abs
                                                            (real_div
                                                             (real_mul
                                                              (real_of_num 2)
                                                             (real_sub
                                                              (real_of_num m''')
                                                             (real_of_num m'')))
                                                            (real_of_num 2)) =
                                                            (real_of_num n) [236]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,235;
                                                        ?n.
                                                            real_abs
                                                            (real_div
                                                             (real_sub
                                                              (real_mul
                                                               (real_of_num 2)
                                                              (real_of_num m'''))
                                                             (real_mul
                                                              (real_of_num 2)
                                                             (real_of_num m'')))
                                                            (real_of_num 2)) =
                                                            (real_of_num n) [237]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_SUB_LDISTRIB]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,236;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_SUC; GSYM REAL_OF_NUM_MUL]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,237;
                                                      (?m. N = 2 * m)
                                                      ==> (?m.
                                                               n' EXP 2 +
                                                               p' EXP 2 +
                                                               q' EXP 2 +
                                                               r' EXP 2 =
                                                               2 * m)
                                                      ==> (?n.
                                                               real_abs
                                                               (
                                                               real_div
                                                               (
                                                               real_sub
                                                               (real_of_num (
                                                               n' EXP 2 +
                                                               p' EXP 2 +
                                                               q' EXP 2 +
                                                               r' EXP 2))
                                                               (real_of_num N))
                                                               (real_of_num 2)) =
                                                               (real_of_num n)) [238]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CHOOSE_THEN SUBST1_TAC))),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,231;
                                                      EVEN N
                                                      ==> EVEN
                                                          (n' EXP 2 +
                                                           p' EXP 2 +
                                                           q' EXP 2 +
                                                           r' EXP 2)
                                                      ==> (?n.
                                                               real_abs
                                                               (
                                                               real_div
                                                               (
                                                               real_sub
                                                               (real_of_num (
                                                               n' EXP 2 +
                                                               p' EXP 2 +
                                                               q' EXP 2 +
                                                               r' EXP 2))
                                                               (real_of_num N))
                                                               (real_of_num 2)) =
                                                               (real_of_num n)) [239]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EVEN; EVEN_EXISTS; ODD_EXISTS]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,238;
                                                      EVEN N
                                                      ==> EVEN
                                                          (n' EXP 2 +
                                                           p' EXP 2 +
                                                           q' EXP 2 +
                                                           r' EXP 2) =
                                                          EVEN N
                                                      ==> (?n.
                                                               real_abs
                                                               (
                                                               real_div
                                                               (
                                                               real_sub
                                                               (real_of_num (
                                                               n' EXP 2 +
                                                               p' EXP 2 +
                                                               q' EXP 2 +
                                                               r' EXP 2))
                                                               (real_of_num N))
                                                               (real_of_num 2)) =
                                                               (real_of_num n)) [240]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,239;
                                                      !m''' m''.
                                                          ?n.
                                                              real_abs
                                                              (real_div
                                                               (
                                                               real_sub
                                                               (real_of_num (
                                                               SUC
                                                               (2 *
                                                               m''')))
                                                               (real_of_num (
                                                               SUC
                                                               (2 *
                                                               m''))))
                                                              (real_of_num 2)) =
                                                              (real_of_num n) [241]
                                                      proof
                                                        let m''' m'' be num;
                                                        ?n.
                                                            real_abs
                                                            (real_sub
                                                             (real_of_num m''')
                                                            (real_of_num m'')) =
                                                            (real_of_num n) [242]
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [REAL_INTEGER_CLOSURES]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228;
                                                        ?n.
                                                            real_abs
                                                            (real_mul
                                                             (real_sub
                                                              (real_of_num m''')
                                                             (real_of_num m''))
                                                            (real_of_num 1)) =
                                                            (real_of_num n) [243]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RID]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,242;
                                                        ?n.
                                                            real_abs
                                                            (real_mul
                                                             (real_sub
                                                              (real_of_num m''')
                                                             (real_of_num m''))
                                                            (real_mul
                                                             (real_of_num 2)
                                                            (real_inv
                                                            (real_of_num 2)))) =
                                                            (real_of_num n) [244]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,243;
                                                        ?n.
                                                            real_abs
                                                            (real_div
                                                             (real_mul
                                                              (real_sub
                                                               (real_of_num m''')
                                                              (real_of_num m''))
                                                             (real_of_num 2))
                                                            (real_of_num 2)) =
                                                            (real_of_num n) [245]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,244;
                                                        ?n.
                                                            real_abs
                                                            (real_div
                                                             (real_mul
                                                              (real_of_num 2)
                                                             (real_sub
                                                              (real_of_num m''')
                                                             (real_of_num m'')))
                                                            (real_of_num 2)) =
                                                            (real_of_num n) [246]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,245;
                                                        ?n.
                                                            real_abs
                                                            (real_div
                                                             (real_sub
                                                              (real_add
                                                               (real_mul
                                                                (real_of_num 2)
                                                               (real_of_num m'''))
                                                              (real_of_num 1))
                                                             (real_add
                                                              (real_mul
                                                               (real_of_num 2)
                                                              (real_of_num m''))
                                                             (real_of_num 1)))
                                                            (real_of_num 2)) =
                                                            (real_of_num n) [247]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(real_sub:real->real->real)\n((real_add:real->real->real)\n ((real_mul:real->real->real) ((real_of_num:num->real)2) (x:real))\n((real_of_num:num->real)1))\n((real_add:real->real->real)\n ((real_mul:real->real->real) ((real_of_num:num->real)2) (y:real))\n((real_of_num:num->real)1)) =\n(real_mul:real->real->real) ((real_of_num:num->real)2)\n((real_sub:real->real->real) (x:real) (y:real))")]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,246;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_SUC; GSYM REAL_OF_NUM_MUL]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,247;
                                                      (?m.
                                                           N =
                                                           SUC (2 * m))
                                                      ==> (?m.
                                                               n' EXP 2 +
                                                               p' EXP 2 +
                                                               q' EXP 2 +
                                                               r' EXP 2 =
                                                               SUC
                                                               (2 * m))
                                                      ==> (?n.
                                                               real_abs
                                                               (
                                                               real_div
                                                               (
                                                               real_sub
                                                               (real_of_num (
                                                               n' EXP 2 +
                                                               p' EXP 2 +
                                                               q' EXP 2 +
                                                               r' EXP 2))
                                                               (real_of_num N))
                                                               (real_of_num 2)) =
                                                               (real_of_num n)) [248]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CHOOSE_THEN SUBST1_TAC))),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,241;
                                                      ~EVEN N
                                                      ==> ~EVEN
                                                           (n' EXP 2 +
                                                            p' EXP 2 +
                                                            q' EXP 2 +
                                                            r' EXP 2)
                                                      ==> (?n.
                                                               real_abs
                                                               (
                                                               real_div
                                                               (
                                                               real_sub
                                                               (real_of_num (
                                                               n' EXP 2 +
                                                               p' EXP 2 +
                                                               q' EXP 2 +
                                                               r' EXP 2))
                                                               (real_of_num N))
                                                               (real_of_num 2)) =
                                                               (real_of_num n)) [249]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EVEN; EVEN_EXISTS; ODD_EXISTS]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,248;
                                                      ~EVEN N
                                                      ==> EVEN
                                                          (n' EXP 2 +
                                                           p' EXP 2 +
                                                           q' EXP 2 +
                                                           r' EXP 2) =
                                                          EVEN N
                                                      ==> (?n.
                                                               real_abs
                                                               (
                                                               real_div
                                                               (
                                                               real_sub
                                                               (real_of_num (
                                                               n' EXP 2 +
                                                               p' EXP 2 +
                                                               q' EXP 2 +
                                                               r' EXP 2))
                                                               (real_of_num N))
                                                               (real_of_num 2)) =
                                                               (real_of_num n)) [250]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,249;
                                                      EVEN
                                                      (n' EXP 2 +
                                                       p' EXP 2 +
                                                       q' EXP 2 +
                                                       r' EXP 2) =
                                                      EVEN N
                                                      ==> (?n.
                                                               real_abs
                                                               (
                                                               real_div
                                                               (
                                                               real_sub
                                                               (real_of_num (
                                                               n' EXP 2 +
                                                               p' EXP 2 +
                                                               q' EXP 2 +
                                                               r' EXP 2))
                                                               (real_of_num N))
                                                               (real_of_num 2)) =
                                                               (real_of_num n)) [251]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISJ_CASES_THEN MP_TAC (TAUT (parse_term "EVEN(N) \\/ ~EVEN(N)"))),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,240,250;
                                                      ?n.
                                                          real_abs
                                                          (real_div
                                                           (real_sub
                                                            (real_of_num (
                                                            n' EXP 2 +
                                                            p' EXP 2 +
                                                            q' EXP 2 +
                                                            r' EXP 2))
                                                           (real_of_num N))
                                                          (real_of_num 2)) =
                                                          (real_of_num n) [252]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "EVEN(n' EXP 2 + p' EXP 2 + q' EXP 2 + r' EXP 2) =\n                  EVEN N")
  MP_TAC),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,230,251;
                                                      ?n.
                                                          real_abs
                                                          (real_div
                                                           (real_sub
                                                            (real_add
                                                             (real_pow
                                                              (real_of_num n')
                                                             2)
                                                            (real_add
                                                             (real_pow
                                                              (real_of_num p')
                                                             2)
                                                            (real_add
                                                             (real_pow
                                                              (real_of_num q')
                                                             2)
                                                            (real_pow
                                                             (real_of_num r')
                                                            2))))
                                                           (real_of_num N))
                                                          (real_of_num 2)) =
                                                          (real_of_num n) [253]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_POW; REAL_OF_NUM_ADD]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,252;
                                                      ?n.
                                                          real_abs
                                                          (real_div
                                                           (real_sub
                                                            (real_of_num N')
                                                           (real_of_num N))
                                                          (real_of_num 2)) =
                                                          (real_of_num n) [254]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM
     (ASSUME
        (parse_term
           "(real_add:real->real->real)\n((real_pow:real->num->real) ((real_of_num:num->real)(n':num)) 2)\n((real_add:real->real->real)\n ((real_pow:real->num->real) ((real_of_num:num->real)(p':num)) 2)\n((real_add:real->real->real)\n ((real_pow:real->num->real) ((real_of_num:num->real)(q':num)) 2)\n((real_pow:real->num->real) ((real_of_num:num->real)(r':num)) 2))) =\n(real_of_num:num->real)(N':num)"))]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,253;
                                                      (?n.
                                                           real_abs
                                                           (real_div
                                                            (real_sub
                                                             (real_of_num N')
                                                            (real_of_num N))
                                                           (real_of_num 2)) =
                                                           (real_of_num n))
                                                      ==> (?m' n' p' q' r'.
                                                               ~
                                                               (m' =
                                                               0) /\
                                                               m' < 2 /\
                                                               real_add
                                                               (
                                                               real_pow
                                                               (
                                                               real_div
                                                               (real_of_num n')
                                                               (real_of_num m'))
                                                               2)
                                                               (
                                                               real_add
                                                               (
                                                               real_pow
                                                               (
                                                               real_div
                                                               (real_of_num p')
                                                               (real_of_num m'))
                                                               2)
                                                               (
                                                               real_add
                                                               (
                                                               real_pow
                                                               (
                                                               real_div
                                                               (real_of_num q')
                                                               (real_of_num m'))
                                                               2)
                                                               (
                                                               real_pow
                                                               (
                                                               real_div
                                                               (real_of_num r')
                                                               (real_of_num m'))
                                                               2))) =
                                                               real_add
                                                               (
                                                               real_pow
                                                               w
                                                               2)
                                                               (
                                                               real_add
                                                               (
                                                               real_pow
                                                               x
                                                               2)
                                                               (
                                                               real_add
                                                               (
                                                               real_pow
                                                               y
                                                               2)
                                                               (
                                                               real_pow
                                                               z
                                                               2)))) [255]
                                                      proof
                                                        assume ?n.
                                                                   real_abs
                                                                   (
                                                                   real_div
                                                                   (
                                                                   real_sub
                                                                   (real_of_num N')
                                                                   (real_of_num N))
                                                                   (real_of_num 2)) =
                                                                   (real_of_num n) [256];
                                                        (?n.
                                                             real_abs
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)) =
                                                             (real_of_num n))
                                                        ==> (?a.
                                                                real_abs
                                                                (
                                                                real_add
                                                                (real_of_num n')
                                                                (
                                                                real_mul
                                                                (
                                                                real_sub
                                                                (real_of_num n)
                                                                (
                                                                real_mul
                                                                (real_of_num 2)
                                                                (real_of_num n')))
                                                                (
                                                                real_div
                                                                (
                                                                real_sub
                                                                (real_of_num N')
                                                                (real_of_num N))
                                                                (real_of_num 2)))) =
                                                                (real_of_num a)) /\
                                                            (?b.
                                                                real_abs
                                                                (
                                                                real_add
                                                                (real_of_num p')
                                                                (
                                                                real_mul
                                                                (
                                                                real_sub
                                                                (real_of_num p)
                                                                (
                                                                real_mul
                                                                (real_of_num 2)
                                                                (real_of_num p')))
                                                                (
                                                                real_div
                                                                (
                                                                real_sub
                                                                (real_of_num N')
                                                                (real_of_num N))
                                                                (real_of_num 2)))) =
                                                                (real_of_num b)) /\
                                                            (?c.
                                                                real_abs
                                                                (
                                                                real_add
                                                                (real_of_num q')
                                                                (
                                                                real_mul
                                                                (
                                                                real_sub
                                                                (real_of_num q)
                                                                (
                                                                real_mul
                                                                (real_of_num 2)
                                                                (real_of_num q')))
                                                                (
                                                                real_div
                                                                (
                                                                real_sub
                                                                (real_of_num N')
                                                                (real_of_num N))
                                                                (real_of_num 2)))) =
                                                                (real_of_num c)) /\
                                                            (?d.
                                                                real_abs
                                                                (
                                                                real_add
                                                                (real_of_num r')
                                                                (
                                                                real_mul
                                                                (
                                                                real_sub
                                                                (real_of_num r)
                                                                (
                                                                real_mul
                                                                (real_of_num 2)
                                                                (real_of_num r')))
                                                                (
                                                                real_div
                                                                (
                                                                real_sub
                                                                (real_of_num N')
                                                                (real_of_num N))
                                                                (real_of_num 2)))) =
                                                                (real_of_num d)) [257]
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [REAL_INTEGER_CLOSURES]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228;
                                                        (?a.
                                                             real_abs
                                                             (real_add
                                                              (real_of_num n')
                                                             (real_mul
                                                              (real_sub
                                                               (real_of_num n)
                                                              (real_mul
                                                               (real_of_num 2)
                                                              (real_of_num n')))
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)))) =
                                                             (real_of_num a)) /\
                                                        (?b.
                                                             real_abs
                                                             (real_add
                                                              (real_of_num p')
                                                             (real_mul
                                                              (real_sub
                                                               (real_of_num p)
                                                              (real_mul
                                                               (real_of_num 2)
                                                              (real_of_num p')))
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)))) =
                                                             (real_of_num b)) /\
                                                        (?c.
                                                             real_abs
                                                             (real_add
                                                              (real_of_num q')
                                                             (real_mul
                                                              (real_sub
                                                               (real_of_num q)
                                                              (real_mul
                                                               (real_of_num 2)
                                                              (real_of_num q')))
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)))) =
                                                             (real_of_num c)) /\
                                                        (?d.
                                                             real_abs
                                                             (real_add
                                                              (real_of_num r')
                                                             (real_mul
                                                              (real_sub
                                                               (real_of_num r)
                                                              (real_mul
                                                               (real_of_num 2)
                                                              (real_of_num r')))
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)))) =
                                                             (real_of_num d)) [258]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "?n. abs ((&N' - &N) / &2) = &n")),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,256,257;
                                                        ?a b c d.
                                                            real_abs
                                                            (real_add
                                                             (real_of_num n')
                                                            (real_mul
                                                             (real_sub
                                                              (real_of_num n)
                                                             (real_mul
                                                              (real_of_num 2)
                                                             (real_of_num n')))
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))) =
                                                            (real_of_num a) /\
                                                            real_abs
                                                            (real_add
                                                             (real_of_num p')
                                                            (real_mul
                                                             (real_sub
                                                              (real_of_num p)
                                                             (real_mul
                                                              (real_of_num 2)
                                                             (real_of_num p')))
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))) =
                                                            (real_of_num b) /\
                                                            real_abs
                                                            (real_add
                                                             (real_of_num q')
                                                            (real_mul
                                                             (real_sub
                                                              (real_of_num q)
                                                             (real_mul
                                                              (real_of_num 2)
                                                             (real_of_num q')))
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))) =
                                                            (real_of_num c) /\
                                                            real_abs
                                                            (real_add
                                                             (real_of_num r')
                                                            (real_mul
                                                             (real_sub
                                                              (real_of_num r)
                                                             (real_mul
                                                              (real_of_num 2)
                                                             (real_of_num r')))
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))) =
                                                            (real_of_num d) [259]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,256,258;
                                                        ?a b c d.
                                                            real_abs
                                                            (real_add
                                                             (real_of_num n')
                                                            (real_mul s
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))) =
                                                            (real_of_num a) /\
                                                            real_abs
                                                            (real_add
                                                             (real_of_num p')
                                                            (real_mul t
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))) =
                                                            (real_of_num b) /\
                                                            real_abs
                                                            (real_add
                                                             (real_of_num q')
                                                            (real_mul u
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))) =
                                                            (real_of_num c) /\
                                                            real_abs
                                                            (real_add
                                                             (real_of_num r')
                                                            (real_mul v
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))) =
                                                            (real_of_num d) [260]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["s"; "t"; "u"; "v"]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,256,259;
                                                        !a b c d.
                                                            real_abs
                                                            (real_add
                                                             (real_of_num n')
                                                            (real_mul s
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))) =
                                                            (real_of_num a) /\
                                                            real_abs
                                                            (real_add
                                                             (real_of_num p')
                                                            (real_mul t
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))) =
                                                            (real_of_num b) /\
                                                            real_abs
                                                            (real_add
                                                             (real_of_num q')
                                                            (real_mul u
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))) =
                                                            (real_of_num c) /\
                                                            real_abs
                                                            (real_add
                                                             (real_of_num r')
                                                            (real_mul v
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))) =
                                                            (real_of_num d)
                                                            ==> real_add
                                                                (
                                                                real_pow
                                                                (real_of_num a)
                                                                2)
                                                                (
                                                                real_add
                                                                (
                                                                real_pow
                                                                (real_of_num b)
                                                                2)
                                                                (
                                                                real_add
                                                                (
                                                                real_pow
                                                                (real_of_num c)
                                                                2)
                                                                (
                                                                real_pow
                                                                (real_of_num d)
                                                                2))) =
                                                                real_add
                                                                (
                                                                real_pow
                                                                w
                                                                2)
                                                                (
                                                                real_add
                                                                (
                                                                real_pow
                                                                x
                                                                2)
                                                                (
                                                                real_add
                                                                (
                                                                real_pow
                                                                y
                                                                2)
                                                                (
                                                                real_pow
                                                                z
                                                                2))) [261]
                                                        proof
                                                          let a b c d be num;
                                                          real_add
                                                          (real_pow
                                                           (real_abs
                                                           (real_add
                                                            (real_of_num n')
                                                           (real_mul s
                                                           (real_div
                                                            (real_sub
                                                             (real_of_num N')
                                                            (real_of_num N))
                                                           (real_of_num 2)))))
                                                          2)
                                                          (real_add
                                                           (real_pow
                                                            (real_abs
                                                            (real_add
                                                             (real_of_num p')
                                                            (real_mul t
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))))
                                                           2)
                                                          (real_add
                                                           (real_pow
                                                            (real_abs
                                                            (real_add
                                                             (real_of_num q')
                                                            (real_mul u
                                                            (real_div
                                                             (real_sub
                                                              (real_of_num N')
                                                             (real_of_num N))
                                                            (real_of_num 2)))))
                                                           2)
                                                          (real_pow
                                                           (real_abs
                                                           (real_add
                                                            (real_of_num r')
                                                           (real_mul v
                                                           (real_div
                                                            (real_sub
                                                             (real_of_num N')
                                                            (real_of_num N))
                                                           (real_of_num 2)))))
                                                          2))) =
                                                          real_add
                                                          (real_pow w
                                                          2)
                                                          (real_add
                                                           (real_pow x
                                                           2)
                                                          (real_add
                                                           (real_pow y
                                                           2)
                                                          (real_pow z
                                                          2))) [262]
                                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_POW2_ABS]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,256;
                                                        qed
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM))),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,256,262;
                                                        (?a b c d.
                                                             real_abs
                                                             (real_add
                                                              (real_of_num n')
                                                             (real_mul
                                                              s
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)))) =
                                                             (real_of_num a) /\
                                                             real_abs
                                                             (real_add
                                                              (real_of_num p')
                                                             (real_mul
                                                              t
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)))) =
                                                             (real_of_num b) /\
                                                             real_abs
                                                             (real_add
                                                              (real_of_num q')
                                                             (real_mul
                                                              u
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)))) =
                                                             (real_of_num c) /\
                                                             real_abs
                                                             (real_add
                                                              (real_of_num r')
                                                             (real_mul
                                                              v
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)))) =
                                                             (real_of_num d))
                                                        ==> (?n' p' q' r'.
                                                                real_add
                                                                (
                                                                real_pow
                                                                (real_of_num n')
                                                                2)
                                                                (
                                                                real_add
                                                                (
                                                                real_pow
                                                                (real_of_num p')
                                                                2)
                                                                (
                                                                real_add
                                                                (
                                                                real_pow
                                                                (real_of_num q')
                                                                2)
                                                                (
                                                                real_pow
                                                                (real_of_num r')
                                                                2))) =
                                                                real_add
                                                                (
                                                                real_pow
                                                                w
                                                                2)
                                                                (
                                                                real_add
                                                                (
                                                                real_pow
                                                                x
                                                                2)
                                                                (
                                                                real_add
                                                                (
                                                                real_pow
                                                                y
                                                                2)
                                                                (
                                                                real_pow
                                                                z
                                                                2)))) [263]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun t -> then_ (MATCH_MP_TAC MONO_EXISTS) (X_GEN_TAC t))
  [parse_term "a:num";
  parse_term "b:num";
  parse_term "c:num";
  parse_term "d:num"]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,256,261;
                                                        (?a b c d.
                                                             real_abs
                                                             (real_add
                                                              (real_of_num n')
                                                             (real_mul
                                                              s
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)))) =
                                                             (real_of_num a) /\
                                                             real_abs
                                                             (real_add
                                                              (real_of_num p')
                                                             (real_mul
                                                              t
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)))) =
                                                             (real_of_num b) /\
                                                             real_abs
                                                             (real_add
                                                              (real_of_num q')
                                                             (real_mul
                                                              u
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)))) =
                                                             (real_of_num c) /\
                                                             real_abs
                                                             (real_add
                                                              (real_of_num r')
                                                             (real_mul
                                                              v
                                                             (real_div
                                                              (real_sub
                                                               (real_of_num N')
                                                              (real_of_num N))
                                                             (real_of_num 2)))) =
                                                             (real_of_num d))
                                                        ==> (?n' p' q' r'.
                                                                1 < 2 /\
                                                                real_add
                                                                (
                                                                real_pow
                                                                (
                                                                real_div
                                                                (real_of_num n')
                                                                (real_of_num 1))
                                                                2)
                                                                (
                                                                real_add
                                                                (
                                                                real_pow
                                                                (
                                                                real_div
                                                                (real_of_num p')
                                                                (real_of_num 1))
                                                                2)
                                                                (
                                                                real_add
                                                                (
                                                                real_pow
                                                                (
                                                                real_div
                                                                (real_of_num q')
                                                                (real_of_num 1))
                                                                2)
                                                                (
                                                                real_pow
                                                                (
                                                                real_div
                                                                (real_of_num r')
                                                                (real_of_num 1))
                                                                2))) =
                                                                real_add
                                                                (
                                                                real_pow
                                                                w
                                                                2)
                                                                (
                                                                real_add
                                                                (
                                                                real_pow
                                                                x
                                                                2)
                                                                (
                                                                real_add
                                                                (
                                                                real_pow
                                                                y
                                                                2)
                                                                (
                                                                real_pow
                                                                z
                                                                2)))) [264]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH; REAL_DIV_1]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,256,263;
                                                        ?n' p' q' r'.
                                                            1 < 2 /\
                                                            real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num n')
                                                             (real_of_num 1))
                                                            2)
                                                            (real_add
                                                             (real_pow
                                                              (real_div
                                                               (real_of_num p')
                                                              (real_of_num 1))
                                                             2)
                                                            (real_add
                                                             (real_pow
                                                              (real_div
                                                               (real_of_num q')
                                                              (real_of_num 1))
                                                             2)
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num r')
                                                             (real_of_num 1))
                                                            2))) =
                                                            real_add
                                                            (real_pow w
                                                            2)
                                                            (real_add
                                                             (real_pow
                                                              x
                                                             2)
                                                            (real_add
                                                             (real_pow
                                                              y
                                                             2)
                                                            (real_pow z
                                                            2))) [265]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?a b c d. (abs(&n' + s * (&N' - &N) / &2) = &a) /\\\n               (abs(&p' + t * (&N' - &N) / &2) = &b) /\\\n               (abs(&q' + u * (&N' - &N) / &2) = &c) /\\\n               (abs(&r' + v * (&N' - &N) / &2) = &d)")
  MP_TAC),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,256,260,264;
                                                        ?n' p' q' r'.
                                                            ~(1 = 0) /\
                                                            1 < 2 /\
                                                            real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num n')
                                                             (real_of_num 1))
                                                            2)
                                                            (real_add
                                                             (real_pow
                                                              (real_div
                                                               (real_of_num p')
                                                              (real_of_num 1))
                                                             2)
                                                            (real_add
                                                             (real_pow
                                                              (real_div
                                                               (real_of_num q')
                                                              (real_of_num 1))
                                                             2)
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num r')
                                                             (real_of_num 1))
                                                            2))) =
                                                            real_add
                                                            (real_pow w
                                                            2)
                                                            (real_add
                                                             (real_pow
                                                              x
                                                             2)
                                                            (real_add
                                                             (real_pow
                                                              y
                                                             2)
                                                            (real_pow z
                                                            2))) [266]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_EQ]),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,256,265;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "1")),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,256,266;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?n. abs((&N' - &N) / &2) = &n") ASSUME_TAC),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,228,254,255;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,226,210,209,208,207,206,227;
                                                  m' = m /\
                                                  m = 2 /\
                                                  EVEN
                                                  (n' + p' + q' + r') =
                                                  EVEN N
                                                  ==> (?m' n' p' q' r'.
                                                           ~(m' = 0) /\
                                                           m' < m /\
                                                           real_add
                                                           (real_pow
                                                            (real_div
                                                             (real_of_num n')
                                                            (real_of_num m'))
                                                           2)
                                                           (real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num p')
                                                             (real_of_num m'))
                                                            2)
                                                           (real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num q')
                                                             (real_of_num m'))
                                                            2)
                                                           (real_pow
                                                            (real_div
                                                             (real_of_num r')
                                                            (real_of_num m'))
                                                           2))) =
                                                           real_add
                                                           (real_pow w
                                                           2)
                                                           (real_add
                                                            (real_pow x
                                                            2)
                                                           (real_add
                                                            (real_pow y
                                                            2)
                                                           (real_pow z
                                                           2)))) [267]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC))),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,205;
                                                  (real_of_num m') =
                                                  (real_of_num m) /\
                                                  m = 2 /\
                                                  EVEN
                                                  (n' + p' + q' + r') =
                                                  EVEN N
                                                  ==> (?m' n' p' q' r'.
                                                           ~(m' = 0) /\
                                                           m' < m /\
                                                           real_add
                                                           (real_pow
                                                            (real_div
                                                             (real_of_num n')
                                                            (real_of_num m'))
                                                           2)
                                                           (real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num p')
                                                             (real_of_num m'))
                                                            2)
                                                           (real_add
                                                            (real_pow
                                                             (real_div
                                                              (real_of_num q')
                                                             (real_of_num m'))
                                                            2)
                                                           (real_pow
                                                            (real_div
                                                             (real_of_num r')
                                                            (real_of_num m'))
                                                           2))) =
                                                           real_add
                                                           (real_pow w
                                                           2)
                                                           (real_add
                                                            (real_pow x
                                                            2)
                                                           (real_add
                                                            (real_pow y
                                                            2)
                                                           (real_pow z
                                                           2)))) [268]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_EQ]),5,4,3,79,81,83,85,89,93,104,126,141,140,139,144,149,173,175,177,179,181,267;
                                                  ?m' n' p' q' r'.
                                                      ~(m' = 0) /\
                                                      m' < m /\
                                                      real_add
                                                      (real_pow
                                                       (real_div
                                                        (real_of_num n')
                                                       (real_of_num m'))
                                                      2)
                                                      (real_add
                                                       (real_pow
                                                        (real_div
                                                         (real_of_num p')
                                                        (real_of_num m'))
                                                       2)
                                                      (real_add
                                                       (real_pow
                                                        (real_div
                                                         (real_of_num q')
                                                        (real_of_num m'))
                                                       2)
                                                      (real_pow
                                                       (real_div
                                                        (real_of_num r')
                                                       (real_of_num m'))
                                                      2))) =
                                                      real_add
                                                      (real_pow w 2)
                                                      (real_add
                                                       (real_pow x 2)
                                                      (real_add
                                                       (real_pow y 2)
                                                      (real_pow z 2))) [269]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC)),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,175,177,179,181,189,268;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(real_add:real->real->real) ((real_pow:real->num->real) (w:real) 2)\n((real_add:real->real->real) ((real_pow:real->num->real) (x:real) 2)\n((real_add:real->real->real) ((real_pow:real->num->real) (y:real) 2)\n((real_pow:real->num->real) (z:real) 2))) =\n(real_of_num:num->real)(N:num)")
  ((o) SUBST1_TAC SYM)),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,175,177,179,181,188,269;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "z = &r' + v * (&N' - &N) / &m'")),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,175,177,179,180;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "y = &q' + u * (&N' - &N) / &m'")),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,175,177,178;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "x = &p' + t * (&N' - &N) / &m'")),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,175,176;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "w = &n' + s * (&N' - &N) / &m'")),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,173,174;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!(z:real).\n    (real_add:real->real->real)\n    ((real_pow:real->num->real)\n     ((real_add:real->real->real) ((real_of_num:num->real)(n':num))\n     ((real_mul:real->real->real) (s:real) (z:real)))\n    2)\n    ((real_add:real->real->real)\n     ((real_pow:real->num->real)\n      ((real_add:real->real->real) ((real_of_num:num->real)(p':num))\n      ((real_mul:real->real->real) (t:real) (z:real)))\n     2)\n    ((real_add:real->real->real)\n     ((real_pow:real->num->real)\n      ((real_add:real->real->real) ((real_of_num:num->real)(q':num))\n      ((real_mul:real->real->real) (u:real) (z:real)))\n     2)\n    ((real_sub:real->real->real)\n     ((real_pow:real->num->real)\n      ((real_add:real->real->real) ((real_of_num:num->real)(r':num))\n      ((real_mul:real->real->real) (v:real) (z:real)))\n     2)\n    ((real_of_num:num->real)(N:num))))) =\n    (real_mul:real->real->real)\n    ((real_sub:real->real->real)\n     ((real_mul:real->real->real) ((real_of_num:num->real)(m:num)) (z:real))\n    ((real_of_num:num->real)1))\n    ((real_add:real->real->real)\n     ((real_mul:real->real->real) ((real_of_num:num->real)(m':num)) (z:real))\n    ((real_sub:real->real->real) ((real_of_num:num->real)(N:num))\n    ((real_of_num:num->real)(N':num))))")
  ASSUME_TAC),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,149,150,172;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(m' = 0)") ASSUME_TAC),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,144,147,148;
                                    real_mul (real_of_num m')
                                    (real_of_num m) =
                                    real_add (real_pow s 2)
                                    (real_add (real_pow t 2)
                                    (real_add (real_pow u 2)
                                    (real_pow v 2)))
                                    ==> (?m' n' p' q' r'.
                                             ~(m' = 0) /\
                                             m' < m /\
                                             real_add
                                             (real_pow
                                              (real_div
                                               (real_of_num n')
                                              (real_of_num m'))
                                             2)
                                             (real_add
                                              (real_pow
                                               (real_div
                                                (real_of_num p')
                                               (real_of_num m'))
                                              2)
                                             (real_add
                                              (real_pow
                                               (real_div
                                                (real_of_num q')
                                               (real_of_num m'))
                                              2)
                                             (real_pow
                                              (real_div
                                               (real_of_num r')
                                              (real_of_num m'))
                                             2))) =
                                             (real_of_num N)) [270]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC GSYM)),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,143;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_SUB_RDISTRIB]),5,4,3,79,81,83,85,89,93,104,126,142,141,140,139,270;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(real_sub:real->real->real)\n((real_mul:real->real->real)\n ((real_add:real->real->real) ((real_of_num:num->real)(N:num))\n ((real_of_num:num->real)(N':num)))\n((real_of_num:num->real)(m:num)))\n((real_of_num:num->real)(M:num)) =\n(real_of_num:num->real)(m':num)")
  (fun th -> then_ (SUBST_ALL_TAC th) (ASSUME_TAC th))),5,4,3,79,81,83,85,89,93,104,126,129,128,132,137,138;
                                real_sub
                                (real_mul
                                 (real_mul
                                  (real_add (real_of_num N)
                                  (real_of_num N'))
                                 (real_of_num m))
                                (real_of_num m))
                                (real_mul (real_of_num M)
                                (real_of_num m)) =
                                real_add (real_pow s 2)
                                (real_add (real_pow t 2)
                                (real_add (real_pow u 2)
                                (real_pow v 2)))
                                ==> (?m' n' p' q' r'.
                                         ~(m' = 0) /\
                                         m' < m /\
                                         real_add
                                         (real_pow
                                          (real_div (real_of_num n')
                                          (real_of_num m'))
                                         2)
                                         (real_add
                                          (real_pow
                                           (real_div (real_of_num p')
                                           (real_of_num m'))
                                          2)
                                         (real_add
                                          (real_pow
                                           (real_div (real_of_num q')
                                           (real_of_num m'))
                                          2)
                                         (real_pow
                                          (real_div (real_of_num r')
                                          (real_of_num m'))
                                         2))) =
                                         (real_of_num N)) [271]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "m':num = (N + N') * m - M")),5,4,3,79,81,83,85,89,93,104,126,129,128,131;
                                real_sub
                                (real_mul
                                 (real_mul
                                  (real_add (real_of_num N)
                                  (real_of_num N'))
                                 (real_of_num m))
                                (real_of_num m))
                                (real_mul
                                 (real_mul
                                  (real_div (real_of_num M)
                                  (real_of_num m))
                                 (real_of_num m))
                                (real_of_num m)) =
                                real_add (real_mul s s)
                                (real_add (real_mul t t)
                                (real_add (real_mul u u)
                                (real_mul v v)))
                                ==> (?m' n' p' q' r'.
                                         ~(m' = 0) /\
                                         m' < m /\
                                         real_add
                                         (real_mul
                                          (real_div (real_of_num n')
                                          (real_of_num m'))
                                         (real_div (real_of_num n')
                                         (real_of_num m')))
                                         (real_add
                                          (real_mul
                                           (real_div (real_of_num p')
                                           (real_of_num m'))
                                          (real_div (real_of_num p')
                                          (real_of_num m')))
                                         (real_add
                                          (real_mul
                                           (real_div (real_of_num q')
                                           (real_of_num m'))
                                          (real_div (real_of_num q')
                                          (real_of_num m')))
                                         (real_mul
                                          (real_div (real_of_num r')
                                          (real_of_num m'))
                                         (real_div (real_of_num r')
                                         (real_of_num m'))))) =
                                         (real_of_num N)) [272]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_DIV_RMUL; REAL_OF_NUM_EQ; GSYM REAL_POW_2]),5,4,3,79,81,83,85,89,93,104,126,129,128,271;
                                real_mul
                                (real_sub
                                 (real_add (real_of_num N)
                                 (real_of_num N'))
                                (real_div (real_of_num M)
                                (real_of_num m)))
                                (real_pow (real_of_num m) 2) =
                                real_add (real_pow s 2)
                                (real_add (real_pow t 2)
                                (real_add (real_pow u 2)
                                (real_pow v 2)))
                                ==> (?m' n' p' q' r'.
                                         ~(m' = 0) /\
                                         m' < m /\
                                         real_add
                                         (real_pow
                                          (real_div (real_of_num n')
                                          (real_of_num m'))
                                         2)
                                         (real_add
                                          (real_pow
                                           (real_div (real_of_num p')
                                           (real_of_num m'))
                                          2)
                                         (real_add
                                          (real_pow
                                           (real_div (real_of_num q')
                                           (real_of_num m'))
                                          2)
                                         (real_pow
                                          (real_div (real_of_num r')
                                          (real_of_num m'))
                                         2))) =
                                         (real_of_num N)) [273]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_2; REAL_SUB_RDISTRIB; REAL_MUL_ASSOC]),5,4,3,79,81,83,85,89,93,104,126,129,128,272;
                                real_sub
                                (real_add (real_of_num N)
                                (real_of_num N'))
                                (real_div (real_of_num M)
                                (real_of_num m)) =
                                real_div
                                (real_add (real_pow s 2)
                                (real_add (real_pow t 2)
                                (real_add (real_pow u 2)
                                (real_pow v 2))))
                                (real_pow (real_of_num m) 2)
                                ==> (?m' n' p' q' r'.
                                         ~(m' = 0) /\
                                         m' < m /\
                                         real_add
                                         (real_pow
                                          (real_div (real_of_num n')
                                          (real_of_num m'))
                                         2)
                                         (real_add
                                          (real_pow
                                           (real_div (real_of_num p')
                                           (real_of_num m'))
                                          2)
                                         (real_add
                                          (real_pow
                                           (real_div (real_of_num q')
                                           (real_of_num m'))
                                          2)
                                         (real_pow
                                          (real_div (real_of_num r')
                                          (real_of_num m'))
                                         2))) =
                                         (real_of_num N)) [274]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_EQ_RDIV_EQ;
  REAL_POW_LT;
  REAL_OF_NUM_LT;
  ARITH_RULE (parse_term "0 < a <=> ~(a = 0)")]),5,4,3,79,81,83,85,89,93,104,126,129,128,273;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(&N + &N') - &M / &m =\n               (s pow 2 + t pow 2 + u pow 2 + v pow 2) / &m pow 2")),5,4,3,79,81,83,85,89,93,104,126,130,129,128,274;
                              real_sub
                              (real_add (real_of_num N)
                              (real_of_num N'))
                              (real_div (real_of_num M)
                              (real_of_num m)) =
                              real_div
                              (real_add (real_pow s 2)
                              (real_add (real_pow t 2)
                              (real_add (real_pow u 2) (real_pow v 2))))
                              (real_pow (real_of_num m) 2)
                              ==> real_lt
                                  (real_sub
                                   (real_mul
                                    (real_add (real_of_num N)
                                    (real_of_num N'))
                                   (real_of_num m))
                                  (real_of_num M))
                                  (real_of_num m) \/
                                  real_sub
                                  (real_mul
                                   (real_add (real_of_num N)
                                   (real_of_num N'))
                                  (real_of_num m))
                                  (real_of_num M) =
                                  (real_of_num m) /\
                                  m = 2 /\
                                  EVEN (n' + p' + q' + r') = EVEN N
                              ==> real_lt (real_of_num M)
                                  (real_mul
                                   (real_add (real_of_num N)
                                   (real_of_num N'))
                                  (real_of_num m))
                              ==> (?m' n' p' q' r'.
                                       ~(m' = 0) /\
                                       m' < m /\
                                       real_add
                                       (real_pow
                                        (real_div (real_of_num n')
                                        (real_of_num m'))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num p')
                                         (real_of_num m'))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num q')
                                         (real_of_num m'))
                                        2)
                                       (real_pow
                                        (real_div (real_of_num r')
                                        (real_of_num m'))
                                       2))) =
                                       (real_of_num N)) [275]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),5,4,3,79,81,83,85,89,93,104,126,127;
                              real_sub
                              (real_add (real_of_num N)
                              (real_of_num N'))
                              (real_div (real_of_num M)
                              (real_of_num m)) =
                              real_div
                              (real_add (real_pow s 2)
                              (real_add (real_pow t 2)
                              (real_add (real_pow u 2) (real_pow v 2))))
                              (real_pow (real_of_num m) 2)
                              ==> real_lt
                                  (real_mul
                                   (real_sub
                                    (real_add (real_of_num N)
                                    (real_of_num N'))
                                   (real_of_num 1))
                                  (real_of_num m))
                                  (real_of_num M) \/
                                  real_mul
                                  (real_sub
                                   (real_add (real_of_num N)
                                   (real_of_num N'))
                                  (real_of_num 1))
                                  (real_of_num m) =
                                  (real_of_num M) /\
                                  m = 2 /\
                                  EVEN (n' + p' + q' + r') = EVEN N
                              ==> real_lt (real_of_num M)
                                  (real_mul
                                   (real_add (real_of_num N)
                                   (real_of_num N'))
                                  (real_of_num m))
                              ==> (?m' n' p' q' r'.
                                       ~(m' = 0) /\
                                       m' < m /\
                                       real_add
                                       (real_pow
                                        (real_div (real_of_num n')
                                        (real_of_num m'))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num p')
                                         (real_of_num m'))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num q')
                                         (real_of_num m'))
                                        2)
                                       (real_pow
                                        (real_div (real_of_num r')
                                        (real_of_num m'))
                                       2))) =
                                       (real_of_num N)) [276]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(real_lt:real->real->bool)\n((real_mul:real->real->real)\n ((real_sub:real->real->real) (a:real) ((real_of_num:num->real)1))\n(m:real))\n(M:real) =\n(real_lt:real->real->bool)\n((real_sub:real->real->real) ((real_mul:real->real->real) (a:real) (m:real))\n(M:real))\n(m:real)");
  REAL_ARITH
    (parse_term
       "((real_mul:real->real->real)\n ((real_sub:real->real->real) (a:real) ((real_of_num:num->real)1))\n (m:real) =\n (M:real)) =\n(real_sub:real->real->real) ((real_mul:real->real->real) (a:real) (m:real))\n(M:real) =\n(m:real)")]),5,4,3,79,81,83,85,89,93,104,126,275;
                              real_sub
                              (real_add (real_of_num N)
                              (real_of_num N'))
                              (real_div (real_of_num M)
                              (real_of_num m)) =
                              real_div
                              (real_add (real_pow s 2)
                              (real_add (real_pow t 2)
                              (real_add (real_pow u 2) (real_pow v 2))))
                              (real_pow (real_of_num m) 2)
                              ==> real_lt
                                  (real_sub
                                   (real_add (real_of_num N)
                                   (real_of_num N'))
                                  (real_of_num 1))
                                  (real_div (real_of_num M)
                                  (real_of_num m)) \/
                                  real_sub
                                  (real_add (real_of_num N)
                                  (real_of_num N'))
                                  (real_of_num 1) =
                                  real_div (real_of_num M)
                                  (real_of_num m) /\
                                  m = 2 /\
                                  EVEN (n' + p' + q' + r') = EVEN N
                              ==> real_lt
                                  (real_div (real_of_num M)
                                  (real_of_num m))
                                  (real_add (real_of_num N)
                                  (real_of_num N'))
                              ==> (?m' n' p' q' r'.
                                       ~(m' = 0) /\
                                       m' < m /\
                                       real_add
                                       (real_pow
                                        (real_div (real_of_num n')
                                        (real_of_num m'))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num p')
                                         (real_of_num m'))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num q')
                                         (real_of_num m'))
                                        2)
                                       (real_pow
                                        (real_div (real_of_num r')
                                        (real_of_num m'))
                                       2))) =
                                       (real_of_num N)) [277] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [REAL_LT_LDIV_EQ;
  REAL_LT_RDIV_EQ;
  REAL_EQ_RDIV_EQ;
  REAL_OF_NUM_LT;
  ARITH_RULE (parse_term "0 < n <=> ~(n = 0)");
  ASSUME (parse_term "~(m = 0)")]),5,4,3,79,81,83,85,89,93,104,126,276;
                              real_sub
                              (real_add (real_of_num N)
                              (real_of_num N'))
                              (real_div (real_of_num M)
                              (real_of_num m)) =
                              real_div
                              (real_add (real_pow s 2)
                              (real_add (real_pow t 2)
                              (real_add (real_pow u 2) (real_pow v 2))))
                              (real_pow (real_of_num m) 2)
                              ==> real_lt
                                  (real_sub
                                   (real_add (real_of_num N)
                                   (real_of_num N'))
                                  (real_div (real_of_num M)
                                  (real_of_num m)))
                                  (real_of_num 1) \/
                                  real_sub
                                  (real_add (real_of_num N)
                                  (real_of_num N'))
                                  (real_div (real_of_num M)
                                  (real_of_num m)) =
                                  (real_of_num 1) /\
                                  m = 2 /\
                                  EVEN (n' + p' + q' + r') = EVEN N
                              ==> real_lt (real_of_num 0)
                                  (real_sub
                                   (real_add (real_of_num N)
                                   (real_of_num N'))
                                  (real_div (real_of_num M)
                                  (real_of_num m)))
                              ==> (?m' n' p' q' r'.
                                       ~(m' = 0) /\
                                       m' < m /\
                                       real_add
                                       (real_pow
                                        (real_div (real_of_num n')
                                        (real_of_num m'))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num p')
                                         (real_of_num m'))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num q')
                                         (real_of_num m'))
                                        2)
                                       (real_pow
                                        (real_div (real_of_num r')
                                        (real_of_num m'))
                                       2))) =
                                       (real_of_num N)) [278]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(real_lt:real->real->bool)\n((real_sub:real->real->real) ((real_add:real->real->real) (a:real) (b:real))\n(c:real))\n((real_of_num:num->real)1) =\n(real_lt:real->real->bool)\n((real_sub:real->real->real) ((real_add:real->real->real) (a:real) (b:real))\n((real_of_num:num->real)1))\n(c:real)");
  REAL_ARITH
    (parse_term
       "((real_sub:real->real->real) ((real_add:real->real->real) (a:real) (b:real))\n (c:real) =\n (real_of_num:num->real)1) =\n(real_sub:real->real->real) ((real_add:real->real->real) (a:real) (b:real))\n((real_of_num:num->real)1) =\n(c:real)");
  REAL_ARITH
    (parse_term
       "(real_lt:real->real->bool) ((real_of_num:num->real)0)\n((real_sub:real->real->real) (a:real) (b:real)) =\n(real_lt:real->real->bool) (b:real) (a:real)")]),5,4,3,79,81,83,85,89,93,104,126,277;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,79,81,83,85,89,93,104,126,278;
                            real_add
                            (real_pow
                             (real_sub
                              (real_div (real_of_num n)
                              (real_of_num m))
                             (real_of_num n'))
                            2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2))) =
                            real_div
                            (real_add (real_pow s 2)
                            (real_add (real_pow t 2)
                            (real_add (real_pow u 2) (real_pow v 2))))
                            (real_pow (real_of_num m) 2)
                            ==> real_lt
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num n)
                                   (real_of_num m))
                                  (real_of_num n'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num p)
                                   (real_of_num m))
                                  (real_of_num p'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num q)
                                   (real_of_num m))
                                  (real_of_num q'))
                                 2)
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num r)
                                  (real_of_num m))
                                 (real_of_num r'))
                                2))))
                                (real_of_num 1) \/
                                real_add
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num n)
                                  (real_of_num m))
                                 (real_of_num n'))
                                2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num p)
                                   (real_of_num m))
                                  (real_of_num p'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num q)
                                   (real_of_num m))
                                  (real_of_num q'))
                                 2)
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num r)
                                  (real_of_num m))
                                 (real_of_num r'))
                                2))) =
                                (real_of_num 1) /\
                                m = 2 /\
                                EVEN (n' + p' + q' + r') = EVEN N
                            ==> real_lt (real_of_num 0)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num n)
                                   (real_of_num m))
                                  (real_of_num n'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num p)
                                   (real_of_num m))
                                  (real_of_num p'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num q)
                                   (real_of_num m))
                                  (real_of_num q'))
                                 2)
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num r)
                                  (real_of_num m))
                                 (real_of_num r'))
                                2))))
                            ==> (?m' n' p' q' r'.
                                     ~(m' = 0) /\
                                     m' < m /\
                                     real_add
                                     (real_pow
                                      (real_div (real_of_num n')
                                      (real_of_num m'))
                                     2)
                                     (real_add
                                      (real_pow
                                       (real_div (real_of_num p')
                                       (real_of_num m'))
                                      2)
                                     (real_add
                                      (real_pow
                                       (real_div (real_of_num q')
                                       (real_of_num m'))
                                      2)
                                     (real_pow
                                      (real_div (real_of_num r')
                                      (real_of_num m'))
                                     2))) =
                                     (real_of_num N)) [279] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +\n                (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2 =\n                (&N + &N') - &M / &m")
  ASSUME_TAC),5,4,3,79,81,83,85,89,93,104,124,125;
                            real_lt
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num n'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2))))
                            (real_of_num 1) \/
                            real_add
                            (real_pow
                             (real_sub
                              (real_div (real_of_num n)
                              (real_of_num m))
                             (real_of_num n'))
                            2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2))) =
                            (real_of_num 1) /\
                            m = 2 /\
                            EVEN (n' + p' + q' + r') = EVEN N
                            ==> real_lt (real_of_num 0)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num n)
                                   (real_of_num m))
                                  (real_of_num n'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num p)
                                   (real_of_num m))
                                  (real_of_num p'))
                                 2)
                                (real_add
                                 (real_pow
                                  (real_sub
                                   (real_div (real_of_num q)
                                   (real_of_num m))
                                  (real_of_num q'))
                                 2)
                                (real_pow
                                 (real_sub
                                  (real_div (real_of_num r)
                                  (real_of_num m))
                                 (real_of_num r'))
                                2))))
                            ==> (?m' n' p' q' r'.
                                     ~(m' = 0) /\
                                     m' < m /\
                                     real_add
                                     (real_pow
                                      (real_div (real_of_num n')
                                      (real_of_num m'))
                                     2)
                                     (real_add
                                      (real_pow
                                       (real_div (real_of_num p')
                                       (real_of_num m'))
                                      2)
                                     (real_add
                                      (real_pow
                                       (real_div (real_of_num q')
                                       (real_of_num m'))
                                      2)
                                     (real_pow
                                      (real_div (real_of_num r')
                                      (real_of_num m'))
                                     2))) =
                                     (real_of_num N)) [280] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +\n    (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2 =\n    (s pow 2 + t pow 2 + u pow 2 + v pow 2) / &m pow 2")
  MP_TAC),5,4,3,79,81,83,85,89,93,104,114,279;
                            real_lt (real_of_num 0)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num n)
                               (real_of_num m))
                              (real_of_num n'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num p)
                               (real_of_num m))
                              (real_of_num p'))
                             2)
                            (real_add
                             (real_pow
                              (real_sub
                               (real_div (real_of_num q)
                               (real_of_num m))
                              (real_of_num q'))
                             2)
                            (real_pow
                             (real_sub
                              (real_div (real_of_num r)
                              (real_of_num m))
                             (real_of_num r'))
                            2))))
                            ==> (?m' n' p' q' r'.
                                     ~(m' = 0) /\
                                     m' < m /\
                                     real_add
                                     (real_pow
                                      (real_div (real_of_num n')
                                      (real_of_num m'))
                                     2)
                                     (real_add
                                      (real_pow
                                       (real_div (real_of_num p')
                                       (real_of_num m'))
                                      2)
                                     (real_add
                                      (real_pow
                                       (real_div (real_of_num q')
                                       (real_of_num m'))
                                      2)
                                     (real_pow
                                      (real_div (real_of_num r')
                                      (real_of_num m'))
                                     2))) =
                                     (real_of_num N)) [281]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_disj concl)))),5,4,3,77,79,81,83,85,89,93,104,280;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "&0 < (&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +\n                     (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2")
  MP_TAC),5,4,3,77,79,81,83,85,89,93,104,107,281;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term
     "(&n / &m = &n') /\\ (&p / &m = &p') /\\\n                 (&q / &m = &q') /\\ (&r / &m = &r')")),5,4,3,77,79,81,83,85,89,93,94,103;
                        2 * (n * n' + p * p' + q * q' + r * r') = M
                        ==> (?m' n' p' q' r'.
                                 ~(m' = 0) /\
                                 m' < m /\
                                 real_add
                                 (real_pow
                                  (real_div (real_of_num n')
                                  (real_of_num m'))
                                 2)
                                 (real_add
                                  (real_pow
                                   (real_div (real_of_num p')
                                   (real_of_num m'))
                                  2)
                                 (real_add
                                  (real_pow
                                   (real_div (real_of_num q')
                                   (real_of_num m'))
                                  2)
                                 (real_pow
                                  (real_div (real_of_num r')
                                  (real_of_num m'))
                                 2))) =
                                 (real_of_num N)) [282] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ASSUME_TAC
     (REWRITE_RULE
        [GSYM REAL_OF_NUM_EQ;
        GSYM REAL_OF_NUM_ADD;
        GSYM REAL_OF_NUM_MUL;
        GSYM REAL_OF_NUM_POW]))),5,4,3,77,79,81,83,85,89,92;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "2 * (n * n' + p * p' + q * q' + r * r') = M")),5,4,3,77,79,81,83,85,89,91,282;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "M = 2 * (n * n' + p * p' + q * q' + r * r')")),5,4,3,77,79,81,83,85,89,90;
                    n' EXP 2 + p' EXP 2 + q' EXP 2 + r' EXP 2 = N'
                    ==> (?m' n' p' q' r'.
                             ~(m' = 0) /\
                             m' < m /\
                             real_add
                             (real_pow
                              (real_div (real_of_num n')
                              (real_of_num m'))
                             2)
                             (real_add
                              (real_pow
                               (real_div (real_of_num p')
                               (real_of_num m'))
                              2)
                             (real_add
                              (real_pow
                               (real_div (real_of_num q')
                               (real_of_num m'))
                              2)
                             (real_pow
                              (real_div (real_of_num r')
                              (real_of_num m'))
                             2))) =
                             (real_of_num N)) [283]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ASSUME_TAC
     (REWRITE_RULE
        [GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_POW]))),5,4,3,77,79,81,83,85,88;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "n' EXP 2 + p' EXP 2 + q' EXP 2 + r' EXP 2 = N'")),5,4,3,77,79,81,83,85,87,283;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "N' = n' EXP 2 + p' EXP 2 + q' EXP 2 + r' EXP 2")),5,4,3,77,79,81,83,85,86;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(v:real) =\n(real_sub:real->real->real) ((real_of_num:num->real)(r:num))\n((real_mul:real->real->real) ((real_of_num:num->real)(m:num))\n((real_of_num:num->real)(r':num)))")),5,4,3,77,79,81,83,84;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(u:real) =\n(real_sub:real->real->real) ((real_of_num:num->real)(q:num))\n((real_mul:real->real->real) ((real_of_num:num->real)(m:num))\n((real_of_num:num->real)(q':num)))")),5,4,3,77,79,81,82;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(t:real) =\n(real_sub:real->real->real) ((real_of_num:num->real)(p:num))\n((real_mul:real->real->real) ((real_of_num:num->real)(m:num))\n((real_of_num:num->real)(p':num)))")),5,4,3,77,79,80;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(s:real) =\n(real_sub:real->real->real) ((real_of_num:num->real)(n:num))\n((real_mul:real->real->real) ((real_of_num:num->real)(m:num))\n((real_of_num:num->real)(n':num)))")),5,4,3,77,78;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,3,76;
      (?n' p' q' r'.
           real_lt
           (real_add
            (real_pow
             (real_sub (real_div (real_of_num n) (real_of_num m))
             (real_of_num n'))
            2)
           (real_add
            (real_pow
             (real_sub (real_div (real_of_num p) (real_of_num m))
             (real_of_num p'))
            2)
           (real_add
            (real_pow
             (real_sub (real_div (real_of_num q) (real_of_num m))
             (real_of_num q'))
            2)
           (real_pow
            (real_sub (real_div (real_of_num r) (real_of_num m))
            (real_of_num r'))
           2))))
           (real_of_num 1) \/
           real_add
           (real_pow
            (real_sub (real_div (real_of_num n) (real_of_num m))
            (real_of_num n'))
           2)
           (real_add
            (real_pow
             (real_sub (real_div (real_of_num p) (real_of_num m))
             (real_of_num p'))
            2)
           (real_add
            (real_pow
             (real_sub (real_div (real_of_num q) (real_of_num m))
             (real_of_num q'))
            2)
           (real_pow
            (real_sub (real_div (real_of_num r) (real_of_num m))
            (real_of_num r'))
           2))) =
           (real_of_num 1) /\
           m = 2 /\
           EVEN (n' + p' + q' + r') = EVEN N)
      ==> (?m' n' p' q' r'.
               ~(m' = 0) /\
               m' < m /\
               real_add
               (real_pow (real_div (real_of_num n') (real_of_num m'))
               2)
               (real_add
                (real_pow (real_div (real_of_num p') (real_of_num m'))
                2)
               (real_add
                (real_pow (real_div (real_of_num q') (real_of_num m'))
                2)
               (real_pow (real_div (real_of_num r') (real_of_num m'))
               2))) =
               (real_of_num N)) [284]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,3,75;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?n' p' q' r'.\n        (&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +\n        (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2 < &1 \\/\n        (((&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +\n          (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2 = &1) /\\\n         (m = 2) /\\ (EVEN(n' + p' + q' + r') = EVEN(N)))")
  MP_TAC),5,4,3,7,74,284;
    ~(?m' n' p' q' r'.
    ~(m' = 0) /\
    m' < m /\
    real_add (real_pow (real_div (real_of_num n') (real_of_num m')) 2)
    (real_add (real_pow (real_div (real_of_num p') (real_of_num m')) 2)
    (real_add (real_pow (real_div (real_of_num q') (real_of_num m')) 2)
    (real_pow (real_div (real_of_num r') (real_of_num m')) 2))) =
    (real_of_num N))
    ==> (?m' n' p' q' r'.
    ~(m' = 0) /\
    m' < m /\
    real_add (real_pow (real_div (real_of_num n') (real_of_num m')) 2)
    (real_add (real_pow (real_div (real_of_num p') (real_of_num m')) 2)
    (real_add (real_pow (real_div (real_of_num q') (real_of_num m')) 2)
    (real_pow (real_div (real_of_num r') (real_of_num m')) 2))) =
    (real_of_num N)) [285]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(~p ==> p) ==> p"))),5,4,3,285;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the main result.                                                    *)
(* ------------------------------------------------------------------------- *)

let AUBREY_THM_4 = Miz3_inline.prove
 (`(?q. ~(q = 0) /\
       ?a b c d.
            (&a / &q) pow 2 + (&b / &q) pow 2 +
            (&c / &q) pow 2 + (&d / &q) pow 2 = &N)
   ==> ?a b c d. &a pow 2 + &b pow 2 + &c pow 2 + &d pow 2 = &N`,
  ("@binding:100/four_squares.ml:762:4:AUBREY_THM_4:0", {miz|parameter N be num;
(?(q:num).
     ~((q:num) = 0) /\
     (?(a:num) (b:num) (c:num) (d:num).
          (real_add:real->real->real)
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((real_of_num:num->real)(a:num))
           ((real_of_num:num->real)(q:num)))
          2)
          ((real_add:real->real->real)
           ((real_pow:real->num->real)
            ((real_div:real->real->real)
             ((real_of_num:num->real)(b:num))
            ((real_of_num:num->real)(q:num)))
           2)
          ((real_add:real->real->real)
           ((real_pow:real->num->real)
            ((real_div:real->real->real)
             ((real_of_num:num->real)(c:num))
            ((real_of_num:num->real)(q:num)))
           2)
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((real_of_num:num->real)(d:num))
           ((real_of_num:num->real)(q:num)))
          2))) =
          (real_of_num:num->real)(N:num)))
==> (?(a:num) (b:num) (c:num) (d:num).
         (real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)(a:num))
         2)
         ((real_add:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)(b:num))
          2)
         ((real_add:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)(c:num))
          2)
         ((real_pow:real->num->real) ((real_of_num:num->real)(d:num))
         2))) =
         (real_of_num:num->real)(N:num)) [1]
proof
  !(m:num).
      (~((m:num) = 0) /\
       (?(a:num) (b:num) (c:num) (d:num).
            (real_add:real->real->real)
            ((real_pow:real->num->real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)(a:num))
             ((real_of_num:num->real)(m:num)))
            2)
            ((real_add:real->real->real)
             ((real_pow:real->num->real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(b:num))
              ((real_of_num:num->real)(m:num)))
             2)
            ((real_add:real->real->real)
             ((real_pow:real->num->real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(c:num))
              ((real_of_num:num->real)(m:num)))
             2)
            ((real_pow:real->num->real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)(d:num))
             ((real_of_num:num->real)(m:num)))
            2))) =
            (real_of_num:num->real)(N:num))) /\
      (!(m':num).
           (m':num) < (m:num)
           ==> ~(~((m':num) = 0) /\
                 (?(a:num) (b:num) (c:num) (d:num).
                      (real_add:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)(a:num))
                       ((real_of_num:num->real)(m':num)))
                      2)
                      ((real_add:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(b:num))
                        ((real_of_num:num->real)(m':num)))
                       2)
                      ((real_add:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(c:num))
                        ((real_of_num:num->real)(m':num)))
                       2)
                      ((real_pow:real->num->real)
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)(d:num))
                       ((real_of_num:num->real)(m':num)))
                      2))) =
                      (real_of_num:num->real)(N:num))))
      ==> (?(a:num) (b:num) (c:num) (d:num).
               (real_add:real->real->real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(a:num))
               2)
               ((real_add:real->real->real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(b:num))
                2)
               ((real_add:real->real->real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(c:num))
                2)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(d:num))
               2))) =
               (real_of_num:num->real)(N:num)) [2]
  proof
    let m be num;
    (m:num) = 1
    ==> (~((m:num) = 0) /\
         (?(a:num) (b:num) (c:num) (d:num).
              (real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(a:num))
               ((real_of_num:num->real)(m:num)))
              2)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_of_num:num->real)(m:num)))
               2)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(c:num))
                ((real_of_num:num->real)(m:num)))
               2)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(d:num))
               ((real_of_num:num->real)(m:num)))
              2))) =
              (real_of_num:num->real)(N:num))) /\
        (!(m':num).
             (m':num) < (m:num)
             ==> ~(~((m':num) = 0) /\
                   (?(a:num) (b:num) (c:num) (d:num).
                        (real_add:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)(a:num))
                         ((real_of_num:num->real)(m':num)))
                        2)
                        ((real_add:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_div:real->real->real)
                           ((real_of_num:num->real)(b:num))
                          ((real_of_num:num->real)(m':num)))
                         2)
                        ((real_add:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_div:real->real->real)
                           ((real_of_num:num->real)(c:num))
                          ((real_of_num:num->real)(m':num)))
                         2)
                        ((real_pow:real->num->real)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)(d:num))
                         ((real_of_num:num->real)(m':num)))
                        2))) =
                        (real_of_num:num->real)(N:num))))
    ==> (?(a:num) (b:num) (c:num) (d:num).
             (real_add:real->real->real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(a:num))
             2)
             ((real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(b:num))
              2)
             ((real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(c:num))
              2)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(d:num))
             2))) =
             (real_of_num:num->real)(N:num)) [3]
    proof
      assume (m:num) = 1 [4];
      (?(a:num) (b:num) (c:num) (d:num).
           (real_add:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)(a:num))
           2)
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(b:num))
            2)
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(c:num))
            2)
           ((real_pow:real->num->real) ((real_of_num:num->real)(d:num))
           2))) =
           (real_of_num:num->real)(N:num)) /\
      (!(m':num).
           (m':num) < 1
           ==> ~(~((m':num) = 0) /\
                 (?(a:num) (b:num) (c:num) (d:num).
                      (real_add:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)(a:num))
                       ((real_of_num:num->real)(m':num)))
                      2)
                      ((real_add:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(b:num))
                        ((real_of_num:num->real)(m':num)))
                       2)
                      ((real_add:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(c:num))
                        ((real_of_num:num->real)(m':num)))
                       2)
                      ((real_pow:real->num->real)
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)(d:num))
                       ((real_of_num:num->real)(m':num)))
                      2))) =
                      (real_of_num:num->real)(N:num))))
      ==> (?(a:num) (b:num) (c:num) (d:num).
               (real_add:real->real->real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(a:num))
               2)
               ((real_add:real->real->real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(b:num))
                2)
               ((real_add:real->real->real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(c:num))
                2)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(d:num))
               2))) =
               (real_of_num:num->real)(N:num)) [5]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_DIV_1; ARITH_EQ]),4,5;
    ~((m:num) = 1)
    ==> (~((m:num) = 0) /\
         (?(a:num) (b:num) (c:num) (d:num).
              (real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(a:num))
               ((real_of_num:num->real)(m:num)))
              2)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_of_num:num->real)(m:num)))
               2)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(c:num))
                ((real_of_num:num->real)(m:num)))
               2)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(d:num))
               ((real_of_num:num->real)(m:num)))
              2))) =
              (real_of_num:num->real)(N:num))) /\
        (!(m':num).
             (m':num) < (m:num)
             ==> ~(~((m':num) = 0) /\
                   (?(a:num) (b:num) (c:num) (d:num).
                        (real_add:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)(a:num))
                         ((real_of_num:num->real)(m':num)))
                        2)
                        ((real_add:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_div:real->real->real)
                           ((real_of_num:num->real)(b:num))
                          ((real_of_num:num->real)(m':num)))
                         2)
                        ((real_add:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_div:real->real->real)
                           ((real_of_num:num->real)(c:num))
                          ((real_of_num:num->real)(m':num)))
                         2)
                        ((real_pow:real->num->real)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)(d:num))
                         ((real_of_num:num->real)(m':num)))
                        2))) =
                        (real_of_num:num->real)(N:num))))
    ==> (?(a:num) (b:num) (c:num) (d:num).
             (real_add:real->real->real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(a:num))
             2)
             ((real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(b:num))
              2)
             ((real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(c:num))
              2)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(d:num))
             2))) =
             (real_of_num:num->real)(N:num)) [6]
    proof
      assume ~((m:num) = 1) [7];
      !(a:num) (b:num) (c:num) (d:num).
          (!(m':num).
               (m':num) < (m:num)
               ==> ~(~((m':num) = 0) /\
                     (?(a:num) (b:num) (c:num) (d:num).
                          (real_add:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_div:real->real->real)
                            ((real_of_num:num->real)(a:num))
                           ((real_of_num:num->real)(m':num)))
                          2)
                          ((real_add:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(b:num))
                            ((real_of_num:num->real)(m':num)))
                           2)
                          ((real_add:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(c:num))
                            ((real_of_num:num->real)(m':num)))
                           2)
                          ((real_pow:real->num->real)
                           ((real_div:real->real->real)
                            ((real_of_num:num->real)(d:num))
                           ((real_of_num:num->real)(m':num)))
                          2))) =
                          (real_of_num:num->real)(N:num))))
          ==> (real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(a:num))
               ((real_of_num:num->real)(m:num)))
              2)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_of_num:num->real)(m:num)))
               2)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(c:num))
                ((real_of_num:num->real)(m:num)))
               2)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(d:num))
               ((real_of_num:num->real)(m:num)))
              2))) =
              (real_of_num:num->real)(N:num)
          ==> ~((m:num) = 0)
          ==> (?(a:num) (b:num) (c:num) (d:num).
                   (real_add:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(a:num))
                   2)
                   ((real_add:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(b:num))
                    2)
                   ((real_add:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(c:num))
                    2)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(d:num))
                   2))) =
                   (real_of_num:num->real)(N:num)) [8]
      proof
        let a b c d be num;
        assume !(m':num).
                   (m':num) < (m:num)
                   ==> ~(~((m':num) = 0) /\
                         (?(a:num) (b:num) (c:num) (d:num).
                              (real_add:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_div:real->real->real)
                                ((real_of_num:num->real)(a:num))
                               ((real_of_num:num->real)(m':num)))
                              2)
                              ((real_add:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_div:real->real->real)
                                 ((real_of_num:num->real)(b:num))
                                ((real_of_num:num->real)(m':num)))
                               2)
                              ((real_add:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_div:real->real->real)
                                 ((real_of_num:num->real)(c:num))
                                ((real_of_num:num->real)(m':num)))
                               2)
                              ((real_pow:real->num->real)
                               ((real_div:real->real->real)
                                ((real_of_num:num->real)(d:num))
                               ((real_of_num:num->real)(m':num)))
                              2))) =
                              (real_of_num:num->real)(N:num))) [9];
        assume (real_add:real->real->real)
               ((real_pow:real->num->real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_of_num:num->real)(m:num)))
               2)
               ((real_add:real->real->real)
                ((real_pow:real->num->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(b:num))
                 ((real_of_num:num->real)(m:num)))
                2)
               ((real_add:real->real->real)
                ((real_pow:real->num->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(c:num))
                 ((real_of_num:num->real)(m:num)))
                2)
               ((real_pow:real->num->real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(d:num))
                ((real_of_num:num->real)(m:num)))
               2))) =
               (real_of_num:num->real)(N:num) [10];
        assume ~((m:num) = 0) [11];
        (!(n:num) (p:num) (q:num) (r:num).
             (real_add:real->real->real)
             ((real_pow:real->num->real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(n:num))
              ((real_of_num:num->real)(m:num)))
             2)
             ((real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(m:num)))
              2)
             ((real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(q:num))
               ((real_of_num:num->real)(m:num)))
              2)
             ((real_pow:real->num->real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(r:num))
              ((real_of_num:num->real)(m:num)))
             2))) =
             (real_of_num:num->real)(N:num)
             ==> (?(m':num) (n':num) (p':num) (q':num) (r':num).
                      ~((m':num) = 0) /\
                      (m':num) < (m:num) /\
                      (real_add:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)(n':num))
                       ((real_of_num:num->real)(m':num)))
                      2)
                      ((real_add:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(p':num))
                        ((real_of_num:num->real)(m':num)))
                       2)
                      ((real_add:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(q':num))
                        ((real_of_num:num->real)(m':num)))
                       2)
                      ((real_pow:real->num->real)
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)(r':num))
                       ((real_of_num:num->real)(m':num)))
                      2))) =
                      (real_of_num:num->real)(N:num)))
        ==> (?(a:num) (b:num) (c:num) (d:num).
                 (real_add:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(a:num))
                 2)
                 ((real_add:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)(b:num))
                  2)
                 ((real_add:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)(c:num))
                  2)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(d:num))
                 2))) =
                 (real_of_num:num->real)(N:num)) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),7,11,10,9;
        (!(n:num) (p:num) (q:num) (r:num).
             ~((m:num) = 0) /\
             ~((m:num) = 1) /\
             (real_add:real->real->real)
             ((real_pow:real->num->real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(n:num))
              ((real_of_num:num->real)(m:num)))
             2)
             ((real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(m:num)))
              2)
             ((real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(q:num))
               ((real_of_num:num->real)(m:num)))
              2)
             ((real_pow:real->num->real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(r:num))
              ((real_of_num:num->real)(m:num)))
             2))) =
             (real_of_num:num->real)(N:num)
             ==> (?(m':num) (n':num) (p':num) (q':num) (r':num).
                      ~((m':num) = 0) /\
                      (m':num) < (m:num) /\
                      (real_add:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)(n':num))
                       ((real_of_num:num->real)(m':num)))
                      2)
                      ((real_add:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(p':num))
                        ((real_of_num:num->real)(m':num)))
                       2)
                      ((real_add:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(q':num))
                        ((real_of_num:num->real)(m':num)))
                       2)
                      ((real_pow:real->num->real)
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)(r':num))
                       ((real_of_num:num->real)(m':num)))
                      2))) =
                      (real_of_num:num->real)(N:num)))
        ==> (?(a:num) (b:num) (c:num) (d:num).
                 (real_add:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(a:num))
                 2)
                 ((real_add:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)(b:num))
                  2)
                 ((real_add:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)(c:num))
                  2)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(d:num))
                 2))) =
                 (real_of_num:num->real)(N:num)) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,11,10,9,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "m:num") AUBREY_LEMMA_4)),7,11,10,9,13;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),7,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 1")),3,6;
  (?(q:num).
       (~((q:num) = 0) /\
        (?(a:num) (b:num) (c:num) (d:num).
             (real_add:real->real->real)
             ((real_pow:real->num->real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_of_num:num->real)(q:num)))
             2)
             ((real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(b:num))
               ((real_of_num:num->real)(q:num)))
              2)
             ((real_add:real->real->real)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(c:num))
               ((real_of_num:num->real)(q:num)))
              2)
             ((real_pow:real->num->real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(d:num))
              ((real_of_num:num->real)(q:num)))
             2))) =
             (real_of_num:num->real)(N:num))) /\
       (!(m:num).
            (m:num) < (q:num)
            ==> ~(~((m:num) = 0) /\
                  (?(a:num) (b:num) (c:num) (d:num).
                       (real_add:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(a:num))
                        ((real_of_num:num->real)(m:num)))
                       2)
                       ((real_add:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)(b:num))
                         ((real_of_num:num->real)(m:num)))
                        2)
                       ((real_add:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)(c:num))
                         ((real_of_num:num->real)(m:num)))
                        2)
                       ((real_pow:real->num->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)(d:num))
                        ((real_of_num:num->real)(m:num)))
                       2))) =
                       (real_of_num:num->real)(N:num)))))
  ==> (?(a:num) (b:num) (c:num) (d:num).
           (real_add:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)(a:num))
           2)
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(b:num))
            2)
           ((real_add:real->real->real)
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(c:num))
            2)
           ((real_pow:real->num->real) ((real_of_num:num->real)(d:num))
           2))) =
           (real_of_num:num->real)(N:num)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") MP_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [num_WOP]),14;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The algebraic lemma.                                                      *)
(* ------------------------------------------------------------------------- *)

let LAGRANGE_IDENTITY = (Miz3_inline.theorem "@binding:100/four_squares.ml:779:4:LAGRANGE_IDENTITY:0" {miz|parameter w1 z2 x1 y2 y1 x2 z1 w2 be real;
(real_mul:real->real->real)
((real_add:real->real->real) ((real_pow:real->num->real) (w1:real) 2)
((real_add:real->real->real) ((real_pow:real->num->real) (x1:real) 2)
((real_add:real->real->real) ((real_pow:real->num->real) (y1:real) 2)
((real_pow:real->num->real) (z1:real) 2))))
((real_add:real->real->real) ((real_pow:real->num->real) (w2:real) 2)
((real_add:real->real->real) ((real_pow:real->num->real) (x2:real) 2)
((real_add:real->real->real) ((real_pow:real->num->real) (y2:real) 2)
((real_pow:real->num->real) (z2:real) 2)))) =
(real_add:real->real->real)
((real_pow:real->num->real)
 ((real_sub:real->real->real)
  ((real_sub:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (w1:real) (w2:real))
   ((real_mul:real->real->real) (x1:real) (x2:real)))
  ((real_mul:real->real->real) (y1:real) (y2:real)))
 ((real_mul:real->real->real) (z1:real) (z2:real)))
2)
((real_add:real->real->real)
 ((real_pow:real->num->real)
  ((real_add:real->real->real)
   ((real_mul:real->real->real) (w1:real) (x2:real))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) (x1:real) (w2:real))
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) (y1:real) (z2:real))
  ((real_mul:real->real->real) (z1:real) (y2:real)))))
 2)
((real_add:real->real->real)
 ((real_pow:real->num->real)
  ((real_add:real->real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) (w1:real) (y2:real))
   ((real_mul:real->real->real) (x1:real) (z2:real)))
  ((real_add:real->real->real)
   ((real_mul:real->real->real) (y1:real) (w2:real))
  ((real_mul:real->real->real) (z1:real) (x2:real))))
 2)
((real_pow:real->num->real)
 ((real_add:real->real->real)
  ((real_mul:real->real->real) (w1:real) (z2:real))
 ((real_add:real->real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) (x1:real) (y2:real))
  ((real_mul:real->real->real) (y1:real) (x2:real)))
 ((real_mul:real->real->real) (z1:real) (w2:real))))
2))) [1] by ACCEPT_TAC (REAL_ARITH
  (parse_term
     "(real_mul:real->real->real)\n((real_add:real->real->real) ((real_pow:real->num->real) (w1:real) 2)\n((real_add:real->real->real) ((real_pow:real->num->real) (x1:real) 2)\n((real_add:real->real->real) ((real_pow:real->num->real) (y1:real) 2)\n((real_pow:real->num->real) (z1:real) 2))))\n((real_add:real->real->real) ((real_pow:real->num->real) (w2:real) 2)\n((real_add:real->real->real) ((real_pow:real->num->real) (x2:real) 2)\n((real_add:real->real->real) ((real_pow:real->num->real) (y2:real) 2)\n((real_pow:real->num->real) (z2:real) 2)))) =\n(real_add:real->real->real)\n((real_pow:real->num->real)\n ((real_sub:real->real->real)\n  ((real_sub:real->real->real)\n   ((real_sub:real->real->real)\n    ((real_mul:real->real->real) (w1:real) (w2:real))\n   ((real_mul:real->real->real) (x1:real) (x2:real)))\n  ((real_mul:real->real->real) (y1:real) (y2:real)))\n ((real_mul:real->real->real) (z1:real) (z2:real)))\n2)\n((real_add:real->real->real)\n ((real_pow:real->num->real)\n  ((real_add:real->real->real)\n   ((real_mul:real->real->real) (w1:real) (x2:real))\n  ((real_add:real->real->real)\n   ((real_mul:real->real->real) (x1:real) (w2:real))\n  ((real_sub:real->real->real)\n   ((real_mul:real->real->real) (y1:real) (z2:real))\n  ((real_mul:real->real->real) (z1:real) (y2:real)))))\n 2)\n((real_add:real->real->real)\n ((real_pow:real->num->real)\n  ((real_add:real->real->real)\n   ((real_sub:real->real->real)\n    ((real_mul:real->real->real) (w1:real) (y2:real))\n   ((real_mul:real->real->real) (x1:real) (z2:real)))\n  ((real_add:real->real->real)\n   ((real_mul:real->real->real) (y1:real) (w2:real))\n  ((real_mul:real->real->real) (z1:real) (x2:real))))\n 2)\n((real_pow:real->num->real)\n ((real_add:real->real->real)\n  ((real_mul:real->real->real) (w1:real) (z2:real))\n ((real_add:real->real->real)\n  ((real_sub:real->real->real)\n   ((real_mul:real->real->real) (x1:real) (y2:real))\n  ((real_mul:real->real->real) (y1:real) (x2:real)))\n ((real_mul:real->real->real) (z1:real) (w2:real))))\n2)))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Now sum of 4 squares.                                                     *)
(* ------------------------------------------------------------------------- *)

let LAGRANGE_REAL_NUM = Miz3_inline.prove
 (`!n. ?w x y z. &n = &w pow 2 + &x pow 2 + &y pow 2 + &z pow 2`,
  ("@binding:100/four_squares.ml:791:4:LAGRANGE_REAL_NUM:0", {miz|!n.
    ?w x y z.
        (real_of_num n) =
        real_add (real_pow (real_of_num w) 2)
        (real_add (real_pow (real_of_num x) 2)
        (real_add (real_pow (real_of_num y) 2)
        (real_pow (real_of_num z) 2))) [1]
proof
  !n.
      (!m.
           m < n
           ==> (?w x y z.
                    (real_of_num m) =
                    real_add (real_pow (real_of_num w) 2)
                    (real_add (real_pow (real_of_num x) 2)
                    (real_add (real_pow (real_of_num y) 2)
                    (real_pow (real_of_num z) 2)))))
      ==> (?w x y z.
               (real_of_num n) =
               real_add (real_pow (real_of_num w) 2)
               (real_add (real_pow (real_of_num x) 2)
               (real_add (real_pow (real_of_num y) 2)
               (real_pow (real_of_num z) 2)))) [2]
  proof
    let n be num;
    (!m.
    m < n
    ==> (?w x y z.
        (real_of_num m) =
        real_add (real_pow (real_of_num w) 2)
        (real_add (real_pow (real_of_num x) 2)
        (real_add (real_pow (real_of_num y) 2)
        (real_pow (real_of_num z) 2)))))
    ==> (?w x y z.
    (real_of_num n) =
    real_add (real_pow (real_of_num w) 2)
    (real_add (real_pow (real_of_num x) 2)
    (real_add (real_pow (real_of_num y) 2) (real_pow (real_of_num z) 2)))) [3]
    proof
      assume !m.
                 m < n
                 ==> (?w x y z.
                          (real_of_num m) =
                          real_add (real_pow (real_of_num w) 2)
                          (real_add (real_pow (real_of_num x) 2)
                          (real_add (real_pow (real_of_num y) 2)
                          (real_pow (real_of_num z) 2)))) [4];
      n = 0
      ==> (?w x y z.
               (real_of_num n) =
               real_add (real_pow (real_of_num w) 2)
               (real_add (real_pow (real_of_num x) 2)
               (real_add (real_pow (real_of_num y) 2)
               (real_pow (real_of_num z) 2)))) [5]
      proof
        assume n = 0 [6];
        (real_of_num 0) =
        real_add (real_pow (real_of_num 0) 2)
        (real_add (real_pow (real_of_num 0) 2)
        (real_add (real_pow (real_of_num 0) 2)
        (real_pow (real_of_num 0) 2))) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),4,6;
        (real_of_num n) =
        real_add (real_pow (real_of_num 0) 2)
        (real_add (real_pow (real_of_num 0) 2)
        (real_add (real_pow (real_of_num 0) 2)
        (real_pow (real_of_num 0) 2))) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (EXISTS_TAC (parse_term "0"))),4,6,8;
      ~(n = 0)
      ==> (?w x y z.
               (real_of_num n) =
               real_add (real_pow (real_of_num w) 2)
               (real_add (real_pow (real_of_num x) 2)
               (real_add (real_pow (real_of_num y) 2)
               (real_pow (real_of_num z) 2)))) [9]
      proof
        assume ~(n = 0) [10];
        n = 1
        ==> (?w x y z.
                 (real_of_num n) =
                 real_add (real_pow (real_of_num w) 2)
                 (real_add (real_pow (real_of_num x) 2)
                 (real_add (real_pow (real_of_num y) 2)
                 (real_pow (real_of_num z) 2)))) [11]
        proof
          assume n = 1 [12];
          (real_of_num 1) =
          real_add (real_pow (real_of_num 1) 2)
          (real_add (real_pow (real_of_num 0) 2)
          (real_add (real_pow (real_of_num 0) 2)
          (real_pow (real_of_num 0) 2))) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),4,10,12;
          (real_of_num n) =
          real_add (real_pow (real_of_num 1) 2)
          (real_add (real_pow (real_of_num 0) 2)
          (real_add (real_pow (real_of_num 0) 2)
          (real_pow (real_of_num 0) 2))) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,12,13;
          ?x y z.
              (real_of_num n) =
              real_add (real_pow (real_of_num 1) 2)
              (real_add (real_pow (real_of_num x) 2)
              (real_add (real_pow (real_of_num y) 2)
              (real_pow (real_of_num z) 2))) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (EXISTS_TAC (parse_term "0"))),4,10,12,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "1")),4,10,12,15;
        ~(n = 1)
        ==> (?w x y z.
                 (real_of_num n) =
                 real_add (real_pow (real_of_num w) 2)
                 (real_add (real_pow (real_of_num x) 2)
                 (real_add (real_pow (real_of_num y) 2)
                 (real_pow (real_of_num z) 2)))) [16]
        proof
          assume ~(n = 1) [17];
          !p.
              num_divides p n
              ==> prime p
              ==> (?w x y z.
                       (real_of_num n) =
                       real_add (real_pow (real_of_num w) 2)
                       (real_add (real_pow (real_of_num x) 2)
                       (real_add (real_pow (real_of_num y) 2)
                       (real_pow (real_of_num z) 2)))) [18]
          proof
            let p be num;
            assume num_divides p n [19];
            assume prime p [20];
            !m.
                n = p * m
                ==> (?w x y z.
                         (real_of_num n) =
                         real_add (real_pow (real_of_num w) 2)
                         (real_add (real_pow (real_of_num x) 2)
                         (real_add (real_pow (real_of_num y) 2)
                         (real_pow (real_of_num z) 2)))) [21]
            proof
              let m be num;
              m = 1
              ==> n = p * m
              ==> (?w x y z.
                       (real_of_num n) =
                       real_add (real_pow (real_of_num w) 2)
                       (real_add (real_pow (real_of_num x) 2)
                       (real_add (real_pow (real_of_num y) 2)
                       (real_pow (real_of_num z) 2)))) [22]
              proof
                assume m = 1 [23];
                prime p
                ==> ~(p = 1)
                ==> ~(p = 0)
                ==> (!m.
                         m < p
                         ==> (?w x y z.
                                  (real_of_num m) =
                                  real_add (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x) 2)
                                  (real_add
                                   (real_pow (real_of_num y) 2)
                                  (real_pow (real_of_num z) 2)))))
                ==> (?w x y z.
                         (real_of_num p) =
                         real_add (real_pow (real_of_num w) 2)
                         (real_add (real_pow (real_of_num x) 2)
                         (real_add (real_pow (real_of_num y) 2)
                         (real_pow (real_of_num z) 2)))) [24]
                proof
                  assume prime p [25];
                  assume ~(p = 1) [26];
                  assume ~(p = 0) [27];
                  assume !m.
                             m < p
                             ==> (?w x y z.
                                      (real_of_num m) =
                                      real_add
                                      (real_pow (real_of_num w) 2)
                                      (real_add
                                       (real_pow (real_of_num x) 2)
                                      (real_add
                                       (real_pow (real_of_num y) 2)
                                      (real_pow (real_of_num z) 2)))) [28];
                  !q x y.
                      2 * x <= p /\
                      2 * y <= p /\
                      q * p = x EXP 2 + y EXP 2 + 1 EXP 2 + 0 EXP 2
                      ==> (?w x y z.
                               (real_of_num p) =
                               real_add (real_pow (real_of_num w) 2)
                               (real_add (real_pow (real_of_num x) 2)
                               (real_add (real_pow (real_of_num y) 2)
                               (real_pow (real_of_num z) 2)))) [29]
                  proof
                    let q x y be num;
                    q * p = x EXP 2 + y EXP 2 + 1 EXP 2 + 0 EXP 2
                    ==> 2 * y <= p
                    ==> 2 * x <= p
                    ==> (?w x y z.
                             (real_of_num p) =
                             real_add (real_pow (real_of_num w) 2)
                             (real_add (real_pow (real_of_num x) 2)
                             (real_add (real_pow (real_of_num y) 2)
                             (real_pow (real_of_num z) 2)))) [30]
                    proof
                      assume q * p =
                             x EXP 2 + y EXP 2 + 1 EXP 2 + 0 EXP 2 [31];
                      assume 2 * y <= p [32];
                      assume 2 * x <= p [33];
                      2 * x <= p /\ 2 * x <= p [34]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),28,27,26,25,33,32,31;
                      (2 * x) * 2 * x <= p * p [35]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),28,27,26,25,33,32,31,34;
                      2 * y <= p /\ 2 * y <= p [36]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),28,27,26,25,33,32,31;
                      (2 * y) * 2 * y <= p * p [37]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),28,27,26,25,33,32,31,36;
                      ~(p = 1) ==> ~(p = 0) ==> 2 <= p [38]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),28,25,33,32,31;
                      2 <= p [39]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "~(p = 0)"; parse_term "~(p = 1)"]),28,27,26,25,33,32,31,38;
                      2 <= p /\ 2 <= p [40]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),28,27,26,25,33,32,31,39;
                      2 * 2 <= p * p [41]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),28,27,26,25,33,32,31,40;
                      (2 * x) * 2 * x <= p * p /\
                      (2 * y) * 2 * y <= p * p /\
                      2 * 2 <= p * p [42]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),28,27,26,25,33,32,31,35,37,41;
                      x * x + y * y + 1 < p * p [43]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "(2 * x) * (2 * x) <= p * p /\\ (2 * y) * (2 * y) <= p * p /\\\n      2 * 2 <= p * p\n      ==> x * x + y * y + 1 < p * p"))),28,27,26,25,33,32,31,42;
                      q * p < p EXP 2 [44]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_2; MULT_CLAUSES; ADD_CLAUSES]),28,27,26,25,33,32,31,43;
                      q < p
                      ==> (?q.
                               ~(q = 0) /\
                               (?w x y z.
                                    real_add
                                    (real_pow
                                     (real_div (real_of_num w)
                                     (real_of_num q))
                                    2)
                                    (real_add
                                     (real_pow
                                      (real_div (real_of_num x)
                                      (real_of_num q))
                                     2)
                                    (real_add
                                     (real_pow
                                      (real_div (real_of_num y)
                                      (real_of_num q))
                                     2)
                                    (real_pow
                                     (real_div (real_of_num z)
                                     (real_of_num q))
                                    2))) =
                                    (real_of_num p))) [45]
                      proof
                        assume q < p [46];
                        !a b c d.
                            (real_of_num q) =
                            real_add (real_pow (real_of_num a) 2)
                            (real_add (real_pow (real_of_num b) 2)
                            (real_add (real_pow (real_of_num c) 2)
                            (real_pow (real_of_num d) 2)))
                            ==> (?q.
                                     ~(q = 0) /\
                                     (?w x y z.
                                          real_add
                                          (real_pow
                                           (real_div (real_of_num w)
                                           (real_of_num q))
                                          2)
                                          (real_add
                                           (real_pow
                                            (real_div (real_of_num x)
                                            (real_of_num q))
                                           2)
                                          (real_add
                                           (real_pow
                                            (real_div (real_of_num y)
                                            (real_of_num q))
                                           2)
                                          (real_pow
                                           (real_div (real_of_num z)
                                           (real_of_num q))
                                          2))) =
                                          (real_of_num p))) [47]
                        proof
                          let a b c d be num;
                          (real_of_num q) =
                          real_add (real_pow (real_of_num a) 2)
                          (real_add (real_pow (real_of_num b) 2)
                          (real_add (real_pow (real_of_num c) 2)
                          (real_pow (real_of_num d) 2)))
                          ==> (?q.
                                   ~(q = 0) /\
                                   (?w x y z.
                                        real_add
                                        (real_pow
                                         (real_div (real_of_num w)
                                         (real_of_num q))
                                        2)
                                        (real_add
                                         (real_pow
                                          (real_div (real_of_num x)
                                          (real_of_num q))
                                         2)
                                        (real_add
                                         (real_pow
                                          (real_div (real_of_num y)
                                          (real_of_num q))
                                         2)
                                        (real_pow
                                         (real_div (real_of_num z)
                                         (real_of_num q))
                                        2))) =
                                        (real_of_num p))) [48]
                          proof
                            assume (real_of_num q) =
                                   real_add
                                   (real_pow (real_of_num a) 2)
                                   (real_add
                                    (real_pow (real_of_num b) 2)
                                   (real_add
                                    (real_pow (real_of_num c) 2)
                                   (real_pow (real_of_num d) 2))) [49];
                            (real_of_num 0) =
                            real_add (real_pow (real_of_num a) 2)
                            (real_add (real_pow (real_of_num b) 2)
                            (real_add (real_pow (real_of_num c) 2)
                            (real_pow (real_of_num d) 2)))
                            ==> 0 < p
                            ==> 0 * p =
                                x EXP 2 + y EXP 2 + 1 EXP 2 + 0 EXP 2
                            ==> F [50]
                            proof
                              assume (real_of_num 0) =
                                     real_add
                                     (real_pow (real_of_num a) 2)
                                     (real_add
                                      (real_pow (real_of_num b) 2)
                                     (real_add
                                      (real_pow (real_of_num c) 2)
                                     (real_pow (real_of_num d) 2))) [51];
                              assume 0 < p [52];
                              assume 0 * p =
                                     x EXP 2 +
                                     y EXP 2 +
                                     1 EXP 2 +
                                     0 EXP 2 [53];
                              ~(x * x + y * y + 1 + 0 = 0) [54]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ADD_EQ_0; ARITH_EQ]),27,26,25,33,32,52,51;
                              x EXP 2 + y EXP 2 + 1 EXP 2 + 0 EXP 2 =
                              0 * p
                              ==> F [55]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; EXP_2]),27,26,25,33,32,52,51,54;
                              0 * p =
                              x EXP 2 + y EXP 2 + 1 EXP 2 + 0 EXP 2
                              ==> F [56]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC SYM)),27,26,25,33,32,52,51,55;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "0 * p = x EXP 2 + y EXP 2 + 1 EXP 2 + 0 EXP 2")),27,26,25,33,32,53,52,51,56;
                            ~(q = 0) [57]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),27,26,25,33,32,31,46,49,50;
                            ~(q = 0)
                            ==> (?q.
                                     ~(q = 0) /\
                                     (?w x y z.
                                          real_add
                                          (real_pow
                                           (real_div (real_of_num w)
                                           (real_of_num q))
                                          2)
                                          (real_add
                                           (real_pow
                                            (real_div (real_of_num x)
                                            (real_of_num q))
                                           2)
                                          (real_add
                                           (real_pow
                                            (real_div (real_of_num y)
                                            (real_of_num q))
                                           2)
                                          (real_pow
                                           (real_div (real_of_num z)
                                           (real_of_num q))
                                          2))) =
                                          (real_of_num p))) [58]
                            proof
                              assume ~(q = 0) [59];
                              (real_of_num p) =
                              real_mul
                              (real_inv (real_pow (real_of_num q) 2))
                              (real_mul (real_pow (real_of_num q) 2)
                              (real_of_num p)) [60] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC
  [REAL_MUL_ASSOC;
  REAL_POW_EQ_0;
  REAL_MUL_LINV;
  REAL_MUL_LID;
  ASSUME (parse_term "~(q = 0)");
  REAL_OF_NUM_EQ]),27,26,25,33,32,31,46,49,59;
                              (real_of_num p) =
                              real_mul
                              (real_inv (real_pow (real_of_num q) 2))
                              (real_mul
                               (real_mul (real_of_num q)
                               (real_of_num q))
                              (real_of_num p)) [61]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_2]),27,26,25,33,32,31,46,49,59,60;
                              (real_of_num p) =
                              real_mul
                              (real_mul
                               (real_mul (real_of_num q)
                               (real_of_num q))
                              (real_of_num p))
                              (real_inv (real_pow (real_of_num q) 2)) [62]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),27,26,25,33,32,31,46,49,59,61;
                              (real_of_num p) =
                              real_mul (real_of_num q)
                              (real_div (real_of_num (q * p))
                              (real_pow (real_of_num q) 2)) [63]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_MUL; REAL_MUL_ASSOC; real_div]),27,26,25,33,32,31,46,49,59,62;
                              (?w.
                                   real_abs
                                   (real_sub
                                    (real_sub
                                     (real_sub (real_of_num (a * x))
                                     (real_of_num (b * y)))
                                    (real_of_num (c * 1)))
                                   (real_of_num (d * 0))) =
                                   (real_of_num w)) /\
                              (?x'.
                                   real_abs
                                   (real_add (real_of_num (a * y))
                                   (real_add (real_of_num (b * x))
                                   (real_sub (real_of_num (c * 0))
                                   (real_of_num (d * 1))))) =
                                   (real_of_num x')) /\
                              (?y'.
                                   real_abs
                                   (real_add
                                    (real_sub (real_of_num (a * 1))
                                    (real_of_num (b * 0)))
                                   (real_add (real_of_num (c * x))
                                   (real_of_num (d * y)))) =
                                   (real_of_num y')) /\
                              (?z.
                                   real_abs
                                   (real_add (real_of_num (a * 0))
                                   (real_add
                                    (real_sub (real_of_num (b * 1))
                                    (real_of_num (c * y)))
                                   (real_of_num (d * x)))) =
                                   (real_of_num z)) [64]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [REAL_INTEGER_CLOSURES]),27,26,25,33,32,31,46,49,59;
                              (?w.
                                   real_abs
                                   (real_sub
                                    (real_sub
                                     (real_sub
                                      (real_mul (real_of_num a)
                                      (real_of_num x))
                                     (real_mul (real_of_num b)
                                     (real_of_num y)))
                                    (real_mul (real_of_num c)
                                    (real_of_num 1)))
                                   (real_mul (real_of_num d)
                                   (real_of_num 0))) =
                                   (real_of_num w)) /\
                              (?x'.
                                   real_abs
                                   (real_add
                                    (real_mul (real_of_num a)
                                    (real_of_num y))
                                   (real_add
                                    (real_mul (real_of_num b)
                                    (real_of_num x))
                                   (real_sub
                                    (real_mul (real_of_num c)
                                    (real_of_num 0))
                                   (real_mul (real_of_num d)
                                   (real_of_num 1))))) =
                                   (real_of_num x')) /\
                              (?y'.
                                   real_abs
                                   (real_add
                                    (real_sub
                                     (real_mul (real_of_num a)
                                     (real_of_num 1))
                                    (real_mul (real_of_num b)
                                    (real_of_num 0)))
                                   (real_add
                                    (real_mul (real_of_num c)
                                    (real_of_num x))
                                   (real_mul (real_of_num d)
                                   (real_of_num y)))) =
                                   (real_of_num y')) /\
                              (?z.
                                   real_abs
                                   (real_add
                                    (real_mul (real_of_num a)
                                    (real_of_num 0))
                                   (real_add
                                    (real_sub
                                     (real_mul (real_of_num b)
                                     (real_of_num 1))
                                    (real_mul (real_of_num c)
                                    (real_of_num y)))
                                   (real_mul (real_of_num d)
                                   (real_of_num x)))) =
                                   (real_of_num z)) [65]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_MUL]),27,26,25,33,32,31,46,49,59,64;
                              ?w x' y' z.
                                  real_add
                                  (real_pow
                                   (real_sub
                                    (real_sub
                                     (real_sub
                                      (real_mul (real_of_num a)
                                      (real_of_num x))
                                     (real_mul (real_of_num b)
                                     (real_of_num y)))
                                    (real_mul (real_of_num c)
                                    (real_of_num 1)))
                                   (real_mul (real_of_num d)
                                   (real_of_num 0)))
                                  2)
                                  (real_add
                                   (real_pow
                                    (real_add
                                     (real_mul (real_of_num a)
                                     (real_of_num y))
                                    (real_add
                                     (real_mul (real_of_num b)
                                     (real_of_num x))
                                    (real_sub
                                     (real_mul (real_of_num c)
                                     (real_of_num 0))
                                    (real_mul (real_of_num d)
                                    (real_of_num 1)))))
                                   2)
                                  (real_add
                                   (real_pow
                                    (real_add
                                     (real_sub
                                      (real_mul (real_of_num a)
                                      (real_of_num 1))
                                     (real_mul (real_of_num b)
                                     (real_of_num 0)))
                                    (real_add
                                     (real_mul (real_of_num c)
                                     (real_of_num x))
                                    (real_mul (real_of_num d)
                                    (real_of_num y))))
                                   2)
                                  (real_pow
                                   (real_add
                                    (real_mul (real_of_num a)
                                    (real_of_num 0))
                                   (real_add
                                    (real_sub
                                     (real_mul (real_of_num b)
                                     (real_of_num 1))
                                    (real_mul (real_of_num c)
                                    (real_of_num y)))
                                   (real_mul (real_of_num d)
                                   (real_of_num x))))
                                  2))) =
                                  real_add (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x') 2)
                                  (real_add
                                   (real_pow (real_of_num y') 2)
                                  (real_pow (real_of_num z) 2))) [66]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(?(a:num). (real_abs:real->real) (w:real) = (real_of_num:num->real)(a:num)) /\\\\\\n(?(b:num). (real_abs:real->real) (x:real) = (real_of_num:num->real)(b:num)) /\\\\\\n(?(c:num). (real_abs:real->real) (y:real) = (real_of_num:num->real)(c:num)) /\\\\\\n(?(d:num). (real_abs:real->real) (z:real) = (real_of_num:num->real)(d:num))\\n==> (?(a:num) (b:num) (c:num) (d:num).\\n         (real_add:real->real->real) ((real_pow:real->num->real) (w:real) 2)\\n         ((real_add:real->real->real) ((real_pow:real->num->real) (x:real) 2)\\n         ((real_add:real->real->real) ((real_pow:real->num->real) (y:real) 2)\\n         ((real_pow:real->num->real) (z:real) 2))) =\\n         (real_add:real->real->real)\\n         ((real_pow:real->num->real) ((real_of_num:num->real)(a:num)) 2)\\n         ((real_add:real->real->real)\\n          ((real_pow:real->num->real) ((real_of_num:num->real)(b:num)) 2)\\n         ((real_add:real->real->real)\\n          ((real_pow:real->num->real) ((real_of_num:num->real)(c:num)) 2)\\n         ((real_pow:real->num->real) ((real_of_num:num->real)(d:num)) 2))))\"),\n      (then_\n         (then_\n            (then_ (then_ STRIP_TAC (ONCE_REWRITE_TAC [GSYM REAL_POW2_ABS]))\n               (ASM_REWRITE_TAC [])) (REWRITE_TAC [REAL_ABS_NUM]))\n         (MESON_TAC []))) in\nMATCH_MP_TAC lemma"),27,26,25,33,32,31,46,49,59,65;
                              ?w x' y' z.
                                  real_add (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x') 2)
                                  (real_add
                                   (real_pow (real_of_num y') 2)
                                  (real_pow (real_of_num z) 2))) =
                                  real_add
                                  (real_pow
                                   (real_sub
                                    (real_sub
                                     (real_sub
                                      (real_mul (real_of_num a)
                                      (real_of_num x))
                                     (real_mul (real_of_num b)
                                     (real_of_num y)))
                                    (real_mul (real_of_num c)
                                    (real_of_num 1)))
                                   (real_mul (real_of_num d)
                                   (real_of_num 0)))
                                  2)
                                  (real_add
                                   (real_pow
                                    (real_add
                                     (real_mul (real_of_num a)
                                     (real_of_num y))
                                    (real_add
                                     (real_mul (real_of_num b)
                                     (real_of_num x))
                                    (real_sub
                                     (real_mul (real_of_num c)
                                     (real_of_num 0))
                                    (real_mul (real_of_num d)
                                    (real_of_num 1)))))
                                   2)
                                  (real_add
                                   (real_pow
                                    (real_add
                                     (real_sub
                                      (real_mul (real_of_num a)
                                      (real_of_num 1))
                                     (real_mul (real_of_num b)
                                     (real_of_num 0)))
                                    (real_add
                                     (real_mul (real_of_num c)
                                     (real_of_num x))
                                    (real_mul (real_of_num d)
                                    (real_of_num y))))
                                   2)
                                  (real_pow
                                   (real_add
                                    (real_mul (real_of_num a)
                                    (real_of_num 0))
                                   (real_add
                                    (real_sub
                                     (real_mul (real_of_num b)
                                     (real_of_num 1))
                                    (real_mul (real_of_num c)
                                    (real_of_num y)))
                                   (real_mul (real_of_num d)
                                   (real_of_num x))))
                                  2))) [67]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV SYM_CONV)),27,26,25,33,32,31,46,49,59,66;
                              ?w x' y' z.
                                  real_add (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x') 2)
                                  (real_add
                                   (real_pow (real_of_num y') 2)
                                  (real_pow (real_of_num z) 2))) =
                                  real_add
                                  (real_pow
                                   (real_sub
                                    (real_sub
                                     (real_sub
                                      (real_mul (real_of_num a)
                                      (real_of_num x))
                                     (real_mul (real_of_num b)
                                     (real_of_num y)))
                                    (real_mul (real_of_num c)
                                    (real_of_num 1)))
                                   (real_mul (real_of_num d)
                                   (real_of_num 0)))
                                  2)
                                  (real_add
                                   (real_pow
                                    (real_add
                                     (real_mul (real_of_num a)
                                     (real_of_num y))
                                    (real_add
                                     (real_mul (real_of_num b)
                                     (real_of_num x))
                                    (real_sub
                                     (real_mul (real_of_num c)
                                     (real_of_num 0))
                                    (real_mul (real_of_num d)
                                    (real_of_num 1)))))
                                   2)
                                  (real_add
                                   (real_pow
                                    (real_add
                                     (real_sub
                                      (real_mul (real_of_num a)
                                      (real_of_num 1))
                                     (real_mul (real_of_num b)
                                     (real_of_num 0)))
                                    (real_add
                                     (real_mul (real_of_num c)
                                     (real_of_num x))
                                    (real_mul (real_of_num d)
                                    (real_of_num y))))
                                   2)
                                  (real_pow
                                   (real_add
                                    (real_mul (real_of_num a)
                                    (real_of_num 0))
                                   (real_add
                                    (real_sub
                                     (real_mul (real_of_num b)
                                     (real_of_num 1))
                                    (real_mul (real_of_num c)
                                    (real_of_num y)))
                                   (real_mul (real_of_num d)
                                   (real_of_num x))))
                                  2))) \/
                                  real_inv (real_pow (real_of_num q) 2) =
                                  (real_of_num 0) [68] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_INV_EQ_0;
  REAL_POW_EQ_0;
  REAL_OF_NUM_EQ;
  ASSUME (parse_term "~(q = 0)")]),27,26,25,33,32,31,46,49,59,67;
                              ?w x' y' z.
                                  real_mul
                                  (real_add
                                   (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x') 2)
                                  (real_add
                                   (real_pow (real_of_num y') 2)
                                  (real_pow (real_of_num z) 2))))
                                  (real_inv
                                  (real_pow (real_of_num q) 2)) =
                                  real_mul
                                  (real_add
                                   (real_pow
                                    (real_sub
                                     (real_sub
                                      (real_sub
                                       (real_mul (real_of_num a)
                                       (real_of_num x))
                                      (real_mul (real_of_num b)
                                      (real_of_num y)))
                                     (real_mul (real_of_num c)
                                     (real_of_num 1)))
                                    (real_mul (real_of_num d)
                                    (real_of_num 0)))
                                   2)
                                  (real_add
                                   (real_pow
                                    (real_add
                                     (real_mul (real_of_num a)
                                     (real_of_num y))
                                    (real_add
                                     (real_mul (real_of_num b)
                                     (real_of_num x))
                                    (real_sub
                                     (real_mul (real_of_num c)
                                     (real_of_num 0))
                                    (real_mul (real_of_num d)
                                    (real_of_num 1)))))
                                   2)
                                  (real_add
                                   (real_pow
                                    (real_add
                                     (real_sub
                                      (real_mul (real_of_num a)
                                      (real_of_num 1))
                                     (real_mul (real_of_num b)
                                     (real_of_num 0)))
                                    (real_add
                                     (real_mul (real_of_num c)
                                     (real_of_num x))
                                    (real_mul (real_of_num d)
                                    (real_of_num y))))
                                   2)
                                  (real_pow
                                   (real_add
                                    (real_mul (real_of_num a)
                                    (real_of_num 0))
                                   (real_add
                                    (real_sub
                                     (real_mul (real_of_num b)
                                     (real_of_num 1))
                                    (real_mul (real_of_num c)
                                    (real_of_num y)))
                                   (real_mul (real_of_num d)
                                   (real_of_num x))))
                                  2))))
                                  (real_inv
                                  (real_pow (real_of_num q) 2)) [69]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_EQ_MUL_RCANCEL]),27,26,25,33,32,31,46,49,59,68;
                              ?w x' y' z.
                                  real_add
                                  (real_div
                                   (real_pow (real_of_num w) 2)
                                  (real_pow (real_of_num q) 2))
                                  (real_add
                                   (real_div
                                    (real_pow (real_of_num x') 2)
                                   (real_pow (real_of_num q) 2))
                                  (real_add
                                   (real_div
                                    (real_pow (real_of_num y') 2)
                                   (real_pow (real_of_num q) 2))
                                  (real_div
                                   (real_pow (real_of_num z) 2)
                                  (real_pow (real_of_num q) 2)))) =
                                  real_add
                                  (real_div
                                   (real_pow
                                    (real_sub
                                     (real_sub
                                      (real_sub
                                       (real_mul (real_of_num a)
                                       (real_of_num x))
                                      (real_mul (real_of_num b)
                                      (real_of_num y)))
                                     (real_mul (real_of_num c)
                                     (real_of_num 1)))
                                    (real_mul (real_of_num d)
                                    (real_of_num 0)))
                                   2)
                                  (real_pow (real_of_num q) 2))
                                  (real_add
                                   (real_div
                                    (real_pow
                                     (real_add
                                      (real_mul (real_of_num a)
                                      (real_of_num y))
                                     (real_add
                                      (real_mul (real_of_num b)
                                      (real_of_num x))
                                     (real_sub
                                      (real_mul (real_of_num c)
                                      (real_of_num 0))
                                     (real_mul (real_of_num d)
                                     (real_of_num 1)))))
                                    2)
                                   (real_pow (real_of_num q) 2))
                                  (real_add
                                   (real_div
                                    (real_pow
                                     (real_add
                                      (real_sub
                                       (real_mul (real_of_num a)
                                       (real_of_num 1))
                                      (real_mul (real_of_num b)
                                      (real_of_num 0)))
                                     (real_add
                                      (real_mul (real_of_num c)
                                      (real_of_num x))
                                     (real_mul (real_of_num d)
                                     (real_of_num y))))
                                    2)
                                   (real_pow (real_of_num q) 2))
                                  (real_div
                                   (real_pow
                                    (real_add
                                     (real_mul (real_of_num a)
                                     (real_of_num 0))
                                    (real_add
                                     (real_sub
                                      (real_mul (real_of_num b)
                                      (real_of_num 1))
                                     (real_mul (real_of_num c)
                                     (real_of_num y)))
                                    (real_mul (real_of_num d)
                                    (real_of_num x))))
                                   2)
                                  (real_pow (real_of_num q) 2)))) [70]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_ADD_RDISTRIB]),27,26,25,33,32,31,46,49,59,69;
                              ?w x' y' z.
                                  real_add
                                  (real_pow
                                   (real_div (real_of_num w)
                                   (real_of_num q))
                                  2)
                                  (real_add
                                   (real_pow
                                    (real_div (real_of_num x')
                                    (real_of_num q))
                                   2)
                                  (real_add
                                   (real_pow
                                    (real_div (real_of_num y')
                                    (real_of_num q))
                                   2)
                                  (real_pow
                                   (real_div (real_of_num z)
                                   (real_of_num q))
                                  2))) =
                                  real_add
                                  (real_pow
                                   (real_div
                                    (real_sub
                                     (real_sub
                                      (real_sub
                                       (real_mul (real_of_num a)
                                       (real_of_num x))
                                      (real_mul (real_of_num b)
                                      (real_of_num y)))
                                     (real_mul (real_of_num c)
                                     (real_of_num 1)))
                                    (real_mul (real_of_num d)
                                    (real_of_num 0)))
                                   (real_of_num q))
                                  2)
                                  (real_add
                                   (real_pow
                                    (real_div
                                     (real_add
                                      (real_mul (real_of_num a)
                                      (real_of_num y))
                                     (real_add
                                      (real_mul (real_of_num b)
                                      (real_of_num x))
                                     (real_sub
                                      (real_mul (real_of_num c)
                                      (real_of_num 0))
                                     (real_mul (real_of_num d)
                                     (real_of_num 1)))))
                                    (real_of_num q))
                                   2)
                                  (real_add
                                   (real_pow
                                    (real_div
                                     (real_add
                                      (real_sub
                                       (real_mul (real_of_num a)
                                       (real_of_num 1))
                                      (real_mul (real_of_num b)
                                      (real_of_num 0)))
                                     (real_add
                                      (real_mul (real_of_num c)
                                      (real_of_num x))
                                     (real_mul (real_of_num d)
                                     (real_of_num y))))
                                    (real_of_num q))
                                   2)
                                  (real_pow
                                   (real_div
                                    (real_add
                                     (real_mul (real_of_num a)
                                     (real_of_num 0))
                                    (real_add
                                     (real_sub
                                      (real_mul (real_of_num b)
                                      (real_of_num 1))
                                     (real_mul (real_of_num c)
                                     (real_of_num y)))
                                    (real_mul (real_of_num d)
                                    (real_of_num x))))
                                   (real_of_num q))
                                  2))) [71]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_DIV]),27,26,25,33,32,31,46,49,59,70;
                              ~(q = 0) /\
                              (?w x' y' z.
                                   real_add
                                   (real_pow
                                    (real_div (real_of_num w)
                                    (real_of_num q))
                                   2)
                                   (real_add
                                    (real_pow
                                     (real_div (real_of_num x')
                                     (real_of_num q))
                                    2)
                                   (real_add
                                    (real_pow
                                     (real_div (real_of_num y')
                                     (real_of_num q))
                                    2)
                                   (real_pow
                                    (real_div (real_of_num z)
                                    (real_of_num q))
                                   2))) =
                                   real_add
                                   (real_pow
                                    (real_div
                                     (real_sub
                                      (real_sub
                                       (real_sub
                                        (real_mul (real_of_num a)
                                        (real_of_num x))
                                       (real_mul (real_of_num b)
                                       (real_of_num y)))
                                      (real_mul (real_of_num c)
                                      (real_of_num 1)))
                                     (real_mul (real_of_num d)
                                     (real_of_num 0)))
                                    (real_of_num q))
                                   2)
                                   (real_add
                                    (real_pow
                                     (real_div
                                      (real_add
                                       (real_mul (real_of_num a)
                                       (real_of_num y))
                                      (real_add
                                       (real_mul (real_of_num b)
                                       (real_of_num x))
                                      (real_sub
                                       (real_mul (real_of_num c)
                                       (real_of_num 0))
                                      (real_mul (real_of_num d)
                                      (real_of_num 1)))))
                                     (real_of_num q))
                                    2)
                                   (real_add
                                    (real_pow
                                     (real_div
                                      (real_add
                                       (real_sub
                                        (real_mul (real_of_num a)
                                        (real_of_num 1))
                                       (real_mul (real_of_num b)
                                       (real_of_num 0)))
                                      (real_add
                                       (real_mul (real_of_num c)
                                       (real_of_num x))
                                      (real_mul (real_of_num d)
                                      (real_of_num y))))
                                     (real_of_num q))
                                    2)
                                   (real_pow
                                    (real_div
                                     (real_add
                                      (real_mul (real_of_num a)
                                      (real_of_num 0))
                                     (real_add
                                      (real_sub
                                       (real_mul (real_of_num b)
                                       (real_of_num 1))
                                      (real_mul (real_of_num c)
                                      (real_of_num y)))
                                     (real_mul (real_of_num d)
                                     (real_of_num x))))
                                    (real_of_num q))
                                   2)))) [72]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "~(q = 0)")]),27,26,25,33,32,31,46,49,59,71;
                              ?q'.
                                  ~(q' = 0) /\
                                  (?w x' y' z.
                                       real_add
                                       (real_pow
                                        (real_div (real_of_num w)
                                        (real_of_num q'))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num x')
                                         (real_of_num q'))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num y')
                                         (real_of_num q'))
                                        2)
                                       (real_pow
                                        (real_div (real_of_num z)
                                        (real_of_num q'))
                                       2))) =
                                       real_add
                                       (real_pow
                                        (real_div
                                         (real_sub
                                          (real_sub
                                           (real_sub
                                            (real_mul (real_of_num a)
                                            (real_of_num x))
                                           (real_mul (real_of_num b)
                                           (real_of_num y)))
                                          (real_mul (real_of_num c)
                                          (real_of_num 1)))
                                         (real_mul (real_of_num d)
                                         (real_of_num 0)))
                                        (real_of_num q))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_div
                                          (real_add
                                           (real_mul (real_of_num a)
                                           (real_of_num y))
                                          (real_add
                                           (real_mul (real_of_num b)
                                           (real_of_num x))
                                          (real_sub
                                           (real_mul (real_of_num c)
                                           (real_of_num 0))
                                          (real_mul (real_of_num d)
                                          (real_of_num 1)))))
                                         (real_of_num q))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_div
                                          (real_add
                                           (real_sub
                                            (real_mul (real_of_num a)
                                            (real_of_num 1))
                                           (real_mul (real_of_num b)
                                           (real_of_num 0)))
                                          (real_add
                                           (real_mul (real_of_num c)
                                           (real_of_num x))
                                          (real_mul (real_of_num d)
                                          (real_of_num y))))
                                         (real_of_num q))
                                        2)
                                       (real_pow
                                        (real_div
                                         (real_add
                                          (real_mul (real_of_num a)
                                          (real_of_num 0))
                                         (real_add
                                          (real_sub
                                           (real_mul (real_of_num b)
                                           (real_of_num 1))
                                          (real_mul (real_of_num c)
                                          (real_of_num y)))
                                         (real_mul (real_of_num d)
                                         (real_of_num x))))
                                        (real_of_num q))
                                       2)))) [73]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "q:num")),27,26,25,33,32,31,46,49,59,72;
                              ?q'.
                                  ~(q' = 0) /\
                                  (?w x' y' z.
                                       real_add
                                       (real_pow
                                        (real_mul (real_of_num w)
                                        (real_inv (real_of_num q')))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_mul (real_of_num x')
                                         (real_inv (real_of_num q')))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_mul (real_of_num y')
                                         (real_inv (real_of_num q')))
                                        2)
                                       (real_pow
                                        (real_mul (real_of_num z)
                                        (real_inv (real_of_num q')))
                                       2))) =
                                       real_add
                                       (real_mul
                                        (real_pow
                                         (real_sub
                                          (real_sub
                                           (real_sub
                                            (real_mul (real_of_num a)
                                            (real_of_num x))
                                           (real_mul (real_of_num b)
                                           (real_of_num y)))
                                          (real_mul (real_of_num c)
                                          (real_of_num 1)))
                                         (real_mul (real_of_num d)
                                         (real_of_num 0)))
                                        2)
                                       (real_inv
                                       (real_pow (real_of_num q) 2)))
                                       (real_add
                                        (real_mul
                                         (real_pow
                                          (real_add
                                           (real_mul (real_of_num a)
                                           (real_of_num y))
                                          (real_add
                                           (real_mul (real_of_num b)
                                           (real_of_num x))
                                          (real_sub
                                           (real_mul (real_of_num c)
                                           (real_of_num 0))
                                          (real_mul (real_of_num d)
                                          (real_of_num 1)))))
                                         2)
                                        (real_inv
                                        (real_pow (real_of_num q) 2)))
                                       (real_add
                                        (real_mul
                                         (real_pow
                                          (real_add
                                           (real_sub
                                            (real_mul (real_of_num a)
                                            (real_of_num 1))
                                           (real_mul (real_of_num b)
                                           (real_of_num 0)))
                                          (real_add
                                           (real_mul (real_of_num c)
                                           (real_of_num x))
                                          (real_mul (real_of_num d)
                                          (real_of_num y))))
                                         2)
                                        (real_inv
                                        (real_pow (real_of_num q) 2)))
                                       (real_mul
                                        (real_pow
                                         (real_add
                                          (real_mul (real_of_num a)
                                          (real_of_num 0))
                                         (real_add
                                          (real_sub
                                           (real_mul (real_of_num b)
                                           (real_of_num 1))
                                          (real_mul (real_of_num c)
                                          (real_of_num y)))
                                         (real_mul (real_of_num d)
                                         (real_of_num x))))
                                        2)
                                       (real_inv
                                       (real_pow (real_of_num q) 2)))))) [74]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_div; GSYM REAL_POW_DIV]),27,26,25,33,32,31,46,49,59,73;
                              ?q'.
                                  ~(q' = 0) /\
                                  (?w x' y' z.
                                       real_add
                                       (real_pow
                                        (real_mul (real_of_num w)
                                        (real_inv (real_of_num q')))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_mul (real_of_num x')
                                         (real_inv (real_of_num q')))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_mul (real_of_num y')
                                         (real_inv (real_of_num q')))
                                        2)
                                       (real_pow
                                        (real_mul (real_of_num z)
                                        (real_inv (real_of_num q')))
                                       2))) =
                                       real_mul
                                       (real_add
                                        (real_pow
                                         (real_sub
                                          (real_sub
                                           (real_sub
                                            (real_mul (real_of_num a)
                                            (real_of_num x))
                                           (real_mul (real_of_num b)
                                           (real_of_num y)))
                                          (real_mul (real_of_num c)
                                          (real_of_num 1)))
                                         (real_mul (real_of_num d)
                                         (real_of_num 0)))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_add
                                          (real_mul (real_of_num a)
                                          (real_of_num y))
                                         (real_add
                                          (real_mul (real_of_num b)
                                          (real_of_num x))
                                         (real_sub
                                          (real_mul (real_of_num c)
                                          (real_of_num 0))
                                         (real_mul (real_of_num d)
                                         (real_of_num 1)))))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_add
                                          (real_sub
                                           (real_mul (real_of_num a)
                                           (real_of_num 1))
                                          (real_mul (real_of_num b)
                                          (real_of_num 0)))
                                         (real_add
                                          (real_mul (real_of_num c)
                                          (real_of_num x))
                                         (real_mul (real_of_num d)
                                         (real_of_num y))))
                                        2)
                                       (real_pow
                                        (real_add
                                         (real_mul (real_of_num a)
                                         (real_of_num 0))
                                        (real_add
                                         (real_sub
                                          (real_mul (real_of_num b)
                                          (real_of_num 1))
                                         (real_mul (real_of_num c)
                                         (real_of_num y)))
                                        (real_mul (real_of_num d)
                                        (real_of_num x))))
                                       2))))
                                       (real_inv
                                       (real_pow (real_of_num q) 2))) [75]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_RDISTRIB]),27,26,25,33,32,31,46,49,59,74;
                              ?q'.
                                  ~(q' = 0) /\
                                  (?w x' y' z.
                                       real_add
                                       (real_pow
                                        (real_mul (real_of_num w)
                                        (real_inv (real_of_num q')))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_mul (real_of_num x')
                                         (real_inv (real_of_num q')))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_mul (real_of_num y')
                                         (real_inv (real_of_num q')))
                                        2)
                                       (real_pow
                                        (real_mul (real_of_num z)
                                        (real_inv (real_of_num q')))
                                       2))) =
                                       real_mul
                                       (real_add
                                        (real_pow
                                         (real_sub
                                          (real_sub
                                           (real_sub
                                            (real_mul (real_of_num a)
                                            (real_of_num x))
                                           (real_mul (real_of_num b)
                                           (real_of_num y)))
                                          (real_mul (real_of_num c)
                                          (real_of_num 1)))
                                         (real_mul (real_of_num d)
                                         (real_of_num 0)))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_add
                                          (real_mul (real_of_num a)
                                          (real_of_num y))
                                         (real_add
                                          (real_mul (real_of_num b)
                                          (real_of_num x))
                                         (real_sub
                                          (real_mul (real_of_num c)
                                          (real_of_num 0))
                                         (real_mul (real_of_num d)
                                         (real_of_num 1)))))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_add
                                          (real_sub
                                           (real_mul (real_of_num a)
                                           (real_of_num 1))
                                          (real_mul (real_of_num b)
                                          (real_of_num 0)))
                                         (real_add
                                          (real_mul (real_of_num c)
                                          (real_of_num x))
                                         (real_mul (real_of_num d)
                                         (real_of_num y))))
                                        2)
                                       (real_pow
                                        (real_add
                                         (real_mul (real_of_num a)
                                         (real_of_num 0))
                                        (real_add
                                         (real_sub
                                          (real_mul (real_of_num b)
                                          (real_of_num 1))
                                         (real_mul (real_of_num c)
                                         (real_of_num y)))
                                        (real_mul (real_of_num d)
                                        (real_of_num x))))
                                       2))))
                                       (real_inv
                                       (real_pow
                                        (real_add
                                         (real_pow (real_of_num a) 2)
                                        (real_add
                                         (real_pow (real_of_num b) 2)
                                        (real_add
                                         (real_pow (real_of_num c) 2)
                                        (real_pow (real_of_num d) 2))))
                                       2))) [76]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC
  (SYM
     (ASSUME
        (parse_term
           "(real_of_num:num->real)(q:num) =\n(real_add:real->real->real)\n((real_pow:real->num->real) ((real_of_num:num->real)(a:num)) 2)\n((real_add:real->real->real)\n ((real_pow:real->num->real) ((real_of_num:num->real)(b:num)) 2)\n((real_add:real->real->real)\n ((real_pow:real->num->real) ((real_of_num:num->real)(c:num)) 2)\n((real_pow:real->num->real) ((real_of_num:num->real)(d:num)) 2)))")))),27,26,25,33,32,31,46,49,59,75;
                              ?q'.
                                  ~(q' = 0) /\
                                  (?w x' y' z.
                                       real_add
                                       (real_pow
                                        (real_div (real_of_num w)
                                        (real_of_num q'))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num x')
                                         (real_of_num q'))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num y')
                                         (real_of_num q'))
                                        2)
                                       (real_pow
                                        (real_div (real_of_num z)
                                        (real_of_num q'))
                                       2))) =
                                       real_mul
                                       (real_add
                                        (real_pow (real_of_num a) 2)
                                       (real_add
                                        (real_pow (real_of_num b) 2)
                                       (real_add
                                        (real_pow (real_of_num c) 2)
                                       (real_pow (real_of_num d) 2))))
                                       (real_div
                                        (real_add
                                         (real_pow (real_of_num x) 2)
                                        (real_add
                                         (real_pow (real_of_num y) 2)
                                        (real_add
                                         (real_pow (real_of_num 1) 2)
                                        (real_pow (real_of_num 0) 2))))
                                       (real_pow
                                        (real_add
                                         (real_pow (real_of_num a) 2)
                                        (real_add
                                         (real_pow (real_of_num b) 2)
                                        (real_add
                                         (real_pow (real_of_num c) 2)
                                        (real_pow (real_of_num d) 2))))
                                       2))) [77]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_ASSOC; LAGRANGE_IDENTITY]),27,26,25,33,32,31,46,49,59,76;
                              ?q'.
                                  ~(q' = 0) /\
                                  (?w x' y' z.
                                       real_add
                                       (real_pow
                                        (real_div (real_of_num w)
                                        (real_of_num q'))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num x')
                                         (real_of_num q'))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num y')
                                         (real_of_num q'))
                                        2)
                                       (real_pow
                                        (real_div (real_of_num z)
                                        (real_of_num q'))
                                       2))) =
                                       real_mul
                                       (real_add
                                        (real_pow (real_of_num a) 2)
                                       (real_add
                                        (real_pow (real_of_num b) 2)
                                       (real_add
                                        (real_pow (real_of_num c) 2)
                                       (real_pow (real_of_num d) 2))))
                                       (real_div
                                        (real_of_num (x EXP 2 +
                                                      y EXP 2 +
                                                      1 EXP 2 +
                                                      0 EXP 2))
                                       (real_pow
                                        (real_add
                                         (real_pow (real_of_num a) 2)
                                        (real_add
                                         (real_pow (real_of_num b) 2)
                                        (real_add
                                         (real_pow (real_of_num c) 2)
                                        (real_pow (real_of_num d) 2))))
                                       2))) [78]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_POW]),27,26,25,33,32,31,46,49,59,77;
                              ?q'.
                                  ~(q' = 0) /\
                                  (?w x y z.
                                       real_add
                                       (real_pow
                                        (real_div (real_of_num w)
                                        (real_of_num q'))
                                       2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num x)
                                         (real_of_num q'))
                                        2)
                                       (real_add
                                        (real_pow
                                         (real_div (real_of_num y)
                                         (real_of_num q'))
                                        2)
                                       (real_pow
                                        (real_div (real_of_num z)
                                        (real_of_num q'))
                                       2))) =
                                       real_mul (real_of_num q)
                                       (real_div (real_of_num (q * p))
                                       (real_pow (real_of_num q) 2))) [79]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),27,26,25,33,32,31,46,49,59,78;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&p = &q * &(q * p) / &q pow 2") SUBST1_TAC),27,26,25,33,32,31,46,49,59,63,79;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(q = 0)") ASSUME_TAC),27,26,25,33,32,31,46,49,57,58;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),27,26,25,33,32,31,46,48;
                        !w x y z.
                            (real_of_num q) =
                            real_add (real_pow (real_of_num w) 2)
                            (real_add (real_pow (real_of_num x) 2)
                            (real_add (real_pow (real_of_num y) 2)
                            (real_pow (real_of_num z) 2)))
                            ==> (?q.
                                     ~(q = 0) /\
                                     (?w x y z.
                                          real_add
                                          (real_pow
                                           (real_div (real_of_num w)
                                           (real_of_num q))
                                          2)
                                          (real_add
                                           (real_pow
                                            (real_div (real_of_num x)
                                            (real_of_num q))
                                           2)
                                          (real_add
                                           (real_pow
                                            (real_div (real_of_num y)
                                            (real_of_num q))
                                           2)
                                          (real_pow
                                           (real_div (real_of_num z)
                                           (real_of_num q))
                                          2))) =
                                          (real_of_num p))) [80] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a:num";
  parse_term "b:num";
  parse_term "c:num";
  parse_term "d:num"]),27,26,25,33,32,31,46,47;
                        (q < p
                         ==> (?w x y z.
                                  (real_of_num q) =
                                  real_add (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x) 2)
                                  (real_add
                                   (real_pow (real_of_num y) 2)
                                  (real_pow (real_of_num z) 2)))))
                        ==> (?q.
                                 ~(q = 0) /\
                                 (?w x y z.
                                      real_add
                                      (real_pow
                                       (real_div (real_of_num w)
                                       (real_of_num q))
                                      2)
                                      (real_add
                                       (real_pow
                                        (real_div (real_of_num x)
                                        (real_of_num q))
                                       2)
                                      (real_add
                                       (real_pow
                                        (real_div (real_of_num y)
                                        (real_of_num q))
                                       2)
                                      (real_pow
                                       (real_div (real_of_num z)
                                       (real_of_num q))
                                      2))) =
                                      (real_of_num p))) [81]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),27,26,25,33,32,31,46,80;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "q:num")))),28,27,26,25,33,32,31,46,81;
                      q < p /\ ~(p = 0)
                      ==> (?q.
                               ~(q = 0) /\
                               (?w x y z.
                                    real_add
                                    (real_pow
                                     (real_div (real_of_num w)
                                     (real_of_num q))
                                    2)
                                    (real_add
                                     (real_pow
                                      (real_div (real_of_num x)
                                      (real_of_num q))
                                     2)
                                    (real_add
                                     (real_pow
                                      (real_div (real_of_num y)
                                      (real_of_num q))
                                     2)
                                    (real_pow
                                     (real_div (real_of_num z)
                                     (real_of_num q))
                                    2))) =
                                    (real_of_num p))) [82]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),28,27,26,25,33,32,31,45;
                      q * p < p EXP 2
                      ==> (?q.
                               ~(q = 0) /\
                               (?w x y z.
                                    real_add
                                    (real_pow
                                     (real_div (real_of_num w)
                                     (real_of_num q))
                                    2)
                                    (real_add
                                     (real_pow
                                      (real_div (real_of_num x)
                                      (real_of_num q))
                                     2)
                                    (real_add
                                     (real_pow
                                      (real_div (real_of_num y)
                                      (real_of_num q))
                                     2)
                                    (real_pow
                                     (real_div (real_of_num z)
                                     (real_of_num q))
                                    2))) =
                                    (real_of_num p))) [83]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_2; LT_MULT_RCANCEL]),28,27,26,25,33,32,31,82;
                      ?q.
                          ~(q = 0) /\
                          (?w x y z.
                               real_add
                               (real_pow
                                (real_div (real_of_num w)
                                (real_of_num q))
                               2)
                               (real_add
                                (real_pow
                                 (real_div (real_of_num x)
                                 (real_of_num q))
                                2)
                               (real_add
                                (real_pow
                                 (real_div (real_of_num y)
                                 (real_of_num q))
                                2)
                               (real_pow
                                (real_div (real_of_num z)
                                (real_of_num q))
                               2))) =
                               (real_of_num p)) [84]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "q * p < p EXP 2") MP_TAC),28,27,26,25,33,32,31,44,83;
                      ?w x y z.
                          real_add (real_pow (real_of_num w) 2)
                          (real_add (real_pow (real_of_num x) 2)
                          (real_add (real_pow (real_of_num y) 2)
                          (real_pow (real_of_num z) 2))) =
                          (real_of_num p) [85]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC AUBREY_THM_4),28,27,26,25,33,32,31,84;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV SYM_CONV)),28,27,26,25,33,32,31,85;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),28,27,26,25,30;
                  !n x y.
                      2 * x <= p /\
                      2 * y <= p /\
                      n * p = x EXP 2 + y EXP 2 + 1 EXP 2 + 0 EXP 2
                      ==> (?w x y z.
                               (real_of_num p) =
                               real_add (real_pow (real_of_num w) 2)
                               (real_add (real_pow (real_of_num x) 2)
                               (real_add (real_pow (real_of_num y) 2)
                               (real_pow (real_of_num z) 2)))) [86]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "q:num"; parse_term "x:num"; parse_term "y:num"]),28,27,26,25,29;
                  (?n x y.
                       2 * x <= p /\
                       2 * y <= p /\
                       n * p = x EXP 2 + y EXP 2 + 1 EXP 2 + 0 EXP 2)
                  ==> (?w x y z.
                           (real_of_num p) =
                           real_add (real_pow (real_of_num w) 2)
                           (real_add (real_pow (real_of_num x) 2)
                           (real_add (real_pow (real_of_num y) 2)
                           (real_pow (real_of_num z) 2)))) [87]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),28,27,26,25,86;
                  (!a.
                       ?n x y.
                           2 * x <= p /\
                           2 * y <= p /\
                           n * p = x EXP 2 + y EXP 2 + a)
                  ==> (?w x y z.
                           (real_of_num p) =
                           real_add (real_pow (real_of_num w) 2)
                           (real_add (real_pow (real_of_num x) 2)
                           (real_add (real_pow (real_of_num y) 2)
                           (real_pow (real_of_num z) 2)))) [88]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "1 EXP 2 + 0 EXP 2")))),28,27,26,25,87;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP LAGRANGE_LEMMA))),28,27,26,25,88;
                n = p
                ==> (?w x y z.
                         (real_of_num n) =
                         real_add (real_pow (real_of_num w) 2)
                         (real_add (real_pow (real_of_num x) 2)
                         (real_add (real_pow (real_of_num y) 2)
                         (real_pow (real_of_num z) 2)))) [89]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),4,10,17,20,24;
                n = p * 1
                ==> (?w x y z.
                         (real_of_num n) =
                         real_add (real_pow (real_of_num w) 2)
                         (real_add (real_pow (real_of_num x) 2)
                         (real_add (real_pow (real_of_num y) 2)
                         (real_pow (real_of_num z) 2)))) [90]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES]),4,10,17,20,89;
                m = 1
                ==> n = p * m
                ==> (?w x y z.
                         (real_of_num n) =
                         real_add (real_pow (real_of_num w) 2)
                         (real_add (real_pow (real_of_num x) 2)
                         (real_add (real_pow (real_of_num y) 2)
                         (real_pow (real_of_num z) 2)))) [91]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),4,10,17,20,90;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "m = 1")),4,10,17,20,23,91;
              ~(m = 1)
              ==> n = p * m
              ==> (?w x y z.
                       (real_of_num n) =
                       real_add (real_pow (real_of_num w) 2)
                       (real_add (real_pow (real_of_num x) 2)
                       (real_add (real_pow (real_of_num y) 2)
                       (real_pow (real_of_num z) 2)))) [92]
              proof
                assume ~(m = 1) [93];
                ~(m = 1)
                ==> prime p
                ==> ~(p * m = 1)
                ==> ~(p * m = 0)
                ==> (!m'.
                         m' < p * m
                         ==> (?w x y z.
                                  (real_of_num m') =
                                  real_add (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x) 2)
                                  (real_add
                                   (real_pow (real_of_num y) 2)
                                  (real_pow (real_of_num z) 2)))))
                ==> (?w x y z.
                         (real_of_num (p * m)) =
                         real_add (real_pow (real_of_num w) 2)
                         (real_add (real_pow (real_of_num x) 2)
                         (real_add (real_pow (real_of_num y) 2)
                         (real_pow (real_of_num z) 2)))) [94]
                proof
                  assume ~(m = 1) [95];
                  assume prime p [96];
                  assume ~(p * m = 1) [97];
                  assume ~(p * m = 0) [98];
                  assume !m'.
                             m' < p * m
                             ==> (?w x y z.
                                      (real_of_num m') =
                                      real_add
                                      (real_pow (real_of_num w) 2)
                                      (real_add
                                       (real_pow (real_of_num x) 2)
                                      (real_add
                                       (real_pow (real_of_num y) 2)
                                      (real_pow (real_of_num z) 2)))) [99];
                  p = 0
                  ==> ~(p = 0 \/ m = 0)
                  ==> (1 < p /\ ~(m = 0)
                       ==> (?w x y z.
                                (real_of_num m) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (~(p = 0) /\ 1 < m
                       ==> (?w x y z.
                                (real_of_num p) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (?w x y z.
                           (real_of_num (p * m)) =
                           real_add (real_pow (real_of_num w) 2)
                           (real_add (real_pow (real_of_num x) 2)
                           (real_add (real_pow (real_of_num y) 2)
                           (real_pow (real_of_num z) 2)))) [100]
                  proof
                    assume p = 0 [101];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),97,96,95,101;
                  ~(p = 0)
                  ==> ~(p = 0 \/ m = 0)
                  ==> (1 < p /\ ~(m = 0)
                       ==> (?w x y z.
                                (real_of_num m) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (~(p = 0) /\ 1 < m
                       ==> (?w x y z.
                                (real_of_num p) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (?w x y z.
                           (real_of_num (p * m)) =
                           real_add (real_pow (real_of_num w) 2)
                           (real_add (real_pow (real_of_num x) 2)
                           (real_add (real_pow (real_of_num y) 2)
                           (real_pow (real_of_num z) 2)))) [102]
                  proof
                    assume ~(p = 0) [103];
                    m = 0
                    ==> ~(m = 0)
                    ==> (1 < p /\ ~(m = 0)
                         ==> (?w x y z.
                                  (real_of_num m) =
                                  real_add (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x) 2)
                                  (real_add
                                   (real_pow (real_of_num y) 2)
                                  (real_pow (real_of_num z) 2)))))
                    ==> (1 < m
                         ==> (?w x y z.
                                  (real_of_num p) =
                                  real_add (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x) 2)
                                  (real_add
                                   (real_pow (real_of_num y) 2)
                                  (real_pow (real_of_num z) 2)))))
                    ==> (?w x y z.
                             (real_of_num (p * m)) =
                             real_add (real_pow (real_of_num w) 2)
                             (real_add (real_pow (real_of_num x) 2)
                             (real_add (real_pow (real_of_num y) 2)
                             (real_pow (real_of_num z) 2)))) [104]
                    proof
                      assume m = 0 [105];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),97,96,95,103,105;
                    ~(m = 0)
                    ==> ~(m = 0)
                    ==> (1 < p /\ ~(m = 0)
                         ==> (?w x y z.
                                  (real_of_num m) =
                                  real_add (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x) 2)
                                  (real_add
                                   (real_pow (real_of_num y) 2)
                                  (real_pow (real_of_num z) 2)))))
                    ==> (1 < m
                         ==> (?w x y z.
                                  (real_of_num p) =
                                  real_add (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x) 2)
                                  (real_add
                                   (real_pow (real_of_num y) 2)
                                  (real_pow (real_of_num z) 2)))))
                    ==> (?w x y z.
                             (real_of_num (p * m)) =
                             real_add (real_pow (real_of_num w) 2)
                             (real_add (real_pow (real_of_num x) 2)
                             (real_add (real_pow (real_of_num y) 2)
                             (real_pow (real_of_num z) 2)))) [106]
                    proof
                      assume ~(m = 0) [107];
                      ~(p = 1) [108]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),97,96,95,103,107;
                      ~(p = 1)
                      ==> (1 < p
                           ==> (?w x y z.
                                    (real_of_num m) =
                                    real_add
                                    (real_pow (real_of_num w) 2)
                                    (real_add
                                     (real_pow (real_of_num x) 2)
                                    (real_add
                                     (real_pow (real_of_num y) 2)
                                    (real_pow (real_of_num z) 2)))))
                      ==> (1 < m
                           ==> (?w x y z.
                                    (real_of_num p) =
                                    real_add
                                    (real_pow (real_of_num w) 2)
                                    (real_add
                                     (real_pow (real_of_num x) 2)
                                    (real_add
                                     (real_pow (real_of_num y) 2)
                                    (real_pow (real_of_num z) 2)))))
                      ==> (?w x y z.
                               (real_of_num (p * m)) =
                               real_add (real_pow (real_of_num w) 2)
                               (real_add (real_pow (real_of_num x) 2)
                               (real_add (real_pow (real_of_num y) 2)
                               (real_pow (real_of_num z) 2)))) [109]
                      proof
                        assume ~(p = 1) [110];
                        !w1 x1 y1 z1.
                            (real_of_num m) =
                            real_add (real_pow (real_of_num w1) 2)
                            (real_add (real_pow (real_of_num x1) 2)
                            (real_add (real_pow (real_of_num y1) 2)
                            (real_pow (real_of_num z1) 2)))
                            ==> (!w x y z.
                                     (real_of_num p) =
                                     real_add
                                     (real_pow (real_of_num w) 2)
                                     (real_add
                                      (real_pow (real_of_num x) 2)
                                     (real_add
                                      (real_pow (real_of_num y) 2)
                                     (real_pow (real_of_num z) 2)))
                                     ==> (?w x y z.
                                              (real_of_num (p * m)) =
                                              real_add
                                              (real_pow (real_of_num w)
                                              2)
                                              (real_add
                                               (real_pow
                                                (real_of_num x)
                                               2)
                                              (real_add
                                               (real_pow
                                                (real_of_num y)
                                               2)
                                              (real_pow (real_of_num z)
                                              2))))) [111]
                        proof
                          let w1 x1 y1 z1 be num;
                          (real_of_num m) =
                          real_add (real_pow (real_of_num w1) 2)
                          (real_add (real_pow (real_of_num x1) 2)
                          (real_add (real_pow (real_of_num y1) 2)
                          (real_pow (real_of_num z1) 2)))
                          ==> (!w x y z.
                                   (real_of_num p) =
                                   real_add
                                   (real_pow (real_of_num w) 2)
                                   (real_add
                                    (real_pow (real_of_num x) 2)
                                   (real_add
                                    (real_pow (real_of_num y) 2)
                                   (real_pow (real_of_num z) 2)))
                                   ==> (?w x y z.
                                            (real_of_num (p * m)) =
                                            real_add
                                            (real_pow (real_of_num w)
                                            2)
                                            (real_add
                                             (real_pow (real_of_num x)
                                             2)
                                            (real_add
                                             (real_pow (real_of_num y)
                                             2)
                                            (real_pow (real_of_num z)
                                            2))))) [112]
                          proof
                            assume (real_of_num m) =
                                   real_add
                                   (real_pow (real_of_num w1) 2)
                                   (real_add
                                    (real_pow (real_of_num x1) 2)
                                   (real_add
                                    (real_pow (real_of_num y1) 2)
                                   (real_pow (real_of_num z1) 2))) [113];
                            !w2 x2 y2 z2.
                                (real_of_num p) =
                                real_add (real_pow (real_of_num w2) 2)
                                (real_add (real_pow (real_of_num x2) 2)
                                (real_add (real_pow (real_of_num y2) 2)
                                (real_pow (real_of_num z2) 2)))
                                ==> (?w x y z.
                                         (real_of_num (p * m)) =
                                         real_add
                                         (real_pow (real_of_num w) 2)
                                         (real_add
                                          (real_pow (real_of_num x) 2)
                                         (real_add
                                          (real_pow (real_of_num y) 2)
                                         (real_pow (real_of_num z) 2)))) [114]
                            proof
                              let w2 x2 y2 z2 be num;
                              (real_of_num p) =
                              real_add (real_pow (real_of_num w2) 2)
                              (real_add (real_pow (real_of_num x2) 2)
                              (real_add (real_pow (real_of_num y2) 2)
                              (real_pow (real_of_num z2) 2)))
                              ==> (?w x y z.
                                       (real_of_num (p * m)) =
                                       real_add
                                       (real_pow (real_of_num w) 2)
                                       (real_add
                                        (real_pow (real_of_num x) 2)
                                       (real_add
                                        (real_pow (real_of_num y) 2)
                                       (real_pow (real_of_num z) 2)))) [115]
                              proof
                                assume (real_of_num p) =
                                       real_add
                                       (real_pow (real_of_num w2) 2)
                                       (real_add
                                        (real_pow (real_of_num x2) 2)
                                       (real_add
                                        (real_pow (real_of_num y2) 2)
                                       (real_pow (real_of_num z2) 2))) [116];
                                (?w.
                                     real_abs
                                     (real_sub
                                      (real_sub
                                       (real_sub
                                        (real_of_num (w2 * w1))
                                       (real_of_num (x2 * x1)))
                                      (real_of_num (y2 * y1)))
                                     (real_of_num (z2 * z1))) =
                                     (real_of_num w)) /\
                                (?x.
                                     real_abs
                                     (real_add (real_of_num (w2 * x1))
                                     (real_add (real_of_num (x2 * w1))
                                     (real_sub (real_of_num (y2 * z1))
                                     (real_of_num (z2 * y1))))) =
                                     (real_of_num x)) /\
                                (?y.
                                     real_abs
                                     (real_add
                                      (real_sub (real_of_num (w2 * y1))
                                      (real_of_num (x2 * z1)))
                                     (real_add (real_of_num (y2 * w1))
                                     (real_of_num (z2 * x1)))) =
                                     (real_of_num y)) /\
                                (?z.
                                     real_abs
                                     (real_add (real_of_num (w2 * z1))
                                     (real_add
                                      (real_sub (real_of_num (x2 * y1))
                                      (real_of_num (y2 * x1)))
                                     (real_of_num (z2 * w1)))) =
                                     (real_of_num z)) [117]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [REAL_INTEGER_CLOSURES]),97,96,95,103,107,110,113,116;
                                (?w.
                                     real_abs
                                     (real_sub
                                      (real_sub
                                       (real_sub
                                        (real_mul (real_of_num w2)
                                        (real_of_num w1))
                                       (real_mul (real_of_num x2)
                                       (real_of_num x1)))
                                      (real_mul (real_of_num y2)
                                      (real_of_num y1)))
                                     (real_mul (real_of_num z2)
                                     (real_of_num z1))) =
                                     (real_of_num w)) /\
                                (?x.
                                     real_abs
                                     (real_add
                                      (real_mul (real_of_num w2)
                                      (real_of_num x1))
                                     (real_add
                                      (real_mul (real_of_num x2)
                                      (real_of_num w1))
                                     (real_sub
                                      (real_mul (real_of_num y2)
                                      (real_of_num z1))
                                     (real_mul (real_of_num z2)
                                     (real_of_num y1))))) =
                                     (real_of_num x)) /\
                                (?y.
                                     real_abs
                                     (real_add
                                      (real_sub
                                       (real_mul (real_of_num w2)
                                       (real_of_num y1))
                                      (real_mul (real_of_num x2)
                                      (real_of_num z1)))
                                     (real_add
                                      (real_mul (real_of_num y2)
                                      (real_of_num w1))
                                     (real_mul (real_of_num z2)
                                     (real_of_num x1)))) =
                                     (real_of_num y)) /\
                                (?z.
                                     real_abs
                                     (real_add
                                      (real_mul (real_of_num w2)
                                      (real_of_num z1))
                                     (real_add
                                      (real_sub
                                       (real_mul (real_of_num x2)
                                       (real_of_num y1))
                                      (real_mul (real_of_num y2)
                                      (real_of_num x1)))
                                     (real_mul (real_of_num z2)
                                     (real_of_num w1)))) =
                                     (real_of_num z)) [118]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_MUL]),97,96,95,103,107,110,113,116,117;
                                ?w x y z.
                                    real_add
                                    (real_pow
                                     (real_sub
                                      (real_sub
                                       (real_sub
                                        (real_mul (real_of_num w2)
                                        (real_of_num w1))
                                       (real_mul (real_of_num x2)
                                       (real_of_num x1)))
                                      (real_mul (real_of_num y2)
                                      (real_of_num y1)))
                                     (real_mul (real_of_num z2)
                                     (real_of_num z1)))
                                    2)
                                    (real_add
                                     (real_pow
                                      (real_add
                                       (real_mul (real_of_num w2)
                                       (real_of_num x1))
                                      (real_add
                                       (real_mul (real_of_num x2)
                                       (real_of_num w1))
                                      (real_sub
                                       (real_mul (real_of_num y2)
                                       (real_of_num z1))
                                      (real_mul (real_of_num z2)
                                      (real_of_num y1)))))
                                     2)
                                    (real_add
                                     (real_pow
                                      (real_add
                                       (real_sub
                                        (real_mul (real_of_num w2)
                                        (real_of_num y1))
                                       (real_mul (real_of_num x2)
                                       (real_of_num z1)))
                                      (real_add
                                       (real_mul (real_of_num y2)
                                       (real_of_num w1))
                                      (real_mul (real_of_num z2)
                                      (real_of_num x1))))
                                     2)
                                    (real_pow
                                     (real_add
                                      (real_mul (real_of_num w2)
                                      (real_of_num z1))
                                     (real_add
                                      (real_sub
                                       (real_mul (real_of_num x2)
                                       (real_of_num y1))
                                      (real_mul (real_of_num y2)
                                      (real_of_num x1)))
                                     (real_mul (real_of_num z2)
                                     (real_of_num w1))))
                                    2))) =
                                    real_add
                                    (real_pow (real_of_num w) 2)
                                    (real_add
                                     (real_pow (real_of_num x) 2)
                                    (real_add
                                     (real_pow (real_of_num y) 2)
                                    (real_pow (real_of_num z) 2))) [119]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(?(a:num). (real_abs:real->real) (w:real) = (real_of_num:num->real)(a:num)) /\\\\\\n(?(b:num). (real_abs:real->real) (x:real) = (real_of_num:num->real)(b:num)) /\\\\\\n(?(c:num). (real_abs:real->real) (y:real) = (real_of_num:num->real)(c:num)) /\\\\\\n(?(d:num). (real_abs:real->real) (z:real) = (real_of_num:num->real)(d:num))\\n==> (?(a:num) (b:num) (c:num) (d:num).\\n         (real_add:real->real->real) ((real_pow:real->num->real) (w:real) 2)\\n         ((real_add:real->real->real) ((real_pow:real->num->real) (x:real) 2)\\n         ((real_add:real->real->real) ((real_pow:real->num->real) (y:real) 2)\\n         ((real_pow:real->num->real) (z:real) 2))) =\\n         (real_add:real->real->real)\\n         ((real_pow:real->num->real) ((real_of_num:num->real)(a:num)) 2)\\n         ((real_add:real->real->real)\\n          ((real_pow:real->num->real) ((real_of_num:num->real)(b:num)) 2)\\n         ((real_add:real->real->real)\\n          ((real_pow:real->num->real) ((real_of_num:num->real)(c:num)) 2)\\n         ((real_pow:real->num->real) ((real_of_num:num->real)(d:num)) 2))))\"),\n      (then_\n         (then_\n            (then_ (then_ STRIP_TAC (ONCE_REWRITE_TAC [GSYM REAL_POW2_ABS]))\n               (ASM_REWRITE_TAC [])) (REWRITE_TAC [REAL_ABS_NUM]))\n         (MESON_TAC []))) in\nMATCH_MP_TAC lemma"),97,96,95,103,107,110,113,116,118;
                                ?w x y z.
                                    real_mul
                                    (real_add
                                     (real_pow (real_of_num w2) 2)
                                    (real_add
                                     (real_pow (real_of_num x2) 2)
                                    (real_add
                                     (real_pow (real_of_num y2) 2)
                                    (real_pow (real_of_num z2) 2))))
                                    (real_add
                                     (real_pow (real_of_num w1) 2)
                                    (real_add
                                     (real_pow (real_of_num x1) 2)
                                    (real_add
                                     (real_pow (real_of_num y1) 2)
                                    (real_pow (real_of_num z1) 2)))) =
                                    real_add
                                    (real_pow (real_of_num w) 2)
                                    (real_add
                                     (real_pow (real_of_num x) 2)
                                    (real_add
                                     (real_pow (real_of_num y) 2)
                                    (real_pow (real_of_num z) 2))) [120]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LAGRANGE_IDENTITY]),97,96,95,103,107,110,113,116,119;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_OF_NUM_MUL]),97,96,95,103,107,110,113,116,120;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),97,96,95,103,107,110,113,115;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "w2:num";
  parse_term "x2:num";
  parse_term "y2:num";
  parse_term "z2:num"]),97,96,95,103,107,110,113,114;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),97,96,95,103,107,110,112;
                        !w x y z.
                            (real_of_num m) =
                            real_add (real_pow (real_of_num w) 2)
                            (real_add (real_pow (real_of_num x) 2)
                            (real_add (real_pow (real_of_num y) 2)
                            (real_pow (real_of_num z) 2)))
                            ==> (!w x y z.
                                     (real_of_num p) =
                                     real_add
                                     (real_pow (real_of_num w) 2)
                                     (real_add
                                      (real_pow (real_of_num x) 2)
                                     (real_add
                                      (real_pow (real_of_num y) 2)
                                     (real_pow (real_of_num z) 2)))
                                     ==> (?w x y z.
                                              (real_of_num (p * m)) =
                                              real_add
                                              (real_pow (real_of_num w)
                                              2)
                                              (real_add
                                               (real_pow
                                                (real_of_num x)
                                               2)
                                              (real_add
                                               (real_pow
                                                (real_of_num y)
                                               2)
                                              (real_pow (real_of_num z)
                                              2))))) [121] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "w1:num";
  parse_term "x1:num";
  parse_term "y1:num";
  parse_term "z1:num"]),97,96,95,103,107,110,111;
                        (?w x y z.
                             (real_of_num m) =
                             real_add (real_pow (real_of_num w) 2)
                             (real_add (real_pow (real_of_num x) 2)
                             (real_add (real_pow (real_of_num y) 2)
                             (real_pow (real_of_num z) 2))))
                        ==> (?w x y z.
                                 (real_of_num p) =
                                 real_add (real_pow (real_of_num w) 2)
                                 (real_add (real_pow (real_of_num x) 2)
                                 (real_add (real_pow (real_of_num y) 2)
                                 (real_pow (real_of_num z) 2))))
                        ==> (?w x y z.
                                 (real_of_num (p * m)) =
                                 real_add (real_pow (real_of_num w) 2)
                                 (real_add (real_pow (real_of_num x) 2)
                                 (real_add (real_pow (real_of_num y) 2)
                                 (real_pow (real_of_num z) 2)))) [122]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),97,96,95,103,107,110,121;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "1 < x <=> ~(x = 0) /\\ ~(x = 1)")]),97,96,95,103,107,110,122;
                      (1 < p
                       ==> (?w x y z.
                                (real_of_num m) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                      ==> (1 < m
                           ==> (?w x y z.
                                    (real_of_num p) =
                                    real_add
                                    (real_pow (real_of_num w) 2)
                                    (real_add
                                     (real_pow (real_of_num x) 2)
                                    (real_add
                                     (real_pow (real_of_num y) 2)
                                    (real_pow (real_of_num z) 2)))))
                      ==> (?w x y z.
                               (real_of_num (p * m)) =
                               real_add (real_pow (real_of_num w) 2)
                               (real_add (real_pow (real_of_num x) 2)
                               (real_add (real_pow (real_of_num y) 2)
                               (real_pow (real_of_num z) 2)))) [123]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(p = 1)") ASSUME_TAC),97,96,95,103,107,108,109;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),97,96,95,103,107,123;
                    ~(m = 0)
                    ==> (1 < p /\ ~(m = 0)
                         ==> (?w x y z.
                                  (real_of_num m) =
                                  real_add (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x) 2)
                                  (real_add
                                   (real_pow (real_of_num y) 2)
                                  (real_pow (real_of_num z) 2)))))
                    ==> (1 < m
                         ==> (?w x y z.
                                  (real_of_num p) =
                                  real_add (real_pow (real_of_num w) 2)
                                  (real_add
                                   (real_pow (real_of_num x) 2)
                                  (real_add
                                   (real_pow (real_of_num y) 2)
                                  (real_pow (real_of_num z) 2)))))
                    ==> (?w x y z.
                             (real_of_num (p * m)) =
                             real_add (real_pow (real_of_num w) 2)
                             (real_add (real_pow (real_of_num x) 2)
                             (real_add (real_pow (real_of_num y) 2)
                             (real_pow (real_of_num z) 2)))) [124]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),97,96,95,103,104,106;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),97,96,95,103,124;
                  ~(p = 0 \/ m = 0)
                  ==> (1 < p /\ ~(m = 0)
                       ==> (?w x y z.
                                (real_of_num m) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (~(p = 0) /\ 1 < m
                       ==> (?w x y z.
                                (real_of_num p) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (?w x y z.
                           (real_of_num (p * m)) =
                           real_add (real_pow (real_of_num w) 2)
                           (real_add (real_pow (real_of_num x) 2)
                           (real_add (real_pow (real_of_num y) 2)
                           (real_pow (real_of_num z) 2)))) [125]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 0")),97,96,95,100,102;
                  ~(p * m = 0)
                  ==> (1 < p /\ ~(m = 0)
                       ==> (?w x y z.
                                (real_of_num m) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (~(p = 0) /\ 1 < m
                       ==> (?w x y z.
                                (real_of_num p) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (?w x y z.
                           (real_of_num (p * m)) =
                           real_add (real_pow (real_of_num w) 2)
                           (real_add (real_pow (real_of_num x) 2)
                           (real_add (real_pow (real_of_num y) 2)
                           (real_pow (real_of_num z) 2)))) [126]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MULT_EQ_0]),97,96,95,125;
                  (1 < p /\ ~(m = 0)
                   ==> (?w x y z.
                            (real_of_num m) =
                            real_add (real_pow (real_of_num w) 2)
                            (real_add (real_pow (real_of_num x) 2)
                            (real_add (real_pow (real_of_num y) 2)
                            (real_pow (real_of_num z) 2)))))
                  ==> (~(p = 0) /\ 1 < m
                       ==> (?w x y z.
                                (real_of_num p) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (?w x y z.
                           (real_of_num (p * m)) =
                           real_add (real_pow (real_of_num w) 2)
                           (real_add (real_pow (real_of_num x) 2)
                           (real_add (real_pow (real_of_num y) 2)
                           (real_pow (real_of_num z) 2)))) [127]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(p * m = 0)")),98,97,96,95,126;
                  (1 < p /\ ~(m = 0)
                   ==> (?w x y z.
                            (real_of_num m) =
                            real_add (real_pow (real_of_num w) 2)
                            (real_add (real_pow (real_of_num x) 2)
                            (real_add (real_pow (real_of_num y) 2)
                            (real_pow (real_of_num z) 2)))))
                  ==> (p * 1 < p * m
                       ==> (?w x y z.
                                (real_of_num p) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (?w x y z.
                           (real_of_num (p * m)) =
                           real_add (real_pow (real_of_num w) 2)
                           (real_add (real_pow (real_of_num x) 2)
                           (real_add (real_pow (real_of_num y) 2)
                           (real_pow (real_of_num z) 2)))) [128]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LT_MULT_LCANCEL]),98,97,96,95,127;
                  (1 < p /\ ~(m = 0)
                   ==> (?w x y z.
                            (real_of_num m) =
                            real_add (real_pow (real_of_num w) 2)
                            (real_add (real_pow (real_of_num x) 2)
                            (real_add (real_pow (real_of_num y) 2)
                            (real_pow (real_of_num z) 2)))))
                  ==> (p < p * m
                       ==> (?w x y z.
                                (real_of_num p) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (?w x y z.
                           (real_of_num (p * m)) =
                           real_add (real_pow (real_of_num w) 2)
                           (real_add (real_pow (real_of_num x) 2)
                           (real_add (real_pow (real_of_num y) 2)
                           (real_pow (real_of_num z) 2)))) [129]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "p < p * m <=> p * 1 < p * m")]),98,97,96,95,128;
                  (1 * m < p * m
                   ==> (?w x y z.
                            (real_of_num m) =
                            real_add (real_pow (real_of_num w) 2)
                            (real_add (real_pow (real_of_num x) 2)
                            (real_add (real_pow (real_of_num y) 2)
                            (real_pow (real_of_num z) 2)))))
                  ==> (p < p * m
                       ==> (?w x y z.
                                (real_of_num p) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (?w x y z.
                           (real_of_num (p * m)) =
                           real_add (real_pow (real_of_num w) 2)
                           (real_add (real_pow (real_of_num x) 2)
                           (real_add (real_pow (real_of_num y) 2)
                           (real_pow (real_of_num z) 2)))) [130]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LT_MULT_RCANCEL]),98,97,96,95,129;
                  (m < p * m
                   ==> (?w x y z.
                            (real_of_num m) =
                            real_add (real_pow (real_of_num w) 2)
                            (real_add (real_pow (real_of_num x) 2)
                            (real_add (real_pow (real_of_num y) 2)
                            (real_pow (real_of_num z) 2)))))
                  ==> (p < p * m
                       ==> (?w x y z.
                                (real_of_num p) =
                                real_add (real_pow (real_of_num w) 2)
                                (real_add (real_pow (real_of_num x) 2)
                                (real_add (real_pow (real_of_num y) 2)
                                (real_pow (real_of_num z) 2)))))
                  ==> (?w x y z.
                           (real_of_num (p * m)) =
                           real_add (real_pow (real_of_num w) 2)
                           (real_add (real_pow (real_of_num x) 2)
                           (real_add (real_pow (real_of_num y) 2)
                           (real_pow (real_of_num z) 2)))) [131]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "m < p * m <=> 1 * m < p * m")]),98,97,96,95,130;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "p:num") th))
       (MP_TAC (SPEC (parse_term "m:num") th)))),99,98,97,96,95,131;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),4,10,17,20,93,94;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = 1")),4,10,17,20,22,92;
            (?x. n = p * x)
            ==> (?w x y z.
                     (real_of_num n) =
                     real_add (real_pow (real_of_num w) 2)
                     (real_add (real_pow (real_of_num x) 2)
                     (real_add (real_pow (real_of_num y) 2)
                     (real_pow (real_of_num z) 2)))) [132]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") MP_TAC)),4,10,17,20,21;
            num_divides p n
            ==> (?w x y z.
                     (real_of_num n) =
                     real_add (real_pow (real_of_num w) 2)
                     (real_add (real_pow (real_of_num x) 2)
                     (real_add (real_pow (real_of_num y) 2)
                     (real_pow (real_of_num z) 2)))) [133]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [divides]),4,10,17,20,132;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p divides n")),4,10,17,20,19,133;
          (?p. prime p /\ num_divides p n)
          ==> (?w x y z.
                   (real_of_num n) =
                   real_add (real_pow (real_of_num w) 2)
                   (real_add (real_pow (real_of_num x) 2)
                   (real_add (real_pow (real_of_num y) 2)
                   (real_pow (real_of_num z) 2)))) [134]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),4,10,17,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIME_FACTOR))),4,10,17,134;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 1")),4,10,11,16;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,5,9;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Also prove it for the natural numbers.                                    *)
(* ------------------------------------------------------------------------- *)

let LAGRANGE_NUM = Miz3_inline.prove
 (`!n. ?w x y z. n = w EXP 2 + x EXP 2 + y EXP 2 + z EXP 2`,
  ("@binding:100/four_squares.ml:889:4:LAGRANGE_NUM:0", {miz|!(n:num). (exists w x y z. n = w EXP 2 + x EXP 2 + y EXP 2 + z EXP 2)
proof
  let n be num;
qed by (MP_TAC (SPEC (parse_term "n:num") LAGRANGE_REAL_NUM) THEN REWRITE_TAC [REAL_POS; REAL_OF_NUM_POW; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And for the integers.                                                     *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

let LAGRANGE_INT = Miz3_inline.prove
 (`!a. &0 <= a <=> ?w x y z. a = w pow 2 + x pow 2 + y pow 2 + z pow 2`,
  ("@binding:100/four_squares.ml:900:4:LAGRANGE_INT:0", {miz|!(a:int). (&0 <= a <=> (exists w x y z. a = w pow 2 + x pow 2 + y pow 2 + z pow 2))
proof
  let a be int;
  &0 <= a ==> (exists w x y z. a = w pow 2 + x pow 2 + y pow 2 + z pow 2) [forward]
  proof
    forall a.
        &0 <= a
        ==> (exists w x y z. a = w pow 2 + x pow 2 + y pow 2 + z pow 2) [sufficient]
    proof
      forall n. exists w x y z. &n = w pow 2 + x pow 2 + y pow 2 + z pow 2 [sufficient2]
      proof
        let n be num;
        ((((==>) :bool->bool->bool)
          (((?) :(num->bool)->bool)
           (\(w :num).
            (((?) :(num->bool)->bool)
             (\(x :num).
              (((?) :(num->bool)->bool)
               (\(y :num).
                (((?) :(num->bool)->bool)
                 (\(z :num).
                  ((((=) :real->real->bool)
                    ((real_of_num :num->real) (n :num)))
                   (((real_add :real->real->real)
                     (((real_pow :real->num->real)
                       ((real_of_num :num->real) (w :num)))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((real_add :real->real->real)
                      (((real_pow :real->num->real)
                        ((real_of_num :num->real) (x :num)))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((real_add :real->real->real)
                       (((real_pow :real->num->real)
                         ((real_of_num :num->real) (y :num)))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                      (((real_pow :real->num->real)
                        ((real_of_num :num->real) (z :num)))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))))))
         (((?) :(int->bool)->bool)
          (\(w :int).
           (((?) :(int->bool)->bool)
            (\(x :int).
             (((?) :(int->bool)->bool)
              (\(y :int).
               (((?) :(int->bool)->bool)
                (\(z :int).
                 ((((=) :int->int->bool) ((int_of_num :num->int) (n :num)))
                  (((int_add :int->int->int)
                    (((int_pow :int->num->int) (w :int))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((int_add :int->int->int)
                     (((int_pow :int->num->int) (x :int))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((int_add :int->int->int)
                      (((int_pow :int->num->int) (y :int))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((int_pow :int->num->int) (z :int))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))))))) [sufficient3]
        proof
          (exists w x y z. n = w EXP 2 + x EXP 2 + y EXP 2 + z EXP 2)
          ==> (exists w x y z. &n = w pow 2 + x pow 2 + y pow 2 + z pow 2) [sufficient4] by (SIMP_TAC [GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_POW; GSYM INT_OF_NUM_ADD] THEN MESON_TAC []);
        qed by REWRITE_TAC [REAL_OF_NUM_POW; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ], sufficient4;
      qed by MP_TAC (SPEC (parse_term "n:num") LAGRANGE_REAL_NUM), sufficient3;
    qed by REWRITE_TAC [GSYM INT_FORALL_POS], sufficient2;
  qed by SPEC_TAC ((parse_term "a:int"), (parse_term "a:int")), sufficient;
  (exists w x y z. a = w pow 2 + x pow 2 + y pow 2 + z pow 2) ==> &0 <= a [backward]
  proof
    assume exists w x y z. a = w pow 2 + x pow 2 + y pow 2 + z pow 2 [given];
    consider w x y z such that a = w pow 2 + x pow 2 + y pow 2 + z pow 2 [given_fact] by MESON_TAC, given;
  qed by ASM_SIMP_TAC [INT_LE_SQUARE; INT_LE_ADD; INT_POW_2], given_fact;
qed by EQ_TAC, forward, backward;
|miz}));;

prioritize_num();;

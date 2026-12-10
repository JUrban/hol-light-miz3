(* ========================================================================= *)
(* #88: Formula for the number of derangements: round[n!/e]                  *)
(* ========================================================================= *)

needs "Library/transc.ml";;
needs "Library/calc_real.ml";;
needs "Library/floor.ml";;

let PAIR_BETA_THM = (Miz3_inline.theorem "@binding:100/derangements.ml:9:4:PAIR_BETA_THM:0" {miz|parameter P be ?208844->?208843->?208835;
parameter a be ?208844;
parameter b be ?208843;
(\((x:?208844),(y:?208843)).
     (P:?208844->?208843->?208835) (x:?208844) (y:?208843))
((a:?208844),(b:?208843)) =
(P:?208844->?208843->?208835) (a:?208844) (b:?208843) [1] by MIZ3_HOL_RULE (GEN_BETA_CONV (parse_term "(\\(x,y). P x y) (a,b)"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Domain and range of a relation.                                           *)
(* ------------------------------------------------------------------------- *)

let domain = new_definition
 `domain r = {x | ?y. r(x,y)}`;;

let range = new_definition
 `range r = {y | ?x. r(x,y)}`;;

(* ------------------------------------------------------------------------- *)
(* Relational composition.                                                   *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("%",(26, "right"));;

let compose = new_definition
 `(r % s) (x,y) <=> ?z. r(x,z) /\ s(z,y)`;;

(* ------------------------------------------------------------------------- *)
(* Identity relation on a domain.                                            *)
(* ------------------------------------------------------------------------- *)

let id = new_definition
 `id(s) (x,y) <=> x IN s /\ x = y`;;

(* ------------------------------------------------------------------------- *)
(* Converse relation.                                                        *)
(* ------------------------------------------------------------------------- *)

let converse = new_definition
 `converse(r) (x,y) = r(y,x)`;;

(* ------------------------------------------------------------------------- *)
(* Transposition.                                                            *)
(* ------------------------------------------------------------------------- *)

let swap = new_definition
 `swap(a,b) (x,y) <=> x = a /\ y = b \/ x = b /\ y = a`;;

(* ------------------------------------------------------------------------- *)
(* When a relation "pairs up" two sets bijectively.                          *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("pairsup",(12,"right"));;

let pairsup = new_definition
 `r pairsup (s,t) <=> (r % converse(r) = id(s)) /\ (converse(r) % r = id(t))`;;

(* ------------------------------------------------------------------------- *)
(* Special case of a permutation.                                            *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("permutes",(12,"right"));;

let permutes = new_definition
 `r permutes s <=> r pairsup (s,s)`;;

(* ------------------------------------------------------------------------- *)
(* Even more special case of derangement.                                    *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("deranges",(12,"right"));;

let deranges = new_definition
 `r deranges s <=> r permutes s /\ !x. ~(r(x,x))`;;

(* ------------------------------------------------------------------------- *)
(* Trivial tactic for properties of relations.                               *)
(* ------------------------------------------------------------------------- *)

let REL_TAC =
  POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM; PAIR_BETA_THM;
              permutes; pairsup; domain; range; compose; id; converse; swap;
              deranges; IN_INSERT; IN_DELETE; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  REWRITE_TAC[IN; EMPTY; INSERT; DELETE; UNION; IN_ELIM_THM; PAIR_EQ;
              id; converse; swap] THEN
  REPEAT(STRIP_TAC ORELSE EQ_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  ASM_MESON_TAC[];;

let REL_RULE tm = prove(tm,REL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Some general properties of relations.                                     *)
(* ------------------------------------------------------------------------- *)

let CONVERSE_COMPOSE = Miz3_inline.prove
 (`!r s. converse(r % s) = converse(s) % converse(r)`,
  ("@binding:100/derangements.ml:100:4:CONVERSE_COMPOSE:0", {miz|!(r:?209092#?209091->bool) (s:?209091#?209087->bool). (converse (r % s) = converse s % converse r) by REL_TAC;
|miz}));;

let CONVERSE_CONVERSE = Miz3_inline.prove
 (`!r. converse(converse r) = r`,
  ("@binding:100/derangements.ml:104:4:CONVERSE_CONVERSE:0", {miz|!(r:?209108#?209107->?209109). (converse (converse r) = r) by REL_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More "explicit" definition of pairing and permutation.                    *)
(* ------------------------------------------------------------------------- *)

let PAIRSUP_EXPLICIT = Miz3_inline.prove
 (`!p s t.
        p pairsup (s,t) <=>
        (!x y. p(x,y) ==> x IN s /\ y IN t) /\
        (!x. x IN s ==> ?!y. y IN t /\ p(x,y)) /\
        (!y. y IN t ==> ?!x. x IN s /\ p(x,y))`,
  ("@binding:100/derangements.ml:112:4:PAIRSUP_EXPLICIT:0", {miz|!(p:?209203#?209202->bool) s t. (p pairsup s,t <=>
(forall x y. p (x,y) ==> x IN s /\ y IN t) /\
(forall x. x IN s ==> (existsunique y. y IN t /\ p (x,y))) /\
(forall y. y IN t ==> (existsunique x. x IN s /\ p (x,y)))) by REL_TAC;
|miz}));;

let PERMUTES_EXPLICIT = Miz3_inline.prove
 (`!p s. p permutes s <=>
         (!x y. p(x,y) ==> x IN s /\ y IN s) /\
         (!x. x IN s ==> ?!y. y IN s /\ p(x,y)) /\
         (!y. y IN s ==> ?!x. x IN s /\ p(x,y))`,
  ("@binding:100/derangements.ml:120:4:PERMUTES_EXPLICIT:0", {miz|!(p:?209289#?209289->bool) s. (p permutes s <=>
(forall x y. p (x,y) ==> x IN s /\ y IN s) /\
(forall x. x IN s ==> (existsunique y. y IN s /\ p (x,y))) /\
(forall y. y IN s ==> (existsunique x. x IN s /\ p (x,y)))) by REL_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Other low-level properties.                                               *)
(* ------------------------------------------------------------------------- *)

let PAIRSUP_DOMRAN = Miz3_inline.prove
 (`!p s t. p pairsup (s,t) ==> domain p = s /\ range p = t`,
  ("@binding:100/derangements.ml:131:4:PAIRSUP_DOMRAN:0", {miz|!(p:?209310#?209311->bool) s t. (p pairsup s,t ==> domain p = s /\ range p = t) by REL_TAC;
|miz}));;

let PERMUTES_DOMRAN = Miz3_inline.prove
 (`!p s. p permutes s ==> domain p = s /\ range p = s`,
  ("@binding:100/derangements.ml:135:4:PERMUTES_DOMRAN:0", {miz|!(p:?209343#?209343->bool) s. (p permutes s ==> domain p = s /\ range p = s) by REL_TAC;
|miz}));;

let PAIRSUP_FUNCTIONAL = Miz3_inline.prove
 (`!p s t. p pairsup (s,t) ==> !x y y'. p(x,y) /\ p(x,y') ==> y = y'`,
  ("@binding:100/derangements.ml:139:4:PAIRSUP_FUNCTIONAL:0", {miz|!(p:?209404#?209407->bool) s t. (p pairsup s,t ==> (forall x y y'. p (x,y) /\ p (x,y') ==> y = y')) by REL_TAC;
|miz}));;

let PERMUTES_FUNCTIONAL = Miz3_inline.prove
 (`!p s. p permutes s ==> !x y y'. p(x,y) /\ p(x,y') ==> y = y'`,
  ("@binding:100/derangements.ml:143:4:PERMUTES_FUNCTIONAL:0", {miz|!(p:?209450#?209450->bool) s. (p permutes s ==> (forall x y y'. p (x,y) /\ p (x,y') ==> y = y')) by REL_TAC;
|miz}));;

let PAIRSUP_COFUNCTIONAL = Miz3_inline.prove
 (`!p s t. p pairsup (s,t) ==> !x x' y. p(x,y) /\ p(x',y) ==> x = x'`,
  ("@binding:100/derangements.ml:147:4:PAIRSUP_COFUNCTIONAL:0", {miz|!(p:?209502#?209498->bool) s t. (p pairsup s,t ==> (forall x x' y. p (x,y) /\ p (x',y) ==> x = x')) by REL_TAC;
|miz}));;

let PERMUTES_COFUNCTIONAL = Miz3_inline.prove
 (`!p s. p permutes s ==> !x x' y. p(x,y) /\ p(x',y) ==> x = x'`,
  ("@binding:100/derangements.ml:151:4:PERMUTES_COFUNCTIONAL:0", {miz|!(p:?209545#?209545->bool) s. (p permutes s ==> (forall x x' y. p (x,y) /\ p (x',y) ==> x = x')) by REL_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some more abstract properties.                                            *)
(* ------------------------------------------------------------------------- *)

let PAIRSUP_ID = Miz3_inline.prove
 (`!s. id(s) pairsup (s,s)`,
  ("@binding:100/derangements.ml:159:4:PAIRSUP_ID:0", {miz|!(s:?209558->bool). (id s pairsup s,s) by REL_TAC;
|miz}));;

let PERMUTES_ID = Miz3_inline.prove
 (`!s. id(s) permutes s`,
  ("@binding:100/derangements.ml:163:4:PERMUTES_ID:0", {miz|!(s:?209572->bool). (id s permutes s) by REL_TAC;
|miz}));;

let PAIRSUP_CONVERSE = Miz3_inline.prove
 (`!p s t. p pairsup (s,t) ==> converse(p) pairsup (t,s)`,
  ("@binding:100/derangements.ml:167:4:PAIRSUP_CONVERSE:0", {miz|!(p:?209590#?209591->bool) s t. (p pairsup s,t ==> converse p pairsup t,s) by REL_TAC;
|miz}));;

let PERMUTES_CONVERSE = Miz3_inline.prove
 (`!p s. p permutes s ==> converse(p) permutes s`,
  ("@binding:100/derangements.ml:171:4:PERMUTES_CONVERSE:0", {miz|!(p:?209621#?209621->bool) s. (p permutes s ==> converse p permutes s) by REL_TAC;
|miz}));;

let PAIRSUP_COMPOSE = Miz3_inline.prove
 (`!p p' s t u. p pairsup (s,t) /\ p' pairsup (t,u) ==> (p % p') pairsup (s,u)`,
  ("@binding:100/derangements.ml:175:4:PAIRSUP_COMPOSE:0", {miz|!(p:?209656#?209657->bool) (p':?209657#?209665->bool) s t u. (p pairsup s,t /\ p' pairsup t,u ==> p % p' pairsup s,u) by REL_TAC;
|miz}));;

let PERMUTES_COMPOSE = Miz3_inline.prove
 (`!p p' s. p permutes s /\ p' permutes s ==> (p % p') permutes s`,
  ("@binding:100/derangements.ml:179:4:PERMUTES_COMPOSE:0", {miz|!(p:?209702#?209702->bool) p' s. (p permutes s /\ p' permutes s ==> p % p' permutes s) by REL_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Transpositions are permutations.                                          *)
(* ------------------------------------------------------------------------- *)

let PERMUTES_SWAP = Miz3_inline.prove
 (`swap(a,b) permutes {a,b}`,
  ("@binding:100/derangements.ml:187:4:PERMUTES_SWAP:0", {miz|parameter a b be ?209730;
swap (a,b) permutes {a, b} by REL_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Clausal theorems for cases on first set.                                  *)
(* ------------------------------------------------------------------------- *)

let PAIRSUP_EMPTY = Miz3_inline.prove
 (`p pairsup ({},{}) <=> (p = {})`,
  ("@binding:100/derangements.ml:195:4:PAIRSUP_EMPTY:0", {miz|parameter p be ?209742#?209743->bool;
p pairsup {},{} <=> p = {} by REL_TAC;
|miz}));;

let PAIRSUP_INSERT = Miz3_inline.prove
 (`!x:A s t:B->bool p.
        p pairsup (x INSERT s,t) <=>
          if x IN s then p pairsup (s,t)
          else ?y q. y IN t /\ p = (x,y) INSERT q /\ q pairsup (s,t DELETE y)`,
  ("@binding:100/derangements.ml:199:4:PAIRSUP_INSERT:0", {miz|!(x:A) (s:A->bool) (t:B->bool) (p:A#B->bool).
    ((p:A#B->bool) pairsup (x:A) INSERT (s:A->bool),(t:B->bool)) =
    (if (x:A) IN (s:A->bool)
     then (p:A#B->bool) pairsup (s:A->bool),(t:B->bool)
     else ?(y:B) (q:A#B->bool).
              (y:B) IN (t:B->bool) /\
              (p:A#B->bool) = ((x:A),(y:B)) INSERT (q:A#B->bool) /\
              (q:A#B->bool) pairsup
              (s:A->bool),(t:B->bool) DELETE (y:B)) [1]
proof
  !(p:A#B->bool) (x:A) (s:A->bool) (t:B->bool).
      ((p:A#B->bool) pairsup (x:A) INSERT (s:A->bool),(t:B->bool)) =
      (if (x:A) IN (s:A->bool)
       then (p:A#B->bool) pairsup (s:A->bool),(t:B->bool)
       else ?(y:B) (q:A#B->bool).
                (y:B) IN (t:B->bool) /\
                (p:A#B->bool) = ((x:A),(y:B)) INSERT (q:A#B->bool) /\
                (q:A#B->bool) pairsup
                (s:A->bool),(t:B->bool) DELETE (y:B)) [2]
  proof
    let p be A#B->bool;
    let x be A;
    let s be A->bool;
    let t be B->bool;
    (x:A) IN (s:A->bool)
    ==> ((p:A#B->bool) pairsup (x:A) INSERT (s:A->bool),(t:B->bool)) =
        ((p:A#B->bool) pairsup (s:A->bool),(t:B->bool)) [3]
    proof
      assume (x:A) IN (s:A->bool) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [SET_RULE (parse_term "x IN s ==> x INSERT s = s")]),4;
    ~((x:A) IN (s:A->bool))
    ==> ((p:A#B->bool) pairsup (x:A) INSERT (s:A->bool),(t:B->bool)) =
        (?(y:B) (q:A#B->bool).
             (y:B) IN (t:B->bool) /\
             (p:A#B->bool) = ((x:A),(y:B)) INSERT (q:A#B->bool) /\
             (q:A#B->bool) pairsup (s:A->bool),(t:B->bool) DELETE (y:B)) [5]
    proof
      assume ~((x:A) IN (s:A->bool)) [6];
      (p:A#B->bool) pairsup (x:A) INSERT (s:A->bool),(t:B->bool)
      ==> (?(y:B) (q:A#B->bool).
               (y:B) IN (t:B->bool) /\
               (p:A#B->bool) = ((x:A),(y:B)) INSERT (q:A#B->bool) /\
               (q:A#B->bool) pairsup
               (s:A->bool),(t:B->bool) DELETE (y:B)) [7]
      proof
        assume (p:A#B->bool) pairsup
               (x:A) INSERT (s:A->bool),(t:B->bool) [8];
        (p:A#B->bool) pairsup (x:A) INSERT (s:A->bool),(t:B->bool) /\
        ~((x:A) IN (s:A->bool))
        ==> (?(y:B).
                 (y:B) IN (t:B->bool) /\ (p:A#B->bool) ((x:A),(y:B))) [9]
          from REL_TAC;
        ?(y:B). (y:B) IN (t:B->bool) /\ (p:A#B->bool) ((x:A),(y:B)) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),6,8,9;
        !(y:B).
            (y:B) IN (t:B->bool) /\ (p:A#B->bool) ((x:A),(y:B))
            ==> (?(q:A#B->bool).
                     (y:B) IN (t:B->bool) /\
                     (p:A#B->bool) = ((x:A),(y:B)) INSERT (q:A#B->bool) /\
                     (q:A#B->bool) pairsup
                     (s:A->bool),(t:B->bool) DELETE (y:B)) [11]
        proof
          let y be B;
          (p:A#B->bool) ((x:A),(y:B))
          ==> (y:B) IN (t:B->bool)
          ==> (?(q:A#B->bool).
                   (y:B) IN (t:B->bool) /\
                   (p:A#B->bool) = ((x:A),(y:B)) INSERT (q:A#B->bool) /\
                   (q:A#B->bool) pairsup
                   (s:A->bool),(t:B->bool) DELETE (y:B)) [12]
          proof
            assume (p:A#B->bool) ((x:A),(y:B)) [13];
            assume (y:B) IN (t:B->bool) [14];
            (p:A#B->bool) ((x:A),(y:B)) /\
            (y:B) IN (t:B->bool) /\
            (p:A#B->bool) pairsup (x:A) INSERT (s:A->bool),(t:B->bool) /\
            ~((x:A) IN (s:A->bool))
            ==> (y:B) IN (t:B->bool) /\
                (p:A#B->bool) =
                ((x:A),(y:B)) INSERT
                ((p:A#B->bool) DELETE ((x:A),(y:B))) /\
                (p:A#B->bool) DELETE ((x:A),(y:B)) pairsup
                (s:A->bool),(t:B->bool) DELETE (y:B) [15] from REL_TAC;
            (y:B) IN (t:B->bool) /\
            (p:A#B->bool) =
            ((x:A),(y:B)) INSERT ((p:A#B->bool) DELETE ((x:A),(y:B))) /\
            (p:A#B->bool) DELETE ((x:A),(y:B)) pairsup
            (s:A->bool),(t:B->bool) DELETE (y:B) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),6,8,14,13,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p DELETE (x:A,y:B)")),6,8,14,13,16;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),6,8,12;
        (?(y:B). (y:B) IN (t:B->bool) /\ (p:A#B->bool) ((x:A),(y:B)))
        ==> (?(y:B) (q:A#B->bool).
                 (y:B) IN (t:B->bool) /\
                 (p:A#B->bool) = ((x:A),(y:B)) INSERT (q:A#B->bool) /\
                 (q:A#B->bool) pairsup
                 (s:A->bool),(t:B->bool) DELETE (y:B)) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,8,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?y. y IN t /\\ p(x:A,y:B)") MP_TAC),6,8,10,17;
      !(q:A#B->bool) (y:B).
          (q:A#B->bool) pairsup (s:A->bool),(t:B->bool) DELETE (y:B)
          ==> (p:A#B->bool) = ((x:A),(y:B)) INSERT (q:A#B->bool)
          ==> (y:B) IN (t:B->bool)
          ==> (p:A#B->bool) pairsup
              (x:A) INSERT (s:A->bool),(t:B->bool) [18]
      proof
        let q be A#B->bool;
        let y be B;
        assume (q:A#B->bool) pairsup
               (s:A->bool),(t:B->bool) DELETE (y:B) [19];
        assume (p:A#B->bool) = ((x:A),(y:B)) INSERT (q:A#B->bool) [20];
        assume (y:B) IN (t:B->bool) [21];
        ~((x:A) IN (s:A->bool))
        ==> (y:B) IN (t:B->bool)
        ==> (q:A#B->bool) pairsup (s:A->bool),(t:B->bool) DELETE (y:B)
        ==> ((x:A),(y:B)) INSERT (q:A#B->bool) pairsup
            (x:A) INSERT (s:A->bool),(t:B->bool) [22] from REL_TAC;
        ((x:A),(y:B)) INSERT (q:A#B->bool) pairsup
        (x:A) INSERT (s:A->bool),(t:B->bool) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,21,19,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),6,21,20,19,23;
      (?(y:B) (q:A#B->bool).
           (y:B) IN (t:B->bool) /\
           (p:A#B->bool) = ((x:A),(y:B)) INSERT (q:A#B->bool) /\
           (q:A#B->bool) pairsup (s:A->bool),(t:B->bool) DELETE (y:B))
      ==> (p:A#B->bool) pairsup (x:A) INSERT (s:A->bool),(t:B->bool) [24]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),6,18;
      ((p:A#B->bool) pairsup (x:A) INSERT (s:A->bool),(t:B->bool)) =
      (?(y:B) (q:A#B->bool).
           (y:B) IN (t:B->bool) /\
           (p:A#B->bool) = ((x:A),(y:B)) INSERT (q:A#B->bool) /\
           (q:A#B->bool) pairsup (s:A->bool),(t:B->bool) DELETE (y:B)) [25]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,7,24;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SET_RULE (parse_term "x IN s ==> x INSERT s = s")]),6,25;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Number of pairings and permutations.                                      *)
(* ------------------------------------------------------------------------- *)

let NUMBER_OF_PAIRINGS = Miz3_inline.prove
 (`!n s:A->bool t:B->bool.
        s HAS_SIZE n /\ t HAS_SIZE n
        ==> {p | p pairsup (s,t)} HAS_SIZE (FACT n)`,
  ("@binding:100/derangements.ml:219:4:NUMBER_OF_PAIRINGS:0", {miz|!(n:num) (s:A->bool) (t:B->bool).
    (s:A->bool) HAS_SIZE (n:num) /\ (t:B->bool) HAS_SIZE (n:num)
    ==> {(p:A#B->bool) | (p:A#B->bool) pairsup (s:A->bool),(t:B->bool)} HAS_SIZE
        (FACT:num->num) (n:num) [1]
proof
  !(s:A->bool) (t:B->bool).
      (s:A->bool) HAS_SIZE 0 /\ (t:B->bool) HAS_SIZE 0
      ==> {(p:A#B->bool) | (p:A#B->bool) pairsup
                           (s:A->bool),(t:B->bool)} HAS_SIZE
          (FACT:num->num) 0 [2]
  proof
    let s be A->bool;
    let t be B->bool;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((=) :(A->bool)->(A->bool)->bool) (s :A->bool))
         (EMPTY :A->bool)))
       ((((=) :(B->bool)->(B->bool)->bool) (t :B->bool))
        (EMPTY :B->bool))))
     ((((HAS_SIZE) :((A#B->bool)->bool)->num->bool)
       ((((INSERT) :(A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
         (EMPTY :A#B->bool)) (EMPTY :(A#B->bool)->bool)))
      ((FACT :num->num) ((NUMERAL :num->num) (_0 :num))))) [3]
      by SIMP_TAC [HAS_SIZE; CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; ARITH; FACT];
    (s:A->bool) = {} /\ (t:B->bool) = {}
    ==> {(p:A#B->bool) | (p:A#B->bool) pairsup (s:A->bool),(t:B->bool)} HAS_SIZE
        (FACT:num->num) 0 [4]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [PAIRSUP_EMPTY; SET_RULE (parse_term "{x | x = a} = {a}")]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE_CLAUSES]),4;
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        (((!) :((B->bool)->bool)->bool)
         (\(t :B->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
               (n :num)))
             ((((HAS_SIZE) :(B->bool)->num->bool) (t :B->bool))
              (n :num))))
           ((((HAS_SIZE) :((A#B->bool)->bool)->num->bool)
             ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
              (\(v :A#B->bool).
               (((?) :((A#B->bool)->bool)->bool)
                (\(p :A#B->bool).
                 ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                    (v :A#B->bool))
                   ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                     (p :A#B->bool))
                    ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                      (s :A->bool)) (t :B->bool)))) (p :A#B->bool)))))))
            ((FACT :num->num) (n :num)))))))))
     (((!) :((A->bool)->bool)->bool)
      (\(s :A->bool).
       (((!) :((B->bool)->bool)->bool)
        (\(t :B->bool).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
              ((SUC :num->num) (n :num))))
            ((((HAS_SIZE) :(B->bool)->num->bool) (t :B->bool))
             ((SUC :num->num) (n :num)))))
          ((((HAS_SIZE) :((A#B->bool)->bool)->num->bool)
            ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
             (\(v :A#B->bool).
              (((?) :((A#B->bool)->bool)->bool)
               (\(p :A#B->bool).
                ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                   (v :A#B->bool))
                  ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                    (p :A#B->bool))
                   ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                     (s :A->bool)) (t :B->bool)))) (p :A#B->bool)))))))
           ((FACT :num->num) ((SUC :num->num) (n :num)))))))))))) [5]
  proof
    let n be num;
    assume !(s:A->bool) (t:B->bool).
               (s:A->bool) HAS_SIZE (n:num) /\
               (t:B->bool) HAS_SIZE (n:num)
               ==> {(p:A#B->bool) | (p:A#B->bool) pairsup
                                    (s:A->bool),(t:B->bool)} HAS_SIZE
                   (FACT:num->num) (n:num) [6];
    !(s:A->bool) (t:B->bool).
        (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) /\
        (t:B->bool) HAS_SIZE (SUC:num->num) (n:num)
        ==> {(p:A#B->bool) | (p:A#B->bool) pairsup
                             (s:A->bool),(t:B->bool)} HAS_SIZE
            (FACT:num->num) ((SUC:num->num) (n:num)) [7]
    proof
      let s be A->bool;
      let t be B->bool;
      (!(a:B).
           (a:B) IN (t:B->bool)
           ==> (t:B->bool) DELETE (a:B) HAS_SIZE (n:num))
      ==> ~((t:B->bool) = {})
      ==> (?(a:A) (t:A->bool).
               (t:A->bool) HAS_SIZE (n:num) /\
               ~((a:A) IN (t:A->bool)) /\
               (s:A->bool) = (a:A) INSERT (t:A->bool))
      ==> {(p:A#B->bool) | (p:A#B->bool) pairsup
                           (s:A->bool),(t:B->bool)} HAS_SIZE
          (FACT:num->num) ((SUC:num->num) (n:num)) [8]
      proof
        assume !(a:B).
                   (a:B) IN (t:B->bool)
                   ==> (t:B->bool) DELETE (a:B) HAS_SIZE (n:num) [9];
        assume ~((t:B->bool) = {}) [10];
        !(a:A) (t':A->bool).
            (s:A->bool) = (a:A) INSERT (t':A->bool)
            ==> ~((a:A) IN (t':A->bool))
            ==> (t':A->bool) HAS_SIZE (n:num)
            ==> {(p:A#B->bool) | (p:A#B->bool) pairsup
                                 (s:A->bool),(t:B->bool)} HAS_SIZE
                (FACT:num->num) ((SUC:num->num) (n:num)) [11]
        proof
          let a be A;
          let t' be A->bool;
          assume (s:A->bool) = (a:A) INSERT (t':A->bool) [12];
          assume ~((a:A) IN (t':A->bool)) [13];
          assume (t':A->bool) HAS_SIZE (n:num) [14];
          (t:B->bool) HAS_SIZE (SUC:num->num) (n:num) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [HAS_SIZE_SUC]),6,10,9,14,13;
          !(y:B).
              (y:B) IN (t:B->bool)
              ==> (IMAGE:((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
                  (\(q:A#B->bool). ((a:A),(y:B)) INSERT (q:A#B->bool))
                  {(q:A#B->bool) | (q:A#B->bool) pairsup
                                   (t':A->bool),
                                   (t:B->bool) DELETE (y:B)} HAS_SIZE
                  (FACT:num->num) (n:num) [16]
          proof
            let y be B;
            assume (y:B) IN (t:B->bool) [17];
            ((((==>) :bool->bool->bool)
            (((!) :((A->bool)->bool)->bool)
            (\(s :A->bool).
            (((!) :((B->bool)->bool)->bool)
            (\(t :B->bool).
            ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
               (n :num)))
             ((((HAS_SIZE) :(B->bool)->num->bool) (t :B->bool))
              (n :num))))
            ((((HAS_SIZE) :((A#B->bool)->bool)->num->bool)
             ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
              (\(v :A#B->bool).
               (((?) :((A#B->bool)->bool)->bool)
                (\(p :A#B->bool).
                 ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                    (v :A#B->bool))
                   ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                     (p :A#B->bool))
                    ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                      (s :A->bool)) (t :B->bool)))) (p :A#B->bool)))))))
            ((FACT :num->num) (n :num)))))))))
            ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
            ((((=) :(B->bool)->(B->bool)->bool) (t :B->bool))
            (EMPTY :B->bool))))
            ((((==>) :bool->bool->bool)
            (((!) :(B->bool)->bool)
            (\(a :B).
            ((((==>) :bool->bool->bool)
            ((((IN) :B->(B->bool)->bool) (a :B)) (t :B->bool)))
            ((((HAS_SIZE) :(B->bool)->num->bool)
             ((((DELETE) :(B->bool)->B->B->bool) (t :B->bool)) (a :B)))
            (n :num))))))
            ((((==>) :bool->bool->bool)
            ((((HAS_SIZE) :(A->bool)->num->bool) (t' :A->bool)) (n :num)))
            ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
            ((((IN) :A->(A->bool)->bool) (a :A)) (t' :A->bool))))
            ((((==>) :bool->bool->bool)
            ((((IN) :B->(B->bool)->bool) (y :B)) (t :B->bool)))
            (((!) :((A#B->bool)->bool)->bool)
            (\(x :A#B->bool).
            (((!) :((A#B->bool)->bool)->bool)
             (\(y' :A#B->bool).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :(A#B->bool)->((A#B->bool)->bool)->bool)
                    (x :A#B->bool))
                   ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
                    (\(v :A#B->bool).
                     (((?) :((A#B->bool)->bool)->bool)
                      (\(q :A#B->bool).
                       ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                          (v :A#B->bool))
                         ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                           (q :A#B->bool))
                          ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                            (t' :A->bool))
                           ((((DELETE) :(B->bool)->B->B->bool)
                             (t :B->bool)) (y :B))))) (q :A#B->bool))))))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(A#B->bool)->((A#B->bool)->bool)->bool)
                     (y' :A#B->bool))
                    ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
                     (\(v :A#B->bool).
                      (((?) :((A#B->bool)->bool)->bool)
                       (\(q :A#B->bool).
                        ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                           (v :A#B->bool))
                          ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                            (q :A#B->bool))
                           ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                             (t' :A->bool))
                            ((((DELETE) :(B->bool)->B->B->bool)
                              (t :B->bool)) (y :B))))) (q :A#B->bool))))))))
                  ((((=) :(A#B->bool)->(A#B->bool)->bool)
                    ((((INSERT) :A#B->(A#B->bool)->A#B->bool)
                      ((((,) :A->B->A#B) (a :A)) (y :B)))
                     (x :A#B->bool)))
                   ((((INSERT) :A#B->(A#B->bool)->A#B->bool)
                     ((((,) :A->B->A#B) (a :A)) (y :B)))
                    (y' :A#B->bool))))))
               ((((=) :(A#B->bool)->(A#B->bool)->bool) (x :A#B->bool))
                (y' :A#B->bool))))))))))))) [18] from REL_TAC;
            (((!) :((A#B->bool)->bool)->bool)
             (\(x :A#B->bool).
              (((!) :((A#B->bool)->bool)->bool)
               (\(y' :A#B->bool).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(A#B->bool)->((A#B->bool)->bool)->bool)
                      (x :A#B->bool))
                     ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
                      (\(v :A#B->bool).
                       (((?) :((A#B->bool)->bool)->bool)
                        (\(q :A#B->bool).
                         ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                            (v :A#B->bool))
                           ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                             (q :A#B->bool))
                            ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                              (t' :A->bool))
                             ((((DELETE) :(B->bool)->B->B->bool)
                               (t :B->bool)) (y :B))))) (q :A#B->bool))))))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(A#B->bool)->((A#B->bool)->bool)->bool)
                       (y' :A#B->bool))
                      ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
                       (\(v :A#B->bool).
                        (((?) :((A#B->bool)->bool)->bool)
                         (\(q :A#B->bool).
                          ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                             (v :A#B->bool))
                            ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                              (q :A#B->bool))
                             ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                               (t' :A->bool))
                              ((((DELETE) :(B->bool)->B->B->bool)
                                (t :B->bool)) (y :B)))))
                           (q :A#B->bool))))))))
                    ((((=) :(A#B->bool)->(A#B->bool)->bool)
                      ((((INSERT) :A#B->(A#B->bool)->A#B->bool)
                        ((((,) :A->B->A#B) (a :A)) (y :B)))
                       (x :A#B->bool)))
                     ((((INSERT) :A#B->(A#B->bool)->A#B->bool)
                       ((((,) :A->B->A#B) (a :A)) (y :B)))
                      (y' :A#B->bool))))))
                 ((((=) :(A#B->bool)->(A#B->bool)->bool)
                   (x :A#B->bool)) (y' :A#B->bool))))))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,10,9,14,13,17,18;
            ((((/\) :bool->bool->bool)
              (((!) :((A#B->bool)->bool)->bool)
               (\(x :A#B->bool).
                (((!) :((A#B->bool)->bool)->bool)
                 (\(y' :A#B->bool).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(A#B->bool)->((A#B->bool)->bool)->bool)
                        (x :A#B->bool))
                       ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
                        (\(v :A#B->bool).
                         (((?) :((A#B->bool)->bool)->bool)
                          (\(q :A#B->bool).
                           ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                              (v :A#B->bool))
                             ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                               (q :A#B->bool))
                              ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                                (t' :A->bool))
                               ((((DELETE) :(B->bool)->B->B->bool)
                                 (t :B->bool)) (y :B)))))
                            (q :A#B->bool))))))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(A#B->bool)->((A#B->bool)->bool)->bool)
                         (y' :A#B->bool))
                        ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
                         (\(v :A#B->bool).
                          (((?) :((A#B->bool)->bool)->bool)
                           (\(q :A#B->bool).
                            ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                               (v :A#B->bool))
                              ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                                (q :A#B->bool))
                               ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                                 (t' :A->bool))
                                ((((DELETE) :(B->bool)->B->B->bool)
                                  (t :B->bool)) (y :B)))))
                             (q :A#B->bool))))))))
                      ((((=) :(A#B->bool)->(A#B->bool)->bool)
                        ((\(q :A#B->bool).
                          ((((INSERT) :A#B->(A#B->bool)->A#B->bool)
                            ((((,) :A->B->A#B) (a :A)) (y :B)))
                           (q :A#B->bool))) (x :A#B->bool)))
                       ((\(q :A#B->bool).
                         ((((INSERT) :A#B->(A#B->bool)->A#B->bool)
                           ((((,) :A->B->A#B) (a :A)) (y :B)))
                          (q :A#B->bool))) (y' :A#B->bool))))))
                   ((((=) :(A#B->bool)->(A#B->bool)->bool)
                     (x :A#B->bool)) (y' :A#B->bool))))))))
             ((((HAS_SIZE) :((A#B->bool)->bool)->num->bool)
               ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
                (\(v :A#B->bool).
                 (((?) :((A#B->bool)->bool)->bool)
                  (\(q :A#B->bool).
                   ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                      (v :A#B->bool))
                     ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                       (q :A#B->bool))
                      ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                        (t' :A->bool))
                       ((((DELETE) :(B->bool)->B->B->bool)
                         (t :B->bool)) (y :B))))) (q :A#B->bool)))))))
              ((FACT :num->num) (n :num)))) [20]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [])),6,10,9,14,13,17,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),6,10,9,14,13,17,20;
          !(y:B) (y':B).
              ~((y:B) = (y':B))
              ==> (y':B) IN (t:B->bool)
              ==> (y:B) IN (t:B->bool)
              ==> (DISJOINT:((A#B->bool)->bool)->((A#B->bool)->bool)->bool)
                  ((IMAGE:((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
                   (\(q:A#B->bool). ((a:A),(y:B)) INSERT (q:A#B->bool))
                  {(q:A#B->bool) | (q:A#B->bool) pairsup
                                   (t':A->bool),
                                   (t:B->bool) DELETE (y:B)})
                  ((IMAGE:((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
                   (\(q:A#B->bool).
                        ((a:A),(y':B)) INSERT (q:A#B->bool))
                  {(q:A#B->bool) | (q:A#B->bool) pairsup
                                   (t':A->bool),
                                   (t:B->bool) DELETE (y':B)}) [21]
          proof
            let y y' be B;
            assume ~((y:B) = (y':B)) [22];
            assume (y':B) IN (t:B->bool) [23];
            assume (y:B) IN (t:B->bool) [24];
            (!(s:A->bool) (t:B->bool).
                 (s:A->bool) HAS_SIZE (n:num) /\
                 (t:B->bool) HAS_SIZE (n:num)
                 ==> {(p:A#B->bool) | (p:A#B->bool) pairsup
                                      (s:A->bool),(t:B->bool)} HAS_SIZE
                     (FACT:num->num) (n:num))
            ==> ~((t:B->bool) = {})
            ==> (!(a:B).
                     (a:B) IN (t:B->bool)
                     ==> (t:B->bool) DELETE (a:B) HAS_SIZE (n:num))
            ==> (t':A->bool) HAS_SIZE (n:num)
            ==> ~((a:A) IN (t':A->bool))
            ==> (y:B) IN (t:B->bool)
            ==> (y':B) IN (t:B->bool)
            ==> ~((y:B) = (y':B))
            ==> (!(x:A#B->bool).
                     ~((?(x':A#B->bool).
                            (x:A#B->bool) =
                            ((a:A),(y:B)) INSERT (x':A#B->bool) /\
                            (x':A#B->bool) IN
                            {(q:A#B->bool) | (q:A#B->bool) pairsup
                                             (t':A->bool),
                                             (t:B->bool) DELETE (y:B)}) /\
                       (?(x':A#B->bool).
                            (x:A#B->bool) =
                            ((a:A),(y':B)) INSERT (x':A#B->bool) /\
                            (x':A#B->bool) IN
                            {(q:A#B->bool) | (q:A#B->bool) pairsup
                                             (t':A->bool),
                                             (t:B->bool) DELETE (y':B)}))) [25]
              from REL_TAC;
            !(x:A#B->bool).
                ~((?(x':A#B->bool).
                       (x:A#B->bool) =
                       ((a:A),(y:B)) INSERT (x':A#B->bool) /\
                       (x':A#B->bool) IN
                       {(q:A#B->bool) | (q:A#B->bool) pairsup
                                        (t':A->bool),
                                        (t:B->bool) DELETE (y:B)}) /\
                  (?(x':A#B->bool).
                       (x:A#B->bool) =
                       ((a:A),(y':B)) INSERT (x':A#B->bool) /\
                       (x':A#B->bool) IN
                       {(q:A#B->bool) | (q:A#B->bool) pairsup
                                        (t':A->bool),
                                        (t:B->bool) DELETE (y':B)})) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,10,9,14,13,24,23,22,25;
            !(x:A#B->bool).
                ((x:A#B->bool) IN
                 (IMAGE:((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
                 (\(q:A#B->bool). ((a:A),(y:B)) INSERT (q:A#B->bool))
                 {(q:A#B->bool) | (q:A#B->bool) pairsup
                                  (t':A->bool),(t:B->bool) DELETE (y:B)} INTER
                 (IMAGE:((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
                 (\(q:A#B->bool). ((a:A),(y':B)) INSERT (q:A#B->bool))
                 {(q:A#B->bool) | (q:A#B->bool) pairsup
                                  (t':A->bool),
                                  (t:B->bool) DELETE (y':B)}) =
                ((x:A#B->bool) IN {}) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INTER; IN_IMAGE; NOT_IN_EMPTY]),6,10,9,14,13,24,23,22,26;
            (IMAGE:((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
            (\(q:A#B->bool). ((a:A),(y:B)) INSERT (q:A#B->bool))
            {(q:A#B->bool) | (q:A#B->bool) pairsup
                             (t':A->bool),(t:B->bool) DELETE (y:B)} INTER
            (IMAGE:((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
            (\(q:A#B->bool). ((a:A),(y':B)) INSERT (q:A#B->bool))
            {(q:A#B->bool) | (q:A#B->bool) pairsup
                             (t':A->bool),(t:B->bool) DELETE (y':B)} =
            {} [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),6,10,9,14,13,24,23,22,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DISJOINT]),6,10,9,14,13,24,23,22,28;
          !(y:B) (y':B).
              (y:B) IN (t:B->bool) /\
              (y':B) IN (t:B->bool) /\
              ~((y:B) = (y':B))
              ==> (DISJOINT:((A#B->bool)->bool)->((A#B->bool)->bool)->bool)
                  ((IMAGE:((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
                   (\(q:A#B->bool). ((a:A),(y:B)) INSERT (q:A#B->bool))
                  {(q:A#B->bool) | (q:A#B->bool) pairsup
                                   (t':A->bool),
                                   (t:B->bool) DELETE (y:B)})
                  ((IMAGE:((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
                   (\(q:A#B->bool).
                        ((a:A),(y':B)) INSERT (q:A#B->bool))
                  {(q:A#B->bool) | (q:A#B->bool) pairsup
                                   (t':A->bool),
                                   (t:B->bool) DELETE (y':B)}) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,10,9,14,13,21;
          ((((/\) :bool->bool->bool)
            ((((HAS_SIZE) :(B->bool)->num->bool) (t :B->bool))
             ((SUC :num->num) (n :num))))
           ((((/\) :bool->bool->bool)
             (((!) :(B->bool)->bool)
              (\(y :B).
               ((((==>) :bool->bool->bool)
                 ((((IN) :B->(B->bool)->bool) (y :B)) (t :B->bool)))
                ((((HAS_SIZE) :((A#B->bool)->bool)->num->bool)
                  (((IMAGE :((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
                    (\(q :A#B->bool).
                     ((((INSERT) :A#B->(A#B->bool)->A#B->bool)
                       ((((,) :A->B->A#B) (a :A)) (y :B)))
                      (q :A#B->bool))))
                   ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
                    (\(v :A#B->bool).
                     (((?) :((A#B->bool)->bool)->bool)
                      (\(q :A#B->bool).
                       ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                          (v :A#B->bool))
                         ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                           (q :A#B->bool))
                          ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                            (t' :A->bool))
                           ((((DELETE) :(B->bool)->B->B->bool)
                             (t :B->bool)) (y :B))))) (q :A#B->bool))))))))
                 ((FACT :num->num) (n :num)))))))
            (((!) :(B->bool)->bool)
             (\(y :B).
              (((!) :(B->bool)->bool)
               (\(y' :B).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :B->(B->bool)->bool) (y :B)) (t :B->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :B->(B->bool)->bool) (y' :B))
                      (t :B->bool)))
                    (((~) :bool->bool)
                     ((((=) :B->B->bool) (y :B)) (y' :B))))))
                 (((DISJOINT :((A#B->bool)->bool)->((A#B->bool)->bool)->bool)
                   (((IMAGE :((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
                     (\(q :A#B->bool).
                      ((((INSERT) :A#B->(A#B->bool)->A#B->bool)
                        ((((,) :A->B->A#B) (a :A)) (y :B)))
                       (q :A#B->bool))))
                    ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
                     (\(v :A#B->bool).
                      (((?) :((A#B->bool)->bool)->bool)
                       (\(q :A#B->bool).
                        ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                           (v :A#B->bool))
                          ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                            (q :A#B->bool))
                           ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                             (t' :A->bool))
                            ((((DELETE) :(B->bool)->B->B->bool)
                              (t :B->bool)) (y :B))))) (q :A#B->bool))))))))
                  (((IMAGE :((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
                    (\(q :A#B->bool).
                     ((((INSERT) :A#B->(A#B->bool)->A#B->bool)
                       ((((,) :A->B->A#B) (a :A)) (y' :B)))
                      (q :A#B->bool))))
                   ((GSPEC :((A#B->bool)->bool)->(A#B->bool)->bool)
                    (\(v :A#B->bool).
                     (((?) :((A#B->bool)->bool)->bool)
                      (\(q :A#B->bool).
                       ((((SETSPEC :(A#B->bool)->bool->(A#B->bool)->bool)
                          (v :A#B->bool))
                         ((((pairsup) :(A#B->bool)->(A->bool)#(B->bool)->bool)
                           (q :A#B->bool))
                          ((((,) :(A->bool)->(B->bool)->(A->bool)#(B->bool))
                            (t' :A->bool))
                           ((((DELETE) :(B->bool)->B->B->bool)
                             (t :B->bool)) (y' :B))))) (q :A#B->bool))))))))))))))) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),6,10,9,14,13,15,16,29;
          (UNIONS:(((A#B->bool)->bool)->bool)->(A#B->bool)->bool)
          {(IMAGE:((A#B->bool)->A#B->bool)->((A#B->bool)->bool)->(A#B->bool)->bool)
           (\(q:A#B->bool). ((a:A),(y:B)) INSERT (q:A#B->bool))
           {(q:A#B->bool) | (q:A#B->bool) pairsup
                            (t':A->bool),(t:B->bool) DELETE (y:B)} | 
          (y:B) | (y:B) IN (t:B->bool)} HAS_SIZE
          (SUC:num->num) (n:num) * (FACT:num->num) (n:num) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_UNIONS),6,10,9,14,13,30;
          {(p:A#B->bool) | (p:A#B->bool) pairsup
                           (a:A) INSERT (t':A->bool),(t:B->bool)} HAS_SIZE
          (FACT:num->num) ((SUC:num->num) (n:num)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"{p | ?y. y IN t /\\\\ A y p} = UNIONS {{p | A y p} | y IN t} /\\\\\\n     {p | ?q. p = (a,y) INSERT q /\\\\ A y q} =\\n           IMAGE (\\\\q. (a,y) INSERT q) {q | A y q}\"),\n      (then_\n         (then_ (then_ CONJ_TAC (GEN_REWRITE_TAC I [EXTENSION]))\n            (REWRITE_TAC [IN_ELIM_THM; IN_UNIONS; IN_IMAGE])) (SET_TAC []))) in\nASM_REWRITE_TAC [PAIRSUP_INSERT; RIGHT_EXISTS_AND_THM; lemma; FACT]"),6,10,9,14,13,31;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),6,10,9,14,13,12,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),6,10,9,11;
      (?(a:A) (t:A->bool).
           (t:A->bool) HAS_SIZE (n:num) /\
           ~((a:A) IN (t:A->bool)) /\
           (s:A->bool) = (a:A) INSERT (t:A->bool)) /\
      ~((t:B->bool) = {}) /\
      (!(a:B).
           (a:B) IN (t:B->bool)
           ==> (t:B->bool) DELETE (a:B) HAS_SIZE (n:num))
      ==> {(p:A#B->bool) | (p:A#B->bool) pairsup
                           (s:A->bool),(t:B->bool)} HAS_SIZE
          (FACT:num->num) ((SUC:num->num) (n:num)) [33]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),6,8;
      (?(a:A) (t:A->bool).
           (t:A->bool) HAS_SIZE (n:num) /\
           ~((a:A) IN (t:A->bool)) /\
           (s:A->bool) = (a:A) INSERT (t:A->bool)) /\
      (t:B->bool) HAS_SIZE (SUC:num->num) (n:num)
      ==> {(p:A#B->bool) | (p:A#B->bool) pairsup
                           (s:A->bool),(t:B->bool)} HAS_SIZE
          (FACT:num->num) ((SUC:num->num) (n:num)) [34]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [HAS_SIZE_SUC]),6,33;
      (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) /\
      (t:B->bool) HAS_SIZE (SUC:num->num) (n:num)
      ==> {(p:A#B->bool) | (p:A#B->bool) pairsup
                           (s:A->bool),(t:B->bool)} HAS_SIZE
          (FACT:num->num) ((SUC:num->num) (n:num)) [35]
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC (funpow 2 LAND_CONV) [HAS_SIZE_CLAUSES]),6,34;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,35;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),6,7;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,5;
|miz}));;

let NUMBER_OF_PERMUTATIONS = Miz3_inline.prove
 (`!s n. s HAS_SIZE n ==> {p | p permutes s} HAS_SIZE (FACT n)`,
  ("@binding:100/derangements.ml:248:4:NUMBER_OF_PERMUTATIONS:0", {miz|!(s:?210068->bool) n. (s HAS_SIZE n ==> {p | p permutes s} HAS_SIZE FACT n) by SIMP_TAC [permutes; NUMBER_OF_PAIRINGS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Number of derangements (we need to justify this later).                   *)
(* ------------------------------------------------------------------------- *)

let derangements = define
 `(derangements 0 = 1) /\
  (derangements 1 = 0) /\
  (derangements(n + 2) = (n + 1) * (derangements n + derangements(n + 1)))`;;

let DERANGEMENT_INDUCT = Miz3_inline.prove
 (`!P. P 0 /\ P 1 /\ (!n. P n /\ P(n + 1) ==> P(n + 2)) ==> !n. P n`,
  ("@binding:100/derangements.ml:261:4:DERANGEMENT_INDUCT:0", {miz|!P. (P 0 /\ P 1 /\ (forall n. P n /\ P (n + 1) ==> P (n + 2))
==> (forall n. P n))
proof
  let P be num->bool;
  assume P 0 /\ P 1 /\ (forall n. P n /\ P (n + 1) ==> P (n + 2)) [hyp];
  forall n. P n /\ P (n + 1) [sufficient]
  proof
    P 0 /\ P (0 + 1) [base] by ASM_SIMP_TAC [ADD1; GSYM ADD_ASSOC; ARITH], hyp;
    now [step]
      let n be num;
      assume P n /\ P (n + 1) [hyp2];
      thus P (SUC n) /\ P (SUC n + 1) by (ASM_SIMP_TAC [ADD1; GSYM ADD_ASSOC] THEN ASM_SIMP_TAC [ARITH]), hyp, hyp2;
    end;
  qed by INDUCT_TAC, base, step;
qed by SUBGOAL_THEN `!n. P n /\ P(n + 1)` (fun th -> MESON_TAC [th]), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Expanding a derangement.                                                  *)
(* ------------------------------------------------------------------------- *)

let DERANGEMENT_ADD2 = Miz3_inline.prove
 (`!p s x y.
        p deranges s /\ ~(x IN s) /\ ~(y IN s) /\ ~(x = y)
        ==> ((x,y) INSERT (y,x) INSERT p) deranges (x INSERT y INSERT s)`,
  ("@binding:100/derangements.ml:272:4:DERANGEMENT_ADD2:0", {miz|!(p:?210236#?210236->bool) s x y. (p deranges s /\ ~(x IN s) /\ ~(y IN s) /\ ~(x = y)
==> (x,y) INSERT (y,x) INSERT p deranges x INSERT y INSERT s) by REL_TAC;
|miz}));;

let DERANGEMENT_ADD1 = Miz3_inline.prove
 (`!p s y x. p deranges s /\ ~(y IN s) /\ p(x,z)
             ==> ((x,y) INSERT (y,z) INSERT (p DELETE (x,z)))
                 deranges (y INSERT s)`,
  ("@binding:100/derangements.ml:278:4:DERANGEMENT_ADD1:0", {miz|parameter z be ?210298;
!(p:?210298#?210298->bool) (s:?210298->bool) (y:?210298) (x:?210298).
    (p:?210298#?210298->bool) deranges (s:?210298->bool) /\
    ~((y:?210298) IN (s:?210298->bool)) /\
    (p:?210298#?210298->bool) ((x:?210298),(z:?210298))
    ==> ((x:?210298),(y:?210298)) INSERT
        ((y:?210298),(z:?210298)) INSERT
        ((p:?210298#?210298->bool) DELETE ((x:?210298),(z:?210298))) deranges
        (y:?210298) INSERT (s:?210298->bool) [1] by REL_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Number of derangements.                                                   *)
(* ------------------------------------------------------------------------- *)

let DERANGEMENT_EMPTY = Miz3_inline.prove
 (`!p. p deranges {} <=> p = {}`,
  ("@binding:100/derangements.ml:288:4:DERANGEMENT_EMPTY:0", {miz|!(p:?210310#?210310->bool). (p deranges {} <=> p = {}) by REL_TAC;
|miz}));;

let DERANGEMENT_SING = Miz3_inline.prove
 (`!x p. ~(p deranges {x})`,
  ("@binding:100/derangements.ml:292:4:DERANGEMENT_SING:0", {miz|!(x:?210331) p. (~(p deranges {x})) by REL_TAC;
|miz}));;

let NUMBER_OF_DERANGEMENTS = Miz3_inline.prove
 (`!n s:A->bool. s HAS_SIZE n ==> {p | p deranges s} HAS_SIZE (derangements n)`,
  ("@binding:100/derangements.ml:296:4:NUMBER_OF_DERANGEMENTS:0", {miz|!(n:num) (s:A->bool).
    (s:A->bool) HAS_SIZE (n:num)
    ==> {(p:A#A->bool) | (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
        (derangements:num->num) (n:num) [1]
proof
  !(s:A->bool).
      (s:A->bool) = {}
      ==> (?(a:A#A->bool).
               {(p:A#A->bool) | 
               (p:A#A->bool) deranges (s:A->bool)} =
               {(a:A#A->bool)}) [2]
  proof
    let s be A->bool;
    assume (s:A->bool) = {} [3];
    !(x:A#A->bool).
        (!(x':A#A). ~((x':A#A) IN (x:A#A->bool))) = (x:A#A->bool) = {} [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [MEMBER_NOT_EMPTY]),3;
    !(x:A#A->bool).
        (!(x':A#A). ((x':A#A) IN (x:A#A->bool)) = ((x':A#A) IN {})) =
        ((x:A#A->bool) IN {{}}) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_IN_EMPTY; IN_SING]),3,4;
    {(p:A#A->bool) | (p:A#A->bool) deranges (s:A->bool)} = {{}} [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DERANGEMENT_EMPTY; EXTENSION; IN_ELIM_THM]),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{}:A#A->bool")),3,6;
  !(s:A->bool).
      (s:A->bool) HAS_SIZE 0
      ==> {(p:A#A->bool) | (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
          1 [7]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV HAS_SIZE_CONV)),2;
  !(a:A) (s:A->bool).
      (s:A->bool) = {(a:A)}
      ==> {(p:A#A->bool) | (p:A#A->bool) deranges (s:A->bool)} = {} [8]
  proof
    let a be A;
    let s be A->bool;
    assume (s:A->bool) = {(a:A)} [9];
    {(p:A#A->bool) | (F:bool)} = {} [10]
      by MIZ3_HOL_CONTEXT [""] (SET_TAC []),9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DERANGEMENT_SING]),9,10;
  !(s:A->bool).
      (?(a:A). (s:A->bool) = {(a:A)})
      ==> {(p:A#A->bool) | (p:A#A->bool) deranges (s:A->bool)} = {} [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),8;
  !(s:A->bool).
      (s:A->bool) HAS_SIZE 1
      ==> {(p:A#A->bool) | (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
          0 [12]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV HAS_SIZE_CONV)),11;
  !(n:num).
      (!(s:A->bool).
           (s:A->bool) HAS_SIZE (n:num)
           ==> {(p:A#A->bool) | 
               (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
               (derangements:num->num) (n:num)) /\
      (!(s:A->bool).
           (s:A->bool) HAS_SIZE (n:num) + 1
           ==> {(p:A#A->bool) | 
               (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
               (derangements:num->num) ((n:num) + 1))
      ==> (!(s:A->bool).
               (s:A->bool) HAS_SIZE (n:num) + 2
               ==> {(p:A#A->bool) | 
                   (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
                   ((n:num) + 1) *
                   ((derangements:num->num) (n:num) +
                    (derangements:num->num) ((n:num) + 1))) [13]
  proof
    let n be num;
    (!(s:A->bool).
         (s:A->bool) HAS_SIZE (n:num) + 1
         ==> {(p:A#A->bool) | (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
             (derangements:num->num) ((n:num) + 1))
    ==> (!(s:A->bool).
             (s:A->bool) HAS_SIZE (n:num)
             ==> {(p:A#A->bool) | 
                 (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
                 (derangements:num->num) (n:num))
    ==> (!(s:A->bool).
             (s:A->bool) HAS_SIZE (n:num) + 2
             ==> {(p:A#A->bool) | 
                 (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
                 ((n:num) + 1) *
                 ((derangements:num->num) (n:num) +
                  (derangements:num->num) ((n:num) + 1))) [14]
    proof
      assume !(s:A->bool).
                 (s:A->bool) HAS_SIZE (n:num) + 1
                 ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                      (s:A->bool)} HAS_SIZE
                     (derangements:num->num) ((n:num) + 1) [15];
      assume !(s:A->bool).
                 (s:A->bool) HAS_SIZE (n:num)
                 ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                      (s:A->bool)} HAS_SIZE
                     (derangements:num->num) (n:num) [16];
      !(t:A->bool).
          (t:A->bool) HAS_SIZE (n:num) + 2
          ==> {(p:A#A->bool) | (p:A#A->bool) deranges (t:A->bool)} HAS_SIZE
              ((n:num) + 1) *
              ((derangements:num->num) (n:num) +
               (derangements:num->num) ((n:num) + 1)) [17]
      proof
        let t be A->bool;
        !(x:A) (s:A->bool).
            (s:A->bool) HAS_SIZE (n:num) + 1 /\
            ~((x:A) IN (s:A->bool)) /\
            (t:A->bool) = (x:A) INSERT (s:A->bool)
            ==> {(p:A#A->bool) | (p:A#A->bool) deranges (t:A->bool)} HAS_SIZE
                ((n:num) + 1) *
                ((derangements:num->num) (n:num) +
                 (derangements:num->num) ((n:num) + 1)) [18]
        proof
          let x be A;
          let s be A->bool;
          (t:A->bool) = (x:A) INSERT (s:A->bool)
          ==> ~((x:A) IN (s:A->bool))
          ==> (s:A->bool) HAS_SIZE (n:num) + 1
          ==> {(p:A#A->bool) | (p:A#A->bool) deranges (t:A->bool)} HAS_SIZE
              ((n:num) + 1) *
              ((derangements:num->num) (n:num) +
               (derangements:num->num) ((n:num) + 1)) [19]
          proof
            assume (t:A->bool) = (x:A) INSERT (s:A->bool) [20];
            assume ~((x:A) IN (s:A->bool)) [21];
            assume (s:A->bool) HAS_SIZE (n:num) + 1 [22];
            !(y:A) (p:A#A->bool).
                (y:A) IN (s:A->bool) /\
                (p:A#A->bool) deranges (s:A->bool) DELETE (y:A)
                ==> ((x:A),(y:A)) INSERT
                    ((y:A),(x:A)) INSERT
                    (p:A#A->bool) deranges
                    (x:A) INSERT (s:A->bool) [23]
            proof
              let y be A;
              let p be A#A->bool;
              (p:A#A->bool) deranges (s:A->bool) DELETE (y:A)
              ==> (y:A) IN (s:A->bool)
              ==> ((x:A),(y:A)) INSERT
                  ((y:A),(x:A)) INSERT
                  (p:A#A->bool) deranges
                  (x:A) INSERT (s:A->bool) [24]
              proof
                assume (p:A#A->bool) deranges (s:A->bool) DELETE (y:A) [25];
                assume (y:A) IN (s:A->bool) [26];
                ~((x:A) = (y:A)) [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),16,15,22,21,26,25;
                (p:A#A->bool) deranges (s:A->bool) DELETE (y:A) /\
                ~((x:A) IN (s:A->bool) DELETE (y:A)) /\
                ~((y:A) IN (s:A->bool) DELETE (y:A)) /\
                ~((x:A) = (y:A)) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_DELETE]),16,15,22,21,26,25,27;
                ((x:A),(y:A)) INSERT ((y:A),(x:A)) INSERT (p:A#A->bool) deranges
                (x:A) INSERT (y:A) INSERT ((s:A->bool) DELETE (y:A)) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DERANGEMENT_ADD2),16,15,22,21,26,25,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (SET_RULE (parse_term "y IN s ==> s = y INSERT (s DELETE y)"))))),16,15,22,21,26,25,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),16,15,22,21,24;
            !(p1:A) (p2:A#A->bool).
                (p1:A) IN (s:A->bool) /\
                (p2:A#A->bool) deranges (s:A->bool) DELETE (p1:A)
                ==> ((x:A),(p1:A)) INSERT
                    ((p1:A),(x:A)) INSERT
                    (p2:A#A->bool) deranges
                    (x:A) INSERT (s:A->bool) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:A"; parse_term "p:A#A->bool"]),16,15,22,21,23;
            !(y:A) (p:A#A->bool).
                (y:A) IN (s:A->bool) /\
                (p:A#A->bool) deranges
                (x:A) INSERT ((s:A->bool) DELETE (y:A))
                ==> (let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                     ((x:A),(y:A)) INSERT
                     ((y:A),(z:A)) INSERT
                     ((p:A#A->bool) DELETE ((x:A),(z:A)))) deranges
                    (x:A) INSERT (s:A->bool) [31]
            proof
              let y be A;
              let p be A#A->bool;
              (p:A#A->bool) deranges
              (x:A) INSERT ((s:A->bool) DELETE (y:A))
              ==> (y:A) IN (s:A->bool)
              ==> (let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                   ((x:A),(y:A)) INSERT
                   ((y:A),(z:A)) INSERT
                   ((p:A#A->bool) DELETE ((x:A),(z:A)))) deranges
                  (x:A) INSERT (s:A->bool) [32]
              proof
                assume (p:A#A->bool) deranges
                       (x:A) INSERT ((s:A->bool) DELETE (y:A)) [33];
                assume (y:A) IN (s:A->bool) [34];
                !(z:A).
                    (@(z:A). (p:A#A->bool) ((x:A),(z:A))) = (z:A)
                    ==> (let (z:A) = (z:A) in
                         ((x:A),(y:A)) INSERT
                         ((y:A),(z:A)) INSERT
                         ((p:A#A->bool) DELETE ((x:A),(z:A)))) deranges
                        (x:A) INSERT (s:A->bool) [35]
                proof
                  let z be A;
                  assume (@(z:A). (p:A#A->bool) ((x:A),(z:A))) = (z:A) [36];
                  (!(s:A->bool).
                       (s:A->bool) HAS_SIZE (n:num)
                       ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                            (s:A->bool)} HAS_SIZE
                           (derangements:num->num) (n:num))
                  ==> (!(s:A->bool).
                           (s:A->bool) HAS_SIZE (n:num) + 1
                           ==> {(p:A#A->bool) | 
                               (p:A#A->bool) deranges
                               (s:A->bool)} HAS_SIZE
                               (derangements:num->num) ((n:num) + 1))
                  ==> (s:A->bool) HAS_SIZE (n:num) + 1
                  ==> ~((x:A) IN (s:A->bool))
                  ==> (y:A) IN (s:A->bool)
                  ==> (p:A#A->bool) deranges
                      (x:A) INSERT ((s:A->bool) DELETE (y:A))
                  ==> (?(z:A). (p:A#A->bool) ((x:A),(z:A))) [37]
                    from REL_TAC;
                  ?(z:A). (p:A#A->bool) ((x:A),(z:A)) [38]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,34,33,37;
                  (p:A#A->bool)
                  ((x:A),(@(z:A). (p:A#A->bool) ((x:A),(z:A)))) [39]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),16,15,22,21,34,33,38;
                  (p:A#A->bool) ((x:A),(z:A)) [40]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) SUBST1_TAC SYM))),16,15,22,21,34,33,36,39;
                  (p:A#A->bool) ((x:A),(z:A))
                  ==> (let (z:A) = (z:A) in
                       ((x:A),(y:A)) INSERT
                       ((y:A),(z:A)) INSERT
                       ((p:A#A->bool) DELETE ((x:A),(z:A)))) deranges
                      (x:A) INSERT (s:A->bool) [41]
                  proof
                    assume (p:A#A->bool) ((x:A),(z:A)) [42];
                    (!(s:A->bool).
                         (s:A->bool) HAS_SIZE (n:num)
                         ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                              (s:A->bool)} HAS_SIZE
                             (derangements:num->num) (n:num))
                    ==> (!(s:A->bool).
                             (s:A->bool) HAS_SIZE (n:num) + 1
                             ==> {(p:A#A->bool) | 
                                 (p:A#A->bool) deranges
                                 (s:A->bool)} HAS_SIZE
                                 (derangements:num->num) ((n:num) + 1))
                    ==> (s:A->bool) HAS_SIZE (n:num) + 1
                    ==> ~((x:A) IN (s:A->bool))
                    ==> (y:A) IN (s:A->bool)
                    ==> (p:A#A->bool) deranges
                        (x:A) INSERT ((s:A->bool) DELETE (y:A))
                    ==> (@(z:A). (p:A#A->bool) ((x:A),(z:A))) = (z:A)
                    ==> (p:A#A->bool) ((x:A),(z:A))
                    ==> (z:A) IN (s:A->bool) [43] from REL_TAC;
                    (z:A) IN (s:A->bool) [44]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,34,33,36,42,43;
                    (z:A) IN (s:A->bool)
                    ==> (let (z:A) = (z:A) in
                         ((x:A),(y:A)) INSERT
                         ((y:A),(z:A)) INSERT
                         ((p:A#A->bool) DELETE ((x:A),(z:A)))) deranges
                        (x:A) INSERT (s:A->bool) [45]
                    proof
                      assume (z:A) IN (s:A->bool) [46];
                      (!(s:A->bool).
                           (s:A->bool) HAS_SIZE (n:num)
                           ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                (s:A->bool)} HAS_SIZE
                               (derangements:num->num) (n:num))
                      ==> (!(s:A->bool).
                               (s:A->bool) HAS_SIZE (n:num) + 1
                               ==> {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool)} HAS_SIZE
                                   (derangements:num->num)
                                   ((n:num) + 1))
                      ==> (s:A->bool) HAS_SIZE (n:num) + 1
                      ==> ~((x:A) IN (s:A->bool))
                      ==> (y:A) IN (s:A->bool)
                      ==> (p:A#A->bool) deranges
                          (x:A) INSERT ((s:A->bool) DELETE (y:A))
                      ==> (@(z:A). (p:A#A->bool) ((x:A),(z:A))) = (z:A)
                      ==> (p:A#A->bool) ((x:A),(z:A))
                      ==> (z:A) IN (s:A->bool)
                      ==> (x:A) INSERT (s:A->bool) =
                          (y:A) INSERT
                          (x:A) INSERT
                          ((s:A->bool) DELETE (y:A)) [47]
                        from SET_TAC [];
                      (x:A) INSERT (s:A->bool) =
                      (y:A) INSERT
                      (x:A) INSERT
                      ((s:A->bool) DELETE (y:A)) [48]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,34,33,36,42,46,47;
                      ~((y:A) = (x:A)) [49]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),16,15,22,21,34,33,36,42,46;
                      ~((y:A) IN
                        (x:A) INSERT ((s:A->bool) DELETE (y:A))) [50]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_DELETE; IN_INSERT]),16,15,22,21,34,33,36,42,46,49;
                      (p:A#A->bool) deranges
                      (x:A) INSERT ((s:A->bool) DELETE (y:A)) /\
                      ~((y:A) IN
                        (x:A) INSERT ((s:A->bool) DELETE (y:A))) /\
                      (p:A#A->bool) ((x:A),(z:A)) [51]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,22,21,34,33,36,42,46,50;
                      ((x:A),(y:A)) INSERT
                      ((y:A),(z:A)) INSERT
                      ((p:A#A->bool) DELETE ((x:A),(z:A))) deranges
                      (y:A) INSERT
                      (x:A) INSERT
                      ((s:A->bool) DELETE (y:A)) [52]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DERANGEMENT_ADD1),16,15,22,21,34,33,36,42,46,51;
                      ((x:A),(y:A)) INSERT
                      ((y:A),(z:A)) INSERT
                      ((p:A#A->bool) DELETE ((x:A),(z:A))) deranges
                      (x:A) INSERT (s:A->bool) [53] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(x:A) INSERT s = y INSERT (x INSERT (s DELETE y))")
  SUBST1_TAC),16,15,22,21,34,33,36,42,46,48,52;
                      (let (z:A) = (z:A) in
                       ((x:A),(y:A)) INSERT
                       ((y:A),(z:A)) INSERT
                       ((p:A#A->bool) DELETE ((x:A),(z:A)))) deranges
                      (x:A) INSERT (s:A->bool) [54]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),16,15,22,21,34,33,36,42,46,53;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),16,15,22,21,34,33,36,42,46,54;
                    (let (z:A) = (z:A) in
                     ((x:A),(y:A)) INSERT
                     ((y:A),(z:A)) INSERT
                     ((p:A#A->bool) DELETE ((x:A),(z:A)))) deranges
                    (x:A) INSERT (s:A->bool) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "z:A IN s") STRIP_ASSUME_TAC),16,15,22,21,34,33,36,42,44,45;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),16,15,22,21,34,33,36,42,55;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(p:A#A->bool)(x:A,z:A)") STRIP_ASSUME_TAC),16,15,22,21,34,33,36,40,41;
                (let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(y:A)) INSERT
                 ((y:A),(z:A)) INSERT
                 ((p:A#A->bool) DELETE ((x:A),(z:A)))) deranges
                (x:A) INSERT (s:A->bool) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "z = @z. p(x:A,z:A)")),16,15,22,21,34,33,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),16,15,22,21,34,33,56;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),16,15,22,21,32;
            !(p1:A) (p2:A#A->bool).
                (p1:A) IN (s:A->bool) /\
                (p2:A#A->bool) deranges
                (x:A) INSERT ((s:A->bool) DELETE (p1:A))
                ==> (let (z:A) = (@(z:A). (p2:A#A->bool) ((x:A),(z:A))) in
                     ((x:A),(p1:A)) INSERT
                     ((p1:A),(z:A)) INSERT
                     ((p2:A#A->bool) DELETE ((x:A),(z:A)))) deranges
                    (x:A) INSERT (s:A->bool) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:A"; parse_term "p:A#A->bool"]),16,15,22,21,31;
            (!(p1:A) (p2:A#A->bool).
                 (p1:A) IN (s:A->bool) /\
                 (p2:A#A->bool) deranges (s:A->bool) DELETE (p1:A)
                 ==> ((x:A),(p1:A)) INSERT
                     ((p1:A),(x:A)) INSERT
                     (p2:A#A->bool) deranges
                     (x:A) INSERT (s:A->bool)) /\
            (!(p1:A) (p2:A#A->bool).
                 (p1:A) IN (s:A->bool) /\
                 (p2:A#A->bool) deranges
                 (x:A) INSERT ((s:A->bool) DELETE (p1:A))
                 ==> (let (z:A) =
                          (@(z:A). (p2:A#A->bool) ((x:A),(z:A))) in
                      ((x:A),(p1:A)) INSERT
                      ((p1:A),(z:A)) INSERT
                      ((p2:A#A->bool) DELETE ((x:A),(z:A)))) deranges
                     (x:A) INSERT (s:A->bool)) [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),16,15,22,21,30,57;
            (!(p1:A) (p2:A#A->bool).
                 (?(y:A) (p:A#A->bool).
                      (p1:A) = (y:A) /\
                      (p2:A#A->bool) = (p:A#A->bool) /\
                      (y:A) IN (s:A->bool) /\
                      (p:A#A->bool) deranges (s:A->bool) DELETE (y:A))
                 ==> ((x:A),(p1:A)) INSERT
                     ((p1:A),(x:A)) INSERT
                     (p2:A#A->bool) deranges
                     (x:A) INSERT (s:A->bool)) /\
            (!(p1:A) (p2:A#A->bool).
                 (?(y:A) (p:A#A->bool).
                      (p1:A) = (y:A) /\
                      (p2:A#A->bool) = (p:A#A->bool) /\
                      (y:A) IN (s:A->bool) /\
                      (p:A#A->bool) deranges
                      (x:A) INSERT ((s:A->bool) DELETE (y:A)))
                 ==> (let (z:A) =
                          (@(z:A). (p2:A#A->bool) ((x:A),(z:A))) in
                      ((x:A),(p1:A)) INSERT
                      ((p1:A),(z:A)) INSERT
                      ((p2:A#A->bool) DELETE ((x:A),(z:A)))) deranges
                     (x:A) INSERT (s:A->bool)) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),16,15,22,21,58;
            (!(p1:A) (p2:A#A->bool).
                 (?(y:A) (p:A#A->bool).
                      ((y:A) IN (s:A->bool) /\
                       (p:A#A->bool) deranges (s:A->bool) DELETE (y:A)) /\
                      (p1:A) = (y:A) /\
                      (p2:A#A->bool) = (p:A#A->bool))
                 ==> ((x:A),(p1:A)) INSERT
                     ((p1:A),(x:A)) INSERT
                     (p2:A#A->bool) deranges
                     (x:A) INSERT (s:A->bool)) /\
            (!(p1:A) (p2:A#A->bool).
                 (?(y:A) (p:A#A->bool).
                      ((y:A) IN (s:A->bool) /\
                       (p:A#A->bool) deranges
                       (x:A) INSERT ((s:A->bool) DELETE (y:A))) /\
                      (p1:A) = (y:A) /\
                      (p2:A#A->bool) = (p:A#A->bool))
                 ==> (let (z:A) =
                          (@(z:A). (p2:A#A->bool) ((x:A),(z:A))) in
                      ((x:A),(p1:A)) INSERT
                      ((p1:A),(z:A)) INSERT
                      ((p2:A#A->bool) DELETE ((x:A),(z:A)))) deranges
                     (x:A) INSERT (s:A->bool)) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b) /\\ c /\\ d <=> c /\\ d /\\ a /\\ b")]),16,15,22,21,59;
            (!(x':A#(A#A->bool)).
                 (x':A#(A#A->bool)) IN
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (s:A->bool) DELETE (y:A)}}
                 ==> (\((y:A),(p:A#A->bool)).
                          ((x:A),(y:A)) INSERT
                          ((y:A),(x:A)) INSERT
                          (p:A#A->bool))
                     (x':A#(A#A->bool)) IN
                     {(p:A#A->bool) | (p:A#A->bool) deranges
                                      (x:A) INSERT (s:A->bool)}) /\
            (!(x':A#(A#A->bool)).
                 (x':A#(A#A->bool)) IN
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (x:A) INSERT
                                        ((s:A->bool) DELETE (y:A))}}
                 ==> (\((y:A),(p:A#A->bool)).
                          let (z:A) =
                              (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                          ((x:A),(y:A)) INSERT
                          ((y:A),(z:A)) INSERT
                          ((p:A#A->bool) DELETE ((x:A),(z:A))))
                     (x':A#(A#A->bool)) IN
                     {(p:A#A->bool) | (p:A#A->bool) deranges
                                      (x:A) INSERT (s:A->bool)}) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; PAIR_BETA_THM; IN_ELIM_THM; PAIR_EQ]),16,15,22,21,60;
            !(x':A#A->bool).
                (x':A#A->bool) IN
                (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                (\((y:A),(p:A#A->bool)).
                     ((x:A),(y:A)) INSERT
                     ((y:A),(x:A)) INSERT
                     (p:A#A->bool))
                {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                       (p:A#A->bool) IN
                                       {(p:A#A->bool) | 
                                       (p:A#A->bool) deranges
                                       (s:A->bool) DELETE (y:A)}} UNION
                (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                (\((y:A),(p:A#A->bool)).
                     let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                     ((x:A),(y:A)) INSERT
                     ((y:A),(z:A)) INSERT
                     ((p:A#A->bool) DELETE ((x:A),(z:A))))
                {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                       (p:A#A->bool) IN
                                       {(p:A#A->bool) | 
                                       (p:A#A->bool) deranges
                                       (x:A) INSERT
                                       ((s:A->bool) DELETE (y:A))}}
                ==> (x':A#A->bool) IN
                    {(p:A#A->bool) | (p:A#A->bool) deranges
                                     (x:A) INSERT (s:A->bool)} [62] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [IN_UNION;
  TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)");
  FORALL_AND_THM;
  FORALL_IN_IMAGE]),16,15,22,21,61;
            !(p:A#A->bool).
                (p:A#A->bool) IN
                {(p:A#A->bool) | (p:A#A->bool) deranges
                                 (x:A) INSERT (s:A->bool)}
                ==> (p:A#A->bool) IN
                    (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                    (\((y:A),(p:A#A->bool)).
                         ((x:A),(y:A)) INSERT
                         ((y:A),(x:A)) INSERT
                         (p:A#A->bool))
                    {(y:A),(p:A#A->bool) | 
                    (y:A) IN (s:A->bool) /\
                    (p:A#A->bool) IN
                    {(p:A#A->bool) | (p:A#A->bool) deranges
                                     (s:A->bool) DELETE (y:A)}} UNION
                    (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                    (\((y:A),(p:A#A->bool)).
                         let (z:A) =
                             (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                         ((x:A),(y:A)) INSERT
                         ((y:A),(z:A)) INSERT
                         ((p:A#A->bool) DELETE ((x:A),(z:A))))
                    {(y:A),(p:A#A->bool) | 
                    (y:A) IN (s:A->bool) /\
                    (p:A#A->bool) IN
                    {(p:A#A->bool) | (p:A#A->bool) deranges
                                     (x:A) INSERT
                                     ((s:A->bool) DELETE (y:A))}} [63]
            proof
              let p be A#A->bool;
              (p:A#A->bool) deranges (x:A) INSERT (s:A->bool)
              ==> (p:A#A->bool) IN
                  (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                  (\((y:A),(p:A#A->bool)).
                       ((x:A),(y:A)) INSERT
                       ((y:A),(x:A)) INSERT
                       (p:A#A->bool))
                  {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                         (p:A#A->bool) deranges
                                         (s:A->bool) DELETE (y:A)} UNION
                  (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                  (\((y:A),(p:A#A->bool)).
                       let (z:A) =
                           (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                       ((x:A),(y:A)) INSERT
                       ((y:A),(z:A)) INSERT
                       ((p:A#A->bool) DELETE ((x:A),(z:A))))
                  {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                         (p:A#A->bool) deranges
                                         (x:A) INSERT
                                         ((s:A->bool) DELETE (y:A))} [64]
              proof
                assume (p:A#A->bool) deranges (x:A) INSERT (s:A->bool) [65];
                (!(s:A->bool).
                     (s:A->bool) HAS_SIZE (n:num)
                     ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                          (s:A->bool)} HAS_SIZE
                         (derangements:num->num) (n:num))
                ==> (!(s:A->bool).
                         (s:A->bool) HAS_SIZE (n:num) + 1
                         ==> {(p:A#A->bool) | 
                             (p:A#A->bool) deranges
                             (s:A->bool)} HAS_SIZE
                             (derangements:num->num) ((n:num) + 1))
                ==> (s:A->bool) HAS_SIZE (n:num) + 1
                ==> ~((x:A) IN (s:A->bool))
                ==> (p:A#A->bool) deranges (x:A) INSERT (s:A->bool)
                ==> (?(y:A).
                         (y:A) IN (s:A->bool) /\
                         (p:A#A->bool) ((x:A),(y:A))) [66] from REL_TAC;
                ?(y:A).
                    (y:A) IN (s:A->bool) /\ (p:A#A->bool) ((x:A),(y:A)) [67]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,65,66;
                !(y:A).
                    (p:A#A->bool) ((x:A),(y:A))
                    ==> (y:A) IN (s:A->bool)
                    ==> (p:A#A->bool) IN
                        (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                        (\((y:A),(p:A#A->bool)).
                             ((x:A),(y:A)) INSERT
                             ((y:A),(x:A)) INSERT
                             (p:A#A->bool))
                        {(y:A),(p:A#A->bool) | 
                        (y:A) IN (s:A->bool) /\
                        (p:A#A->bool) deranges (s:A->bool) DELETE (y:A)} UNION
                        (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                        (\((y:A),(p:A#A->bool)).
                             let (z:A) =
                                 (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                             ((x:A),(y:A)) INSERT
                             ((y:A),(z:A)) INSERT
                             ((p:A#A->bool) DELETE ((x:A),(z:A))))
                        {(y:A),(p:A#A->bool) | 
                        (y:A) IN (s:A->bool) /\
                        (p:A#A->bool) deranges
                        (x:A) INSERT ((s:A->bool) DELETE (y:A))} [68]
                proof
                  let y be A;
                  assume (p:A#A->bool) ((x:A),(y:A)) [69];
                  assume (y:A) IN (s:A->bool) [70];
                  (p:A#A->bool) ((y:A),(x:A))
                  ==> (p:A#A->bool) IN
                      (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                      (\((y:A),(p:A#A->bool)).
                           ((x:A),(y:A)) INSERT
                           ((y:A),(x:A)) INSERT
                           (p:A#A->bool))
                      {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                             (p:A#A->bool) deranges
                                             (s:A->bool) DELETE (y:A)} \/
                      (p:A#A->bool) IN
                      (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                      (\((y:A),(p:A#A->bool)).
                           let (z:A) =
                               (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                           ((x:A),(y:A)) INSERT
                           ((y:A),(z:A)) INSERT
                           ((p:A#A->bool) DELETE ((x:A),(z:A))))
                      {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                             (p:A#A->bool) deranges
                                             (x:A) INSERT
                                             ((s:A->bool) DELETE (y:A))} [71]
                  proof
                    assume (p:A#A->bool) ((y:A),(x:A)) [72];
                    (p:A#A->bool) ((y:A),(x:A))
                    ==> (p:A#A->bool) ((x:A),(y:A))
                    ==> (p:A#A->bool) =
                        ((x:A),(y:A)) INSERT
                        ((y:A),(x:A)) INSERT
                        ((p:A#A->bool) DELETE
                         ((y:A),(x:A)) DELETE
                         ((x:A),(y:A))) [73]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SET_TAC []),16,15,22,21,65,70;
                    (p:A#A->bool) =
                    ((x:A),(y:A)) INSERT
                    ((y:A),(x:A)) INSERT
                    ((p:A#A->bool) DELETE
                     ((y:A),(x:A)) DELETE
                     ((x:A),(y:A))) [74]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "(p:A#A->bool)(x,y)"; parse_term "(p:A#A->bool)(y,x)"]),16,15,22,21,65,70,69,72,73;
                    (p:A#A->bool) =
                    (\((y:A),(p:A#A->bool)).
                         ((x:A),(y:A)) INSERT
                         ((y:A),(x:A)) INSERT
                         (p:A#A->bool))
                    ((y:A),
                     (p:A#A->bool) DELETE
                     ((y:A),(x:A)) DELETE
                     ((x:A),(y:A))) [75]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_BETA_THM]),16,15,22,21,65,70,69,72,74;
                    (!(s:A->bool).
                         (s:A->bool) HAS_SIZE (n:num)
                         ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                              (s:A->bool)} HAS_SIZE
                             (derangements:num->num) (n:num))
                    ==> (!(s:A->bool).
                             (s:A->bool) HAS_SIZE (n:num) + 1
                             ==> {(p:A#A->bool) | 
                                 (p:A#A->bool) deranges
                                 (s:A->bool)} HAS_SIZE
                                 (derangements:num->num) ((n:num) + 1))
                    ==> (s:A->bool) HAS_SIZE (n:num) + 1
                    ==> ~((x:A) IN (s:A->bool))
                    ==> (p:A#A->bool) deranges (x:A) INSERT (s:A->bool)
                    ==> (y:A) IN (s:A->bool)
                    ==> (p:A#A->bool) ((x:A),(y:A))
                    ==> (p:A#A->bool) ((y:A),(x:A))
                    ==> (p:A#A->bool) DELETE
                        ((y:A),(x:A)) DELETE
                        ((x:A),(y:A)) deranges
                        (s:A->bool) DELETE (y:A) [76] from REL_TAC;
                    (p:A#A->bool) DELETE
                    ((y:A),(x:A)) DELETE
                    ((x:A),(y:A)) deranges
                    (s:A->bool) DELETE (y:A) [77]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,65,70,69,72,76;
                    ?(y':A) (p':A#A->bool).
                        (y:A) = (y':A) /\
                        (p:A#A->bool) DELETE
                        ((y:A),(x:A)) DELETE
                        ((x:A),(y:A)) =
                        (p':A#A->bool) /\
                        (y':A) IN (s:A->bool) /\
                        (p':A#A->bool) deranges
                        (s:A->bool) DELETE (y':A) [78]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),16,15,22,21,65,70,69,72,77;
                    ?(y':A) (p':A#A->bool).
                        ((y':A) IN (s:A->bool) /\
                         (p':A#A->bool) deranges
                         (s:A->bool) DELETE (y':A)) /\
                        (y:A) = (y':A) /\
                        (p:A#A->bool) DELETE
                        ((y:A),(x:A)) DELETE
                        ((x:A),(y:A)) =
                        (p':A#A->bool) [79]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b) /\\ c /\\ d <=> c /\\ d /\\ a /\\ b")]),16,15,22,21,65,70,69,72,78;
                    (y:A),
                    (p:A#A->bool) DELETE
                    ((y:A),(x:A)) DELETE
                    ((x:A),(y:A)) IN
                    {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                           (p:A#A->bool) deranges
                                           (s:A->bool) DELETE (y:A)} [80]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; PAIR_EQ]),16,15,22,21,65,70,69,72,79;
                    (p:A#A->bool) =
                    (\((y:A),(p:A#A->bool)).
                         ((x:A),(y:A)) INSERT
                         ((y:A),(x:A)) INSERT
                         (p:A#A->bool))
                    ((y:A),
                     (p:A#A->bool) DELETE
                     ((y:A),(x:A)) DELETE
                     ((x:A),(y:A))) /\
                    (y:A),
                    (p:A#A->bool) DELETE
                    ((y:A),(x:A)) DELETE
                    ((x:A),(y:A)) IN
                    {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                           (p:A#A->bool) deranges
                                           (s:A->bool) DELETE (y:A)} [81]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,15,22,21,65,70,69,72,75,80;
                    ?(x':A#(A#A->bool)).
                        (p:A#A->bool) =
                        (\((y:A),(p:A#A->bool)).
                             ((x:A),(y:A)) INSERT
                             ((y:A),(x:A)) INSERT
                             (p:A#A->bool))
                        (x':A#(A#A->bool)) /\
                        (x':A#(A#A->bool)) IN
                        {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                               (p:A#A->bool) deranges
                                               (s:A->bool) DELETE (y:A)} [82]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:A,(p DELETE (y,x)) DELETE (x:A,y:A)")),16,15,22,21,65,70,69,72,81;
                    (p:A#A->bool) IN
                    (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                    (\((y:A),(p:A#A->bool)).
                         ((x:A),(y:A)) INSERT
                         ((y:A),(x:A)) INSERT
                         (p:A#A->bool))
                    {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                           (p:A#A->bool) deranges
                                           (s:A->bool) DELETE (y:A)} [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),16,15,22,21,65,70,69,72,82;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),16,15,22,21,65,70,69,72,83;
                  ~(p:A#A->bool) ((y:A),(x:A))
                  ==> (p:A#A->bool) IN
                      (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                      (\((y:A),(p:A#A->bool)).
                           ((x:A),(y:A)) INSERT
                           ((y:A),(x:A)) INSERT
                           (p:A#A->bool))
                      {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                             (p:A#A->bool) deranges
                                             (s:A->bool) DELETE (y:A)} \/
                      (p:A#A->bool) IN
                      (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                      (\((y:A),(p:A#A->bool)).
                           let (z:A) =
                               (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                           ((x:A),(y:A)) INSERT
                           ((y:A),(z:A)) INSERT
                           ((p:A#A->bool) DELETE ((x:A),(z:A))))
                      {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                             (p:A#A->bool) deranges
                                             (x:A) INSERT
                                             ((s:A->bool) DELETE (y:A))} [84]
                  proof
                    assume ~(p:A#A->bool) ((y:A),(x:A)) [85];
                    (!(s:A->bool).
                         (s:A->bool) HAS_SIZE (n:num)
                         ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                              (s:A->bool)} HAS_SIZE
                             (derangements:num->num) (n:num))
                    ==> (!(s:A->bool).
                             (s:A->bool) HAS_SIZE (n:num) + 1
                             ==> {(p:A#A->bool) | 
                                 (p:A#A->bool) deranges
                                 (s:A->bool)} HAS_SIZE
                                 (derangements:num->num) ((n:num) + 1))
                    ==> (s:A->bool) HAS_SIZE (n:num) + 1
                    ==> ~((x:A) IN (s:A->bool))
                    ==> (p:A#A->bool) deranges (x:A) INSERT (s:A->bool)
                    ==> (y:A) IN (s:A->bool)
                    ==> (p:A#A->bool) ((x:A),(y:A))
                    ==> ~(p:A#A->bool) ((y:A),(x:A))
                    ==> (?(z:A). (p:A#A->bool) ((y:A),(z:A))) [86]
                      from REL_TAC;
                    ?(z:A). (p:A#A->bool) ((y:A),(z:A)) [87]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,65,70,69,85,86;
                    !(z:A).
                        (p:A#A->bool) ((y:A),(z:A))
                        ==> (p:A#A->bool) IN
                            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                            (\((y:A),(p:A#A->bool)).
                                 ((x:A),(y:A)) INSERT
                                 ((y:A),(x:A)) INSERT
                                 (p:A#A->bool))
                            {(y:A),(p:A#A->bool) | 
                            (y:A) IN (s:A->bool) /\
                            (p:A#A->bool) deranges
                            (s:A->bool) DELETE (y:A)} \/
                            (p:A#A->bool) IN
                            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                            (\((y:A),(p:A#A->bool)).
                                 let (z:A) =
                                     (@(z:A).
                                          (p:A#A->bool) ((x:A),(z:A))) in
                                 ((x:A),(y:A)) INSERT
                                 ((y:A),(z:A)) INSERT
                                 ((p:A#A->bool) DELETE ((x:A),(z:A))))
                            {(y:A),(p:A#A->bool) | 
                            (y:A) IN (s:A->bool) /\
                            (p:A#A->bool) deranges
                            (x:A) INSERT ((s:A->bool) DELETE (y:A))} [88]
                    proof
                      let z be A;
                      assume (p:A#A->bool) ((y:A),(z:A)) [89];
                      (!(s:A->bool).
                           (s:A->bool) HAS_SIZE (n:num)
                           ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                (s:A->bool)} HAS_SIZE
                               (derangements:num->num) (n:num))
                      ==> (!(s:A->bool).
                               (s:A->bool) HAS_SIZE (n:num) + 1
                               ==> {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool)} HAS_SIZE
                                   (derangements:num->num)
                                   ((n:num) + 1))
                      ==> (s:A->bool) HAS_SIZE (n:num) + 1
                      ==> ~((x:A) IN (s:A->bool))
                      ==> (p:A#A->bool) deranges
                          (x:A) INSERT (s:A->bool)
                      ==> (y:A) IN (s:A->bool)
                      ==> (p:A#A->bool) ((x:A),(y:A))
                      ==> ~(p:A#A->bool) ((y:A),(x:A))
                      ==> (p:A#A->bool) ((y:A),(z:A))
                      ==> (z:A) IN (s:A->bool) [90] from REL_TAC;
                      (z:A) IN (s:A->bool) [91]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,65,70,69,85,89,90;
                      (z:A) IN (s:A->bool)
                      ==> (p:A#A->bool) IN
                          (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                          (\((y:A),(p:A#A->bool)).
                               ((x:A),(y:A)) INSERT
                               ((y:A),(x:A)) INSERT
                               (p:A#A->bool))
                          {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                                 (p:A#A->bool) deranges
                                                 (s:A->bool) DELETE
                                                 (y:A)} \/
                          (p:A#A->bool) IN
                          (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                          (\((y:A),(p:A#A->bool)).
                               let (z:A) =
                                   (@(z:A).
                                        (p:A#A->bool) ((x:A),(z:A))) in
                               ((x:A),(y:A)) INSERT
                               ((y:A),(z:A)) INSERT
                               ((p:A#A->bool) DELETE ((x:A),(z:A))))
                          {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                                 (p:A#A->bool) deranges
                                                 (x:A) INSERT
                                                 ((s:A->bool) DELETE
                                                  (y:A))} [92]
                      proof
                        assume (z:A) IN (s:A->bool) [93];
                        (!(s:A->bool).
                             (s:A->bool) HAS_SIZE (n:num)
                             ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                  (s:A->bool)} HAS_SIZE
                                 (derangements:num->num) (n:num))
                        ==> (!(s:A->bool).
                                 (s:A->bool) HAS_SIZE (n:num) + 1
                                 ==> {(p:A#A->bool) | 
                                     (p:A#A->bool) deranges
                                     (s:A->bool)} HAS_SIZE
                                     (derangements:num->num)
                                     ((n:num) + 1))
                        ==> (s:A->bool) HAS_SIZE (n:num) + 1
                        ==> ~((x:A) IN (s:A->bool))
                        ==> (p:A#A->bool) deranges
                            (x:A) INSERT (s:A->bool)
                        ==> (y:A) IN (s:A->bool)
                        ==> (p:A#A->bool) ((x:A),(y:A))
                        ==> ~(p:A#A->bool) ((y:A),(x:A))
                        ==> (p:A#A->bool) ((y:A),(z:A))
                        ==> (z:A) IN (s:A->bool)
                        ==> (!(y':A).
                                 (\(w:A).
                                      (((x:A),(z:A)) INSERT
                                       ((p:A#A->bool) DELETE
                                        ((x:A),(y:A)) DELETE
                                        ((y:A),(z:A))))
                                      ((x:A),(w:A)))
                                 (y':A) =
                                 (y':A) =
                                 (z:A)) [94]
                          from MIZ3_HOL_RAW (fun () -> (fun _ -> (REL_TAC)));
                        !(y':A).
                            (\(w:A).
                                 (((x:A),(z:A)) INSERT
                                  ((p:A#A->bool) DELETE
                                   ((x:A),(y:A)) DELETE
                                   ((y:A),(z:A))))
                                 ((x:A),(w:A)))
                            (y':A) =
                            (y':A) =
                            (z:A) [95]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC))),16,15,22,21,65,70,69,85,89,93,94;
                        (@(w:A).
                             (((x:A),(z:A)) INSERT
                              ((p:A#A->bool) DELETE
                               ((x:A),(y:A)) DELETE
                               ((y:A),(z:A))))
                             ((x:A),(w:A))) =
                        (z:A) [96]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),16,15,22,21,65,70,69,85,89,93,95;
                        !(u:A) (v:A).
                            (p:A#A->bool) ((u:A),(v:A)) =
                            (((((p:A#A->bool) ((u:A),(v:A)) /\
                                ~((u:A) = (x:A) /\ (v:A) = (y:A))) /\
                               ~((u:A) = (y:A) /\ (v:A) = (z:A)) \/
                               (u:A) = (x:A) /\ (v:A) = (z:A)) /\
                              ~((u:A) = (x:A) /\ (v:A) = (z:A)) \/
                              (u:A) = (y:A) /\ (v:A) = (z:A)) \/
                             (u:A) = (x:A) /\ (v:A) = (y:A)) [97]
                        proof
                          let u v be A;
                          (u:A) = (x:A)
                          ==> (p:A#A->bool) ((u:A),(v:A)) =
                              (((((p:A#A->bool) ((u:A),(v:A)) /\
                                  ~((u:A) = (x:A) /\ (v:A) = (y:A))) /\
                                 ~((u:A) = (y:A) /\ (v:A) = (z:A)) \/
                                 (u:A) = (x:A) /\ (v:A) = (z:A)) /\
                                ~((u:A) = (x:A) /\ (v:A) = (z:A)) \/
                                (u:A) = (y:A) /\ (v:A) = (z:A)) \/
                               (u:A) = (x:A) /\ (v:A) = (y:A)) [98]
                          proof
                            assume (u:A) = (x:A) [99];
                            (!(s:A->bool).
                                 (s:A->bool) HAS_SIZE (n:num)
                                 ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                      (s:A->bool)} HAS_SIZE
                                     (derangements:num->num) (n:num))
                            ==> (!(s:A->bool).
                                     (s:A->bool) HAS_SIZE (n:num) + 1
                                     ==> {(p:A#A->bool) | 
                                         (p:A#A->bool) deranges
                                         (s:A->bool)} HAS_SIZE
                                         (derangements:num->num)
                                         ((n:num) + 1))
                            ==> (s:A->bool) HAS_SIZE (n:num) + 1
                            ==> ~((x:A) IN (s:A->bool))
                            ==> (p:A#A->bool) deranges
                                (x:A) INSERT (s:A->bool)
                            ==> (y:A) IN (s:A->bool)
                            ==> (p:A#A->bool) ((x:A),(y:A))
                            ==> ~(p:A#A->bool) ((y:A),(x:A))
                            ==> (p:A#A->bool) ((y:A),(z:A))
                            ==> (z:A) IN (s:A->bool)
                            ==> (p:A#A->bool) ((x:A),(v:A)) =
                                (((((p:A#A->bool) ((x:A),(v:A)) /\
                                    ~((v:A) = (y:A))) /\
                                   ~((x:A) = (y:A) /\ (v:A) = (z:A)) \/
                                   (v:A) = (z:A)) /\
                                  ~((v:A) = (z:A)) \/
                                  (x:A) = (y:A) /\ (v:A) = (z:A)) \/
                                 (v:A) = (y:A)) [100] from REL_TAC;
                            (p:A#A->bool) ((x:A),(v:A)) =
                            (((((p:A#A->bool) ((x:A),(v:A)) /\
                                ~((v:A) = (y:A))) /\
                               ~((x:A) = (y:A) /\ (v:A) = (z:A)) \/
                               (v:A) = (z:A)) /\
                              ~((v:A) = (z:A)) \/
                              (x:A) = (y:A) /\ (v:A) = (z:A)) \/
                             (v:A) = (y:A)) [101]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,65,70,69,85,89,93,100;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,22,21,65,70,69,85,89,93,99,101;
                          ~((u:A) = (x:A))
                          ==> (p:A#A->bool) ((u:A),(v:A)) =
                              (((((p:A#A->bool) ((u:A),(v:A)) /\
                                  ~((u:A) = (x:A) /\ (v:A) = (y:A))) /\
                                 ~((u:A) = (y:A) /\ (v:A) = (z:A)) \/
                                 (u:A) = (x:A) /\ (v:A) = (z:A)) /\
                                ~((u:A) = (x:A) /\ (v:A) = (z:A)) \/
                                (u:A) = (y:A) /\ (v:A) = (z:A)) \/
                               (u:A) = (x:A) /\ (v:A) = (y:A)) [102]
                          proof
                            assume ~((u:A) = (x:A)) [103];
                            (!(s:A->bool).
                                 (s:A->bool) HAS_SIZE (n:num)
                                 ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                      (s:A->bool)} HAS_SIZE
                                     (derangements:num->num) (n:num))
                            ==> (!(s:A->bool).
                                     (s:A->bool) HAS_SIZE (n:num) + 1
                                     ==> {(p:A#A->bool) | 
                                         (p:A#A->bool) deranges
                                         (s:A->bool)} HAS_SIZE
                                         (derangements:num->num)
                                         ((n:num) + 1))
                            ==> (s:A->bool) HAS_SIZE (n:num) + 1
                            ==> ~((x:A) IN (s:A->bool))
                            ==> (p:A#A->bool) deranges
                                (x:A) INSERT (s:A->bool)
                            ==> (y:A) IN (s:A->bool)
                            ==> (p:A#A->bool) ((x:A),(y:A))
                            ==> ~(p:A#A->bool) ((y:A),(x:A))
                            ==> (p:A#A->bool) ((y:A),(z:A))
                            ==> (z:A) IN (s:A->bool)
                            ==> ~((u:A) = (x:A))
                            ==> (p:A#A->bool) ((u:A),(v:A)) =
                                ((p:A#A->bool) ((u:A),(v:A)) /\
                                 ~((u:A) = (y:A) /\ (v:A) = (z:A)) \/
                                 (u:A) = (y:A) /\ (v:A) = (z:A)) [104]
                              from REL_TAC;
                            (p:A#A->bool) ((u:A),(v:A)) =
                            ((p:A#A->bool) ((u:A),(v:A)) /\
                             ~((u:A) = (y:A) /\ (v:A) = (z:A)) \/
                             (u:A) = (y:A) /\ (v:A) = (z:A)) [105]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,65,70,69,85,89,93,103,104;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,22,21,65,70,69,85,89,93,103,105;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u:A = x")),16,15,22,21,65,70,69,85,89,93,98,102;
                        !(p1:A) (p2:A).
                            (p:A#A->bool) ((p1:A),(p2:A)) =
                            (((((p:A#A->bool) ((p1:A),(p2:A)) /\
                                ~((p1:A) = (x:A) /\ (p2:A) = (y:A))) /\
                               ~((p1:A) = (y:A) /\ (p2:A) = (z:A)) \/
                               (p1:A) = (x:A) /\ (p2:A) = (z:A)) /\
                              ~((p1:A) = (x:A) /\ (p2:A) = (z:A)) \/
                              (p1:A) = (y:A) /\ (p2:A) = (z:A)) \/
                             (p1:A) = (x:A) /\ (p2:A) = (y:A)) [106]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "u:A"; parse_term "v:A"]),16,15,22,21,65,70,69,85,89,93,97;
                        !(p1:A) (p2:A).
                            ((p1:A),(p2:A) IN (p:A#A->bool)) =
                            ((p1:A),(p2:A) IN
                             ((x:A),(y:A)) INSERT
                             ((y:A),(z:A)) INSERT
                             ((((x:A),(z:A)) INSERT
                               ((p:A#A->bool) DELETE
                                ((x:A),(y:A)) DELETE
                                ((y:A),(z:A)))) DELETE
                              ((x:A),(z:A)))) [107]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN; INSERT; DELETE; PAIR_BETA_THM; IN_ELIM_THM; PAIR_EQ]),16,15,22,21,65,70,69,85,89,93,106;
                        (p:A#A->bool) =
                        ((x:A),(y:A)) INSERT
                        ((y:A),(z:A)) INSERT
                        ((((x:A),(z:A)) INSERT
                          ((p:A#A->bool) DELETE
                           ((x:A),(y:A)) DELETE
                           ((y:A),(z:A)))) DELETE
                         ((x:A),(z:A))) [108]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; FORALL_PAIR_THM; PAIR_BETA_THM]),16,15,22,21,65,70,69,85,89,93,107;
                        (!(s:A->bool).
                             (s:A->bool) HAS_SIZE (n:num)
                             ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                  (s:A->bool)} HAS_SIZE
                                 (derangements:num->num) (n:num))
                        ==> (!(s:A->bool).
                                 (s:A->bool) HAS_SIZE (n:num) + 1
                                 ==> {(p:A#A->bool) | 
                                     (p:A#A->bool) deranges
                                     (s:A->bool)} HAS_SIZE
                                     (derangements:num->num)
                                     ((n:num) + 1))
                        ==> (s:A->bool) HAS_SIZE (n:num) + 1
                        ==> ~((x:A) IN (s:A->bool))
                        ==> (p:A#A->bool) deranges
                            (x:A) INSERT (s:A->bool)
                        ==> (y:A) IN (s:A->bool)
                        ==> (p:A#A->bool) ((x:A),(y:A))
                        ==> ~(p:A#A->bool) ((y:A),(x:A))
                        ==> (p:A#A->bool) ((y:A),(z:A))
                        ==> (z:A) IN (s:A->bool)
                        ==> ((x:A),(z:A)) INSERT
                            ((p:A#A->bool) DELETE
                             ((x:A),(y:A)) DELETE
                             ((y:A),(z:A))) deranges
                            (x:A) INSERT ((s:A->bool) DELETE (y:A)) [109]
                          from REL_TAC;
                        ((x:A),(z:A)) INSERT
                        ((p:A#A->bool) DELETE
                         ((x:A),(y:A)) DELETE
                         ((y:A),(z:A))) deranges
                        (x:A) INSERT ((s:A->bool) DELETE (y:A)) [110]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,65,70,69,85,89,93,109;
                        ?(y':A) (p':A#A->bool).
                            (y:A) = (y':A) /\
                            ((x:A),(z:A)) INSERT
                            ((p:A#A->bool) DELETE
                             ((x:A),(y:A)) DELETE
                             ((y:A),(z:A))) =
                            (p':A#A->bool) /\
                            (y':A) IN (s:A->bool) /\
                            (p':A#A->bool) deranges
                            (x:A) INSERT ((s:A->bool) DELETE (y':A)) [111]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),16,15,22,21,65,70,69,85,89,93,110;
                        ?(y':A) (p':A#A->bool).
                            ((y':A) IN (s:A->bool) /\
                             (p':A#A->bool) deranges
                             (x:A) INSERT ((s:A->bool) DELETE (y':A))) /\
                            (y:A) = (y':A) /\
                            ((x:A),(z:A)) INSERT
                            ((p:A#A->bool) DELETE
                             ((x:A),(y:A)) DELETE
                             ((y:A),(z:A))) =
                            (p':A#A->bool) [112]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b) /\\ c /\\ d <=> c /\\ d /\\ a /\\ b")]),16,15,22,21,65,70,69,85,89,93,111;
                        (y:A),
                        ((x:A),(z:A)) INSERT
                        ((p:A#A->bool) DELETE
                         ((x:A),(y:A)) DELETE
                         ((y:A),(z:A))) IN
                        {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                               (p:A#A->bool) deranges
                                               (x:A) INSERT
                                               ((s:A->bool) DELETE
                                                (y:A))} [113]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; PAIR_EQ]),16,15,22,21,65,70,69,85,89,93,112;
                        (p:A#A->bool) =
                        ((x:A),(y:A)) INSERT
                        ((y:A),(z:A)) INSERT
                        ((((x:A),(z:A)) INSERT
                          ((p:A#A->bool) DELETE
                           ((x:A),(y:A)) DELETE
                           ((y:A),(z:A)))) DELETE
                         ((x:A),(z:A))) /\
                        (y:A),
                        ((x:A),(z:A)) INSERT
                        ((p:A#A->bool) DELETE
                         ((x:A),(y:A)) DELETE
                         ((y:A),(z:A))) IN
                        {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                               (p:A#A->bool) deranges
                                               (x:A) INSERT
                                               ((s:A->bool) DELETE
                                                (y:A))} [114]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,15,22,21,65,70,69,85,89,93,108,113;
                        (p:A#A->bool) =
                        (let (z':A) = (z:A) in
                         ((x:A),(y:A)) INSERT
                         ((y:A),(z':A)) INSERT
                         ((((x:A),(z:A)) INSERT
                           ((p:A#A->bool) DELETE
                            ((x:A),(y:A)) DELETE
                            ((y:A),(z:A)))) DELETE
                          ((x:A),(z':A)))) /\
                        (y:A),
                        ((x:A),(z:A)) INSERT
                        ((p:A#A->bool) DELETE
                         ((x:A),(y:A)) DELETE
                         ((y:A),(z:A))) IN
                        {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                               (p:A#A->bool) deranges
                                               (x:A) INSERT
                                               ((s:A->bool) DELETE
                                                (y:A))} [115]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),16,15,22,21,65,70,69,85,89,93,114;
                        (p:A#A->bool) =
                        (let (z':A) =
                             (@(z':A).
                                  (((x:A),(z:A)) INSERT
                                   ((p:A#A->bool) DELETE
                                    ((x:A),(y:A)) DELETE
                                    ((y:A),(z:A))))
                                  ((x:A),(z':A))) in
                         ((x:A),(y:A)) INSERT
                         ((y:A),(z':A)) INSERT
                         ((((x:A),(z:A)) INSERT
                           ((p:A#A->bool) DELETE
                            ((x:A),(y:A)) DELETE
                            ((y:A),(z:A)))) DELETE
                          ((x:A),(z':A)))) /\
                        (y:A),
                        ((x:A),(z:A)) INSERT
                        ((p:A#A->bool) DELETE
                         ((x:A),(y:A)) DELETE
                         ((y:A),(z:A))) IN
                        {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                               (p:A#A->bool) deranges
                                               (x:A) INSERT
                                               ((s:A->bool) DELETE
                                                (y:A))} [116] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(@w:A. ((x,z) INSERT (p DELETE (x,y) DELETE (y,z))) (x,w)) = z")
  SUBST1_TAC),16,15,22,21,65,70,69,85,89,93,96,115;
                        ?(p2:A#A->bool).
                            (p:A#A->bool) =
                            (let (z:A) =
                                 (@(z:A). (p2:A#A->bool) ((x:A),(z:A))) in
                             ((x:A),(y:A)) INSERT
                             ((y:A),(z:A)) INSERT
                             ((p2:A#A->bool) DELETE ((x:A),(z:A)))) /\
                            (y:A),(p2:A#A->bool) IN
                            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                                   (p:A#A->bool) deranges
                                                   (x:A) INSERT
                                                   ((s:A->bool) DELETE
                                                    (y:A))} [117]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(x:A,z:A) INSERT ((p DELETE (x,y)) DELETE (y,z))")),16,15,22,21,65,70,69,85,89,93,116;
                        ?(p1:A) (p2:A#A->bool).
                            (p:A#A->bool) =
                            (let (z:A) =
                                 (@(z:A). (p2:A#A->bool) ((x:A),(z:A))) in
                             ((x:A),(p1:A)) INSERT
                             ((p1:A),(z:A)) INSERT
                             ((p2:A#A->bool) DELETE ((x:A),(z:A)))) /\
                            (p1:A),(p2:A#A->bool) IN
                            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                                   (p:A#A->bool) deranges
                                                   (x:A) INSERT
                                                   ((s:A->bool) DELETE
                                                    (y:A))} [118]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:A")),16,15,22,21,65,70,69,85,89,93,117;
                        (p:A#A->bool) IN
                        (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                        (\((y:A),(p:A#A->bool)).
                             let (z:A) =
                                 (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                             ((x:A),(y:A)) INSERT
                             ((y:A),(z:A)) INSERT
                             ((p:A#A->bool) DELETE ((x:A),(z:A))))
                        {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                               (p:A#A->bool) deranges
                                               (x:A) INSERT
                                               ((s:A->bool) DELETE
                                                (y:A))} [119]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; EXISTS_PAIR_THM; PAIR_BETA_THM]),16,15,22,21,65,70,69,85,89,93,118;
                        (p:A#A->bool) IN
                        (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                        (\((y:A),(p:A#A->bool)).
                             ((x:A),(y:A)) INSERT
                             ((y:A),(x:A)) INSERT
                             (p:A#A->bool))
                        {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                               (p:A#A->bool) deranges
                                               (s:A->bool) DELETE (y:A)} \/
                        (p:A#A->bool) IN
                        (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                        (\((y:A),(p:A#A->bool)).
                             let (z:A) =
                                 (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                             ((x:A),(y:A)) INSERT
                             ((y:A),(z:A)) INSERT
                             ((p:A#A->bool) DELETE ((x:A),(z:A))))
                        {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                               (p:A#A->bool) deranges
                                               (x:A) INSERT
                                               ((s:A->bool) DELETE
                                                (y:A))} [120]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),16,15,22,21,65,70,69,85,89,93,119;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),16,15,22,21,65,70,69,85,89,93,120;
                      (p:A#A->bool) IN
                      (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                      (\((y:A),(p:A#A->bool)).
                           ((x:A),(y:A)) INSERT
                           ((y:A),(x:A)) INSERT
                           (p:A#A->bool))
                      {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                             (p:A#A->bool) deranges
                                             (s:A->bool) DELETE (y:A)} \/
                      (p:A#A->bool) IN
                      (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                      (\((y:A),(p:A#A->bool)).
                           let (z:A) =
                               (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                           ((x:A),(y:A)) INSERT
                           ((y:A),(z:A)) INSERT
                           ((p:A#A->bool) DELETE ((x:A),(z:A))))
                      {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                             (p:A#A->bool) deranges
                                             (x:A) INSERT
                                             ((s:A->bool) DELETE (y:A))} [121]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "z:A IN s") ASSUME_TAC),16,15,22,21,65,70,69,85,89,91,92;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),16,15,22,21,65,70,69,85,89,121;
                    (p:A#A->bool) IN
                    (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                    (\((y:A),(p:A#A->bool)).
                         ((x:A),(y:A)) INSERT
                         ((y:A),(x:A)) INSERT
                         (p:A#A->bool))
                    {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                           (p:A#A->bool) deranges
                                           (s:A->bool) DELETE (y:A)} \/
                    (p:A#A->bool) IN
                    (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                    (\((y:A),(p:A#A->bool)).
                         let (z:A) =
                             (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                         ((x:A),(y:A)) INSERT
                         ((y:A),(z:A)) INSERT
                         ((p:A#A->bool) DELETE ((x:A),(z:A))))
                    {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                           (p:A#A->bool) deranges
                                           (x:A) INSERT
                                           ((s:A->bool) DELETE (y:A))} [122]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?z. p(y:A,z:A)") STRIP_ASSUME_TAC),16,15,22,21,65,70,69,85,87,88;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),16,15,22,21,65,70,69,85,122;
                  (p:A#A->bool) IN
                  (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                  (\((y:A),(p:A#A->bool)).
                       ((x:A),(y:A)) INSERT
                       ((y:A),(x:A)) INSERT
                       (p:A#A->bool))
                  {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                         (p:A#A->bool) deranges
                                         (s:A->bool) DELETE (y:A)} \/
                  (p:A#A->bool) IN
                  (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                  (\((y:A),(p:A#A->bool)).
                       let (z:A) =
                           (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                       ((x:A),(y:A)) INSERT
                       ((y:A),(z:A)) INSERT
                       ((p:A#A->bool) DELETE ((x:A),(z:A))))
                  {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                         (p:A#A->bool) deranges
                                         (x:A) INSERT
                                         ((s:A->bool) DELETE (y:A))} [123]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(p:A#A->bool)(y,x)")),16,15,22,21,65,70,69,71,84;
                  (p:A#A->bool) IN
                  (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                  (\((y:A),(p:A#A->bool)).
                       ((x:A),(y:A)) INSERT
                       ((y:A),(x:A)) INSERT
                       (p:A#A->bool))
                  {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                         (p:A#A->bool) deranges
                                         (s:A->bool) DELETE (y:A)} UNION
                  (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                  (\((y:A),(p:A#A->bool)).
                       let (z:A) =
                           (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                       ((x:A),(y:A)) INSERT
                       ((y:A),(z:A)) INSERT
                       ((p:A#A->bool) DELETE ((x:A),(z:A))))
                  {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                         (p:A#A->bool) deranges
                                         (x:A) INSERT
                                         ((s:A->bool) DELETE (y:A))} [124]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION]),16,15,22,21,65,70,69,123;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),16,15,22,21,65,70,69,124;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?y. y IN s /\\ p(x:A,y:A)") STRIP_ASSUME_TAC),16,15,22,21,65,67,68;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),16,15,22,21,64;
            !(x':A#A->bool).
                (x':A#A->bool) IN
                {(p:A#A->bool) | (p:A#A->bool) deranges
                                 (x:A) INSERT (s:A->bool)}
                ==> (x':A#A->bool) IN
                    (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                    (\((y:A),(p:A#A->bool)).
                         ((x:A),(y:A)) INSERT
                         ((y:A),(x:A)) INSERT
                         (p:A#A->bool))
                    {(y:A),(p:A#A->bool) | 
                    (y:A) IN (s:A->bool) /\
                    (p:A#A->bool) IN
                    {(p:A#A->bool) | (p:A#A->bool) deranges
                                     (s:A->bool) DELETE (y:A)}} UNION
                    (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                    (\((y:A),(p:A#A->bool)).
                         let (z:A) =
                             (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                         ((x:A),(y:A)) INSERT
                         ((y:A),(z:A)) INSERT
                         ((p:A#A->bool) DELETE ((x:A),(z:A))))
                    {(y:A),(p:A#A->bool) | 
                    (y:A) IN (s:A->bool) /\
                    (p:A#A->bool) IN
                    {(p:A#A->bool) | (p:A#A->bool) deranges
                                     (x:A) INSERT
                                     ((s:A->bool) DELETE (y:A))}} [125]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:A#A->bool")),16,15,22,21,63;
            (!(x':A#A->bool).
                 (x':A#A->bool) IN
                 (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                 (\((y:A),(p:A#A->bool)).
                      ((x:A),(y:A)) INSERT
                      ((y:A),(x:A)) INSERT
                      (p:A#A->bool))
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (s:A->bool) DELETE (y:A)}} UNION
                 (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                 (\((y:A),(p:A#A->bool)).
                      let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                      ((x:A),(y:A)) INSERT
                      ((y:A),(z:A)) INSERT
                      ((p:A#A->bool) DELETE ((x:A),(z:A))))
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (x:A) INSERT
                                        ((s:A->bool) DELETE (y:A))}}
                 ==> (x':A#A->bool) IN
                     {(p:A#A->bool) | (p:A#A->bool) deranges
                                      (x:A) INSERT (s:A->bool)}) /\
            (!(x':A#A->bool).
                 (x':A#A->bool) IN
                 {(p:A#A->bool) | (p:A#A->bool) deranges
                                  (x:A) INSERT (s:A->bool)}
                 ==> (x':A#A->bool) IN
                     (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                     (\((y:A),(p:A#A->bool)).
                          ((x:A),(y:A)) INSERT
                          ((y:A),(x:A)) INSERT
                          (p:A#A->bool))
                     {(y:A),(p:A#A->bool) | 
                     (y:A) IN (s:A->bool) /\
                     (p:A#A->bool) IN
                     {(p:A#A->bool) | (p:A#A->bool) deranges
                                      (s:A->bool) DELETE (y:A)}} UNION
                     (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                     (\((y:A),(p:A#A->bool)).
                          let (z:A) =
                              (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                          ((x:A),(y:A)) INSERT
                          ((y:A),(z:A)) INSERT
                          ((p:A#A->bool) DELETE ((x:A),(z:A))))
                     {(y:A),(p:A#A->bool) | 
                     (y:A) IN (s:A->bool) /\
                     (p:A#A->bool) IN
                     {(p:A#A->bool) | (p:A#A->bool) deranges
                                      (x:A) INSERT
                                      ((s:A->bool) DELETE (y:A))}}) [126]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),16,15,22,21,62,125;
            !(x':A#A->bool).
                ((x':A#A->bool) IN
                 (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                 (\((y:A),(p:A#A->bool)).
                      ((x:A),(y:A)) INSERT
                      ((y:A),(x:A)) INSERT
                      (p:A#A->bool))
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (s:A->bool) DELETE (y:A)}} UNION
                 (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                 (\((y:A),(p:A#A->bool)).
                      let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                      ((x:A),(y:A)) INSERT
                      ((y:A),(z:A)) INSERT
                      ((p:A#A->bool) DELETE ((x:A),(z:A))))
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (x:A) INSERT
                                        ((s:A->bool) DELETE (y:A))}}
                 ==> (x':A#A->bool) IN
                     {(p:A#A->bool) | (p:A#A->bool) deranges
                                      (x:A) INSERT (s:A->bool)}) /\
                ((x':A#A->bool) IN
                 {(p:A#A->bool) | (p:A#A->bool) deranges
                                  (x:A) INSERT (s:A->bool)}
                 ==> (x':A#A->bool) IN
                     (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                     (\((y:A),(p:A#A->bool)).
                          ((x:A),(y:A)) INSERT
                          ((y:A),(x:A)) INSERT
                          (p:A#A->bool))
                     {(y:A),(p:A#A->bool) | 
                     (y:A) IN (s:A->bool) /\
                     (p:A#A->bool) IN
                     {(p:A#A->bool) | (p:A#A->bool) deranges
                                      (s:A->bool) DELETE (y:A)}} UNION
                     (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                     (\((y:A),(p:A#A->bool)).
                          let (z:A) =
                              (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                          ((x:A),(y:A)) INSERT
                          ((y:A),(z:A)) INSERT
                          ((p:A#A->bool) DELETE ((x:A),(z:A))))
                     {(y:A),(p:A#A->bool) | 
                     (y:A) IN (s:A->bool) /\
                     (p:A#A->bool) IN
                     {(p:A#A->bool) | (p:A#A->bool) deranges
                                      (x:A) INSERT
                                      ((s:A->bool) DELETE (y:A))}}) [127]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),16,15,22,21,126;
            !(x':A#A->bool).
                ((x':A#A->bool) IN
                 {(p:A#A->bool) | (p:A#A->bool) deranges
                                  (x:A) INSERT (s:A->bool)}) =
                ((x':A#A->bool) IN
                 (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                 (\((y:A),(p:A#A->bool)).
                      ((x:A),(y:A)) INSERT
                      ((y:A),(x:A)) INSERT
                      (p:A#A->bool))
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (s:A->bool) DELETE (y:A)}} UNION
                 (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                 (\((y:A),(p:A#A->bool)).
                      let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                      ((x:A),(y:A)) INSERT
                      ((y:A),(z:A)) INSERT
                      ((p:A#A->bool) DELETE ((x:A),(z:A))))
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (x:A) INSERT
                                        ((s:A->bool) DELETE (y:A))}}) [128]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a <=> b) <=> (b ==> a) /\\ (a ==> b)")]),16,15,22,21,127;
            {(p:A#A->bool) | (p:A#A->bool) deranges
                             (x:A) INSERT (s:A->bool)} =
            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
            (\((y:A),(p:A#A->bool)).
                 ((x:A),(y:A)) INSERT
                 ((y:A),(x:A)) INSERT
                 (p:A#A->bool))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool) DELETE (y:A)}} UNION
            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
            (\((y:A),(p:A#A->bool)).
                 let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(y:A)) INSERT
                 ((y:A),(z:A)) INSERT
                 ((p:A#A->bool) DELETE ((x:A),(z:A))))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (x:A) INSERT
                                   ((s:A->bool) DELETE (y:A))}} [129]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),16,15,22,21,128;
            ~((x:A) IN (s:A->bool))
            ==> (!(p1:A) (p2:A#A->bool) (p1':A) 
                     (p2':A#A->bool).
                     ((p1:A) IN (s:A->bool) /\
                      (p2:A#A->bool) deranges (s:A->bool) DELETE (p1:A)) /\
                     ((p1':A) IN (s:A->bool) /\
                      (p2':A#A->bool) deranges
                      (s:A->bool) DELETE (p1':A)) /\
                     (!(p1'':A) (p2'':A).
                          (((p1'':A),(p2'':A) IN (p2:A#A->bool) \/
                            (p1'':A) = (p1:A) /\ (p2'':A) = (x:A)) \/
                           (p1'':A) = (x:A) /\ (p2'':A) = (p1:A)) =
                          (((p1'':A),(p2'':A) IN (p2':A#A->bool) \/
                            (p1'':A) = (p1':A) /\ (p2'':A) = (x:A)) \/
                           (p1'':A) = (x:A) /\ (p2'':A) = (p1':A)))
                     ==> (p1:A) = (p1':A) /\
                         (!(p1:A) (p2'':A).
                              (p2:A#A->bool) ((p1:A),(p2'':A)) =
                              (p2':A#A->bool) ((p1:A),(p2'':A)))) [130]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (REL_TAC),16,15,22;
            !(p1:A) (p2:A#A->bool) (p1':A) 
                (p2':A#A->bool).
                ((p1:A) IN (s:A->bool) /\
                 (p2:A#A->bool) deranges (s:A->bool) DELETE (p1:A)) /\
                ((p1':A) IN (s:A->bool) /\
                 (p2':A#A->bool) deranges (s:A->bool) DELETE (p1':A)) /\
                (!(p1'':A) (p2'':A).
                     (((p1'':A),(p2'':A) IN (p2:A#A->bool) \/
                       (p1'':A) = (p1:A) /\ (p2'':A) = (x:A)) \/
                      (p1'':A) = (x:A) /\ (p2'':A) = (p1:A)) =
                     (((p1'':A),(p2'':A) IN (p2':A#A->bool) \/
                       (p1'':A) = (p1':A) /\ (p2'':A) = (x:A)) \/
                      (p1'':A) = (x:A) /\ (p2'':A) = (p1':A)))
                ==> (p1:A) = (p1':A) /\
                    (!(p1:A) (p2'':A).
                         (p2:A#A->bool) ((p1:A),(p2'':A)) =
                         (p2':A#A->bool) ((p1:A),(p2'':A))) [131]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(x:A IN s)")),16,15,22,21,130;
            !(p1:A) (p2:A#A->bool) (p1':A) 
                (p2':A#A->bool).
                ((p1:A) IN (s:A->bool) /\
                 (p2:A#A->bool) deranges (s:A->bool) DELETE (p1:A)) /\
                ((p1':A) IN (s:A->bool) /\
                 (p2':A#A->bool) deranges (s:A->bool) DELETE (p1':A)) /\
                ((x:A),(p1:A)) INSERT
                ((p1:A),(x:A)) INSERT
                (p2:A#A->bool) =
                ((x:A),(p1':A)) INSERT
                ((p1':A),(x:A)) INSERT
                (p2':A#A->bool)
                ==> (p1:A) = (p1':A) /\
                    (p2:A#A->bool) = (p2':A#A->bool) [132]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; INSERT; IN_ELIM_THM; FORALL_PAIR_THM; PAIR_EQ]),16,15,22,21,131;
            !(p1:A) (p2:A#A->bool) (p1':A) 
                (p2':A#A->bool).
                (?(y:A) (p:A#A->bool).
                     (p1:A) = (y:A) /\
                     (p2:A#A->bool) = (p:A#A->bool) /\
                     (y:A) IN (s:A->bool) /\
                     (p:A#A->bool) deranges (s:A->bool) DELETE (y:A)) /\
                (?(y:A) (p:A#A->bool).
                     (p1':A) = (y:A) /\
                     (p2':A#A->bool) = (p:A#A->bool) /\
                     (y:A) IN (s:A->bool) /\
                     (p:A#A->bool) deranges (s:A->bool) DELETE (y:A)) /\
                ((x:A),(p1:A)) INSERT
                ((p1:A),(x:A)) INSERT
                (p2:A#A->bool) =
                ((x:A),(p1':A)) INSERT
                ((p1':A),(x:A)) INSERT
                (p2':A#A->bool)
                ==> (p1:A) = (p1':A) /\
                    (p2:A#A->bool) = (p2':A#A->bool) [133]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),16,15,22,21,132;
            !(p1:A) (p2:A#A->bool) (p1':A) 
                (p2':A#A->bool).
                (?(y:A) (p:A#A->bool).
                     ((y:A) IN (s:A->bool) /\
                      (p:A#A->bool) deranges (s:A->bool) DELETE (y:A)) /\
                     (p1:A) = (y:A) /\
                     (p2:A#A->bool) = (p:A#A->bool)) /\
                (?(y:A) (p:A#A->bool).
                     ((y:A) IN (s:A->bool) /\
                      (p:A#A->bool) deranges (s:A->bool) DELETE (y:A)) /\
                     (p1':A) = (y:A) /\
                     (p2':A#A->bool) = (p:A#A->bool)) /\
                ((x:A),(p1:A)) INSERT
                ((p1:A),(x:A)) INSERT
                (p2:A#A->bool) =
                ((x:A),(p1':A)) INSERT
                ((p1':A),(x:A)) INSERT
                (p2':A#A->bool)
                ==> (p1:A) = (p1':A) /\
                    (p2:A#A->bool) = (p2':A#A->bool) [134]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b) /\\ c /\\ d <=> c /\\ d /\\ a /\\ b")]),16,15,22,21,133;
            !(x':A#(A#A->bool)) (y:A#(A#A->bool)).
                (x':A#(A#A->bool)) IN
                {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                       (p:A#A->bool) IN
                                       {(p:A#A->bool) | 
                                       (p:A#A->bool) deranges
                                       (s:A->bool) DELETE (y:A)}} /\
                (y:A#(A#A->bool)) IN
                {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                       (p:A#A->bool) IN
                                       {(p:A#A->bool) | 
                                       (p:A#A->bool) deranges
                                       (s:A->bool) DELETE (y:A)}} /\
                (\((y:A),(p:A#A->bool)).
                     ((x:A),(y:A)) INSERT
                     ((y:A),(x:A)) INSERT
                     (p:A#A->bool))
                (x':A#(A#A->bool)) =
                (\((y:A),(p:A#A->bool)).
                     ((x:A),(y:A)) INSERT
                     ((y:A),(x:A)) INSERT
                     (p:A#A->bool))
                (y:A#(A#A->bool))
                ==> (x':A#(A#A->bool)) = (y:A#(A#A->bool)) [135]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_THM; PAIR_BETA_THM; PAIR_EQ]),16,15,22,21,134;
            !(y:A).
                (y:A) IN (s:A->bool)
                ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                     (s:A->bool) DELETE (y:A)} HAS_SIZE
                    (derangements:num->num) (n:num) [136]
            proof
              let y be A;
              assume (y:A) IN (s:A->bool) [137];
              (FINITE:(A->bool)->bool) (s:A->bool) /\
              (CARD:(A->bool)->num) (s:A->bool) = (n:num) + 1
              ==> (if (y:A) IN (s:A->bool)
                   then ((n:num) + 1) - 1
                   else (n:num) + 1) =
                  (n:num) [138]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ADD_SUB]),15,21,137;
              (s:A->bool) HAS_SIZE (n:num) + 1
              ==> (s:A->bool) DELETE (y:A) HAS_SIZE (n:num) [139]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [HAS_SIZE; FINITE_DELETE; CARD_DELETE]),15,21,137,138;
              (s:A->bool) DELETE (y:A) HAS_SIZE (n:num) [140]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(s:A->bool) HAS_SIZE (n + 1)")),15,22,21,137,139;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),16,15,22,21,137,140;
            (s:A->bool) HAS_SIZE (n:num) + 1 /\
            (!(y:A).
                 (y:A) IN (s:A->bool)
                 ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                      (s:A->bool) DELETE (y:A)} HAS_SIZE
                     (derangements:num->num) (n:num)) [141]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,22,21,136;
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool) DELETE (y:A)}} HAS_SIZE
            ((n:num) + 1) * (derangements:num->num) (n:num) [142]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_PRODUCT_DEPENDENT),16,15,22,21,141;
            (!(x':A#(A#A->bool)) (y:A#(A#A->bool)).
                 (x':A#(A#A->bool)) IN
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (s:A->bool) DELETE (y:A)}} /\
                 (y:A#(A#A->bool)) IN
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (s:A->bool) DELETE (y:A)}} /\
                 (\((y:A),(p:A#A->bool)).
                      ((x:A),(y:A)) INSERT
                      ((y:A),(x:A)) INSERT
                      (p:A#A->bool))
                 (x':A#(A#A->bool)) =
                 (\((y:A),(p:A#A->bool)).
                      ((x:A),(y:A)) INSERT
                      ((y:A),(x:A)) INSERT
                      (p:A#A->bool))
                 (y:A#(A#A->bool))
                 ==> (x':A#(A#A->bool)) = (y:A#(A#A->bool))) /\
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool) DELETE (y:A)}} HAS_SIZE
            ((n:num) + 1) * (derangements:num->num) (n:num) [143]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),16,15,22,21,135,142;
            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
            (\((y:A),(p:A#A->bool)).
                 ((x:A),(y:A)) INSERT
                 ((y:A),(x:A)) INSERT
                 (p:A#A->bool))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool) DELETE (y:A)}} HAS_SIZE
            ((n:num) + 1) * (derangements:num->num) (n:num) [144]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),16,15,22,21,143;
            !(y:A) (y':A) (p:A#A->bool) (p':A#A->bool).
                ((y:A) IN (s:A->bool) /\
                 (p:A#A->bool) deranges
                 (x:A) INSERT ((s:A->bool) DELETE (y:A))) /\
                ((y':A) IN (s:A->bool) /\
                 (p':A#A->bool) deranges
                 (x:A) INSERT ((s:A->bool) DELETE (y':A))) /\
                (let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(y:A)) INSERT
                 ((y:A),(z:A)) INSERT
                 ((p:A#A->bool) DELETE ((x:A),(z:A)))) =
                (let (z:A) = (@(z:A). (p':A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(y':A)) INSERT
                 ((y':A),(z:A)) INSERT
                 ((p':A#A->bool) DELETE ((x:A),(z:A))))
                ==> (y:A) = (y':A) /\ (p:A#A->bool) = (p':A#A->bool) [145]
            proof
              let y y' be A;
              let p p' be A#A->bool;
              (p:A#A->bool) deranges
              (x:A) INSERT ((s:A->bool) DELETE (y:A))
              ==> (y:A) IN (s:A->bool)
              ==> ((y':A) IN (s:A->bool) /\
                   (p':A#A->bool) deranges
                   (x:A) INSERT ((s:A->bool) DELETE (y':A))) /\
                  (let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                   ((x:A),(y:A)) INSERT
                   ((y:A),(z:A)) INSERT
                   ((p:A#A->bool) DELETE ((x:A),(z:A)))) =
                  (let (z:A) = (@(z:A). (p':A#A->bool) ((x:A),(z:A))) in
                   ((x:A),(y':A)) INSERT
                   ((y':A),(z:A)) INSERT
                   ((p':A#A->bool) DELETE ((x:A),(z:A))))
              ==> (y:A) = (y':A) /\ (p:A#A->bool) = (p':A#A->bool) [146]
              proof
                assume (p:A#A->bool) deranges
                       (x:A) INSERT ((s:A->bool) DELETE (y:A)) [147];
                assume (y:A) IN (s:A->bool) [148];
                (p':A#A->bool) deranges
                (x:A) INSERT ((s:A->bool) DELETE (y':A))
                ==> (y':A) IN (s:A->bool)
                ==> (let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                     ((x:A),(y:A)) INSERT
                     ((y:A),(z:A)) INSERT
                     ((p:A#A->bool) DELETE ((x:A),(z:A)))) =
                    (let (z:A) = (@(z:A). (p':A#A->bool) ((x:A),(z:A))) in
                     ((x:A),(y':A)) INSERT
                     ((y':A),(z:A)) INSERT
                     ((p':A#A->bool) DELETE ((x:A),(z:A))))
                ==> (y:A) = (y':A) /\ (p:A#A->bool) = (p':A#A->bool) [149]
                proof
                  assume (p':A#A->bool) deranges
                         (x:A) INSERT ((s:A->bool) DELETE (y':A)) [150];
                  assume (y':A) IN (s:A->bool) [151];
                  !(z:A) (z':A).
                      (@(z:A). (p':A#A->bool) ((x:A),(z:A))) = (z':A)
                      ==> (@(z:A). (p:A#A->bool) ((x:A),(z:A))) = (z:A)
                      ==> (let (z:A) = (z:A) in
                           ((x:A),(y:A)) INSERT
                           ((y:A),(z:A)) INSERT
                           ((p:A#A->bool) DELETE ((x:A),(z:A)))) =
                          (let (z:A) = (z':A) in
                           ((x:A),(y':A)) INSERT
                           ((y':A),(z:A)) INSERT
                           ((p':A#A->bool) DELETE ((x:A),(z:A))))
                      ==> (y:A) = (y':A) /\
                          (p:A#A->bool) = (p':A#A->bool) [152]
                  proof
                    let z z' be A;
                    assume (@(z:A). (p':A#A->bool) ((x:A),(z:A))) =
                           (z':A) [153];
                    assume (@(z:A). (p:A#A->bool) ((x:A),(z:A))) =
                           (z:A) [154];
                    (!(s:A->bool).
                         (s:A->bool) HAS_SIZE (n:num)
                         ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                              (s:A->bool)} HAS_SIZE
                             (derangements:num->num) (n:num))
                    ==> (!(s:A->bool).
                             (s:A->bool) HAS_SIZE (n:num) + 1
                             ==> {(p:A#A->bool) | 
                                 (p:A#A->bool) deranges
                                 (s:A->bool)} HAS_SIZE
                                 (derangements:num->num) ((n:num) + 1))
                    ==> (s:A->bool) HAS_SIZE (n:num) + 1
                    ==> ~((x:A) IN (s:A->bool))
                    ==> (y:A) IN (s:A->bool)
                    ==> (p:A#A->bool) deranges
                        (x:A) INSERT ((s:A->bool) DELETE (y:A))
                    ==> (y':A) IN (s:A->bool)
                    ==> (p':A#A->bool) deranges
                        (x:A) INSERT ((s:A->bool) DELETE (y':A))
                    ==> (?(z:A). (p:A#A->bool) ((x:A),(z:A))) [155]
                      from REL_TAC;
                    ?(z:A). (p:A#A->bool) ((x:A),(z:A)) [156]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,148,147,151,150,155;
                    (p:A#A->bool)
                    ((x:A),(@(z:A). (p:A#A->bool) ((x:A),(z:A)))) [157]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),16,15,22,21,148,147,151,150,156;
                    (!(s:A->bool).
                         (s:A->bool) HAS_SIZE (n:num)
                         ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                              (s:A->bool)} HAS_SIZE
                             (derangements:num->num) (n:num))
                    ==> (!(s:A->bool).
                             (s:A->bool) HAS_SIZE (n:num) + 1
                             ==> {(p:A#A->bool) | 
                                 (p:A#A->bool) deranges
                                 (s:A->bool)} HAS_SIZE
                                 (derangements:num->num) ((n:num) + 1))
                    ==> (s:A->bool) HAS_SIZE (n:num) + 1
                    ==> ~((x:A) IN (s:A->bool))
                    ==> (y:A) IN (s:A->bool)
                    ==> (p:A#A->bool) deranges
                        (x:A) INSERT ((s:A->bool) DELETE (y:A))
                    ==> (y':A) IN (s:A->bool)
                    ==> (p':A#A->bool) deranges
                        (x:A) INSERT ((s:A->bool) DELETE (y':A))
                    ==> (?(z:A). (p':A#A->bool) ((x:A),(z:A))) [158]
                      from REL_TAC;
                    ?(z:A). (p':A#A->bool) ((x:A),(z:A)) [159]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,148,147,151,150,158;
                    (p':A#A->bool)
                    ((x:A),(@(z:A). (p':A#A->bool) ((x:A),(z:A)))) [160]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),16,15,22,21,148,147,151,150,159;
                    (p:A#A->bool)
                    ((x:A),(@(z:A). (p:A#A->bool) ((x:A),(z:A)))) /\
                    (p':A#A->bool)
                    ((x:A),(@(z:A). (p':A#A->bool) ((x:A),(z:A)))) [161]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,15,22,21,148,147,151,150,157,160;
                    (p:A#A->bool) ((x:A),(z:A)) /\
                    (p':A#A->bool) ((x:A),(z':A)) [162]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) SUBST1_TAC SYM))),16,15,22,21,148,147,151,150,154,153,161;
                    (p':A#A->bool) ((x:A),(z':A))
                    ==> (p:A#A->bool) ((x:A),(z:A))
                    ==> ((x:A),(y:A)) INSERT
                        ((y:A),(z:A)) INSERT
                        ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                        ((x:A),(y':A)) INSERT
                        ((y':A),(z':A)) INSERT
                        ((p':A#A->bool) DELETE ((x:A),(z':A)))
                    ==> (y:A) = (y':A) /\
                        (p:A#A->bool) = (p':A#A->bool) [163]
                    proof
                      assume (p':A#A->bool) ((x:A),(z':A)) [164];
                      assume (p:A#A->bool) ((x:A),(z:A)) [165];
                      (!(s:A->bool).
                           (s:A->bool) HAS_SIZE (n:num)
                           ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                (s:A->bool)} HAS_SIZE
                               (derangements:num->num) (n:num))
                      ==> (!(s:A->bool).
                               (s:A->bool) HAS_SIZE (n:num) + 1
                               ==> {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool)} HAS_SIZE
                                   (derangements:num->num)
                                   ((n:num) + 1))
                      ==> (s:A->bool) HAS_SIZE (n:num) + 1
                      ==> ~((x:A) IN (s:A->bool))
                      ==> (y:A) IN (s:A->bool)
                      ==> (p:A#A->bool) deranges
                          (x:A) INSERT ((s:A->bool) DELETE (y:A))
                      ==> (y':A) IN (s:A->bool)
                      ==> (p':A#A->bool) deranges
                          (x:A) INSERT ((s:A->bool) DELETE (y':A))
                      ==> (p:A#A->bool) ((x:A),(z:A))
                      ==> (p':A#A->bool) ((x:A),(z':A))
                      ==> (z:A) IN (s:A->bool) /\ (z':A) IN (s:A->bool) [166]
                        from REL_TAC;
                      (z:A) IN (s:A->bool) /\ (z':A) IN (s:A->bool) [167]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,148,147,151,150,165,164,166;
                      (z':A) IN (s:A->bool)
                      ==> (z:A) IN (s:A->bool)
                      ==> ((x:A),(y:A)) INSERT
                          ((y:A),(z:A)) INSERT
                          ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                          ((x:A),(y':A)) INSERT
                          ((y':A),(z':A)) INSERT
                          ((p':A#A->bool) DELETE ((x:A),(z':A)))
                      ==> (y:A) = (y':A) /\
                          (p:A#A->bool) = (p':A#A->bool) [168]
                      proof
                        assume (z':A) IN (s:A->bool) [169];
                        assume (z:A) IN (s:A->bool) [170];
                        (!(s:A->bool).
                             (s:A->bool) HAS_SIZE (n:num)
                             ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                  (s:A->bool)} HAS_SIZE
                                 (derangements:num->num) (n:num))
                        ==> (!(s:A->bool).
                                 (s:A->bool) HAS_SIZE (n:num) + 1
                                 ==> {(p:A#A->bool) | 
                                     (p:A#A->bool) deranges
                                     (s:A->bool)} HAS_SIZE
                                     (derangements:num->num)
                                     ((n:num) + 1))
                        ==> (s:A->bool) HAS_SIZE (n:num) + 1
                        ==> ~((x:A) IN (s:A->bool))
                        ==> (y:A) IN (s:A->bool)
                        ==> (p:A#A->bool) deranges
                            (x:A) INSERT ((s:A->bool) DELETE (y:A))
                        ==> (y':A) IN (s:A->bool)
                        ==> (p':A#A->bool) deranges
                            (x:A) INSERT ((s:A->bool) DELETE (y':A))
                        ==> (p:A#A->bool) ((x:A),(z:A))
                        ==> (p':A#A->bool) ((x:A),(z':A))
                        ==> (z:A) IN (s:A->bool)
                        ==> (z':A) IN (s:A->bool)
                        ==> ((x:A),(y:A) IN (p':A#A->bool) /\
                             ~((y:A) = (z':A)) \/
                             (x:A) = (y':A) /\ (y:A) = (z':A)) \/
                            (y:A) = (y':A)
                        ==> (y:A) = (y':A) [171] from REL_TAC;
                        ((x:A),(y:A) IN (p':A#A->bool) /\
                         ~((y:A) = (z':A)) \/
                         (x:A) = (y':A) /\ (y:A) = (z':A)) \/
                        (y:A) = (y':A)
                        ==> (y:A) = (y':A) [172]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,148,147,151,150,165,164,170,169,171;
                        (((x:A),(y:A)) INSERT
                         ((y:A),(z:A)) INSERT
                         ((p:A#A->bool) DELETE ((x:A),(z:A))))
                        ((x:A),(y:A)) =
                        (((x:A),(y':A)) INSERT
                         ((y':A),(z':A)) INSERT
                         ((p':A#A->bool) DELETE ((x:A),(z':A))))
                        ((x:A),(y:A))
                        ==> (y:A) = (y':A) [173]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INSERT; DELETE; IN_ELIM_THM; PAIR_BETA_THM; PAIR_EQ]),16,15,22,21,148,147,151,150,165,164,170,169,172;
                        ((x:A),(y:A)) INSERT
                        ((y:A),(z:A)) INSERT
                        ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                        ((x:A),(y':A)) INSERT
                        ((y':A),(z':A)) INSERT
                        ((p':A#A->bool) DELETE ((x:A),(z':A)))
                        ==> (y:A) = (y':A) [174]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (C AP_THM (parse_term "(x:A,y:A)")))),16,15,22,21,148,147,151,150,165,164,170,169,173;
                        (z':A) IN (s:A->bool)
                        ==> (z:A) IN (s:A->bool)
                        ==> (p':A#A->bool) ((x:A),(z':A))
                        ==> (p:A#A->bool) ((x:A),(z:A))
                        ==> (p':A#A->bool) deranges
                            (x:A) INSERT ((s:A->bool) DELETE (y:A))
                        ==> ((x:A),(y:A)) INSERT
                            ((y:A),(z:A)) INSERT
                            ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                            ((x:A),(y:A)) INSERT
                            ((y:A),(z':A)) INSERT
                            ((p':A#A->bool) DELETE ((x:A),(z':A)))
                        ==> (p:A#A->bool) = (p':A#A->bool) [175]
                        proof
                          assume (z':A) IN (s:A->bool) [176];
                          assume (z:A) IN (s:A->bool) [177];
                          assume (p':A#A->bool) ((x:A),(z':A)) [178];
                          assume (p:A#A->bool) ((x:A),(z:A)) [179];
                          assume (p':A#A->bool) deranges
                                 (x:A) INSERT
                                 ((s:A->bool) DELETE (y:A)) [180];
                          (z':A) = (z:A)
                          ==> ((x:A),(y:A)) INSERT
                              ((y:A),(z:A)) INSERT
                              ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                              ((x:A),(y:A)) INSERT
                              ((y:A),(z':A)) INSERT
                              ((p':A#A->bool) DELETE ((x:A),(z':A)))
                          ==> (p:A#A->bool) = (p':A#A->bool) [181]
                          proof
                            assume (z':A) = (z:A) [182];
                            (z:A) IN (s:A->bool)
                            ==> (z:A) IN (s:A->bool)
                            ==> (p':A#A->bool) ((x:A),(z:A))
                            ==> ((x:A),(y:A)) INSERT
                                ((y:A),(z:A)) INSERT
                                ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                                ((x:A),(y:A)) INSERT
                                ((y:A),(z:A)) INSERT
                                ((p':A#A->bool) DELETE ((x:A),(z:A)))
                            ==> (p:A#A->bool) = (p':A#A->bool) [183]
                            proof
                              assume (z:A) IN (s:A->bool) [184];
                              assume (z:A) IN (s:A->bool) [185];
                              assume (p':A#A->bool) ((x:A),(z:A)) [186];
                              (!(s:A->bool).
                                   (s:A->bool) HAS_SIZE (n:num)
                                   ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                        (s:A->bool)} HAS_SIZE
                                       (derangements:num->num) (n:num))
                              ==> (!(s:A->bool).
                                       (s:A->bool) HAS_SIZE (n:num) + 1
                                       ==> {(p:A#A->bool) | 
                                           (p:A#A->bool) deranges
                                           (s:A->bool)} HAS_SIZE
                                           (derangements:num->num)
                                           ((n:num) + 1))
                              ==> (s:A->bool) HAS_SIZE (n:num) + 1
                              ==> ~((x:A) IN (s:A->bool))
                              ==> (y:A) IN (s:A->bool)
                              ==> (p:A#A->bool) deranges
                                  (x:A) INSERT
                                  ((s:A->bool) DELETE (y:A))
                              ==> (y:A) IN (s:A->bool)
                              ==> (p':A#A->bool) deranges
                                  (x:A) INSERT
                                  ((s:A->bool) DELETE (y:A))
                              ==> (p:A#A->bool) ((x:A),(z:A))
                              ==> (p':A#A->bool) ((x:A),(z:A))
                              ==> (z:A) IN (s:A->bool)
                              ==> (z:A) IN (s:A->bool)
                              ==> (~((x:A),(y:A) IN
                                     (p:A#A->bool) DELETE ((x:A),(z:A))) /\
                                   ~((x:A),(y:A) IN
                                     (p':A#A->bool) DELETE
                                     ((x:A),(z:A))) /\
                                   ~((y:A),(z:A) IN
                                     (p:A#A->bool) DELETE ((x:A),(z:A))) /\
                                   ~((y:A),(z:A) IN
                                     (p':A#A->bool) DELETE
                                     ((x:A),(z:A)))
                                   ==> (p:A#A->bool) DELETE
                                       ((x:A),(z:A)) =
                                       (p':A#A->bool) DELETE
                                       ((x:A),(z:A)))
                              ==> (p:A#A->bool) = (p':A#A->bool) [187]
                                from REL_TAC;
                              (~((x:A),(y:A) IN
                                 (p:A#A->bool) DELETE ((x:A),(z:A))) /\
                               ~((x:A),(y:A) IN
                                 (p':A#A->bool) DELETE ((x:A),(z:A))) /\
                               ~((y:A),(z:A) IN
                                 (p:A#A->bool) DELETE ((x:A),(z:A))) /\
                               ~((y:A),(z:A) IN
                                 (p':A#A->bool) DELETE ((x:A),(z:A)))
                               ==> (p:A#A->bool) DELETE ((x:A),(z:A)) =
                                   (p':A#A->bool) DELETE ((x:A),(z:A)))
                              ==> (p:A#A->bool) = (p':A#A->bool) [188]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,148,147,148,180,179,186,185,185,187;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (SET_RULE
           (parse_term
              "a INSERT b INSERT s = a INSERT b INSERT t\n        ==> ~(a IN s) /\\ ~(a IN t) /\\ ~(b IN s) /\\ ~(b IN t) ==> s = t"))))),16,15,22,21,148,147,148,180,179,186,185,185,188;
                            ((x:A),(y:A)) INSERT
                            ((y:A),(z:A)) INSERT
                            ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                            ((x:A),(y:A)) INSERT
                            ((y:A),(z:A)) INSERT
                            ((p':A#A->bool) DELETE ((x:A),(z:A)))
                            ==> (p:A#A->bool) = (p':A#A->bool) [189]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),16,15,22,21,148,147,148,180,179,178,177,176,182,183;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,22,21,148,147,148,180,179,178,177,176,182,189;
                          ~((z':A) = (z:A))
                          ==> ((x:A),(y:A)) INSERT
                              ((y:A),(z:A)) INSERT
                              ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                              ((x:A),(y:A)) INSERT
                              ((y:A),(z':A)) INSERT
                              ((p':A#A->bool) DELETE ((x:A),(z':A)))
                          ==> (p:A#A->bool) = (p':A#A->bool) [190]
                          proof
                            assume ~((z':A) = (z:A)) [191];
                            (!(s:A->bool).
                                 (s:A->bool) HAS_SIZE (n:num)
                                 ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                      (s:A->bool)} HAS_SIZE
                                     (derangements:num->num) (n:num))
                            ==> (!(s:A->bool).
                                     (s:A->bool) HAS_SIZE (n:num) + 1
                                     ==> {(p:A#A->bool) | 
                                         (p:A#A->bool) deranges
                                         (s:A->bool)} HAS_SIZE
                                         (derangements:num->num)
                                         ((n:num) + 1))
                            ==> (s:A->bool) HAS_SIZE (n:num) + 1
                            ==> ~((x:A) IN (s:A->bool))
                            ==> (y:A) IN (s:A->bool)
                            ==> (p:A#A->bool) deranges
                                (x:A) INSERT ((s:A->bool) DELETE (y:A))
                            ==> (y:A) IN (s:A->bool)
                            ==> (p':A#A->bool) deranges
                                (x:A) INSERT ((s:A->bool) DELETE (y:A))
                            ==> (p:A#A->bool) ((x:A),(z:A))
                            ==> (p':A#A->bool) ((x:A),(z':A))
                            ==> (z:A) IN (s:A->bool)
                            ==> (z':A) IN (s:A->bool)
                            ==> ~((z':A) = (z:A))
                            ==> ((y:A),(z:A) IN (p':A#A->bool) /\
                                 ~((y:A) = (x:A) /\ (z:A) = (z':A)) \/
                                 (z:A) = (z':A)) \/
                                (y:A) = (x:A) /\ (z:A) = (y:A)
                            ==> (p:A#A->bool) = (p':A#A->bool) [192]
                              from REL_TAC;
                            ((y:A),(z:A) IN (p':A#A->bool) /\
                             ~((y:A) = (x:A) /\ (z:A) = (z':A)) \/
                             (z:A) = (z':A)) \/
                            (y:A) = (x:A) /\ (z:A) = (y:A)
                            ==> (p:A#A->bool) = (p':A#A->bool) [193]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,148,147,148,180,179,178,177,176,191,192;
                            (((x:A),(y:A)) INSERT
                             ((y:A),(z:A)) INSERT
                             ((p:A#A->bool) DELETE ((x:A),(z:A))))
                            ((y:A),(z:A)) =
                            (((x:A),(y:A)) INSERT
                             ((y:A),(z':A)) INSERT
                             ((p':A#A->bool) DELETE ((x:A),(z':A))))
                            ((y:A),(z:A))
                            ==> (p:A#A->bool) = (p':A#A->bool) [194]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INSERT; DELETE; IN_ELIM_THM; PAIR_BETA_THM; PAIR_EQ]),16,15,22,21,148,147,148,180,179,178,177,176,191,193;
                            ((x:A),(y:A)) INSERT
                            ((y:A),(z:A)) INSERT
                            ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                            ((x:A),(y:A)) INSERT
                            ((y:A),(z':A)) INSERT
                            ((p':A#A->bool) DELETE ((x:A),(z':A)))
                            ==> (p:A#A->bool) = (p':A#A->bool) [195]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (C AP_THM (parse_term "(y:A,z:A)")))),16,15,22,21,148,147,148,180,179,178,177,176,191,194;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,22,21,148,147,148,180,179,178,177,176,191,195;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z':A = z")),16,15,22,21,148,147,148,180,179,178,177,176,181,190;
                        (y:A) = (y':A)
                        ==> ((x:A),(y:A)) INSERT
                            ((y:A),(z:A)) INSERT
                            ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                            ((x:A),(y':A)) INSERT
                            ((y':A),(z':A)) INSERT
                            ((p':A#A->bool) DELETE ((x:A),(z':A)))
                        ==> (p:A#A->bool) = (p':A#A->bool) [196]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),16,15,22,21,148,147,151,150,165,164,170,169,175;
                        ((x:A),(y:A)) INSERT
                        ((y:A),(z:A)) INSERT
                        ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                        ((x:A),(y':A)) INSERT
                        ((y':A),(z':A)) INSERT
                        ((p':A#A->bool) DELETE ((x:A),(z':A)))
                        ==> (y:A) = (y':A)
                        ==> (p:A#A->bool) = (p':A#A->bool) [197]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b ==> a ==> c")]),16,15,22,21,148,147,151,150,165,164,170,169,196;
                        ((x:A),(y:A)) INSERT
                        ((y:A),(z:A)) INSERT
                        ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                        ((x:A),(y':A)) INSERT
                        ((y':A),(z':A)) INSERT
                        ((p':A#A->bool) DELETE ((x:A),(z':A)))
                        ==> (y:A) = (y':A) /\
                            (p:A#A->bool) = (p':A#A->bool) [198]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN
  (fun th ->
     then_
       (then_
          (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b")))
          CONJ_TAC) (MP_TAC th))),16,15,22,21,148,147,151,150,165,164,170,169,174,197;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),16,15,22,21,148,147,151,150,165,164,170,169,198;
                      ((x:A),(y:A)) INSERT
                      ((y:A),(z:A)) INSERT
                      ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                      ((x:A),(y':A)) INSERT
                      ((y':A),(z':A)) INSERT
                      ((p':A#A->bool) DELETE ((x:A),(z':A)))
                      ==> (y:A) = (y':A) /\
                          (p:A#A->bool) = (p':A#A->bool) [199]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "z:A IN s /\\ z':A IN s") STRIP_ASSUME_TAC),16,15,22,21,148,147,151,150,165,164,167,168;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),16,15,22,21,148,147,151,150,154,153,165,164,199;
                    ((x:A),(y:A)) INSERT
                    ((y:A),(z:A)) INSERT
                    ((p:A#A->bool) DELETE ((x:A),(z:A))) =
                    ((x:A),(y':A)) INSERT
                    ((y':A),(z':A)) INSERT
                    ((p':A#A->bool) DELETE ((x:A),(z':A)))
                    ==> (y:A) = (y':A) /\
                        (p:A#A->bool) = (p':A#A->bool) [200]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p(x:A,z:A) /\\ p'(x:A,z':A)") STRIP_ASSUME_TAC),16,15,22,21,148,147,151,150,154,153,162,163;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),16,15,22,21,148,147,151,150,154,153,200;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY ABBREV_TAC
  [parse_term "z = @z. p(x:A,z:A)"; parse_term "z' = @z. p'(x:A,z:A)"]),16,15,22,21,148,147,151,150,152;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)),16,15,22,21,148,147,149;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)),16,15,22,21,146;
            !(p1:A) (p2:A#A->bool) (p1':A) 
                (p2':A#A->bool).
                ((p1:A) IN (s:A->bool) /\
                 (p2:A#A->bool) deranges
                 (x:A) INSERT ((s:A->bool) DELETE (p1:A))) /\
                ((p1':A) IN (s:A->bool) /\
                 (p2':A#A->bool) deranges
                 (x:A) INSERT ((s:A->bool) DELETE (p1':A))) /\
                (let (z:A) = (@(z:A). (p2:A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(p1:A)) INSERT
                 ((p1:A),(z:A)) INSERT
                 ((p2:A#A->bool) DELETE ((x:A),(z:A)))) =
                (let (z:A) = (@(z:A). (p2':A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(p1':A)) INSERT
                 ((p1':A),(z:A)) INSERT
                 ((p2':A#A->bool) DELETE ((x:A),(z:A))))
                ==> (p1:A) = (p1':A) /\
                    (p2:A#A->bool) = (p2':A#A->bool) [201] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "y:A";
  parse_term "p:(A#A)->bool";
  parse_term "y':A";
  parse_term "p':(A#A->bool)"]),16,15,22,21,145;
            !(p1:A) (p2:A#A->bool) (p1':A) 
                (p2':A#A->bool).
                (?(y:A) (p:A#A->bool).
                     (p1:A) = (y:A) /\
                     (p2:A#A->bool) = (p:A#A->bool) /\
                     (y:A) IN (s:A->bool) /\
                     (p:A#A->bool) deranges
                     (x:A) INSERT ((s:A->bool) DELETE (y:A))) /\
                (?(y:A) (p:A#A->bool).
                     (p1':A) = (y:A) /\
                     (p2':A#A->bool) = (p:A#A->bool) /\
                     (y:A) IN (s:A->bool) /\
                     (p:A#A->bool) deranges
                     (x:A) INSERT ((s:A->bool) DELETE (y:A))) /\
                (let (z:A) = (@(z:A). (p2:A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(p1:A)) INSERT
                 ((p1:A),(z:A)) INSERT
                 ((p2:A#A->bool) DELETE ((x:A),(z:A)))) =
                (let (z:A) = (@(z:A). (p2':A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(p1':A)) INSERT
                 ((p1':A),(z:A)) INSERT
                 ((p2':A#A->bool) DELETE ((x:A),(z:A))))
                ==> (p1:A) = (p1':A) /\
                    (p2:A#A->bool) = (p2':A#A->bool) [202]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),16,15,22,21,201;
            !(p1:A) (p2:A#A->bool) (p1':A) 
                (p2':A#A->bool).
                (?(y:A) (p:A#A->bool).
                     ((y:A) IN (s:A->bool) /\
                      (p:A#A->bool) deranges
                      (x:A) INSERT ((s:A->bool) DELETE (y:A))) /\
                     (p1:A) = (y:A) /\
                     (p2:A#A->bool) = (p:A#A->bool)) /\
                (?(y:A) (p:A#A->bool).
                     ((y:A) IN (s:A->bool) /\
                      (p:A#A->bool) deranges
                      (x:A) INSERT ((s:A->bool) DELETE (y:A))) /\
                     (p1':A) = (y:A) /\
                     (p2':A#A->bool) = (p:A#A->bool)) /\
                (let (z:A) = (@(z:A). (p2:A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(p1:A)) INSERT
                 ((p1:A),(z:A)) INSERT
                 ((p2:A#A->bool) DELETE ((x:A),(z:A)))) =
                (let (z:A) = (@(z:A). (p2':A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(p1':A)) INSERT
                 ((p1':A),(z:A)) INSERT
                 ((p2':A#A->bool) DELETE ((x:A),(z:A))))
                ==> (p1:A) = (p1':A) /\
                    (p2:A#A->bool) = (p2':A#A->bool) [203]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b) /\\ c /\\ d <=> c /\\ d /\\ a /\\ b")]),16,15,22,21,202;
            !(x':A#(A#A->bool)) (y:A#(A#A->bool)).
                (x':A#(A#A->bool)) IN
                {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                       (p:A#A->bool) IN
                                       {(p:A#A->bool) | 
                                       (p:A#A->bool) deranges
                                       (x:A) INSERT
                                       ((s:A->bool) DELETE (y:A))}} /\
                (y:A#(A#A->bool)) IN
                {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                       (p:A#A->bool) IN
                                       {(p:A#A->bool) | 
                                       (p:A#A->bool) deranges
                                       (x:A) INSERT
                                       ((s:A->bool) DELETE (y:A))}} /\
                (\((y:A),(p:A#A->bool)).
                     let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                     ((x:A),(y:A)) INSERT
                     ((y:A),(z:A)) INSERT
                     ((p:A#A->bool) DELETE ((x:A),(z:A))))
                (x':A#(A#A->bool)) =
                (\((y:A),(p:A#A->bool)).
                     let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                     ((x:A),(y:A)) INSERT
                     ((y:A),(z:A)) INSERT
                     ((p:A#A->bool) DELETE ((x:A),(z:A))))
                (y:A#(A#A->bool))
                ==> (x':A#(A#A->bool)) = (y:A#(A#A->bool)) [204]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_THM; PAIR_BETA_THM; PAIR_EQ]),16,15,22,21,203;
            !(y:A).
                (y:A) IN (s:A->bool)
                ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                     (x:A) INSERT
                                     ((s:A->bool) DELETE (y:A))} HAS_SIZE
                    (derangements:num->num) ((n:num) + 1) [205]
            proof
              let y be A;
              assume (y:A) IN (s:A->bool) [206];
              (FINITE:(A->bool)->bool) (s:A->bool) /\
              (CARD:(A->bool)->num) (s:A->bool) = (n:num) + 1
              ==> (SUC:num->num) (((n:num) + 1) - 1) = (n:num) + 1 [207]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),16,21,206;
              (FINITE:(A->bool)->bool) (s:A->bool) /\
              (CARD:(A->bool)->num) (s:A->bool) = (n:num) + 1
              ==> (if (x:A) IN (s:A->bool) DELETE (y:A)
                   then ((n:num) + 1) - 1
                   else (SUC:num->num) (((n:num) + 1) - 1)) =
                  (n:num) + 1 [208]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [IN_DELETE]),16,21,206,207;
              (FINITE:(A->bool)->bool) (s:A->bool) /\
              (CARD:(A->bool)->num) (s:A->bool) = (n:num) + 1
              ==> (CARD:(A->bool)->num)
                  ((x:A) INSERT ((s:A->bool) DELETE (y:A))) =
                  (n:num) + 1 [209]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [CARD_DELETE; CARD_CLAUSES; FINITE_DELETE]),16,21,206,208;
              (s:A->bool) HAS_SIZE (n:num) + 1
              ==> (x:A) INSERT ((s:A->bool) DELETE (y:A)) HAS_SIZE
                  (n:num) + 1 [210]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [HAS_SIZE; FINITE_INSERT; FINITE_DELETE]),16,21,206,209;
              (x:A) INSERT ((s:A->bool) DELETE (y:A)) HAS_SIZE
              (n:num) + 1 [211]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(s:A->bool) HAS_SIZE n + 1")),16,22,21,206,210;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),16,15,22,21,206,211;
            (s:A->bool) HAS_SIZE (n:num) + 1 /\
            (!(y:A).
                 (y:A) IN (s:A->bool)
                 ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                      (x:A) INSERT
                                      ((s:A->bool) DELETE (y:A))} HAS_SIZE
                     (derangements:num->num) ((n:num) + 1)) [212]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,22,21,205;
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (x:A) INSERT
                                   ((s:A->bool) DELETE (y:A))}} HAS_SIZE
            ((n:num) + 1) * (derangements:num->num) ((n:num) + 1) [213]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_PRODUCT_DEPENDENT),16,15,22,21,212;
            (!(x':A#(A#A->bool)) (y:A#(A#A->bool)).
                 (x':A#(A#A->bool)) IN
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (x:A) INSERT
                                        ((s:A->bool) DELETE (y:A))}} /\
                 (y:A#(A#A->bool)) IN
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (x:A) INSERT
                                        ((s:A->bool) DELETE (y:A))}} /\
                 (\((y:A),(p:A#A->bool)).
                      let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                      ((x:A),(y:A)) INSERT
                      ((y:A),(z:A)) INSERT
                      ((p:A#A->bool) DELETE ((x:A),(z:A))))
                 (x':A#(A#A->bool)) =
                 (\((y:A),(p:A#A->bool)).
                      let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                      ((x:A),(y:A)) INSERT
                      ((y:A),(z:A)) INSERT
                      ((p:A#A->bool) DELETE ((x:A),(z:A))))
                 (y:A#(A#A->bool))
                 ==> (x':A#(A#A->bool)) = (y:A#(A#A->bool))) /\
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (x:A) INSERT
                                   ((s:A->bool) DELETE (y:A))}} HAS_SIZE
            ((n:num) + 1) * (derangements:num->num) ((n:num) + 1) [214]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),16,15,22,21,204,213;
            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
            (\((y:A),(p:A#A->bool)).
                 let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(y:A)) INSERT
                 ((y:A),(z:A)) INSERT
                 ((p:A#A->bool) DELETE ((x:A),(z:A))))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (x:A) INSERT
                                   ((s:A->bool) DELETE (y:A))}} HAS_SIZE
            ((n:num) + 1) * (derangements:num->num) ((n:num) + 1) [215]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),16,15,22,21,214;
            !(y:A) (p:A#A->bool).
                (y:A),(p:A#A->bool) IN
                {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                       (p:A#A->bool) IN
                                       {(p:A#A->bool) | 
                                       (p:A#A->bool) deranges
                                       (s:A->bool) DELETE (y:A)}}
                ==> ~(((x:A),(y:A)) INSERT
                      ((y:A),(x:A)) INSERT
                      (p:A#A->bool) IN
                      (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                      (\((y:A),(p:A#A->bool)).
                           let (z:A) =
                               (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                           ((x:A),(y:A)) INSERT
                           ((y:A),(z:A)) INSERT
                           ((p:A#A->bool) DELETE ((x:A),(z:A))))
                      {(y:A),(p:A#A->bool) | 
                      (y:A) IN (s:A->bool) /\
                      (p:A#A->bool) IN
                      {(p:A#A->bool) | (p:A#A->bool) deranges
                                       (x:A) INSERT
                                       ((s:A->bool) DELETE (y:A))}}) [216]
            proof
              let y be A;
              let p be A#A->bool;
              (p:A#A->bool) deranges (s:A->bool) DELETE (y:A)
              ==> (y:A) IN (s:A->bool)
              ==> ~(((x:A),(y:A)) INSERT
                    ((y:A),(x:A)) INSERT
                    (p:A#A->bool) IN
                    (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                    (\((y:A),(p:A#A->bool)).
                         let (z:A) =
                             (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                         ((x:A),(y:A)) INSERT
                         ((y:A),(z:A)) INSERT
                         ((p:A#A->bool) DELETE ((x:A),(z:A))))
                    {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                           (p:A#A->bool) deranges
                                           (x:A) INSERT
                                           ((s:A->bool) DELETE (y:A))}) [217]
              proof
                assume (p:A#A->bool) deranges (s:A->bool) DELETE (y:A) [218];
                assume (y:A) IN (s:A->bool) [219];
                !(z:A) (q:A#A->bool).
                    ~(((x:A),(y:A)) INSERT
                      ((y:A),(x:A)) INSERT
                      (p:A#A->bool) =
                      (let (z':A) =
                           (@(z:A). (q:A#A->bool) ((x:A),(z:A))) in
                       ((x:A),(z:A)) INSERT
                       ((z:A),(z':A)) INSERT
                       ((q:A#A->bool) DELETE ((x:A),(z':A)))) /\
                      (z:A),(q:A#A->bool) IN
                      {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                             (p:A#A->bool) deranges
                                             (x:A) INSERT
                                             ((s:A->bool) DELETE (y:A))}) [220]
                proof
                  let z be A;
                  let q be A#A->bool;
                  (q:A#A->bool) deranges
                  (x:A) INSERT ((s:A->bool) DELETE (z:A))
                  ==> (z:A) IN (s:A->bool)
                  ==> ((x:A),(y:A)) INSERT
                      ((y:A),(x:A)) INSERT
                      (p:A#A->bool) =
                      (let (z':A) =
                           (@(z:A). (q:A#A->bool) ((x:A),(z:A))) in
                       ((x:A),(z:A)) INSERT
                       ((z:A),(z':A)) INSERT
                       ((q:A#A->bool) DELETE ((x:A),(z':A))))
                  ==> (F:bool) [221]
                  proof
                    assume (q:A#A->bool) deranges
                           (x:A) INSERT ((s:A->bool) DELETE (z:A)) [222];
                    assume (z:A) IN (s:A->bool) [223];
                    !(w:A).
                        (@(w:A). (q:A#A->bool) ((x:A),(w:A))) = (w:A)
                        ==> ((x:A),(y:A)) INSERT
                            ((y:A),(x:A)) INSERT
                            (p:A#A->bool) =
                            (let (z':A) = (w:A) in
                             ((x:A),(z:A)) INSERT
                             ((z:A),(z':A)) INSERT
                             ((q:A#A->bool) DELETE ((x:A),(z':A))))
                        ==> (F:bool) [224]
                    proof
                      let w be A;
                      assume (@(w:A). (q:A#A->bool) ((x:A),(w:A))) =
                             (w:A) [225];
                      (!(s:A->bool).
                           (s:A->bool) HAS_SIZE (n:num)
                           ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                (s:A->bool)} HAS_SIZE
                               (derangements:num->num) (n:num))
                      ==> (!(s:A->bool).
                               (s:A->bool) HAS_SIZE (n:num) + 1
                               ==> {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool)} HAS_SIZE
                                   (derangements:num->num)
                                   ((n:num) + 1))
                      ==> (s:A->bool) HAS_SIZE (n:num) + 1
                      ==> ~((x:A) IN (s:A->bool))
                      ==> (y:A) IN (s:A->bool)
                      ==> (p:A#A->bool) deranges
                          (s:A->bool) DELETE (y:A)
                      ==> (z:A) IN (s:A->bool)
                      ==> (q:A#A->bool) deranges
                          (x:A) INSERT ((s:A->bool) DELETE (z:A))
                      ==> (?(w:A). (q:A#A->bool) ((x:A),(w:A))) [226]
                        from REL_TAC;
                      ?(w:A). (q:A#A->bool) ((x:A),(w:A)) [227]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,219,218,223,222,226;
                      (q:A#A->bool)
                      ((x:A),(@(w:A). (q:A#A->bool) ((x:A),(w:A)))) [228]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),16,15,22,21,219,218,223,222,227;
                      (q:A#A->bool) ((x:A),(w:A)) [229]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) SUBST1_TAC SYM))),16,15,22,21,219,218,223,222,225,228;
                      (q:A#A->bool) ((x:A),(w:A))
                      ==> ((x:A),(y:A)) INSERT
                          ((y:A),(x:A)) INSERT
                          (p:A#A->bool) =
                          (let (z':A) = (w:A) in
                           ((x:A),(z:A)) INSERT
                           ((z:A),(z':A)) INSERT
                           ((q:A#A->bool) DELETE ((x:A),(z':A))))
                      ==> (F:bool) [230]
                      proof
                        assume (q:A#A->bool) ((x:A),(w:A)) [231];
                        (!(s:A->bool).
                             (s:A->bool) HAS_SIZE (n:num)
                             ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                  (s:A->bool)} HAS_SIZE
                                 (derangements:num->num) (n:num))
                        ==> (!(s:A->bool).
                                 (s:A->bool) HAS_SIZE (n:num) + 1
                                 ==> {(p:A#A->bool) | 
                                     (p:A#A->bool) deranges
                                     (s:A->bool)} HAS_SIZE
                                     (derangements:num->num)
                                     ((n:num) + 1))
                        ==> (s:A->bool) HAS_SIZE (n:num) + 1
                        ==> ~((x:A) IN (s:A->bool))
                        ==> (y:A) IN (s:A->bool)
                        ==> (p:A#A->bool) deranges
                            (s:A->bool) DELETE (y:A)
                        ==> (z:A) IN (s:A->bool)
                        ==> (q:A#A->bool) deranges
                            (x:A) INSERT ((s:A->bool) DELETE (z:A))
                        ==> (@(w:A). (q:A#A->bool) ((x:A),(w:A))) =
                            (w:A)
                        ==> (q:A#A->bool) ((x:A),(w:A))
                        ==> (w:A) IN (s:A->bool) [232] from REL_TAC;
                        (w:A) IN (s:A->bool) [233]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,219,218,223,222,225,231,232;
                        (w:A) IN (s:A->bool)
                        ==> ((x:A),(y:A)) INSERT
                            ((y:A),(x:A)) INSERT
                            (p:A#A->bool) =
                            (let (z':A) = (w:A) in
                             ((x:A),(z:A)) INSERT
                             ((z:A),(z':A)) INSERT
                             ((q:A#A->bool) DELETE ((x:A),(z':A))))
                        ==> (F:bool) [234]
                        proof
                          assume (w:A) IN (s:A->bool) [235];
                          (w:A) = (z:A)
                          ==> ~(((x:A),(y:A)) INSERT
                                ((y:A),(x:A)) INSERT
                                (p:A#A->bool) =
                                ((x:A),(z:A)) INSERT
                                ((z:A),(w:A)) INSERT
                                ((q:A#A->bool) DELETE ((x:A),(w:A)))) [236]
                          proof
                            assume (w:A) = (z:A) [237];
                            (!(s:A->bool).
                                 (s:A->bool) HAS_SIZE (n:num)
                                 ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                      (s:A->bool)} HAS_SIZE
                                     (derangements:num->num) (n:num))
                            ==> (!(s:A->bool).
                                     (s:A->bool) HAS_SIZE (n:num) + 1
                                     ==> {(p:A#A->bool) | 
                                         (p:A#A->bool) deranges
                                         (s:A->bool)} HAS_SIZE
                                         (derangements:num->num)
                                         ((n:num) + 1))
                            ==> (s:A->bool) HAS_SIZE (n:num) + 1
                            ==> ~((x:A) IN (s:A->bool))
                            ==> (y:A) IN (s:A->bool)
                            ==> (p:A#A->bool) deranges
                                (s:A->bool) DELETE (y:A)
                            ==> (z:A) IN (s:A->bool)
                            ==> (q:A#A->bool) deranges
                                (x:A) INSERT ((s:A->bool) DELETE (z:A))
                            ==> (q:A#A->bool) ((x:A),(w:A))
                            ==> (w:A) IN (s:A->bool)
                            ==> (w:A) = (z:A)
                            ==> ~(((x:A),(y:A)) INSERT
                                  ((y:A),(x:A)) INSERT
                                  (p:A#A->bool) =
                                  ((x:A),(z:A)) INSERT
                                  ((z:A),(z:A)) INSERT
                                  ((q:A#A->bool) DELETE ((x:A),(z:A)))) [238]
                              from REL_TAC;
                            ~(((x:A),(y:A)) INSERT
                              ((y:A),(x:A)) INSERT
                              (p:A#A->bool) =
                              ((x:A),(z:A)) INSERT
                              ((z:A),(z:A)) INSERT
                              ((q:A#A->bool) DELETE ((x:A),(z:A)))) [239]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,219,218,223,222,231,235,237,238;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,22,21,219,218,223,222,231,235,237,239;
                          ~((w:A) = (z:A))
                          ==> ~(((x:A),(y:A)) INSERT
                                ((y:A),(x:A)) INSERT
                                (p:A#A->bool) =
                                ((x:A),(z:A)) INSERT
                                ((z:A),(w:A)) INSERT
                                ((q:A#A->bool) DELETE ((x:A),(w:A)))) [240]
                          proof
                            assume ~((w:A) = (z:A)) [241];
                            (w:A) = (y:A)
                            ==> ~(((x:A),(y:A)) INSERT
                                  ((y:A),(x:A)) INSERT
                                  (p:A#A->bool) =
                                  ((x:A),(z:A)) INSERT
                                  ((z:A),(w:A)) INSERT
                                  ((q:A#A->bool) DELETE ((x:A),(w:A)))) [242]
                            proof
                              assume (w:A) = (y:A) [243];
                              ~((y:A) = (z:A))
                              ==> (y:A) IN (s:A->bool)
                              ==> (q:A#A->bool) ((x:A),(y:A))
                              ==> ~(((x:A),(y:A)) INSERT
                                    ((y:A),(x:A)) INSERT
                                    (p:A#A->bool) =
                                    ((x:A),(z:A)) INSERT
                                    ((z:A),(y:A)) INSERT
                                    ((q:A#A->bool) DELETE
                                     ((x:A),(y:A)))) [244]
                              proof
                                assume ~((y:A) = (z:A)) [245];
                                assume (y:A) IN (s:A->bool) [246];
                                assume (q:A#A->bool) ((x:A),(y:A)) [247];
                                (!(s:A->bool).
                                     (s:A->bool) HAS_SIZE (n:num)
                                     ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                          (s:A->bool)} HAS_SIZE
                                         (derangements:num->num)
                                         (n:num))
                                ==> (!(s:A->bool).
                                         (s:A->bool) HAS_SIZE
                                         (n:num) + 1
                                         ==> {(p:A#A->bool) | 
                                             (p:A#A->bool) deranges
                                             (s:A->bool)} HAS_SIZE
                                             (derangements:num->num)
                                             ((n:num) + 1))
                                ==> (s:A->bool) HAS_SIZE (n:num) + 1
                                ==> ~((x:A) IN (s:A->bool))
                                ==> (y:A) IN (s:A->bool)
                                ==> (p:A#A->bool) deranges
                                    (s:A->bool) DELETE (y:A)
                                ==> (z:A) IN (s:A->bool)
                                ==> (q:A#A->bool) deranges
                                    (x:A) INSERT
                                    ((s:A->bool) DELETE (z:A))
                                ==> (q:A#A->bool) ((x:A),(y:A))
                                ==> (y:A) IN (s:A->bool)
                                ==> ~((y:A) = (z:A))
                                ==> ~(((x:A),(y:A)) INSERT
                                      ((y:A),(x:A)) INSERT
                                      (p:A#A->bool) =
                                      ((x:A),(z:A)) INSERT
                                      ((z:A),(y:A)) INSERT
                                      ((q:A#A->bool) DELETE
                                       ((x:A),(y:A)))) [248]
                                  from REL_TAC;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,246,218,223,222,247,246,245,248;
                              ~(((x:A),(y:A)) INSERT
                                ((y:A),(x:A)) INSERT
                                (p:A#A->bool) =
                                ((x:A),(z:A)) INSERT
                                ((z:A),(y:A)) INSERT
                                ((q:A#A->bool) DELETE ((x:A),(y:A)))) [249]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),16,15,22,21,219,218,223,222,231,235,241,243,244;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,22,21,219,218,223,222,231,235,241,243,249;
                            ~((w:A) = (y:A))
                            ==> ~(((x:A),(y:A)) INSERT
                                  ((y:A),(x:A)) INSERT
                                  (p:A#A->bool) =
                                  ((x:A),(z:A)) INSERT
                                  ((z:A),(w:A)) INSERT
                                  ((q:A#A->bool) DELETE ((x:A),(w:A)))) [250]
                            proof
                              assume ~((w:A) = (y:A)) [251];
                              (y:A) = (z:A)
                              ==> ~(((x:A),(y:A)) INSERT
                                    ((y:A),(x:A)) INSERT
                                    (p:A#A->bool) =
                                    ((x:A),(z:A)) INSERT
                                    ((z:A),(w:A)) INSERT
                                    ((q:A#A->bool) DELETE
                                     ((x:A),(w:A)))) [252]
                              proof
                                assume (y:A) = (z:A) [253];
                                ~((w:A) = (z:A))
                                ==> ~((w:A) = (z:A))
                                ==> (w:A) IN (s:A->bool)
                                ==> (q:A#A->bool) ((x:A),(w:A))
                                ==> (q:A#A->bool) deranges
                                    (x:A) INSERT
                                    ((s:A->bool) DELETE (z:A))
                                ==> (z:A) IN (s:A->bool)
                                ==> (p:A#A->bool) deranges
                                    (s:A->bool) DELETE (z:A)
                                ==> ~(((x:A),(z:A)) INSERT
                                      ((z:A),(x:A)) INSERT
                                      (p:A#A->bool) =
                                      ((x:A),(z:A)) INSERT
                                      ((z:A),(w:A)) INSERT
                                      ((q:A#A->bool) DELETE
                                       ((x:A),(w:A)))) [254]
                                proof
                                  assume ~((w:A) = (z:A)) [255];
                                  assume ~((w:A) = (z:A)) [256];
                                  assume (w:A) IN (s:A->bool) [257];
                                  assume (q:A#A->bool) ((x:A),(w:A)) [258];
                                  assume (q:A#A->bool) deranges
                                         (x:A) INSERT
                                         ((s:A->bool) DELETE (z:A)) [259];
                                  assume (z:A) IN (s:A->bool) [260];
                                  assume (p:A#A->bool) deranges
                                         (s:A->bool) DELETE (z:A) [261];
                                  (!(s:A->bool).
                                       (s:A->bool) HAS_SIZE (n:num)
                                       ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                            (s:A->bool)} HAS_SIZE
                                           (derangements:num->num)
                                           (n:num))
                                  ==> (!(s:A->bool).
                                           (s:A->bool) HAS_SIZE
                                           (n:num) + 1
                                           ==> {(p:A#A->bool) | 
                                               (p:A#A->bool) deranges
                                               (s:A->bool)} HAS_SIZE
                                               (derangements:num->num)
                                               ((n:num) + 1))
                                  ==> (s:A->bool) HAS_SIZE (n:num) + 1
                                  ==> ~((x:A) IN (s:A->bool))
                                  ==> (z:A) IN (s:A->bool)
                                  ==> (p:A#A->bool) deranges
                                      (s:A->bool) DELETE (z:A)
                                  ==> (z:A) IN (s:A->bool)
                                  ==> (q:A#A->bool) deranges
                                      (x:A) INSERT
                                      ((s:A->bool) DELETE (z:A))
                                  ==> (q:A#A->bool) ((x:A),(w:A))
                                  ==> (w:A) IN (s:A->bool)
                                  ==> ~((w:A) = (z:A))
                                  ==> ~((w:A) = (z:A))
                                  ==> ~(((x:A),(z:A)) INSERT
                                        ((z:A),(x:A)) INSERT
                                        (p:A#A->bool) =
                                        ((x:A),(z:A)) INSERT
                                        ((z:A),(w:A)) INSERT
                                        ((q:A#A->bool) DELETE
                                         ((x:A),(w:A)))) [262]
                                    from REL_TAC;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,260,261,260,259,258,257,256,256,262;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),16,15,22,21,219,218,223,222,231,235,241,251,253,254;
                              ~((y:A) = (z:A))
                              ==> ~(((x:A),(y:A)) INSERT
                                    ((y:A),(x:A)) INSERT
                                    (p:A#A->bool) =
                                    ((x:A),(z:A)) INSERT
                                    ((z:A),(w:A)) INSERT
                                    ((q:A#A->bool) DELETE
                                     ((x:A),(w:A)))) [263]
                              proof
                                assume ~((y:A) = (z:A)) [264];
                                (!(s:A->bool).
                                     (s:A->bool) HAS_SIZE (n:num)
                                     ==> {(p:A#A->bool) | (p:A#A->bool) deranges
                                                          (s:A->bool)} HAS_SIZE
                                         (derangements:num->num)
                                         (n:num))
                                ==> (!(s:A->bool).
                                         (s:A->bool) HAS_SIZE
                                         (n:num) + 1
                                         ==> {(p:A#A->bool) | 
                                             (p:A#A->bool) deranges
                                             (s:A->bool)} HAS_SIZE
                                             (derangements:num->num)
                                             ((n:num) + 1))
                                ==> (s:A->bool) HAS_SIZE (n:num) + 1
                                ==> ~((x:A) IN (s:A->bool))
                                ==> (y:A) IN (s:A->bool)
                                ==> (p:A#A->bool) deranges
                                    (s:A->bool) DELETE (y:A)
                                ==> (z:A) IN (s:A->bool)
                                ==> (q:A#A->bool) deranges
                                    (x:A) INSERT
                                    ((s:A->bool) DELETE (z:A))
                                ==> (q:A#A->bool) ((x:A),(w:A))
                                ==> (w:A) IN (s:A->bool)
                                ==> ~((w:A) = (z:A))
                                ==> ~((w:A) = (y:A))
                                ==> ~((y:A) = (z:A))
                                ==> ~(((x:A),(y:A)) INSERT
                                      ((y:A),(x:A)) INSERT
                                      (p:A#A->bool) =
                                      ((x:A),(z:A)) INSERT
                                      ((z:A),(w:A)) INSERT
                                      ((q:A#A->bool) DELETE
                                       ((x:A),(w:A)))) [265]
                                  from REL_TAC;
                                ~(((x:A),(y:A)) INSERT
                                  ((y:A),(x:A)) INSERT
                                  (p:A#A->bool) =
                                  ((x:A),(z:A)) INSERT
                                  ((z:A),(w:A)) INSERT
                                  ((q:A#A->bool) DELETE ((x:A),(w:A)))) [266]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),16,15,22,21,219,218,223,222,231,235,241,251,264,265;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),16,15,22,21,219,218,223,222,231,235,241,251,264,266;
                              ~(((x:A),(y:A)) INSERT
                                ((y:A),(x:A)) INSERT
                                (p:A#A->bool) =
                                ((x:A),(z:A)) INSERT
                                ((z:A),(w:A)) INSERT
                                ((q:A#A->bool) DELETE ((x:A),(w:A)))) [267]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y:A = z")),16,15,22,21,219,218,223,222,231,235,241,251,252,263;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,22,21,219,218,223,222,231,235,241,251,267;
                            ~(((x:A),(y:A)) INSERT
                              ((y:A),(x:A)) INSERT
                              (p:A#A->bool) =
                              ((x:A),(z:A)) INSERT
                              ((z:A),(w:A)) INSERT
                              ((q:A#A->bool) DELETE ((x:A),(w:A)))) [268]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "w:A = y")),16,15,22,21,219,218,223,222,231,235,241,242,250;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,15,22,21,219,218,223,222,231,235,241,268;
                          ~(((x:A),(y:A)) INSERT
                            ((y:A),(x:A)) INSERT
                            (p:A#A->bool) =
                            ((x:A),(z:A)) INSERT
                            ((z:A),(w:A)) INSERT
                            ((q:A#A->bool) DELETE ((x:A),(w:A)))) [269]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "w:A = z")),16,15,22,21,219,218,223,222,231,235,236,240;
                          ((x:A),(y:A)) INSERT
                          ((y:A),(x:A)) INSERT
                          (p:A#A->bool) =
                          (let (z':A) = (w:A) in
                           ((x:A),(z:A)) INSERT
                           ((z:A),(z':A)) INSERT
                           ((q:A#A->bool) DELETE ((x:A),(z':A))))
                          ==> (F:bool) [270]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),16,15,22,21,219,218,223,222,225,231,235,269;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),16,15,22,21,219,218,223,222,225,231,235,270;
                        ((x:A),(y:A)) INSERT
                        ((y:A),(x:A)) INSERT
                        (p:A#A->bool) =
                        (let (z':A) = (w:A) in
                         ((x:A),(z:A)) INSERT
                         ((z:A),(z':A)) INSERT
                         ((q:A#A->bool) DELETE ((x:A),(z':A))))
                        ==> (F:bool) [271]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "w:A IN s") STRIP_ASSUME_TAC),16,15,22,21,219,218,223,222,225,231,233,234;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),16,15,22,21,219,218,223,222,225,231,271;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(q:A#A->bool)(x:A,w:A)") STRIP_ASSUME_TAC),16,15,22,21,219,218,223,222,225,229,230;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "w = @w. q(x:A,w:A)")),16,15,22,21,219,218,223,222,224;
                  ~(((x:A),(y:A)) INSERT
                    ((y:A),(x:A)) INSERT
                    (p:A#A->bool) =
                    (let (z':A) = (@(z:A). (q:A#A->bool) ((x:A),(z:A))) in
                     ((x:A),(z:A)) INSERT
                     ((z:A),(z':A)) INSERT
                     ((q:A#A->bool) DELETE ((x:A),(z':A)))) /\
                    (z:A) IN (s:A->bool) /\
                    (q:A#A->bool) deranges
                    (x:A) INSERT ((s:A->bool) DELETE (z:A))) [272]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),16,15,22,21,219,218,221;
                  ~(((x:A),(y:A)) INSERT
                    ((y:A),(x:A)) INSERT
                    (p:A#A->bool) =
                    (let (z':A) = (@(z:A). (q:A#A->bool) ((x:A),(z:A))) in
                     ((x:A),(z:A)) INSERT
                     ((z:A),(z':A)) INSERT
                     ((q:A#A->bool) DELETE ((x:A),(z':A)))) /\
                    (?(y:A) (p:A#A->bool).
                         (z:A) = (y:A) /\
                         (q:A#A->bool) = (p:A#A->bool) /\
                         (y:A) IN (s:A->bool) /\
                         (p:A#A->bool) deranges
                         (x:A) INSERT ((s:A->bool) DELETE (y:A)))) [273]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),16,15,22,21,219,218,272;
                  ~(((x:A),(y:A)) INSERT
                    ((y:A),(x:A)) INSERT
                    (p:A#A->bool) =
                    (let (z':A) = (@(z:A). (q:A#A->bool) ((x:A),(z:A))) in
                     ((x:A),(z:A)) INSERT
                     ((z:A),(z':A)) INSERT
                     ((q:A#A->bool) DELETE ((x:A),(z':A)))) /\
                    (?(y:A) (p:A#A->bool).
                         ((y:A) IN (s:A->bool) /\
                          (p:A#A->bool) deranges
                          (x:A) INSERT ((s:A->bool) DELETE (y:A))) /\
                         (z:A) = (y:A) /\
                         (q:A#A->bool) = (p:A#A->bool))) [274]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b) /\\ c /\\ d <=> c /\\ d /\\ a /\\ b")]),16,15,22,21,219,218,273;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_BETA_THM; IN_ELIM_THM; PAIR_EQ]),16,15,22,21,219,218,274;
                !(p1:A) (p2:A#A->bool).
                    ~(((x:A),(y:A)) INSERT
                      ((y:A),(x:A)) INSERT
                      (p:A#A->bool) =
                      (let (z:A) =
                           (@(z:A). (p2:A#A->bool) ((x:A),(z:A))) in
                       ((x:A),(p1:A)) INSERT
                       ((p1:A),(z:A)) INSERT
                       ((p2:A#A->bool) DELETE ((x:A),(z:A)))) /\
                      (p1:A),(p2:A#A->bool) IN
                      {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                             (p:A#A->bool) deranges
                                             (x:A) INSERT
                                             ((s:A->bool) DELETE (y:A))}) [275]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "z:A"; parse_term "q:A#A->bool"]),16,15,22,21,219,218,220;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; EXISTS_PAIR_THM; NOT_EXISTS_THM]),16,15,22,21,219,218,275;
              (y:A) IN (s:A->bool) /\
              (p:A#A->bool) deranges (s:A->bool) DELETE (y:A)
              ==> ~(((x:A),(y:A)) INSERT
                    ((y:A),(x:A)) INSERT
                    (p:A#A->bool) IN
                    (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                    (\((y:A),(p:A#A->bool)).
                         let (z:A) =
                             (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                         ((x:A),(y:A)) INSERT
                         ((y:A),(z:A)) INSERT
                         ((p:A#A->bool) DELETE ((x:A),(z:A))))
                    {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                           (p:A#A->bool) deranges
                                           (x:A) INSERT
                                           ((s:A->bool) DELETE (y:A))}) [276]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),16,15,22,21,217;
              (?(y':A) (p':A#A->bool).
                   (y:A) = (y':A) /\
                   (p:A#A->bool) = (p':A#A->bool) /\
                   (y':A) IN (s:A->bool) /\
                   (p':A#A->bool) deranges (s:A->bool) DELETE (y':A))
              ==> ~(((x:A),(y:A)) INSERT
                    ((y:A),(x:A)) INSERT
                    (p:A#A->bool) IN
                    (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                    (\((y:A),(p:A#A->bool)).
                         let (z:A) =
                             (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                         ((x:A),(y:A)) INSERT
                         ((y:A),(z:A)) INSERT
                         ((p:A#A->bool) DELETE ((x:A),(z:A))))
                    {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                           (p:A#A->bool) deranges
                                           (x:A) INSERT
                                           ((s:A->bool) DELETE (y:A))}) [277]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),16,15,22,21,276;
              (?(y':A) (p':A#A->bool).
                   ((y':A) IN (s:A->bool) /\
                    (p':A#A->bool) deranges (s:A->bool) DELETE (y':A)) /\
                   (y:A) = (y':A) /\
                   (p:A#A->bool) = (p':A#A->bool))
              ==> ~(((x:A),(y:A)) INSERT
                    ((y:A),(x:A)) INSERT
                    (p:A#A->bool) IN
                    (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                    (\((y:A),(p:A#A->bool)).
                         let (z:A) =
                             (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                         ((x:A),(y:A)) INSERT
                         ((y:A),(z:A)) INSERT
                         ((p:A#A->bool) DELETE ((x:A),(z:A))))
                    {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                           (p:A#A->bool) deranges
                                           (x:A) INSERT
                                           ((s:A->bool) DELETE (y:A))}) [278]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b) /\\ c /\\ d <=> c /\\ d /\\ a /\\ b")]),16,15,22,21,277;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; PAIR_BETA_THM; PAIR_EQ]),16,15,22,21,278;
            !(p1:A) (p2:A#A->bool).
                (p1:A),(p2:A#A->bool) IN
                {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                       (p:A#A->bool) IN
                                       {(p:A#A->bool) | 
                                       (p:A#A->bool) deranges
                                       (s:A->bool) DELETE (y:A)}}
                ==> ~(((x:A),(p1:A)) INSERT
                      ((p1:A),(x:A)) INSERT
                      (p2:A#A->bool) IN
                      (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                      (\((y:A),(p:A#A->bool)).
                           let (z:A) =
                               (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                           ((x:A),(y:A)) INSERT
                           ((y:A),(z:A)) INSERT
                           ((p:A#A->bool) DELETE ((x:A),(z:A))))
                      {(y:A),(p:A#A->bool) | 
                      (y:A) IN (s:A->bool) /\
                      (p:A#A->bool) IN
                      {(p:A#A->bool) | (p:A#A->bool) deranges
                                       (x:A) INSERT
                                       ((s:A->bool) DELETE (y:A))}}) [279]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:A"; parse_term "p:A#A->bool"]),16,15,22,21,216;
            !(x':A#(A#A->bool)).
                (x':A#(A#A->bool)) IN
                {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                       (p:A#A->bool) IN
                                       {(p:A#A->bool) | 
                                       (p:A#A->bool) deranges
                                       (s:A->bool) DELETE (y:A)}}
                ==> ~((\((y:A),(p:A#A->bool)).
                           ((x:A),(y:A)) INSERT
                           ((y:A),(x:A)) INSERT
                           (p:A#A->bool))
                      (x':A#(A#A->bool)) IN
                      (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                      (\((y:A),(p:A#A->bool)).
                           let (z:A) =
                               (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                           ((x:A),(y:A)) INSERT
                           ((y:A),(z:A)) INSERT
                           ((p:A#A->bool) DELETE ((x:A),(z:A))))
                      {(y:A),(p:A#A->bool) | 
                      (y:A) IN (s:A->bool) /\
                      (p:A#A->bool) IN
                      {(p:A#A->bool) | (p:A#A->bool) deranges
                                       (x:A) INSERT
                                       ((s:A->bool) DELETE (y:A))}}) [280]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM]),16,15,22,21,279;
            !(x':A#A->bool).
                (x':A#A->bool) IN
                (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                (\((y:A),(p:A#A->bool)).
                     ((x:A),(y:A)) INSERT
                     ((y:A),(x:A)) INSERT
                     (p:A#A->bool))
                {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                       (p:A#A->bool) IN
                                       {(p:A#A->bool) | 
                                       (p:A#A->bool) deranges
                                       (s:A->bool) DELETE (y:A)}}
                ==> ~((x':A#A->bool) IN
                      (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                      (\((y:A),(p:A#A->bool)).
                           let (z:A) =
                               (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                           ((x:A),(y:A)) INSERT
                           ((y:A),(z:A)) INSERT
                           ((p:A#A->bool) DELETE ((x:A),(z:A))))
                      {(y:A),(p:A#A->bool) | 
                      (y:A) IN (s:A->bool) /\
                      (p:A#A->bool) IN
                      {(p:A#A->bool) | (p:A#A->bool) deranges
                                       (x:A) INSERT
                                       ((s:A->bool) DELETE (y:A))}}) [281]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_IMAGE]),16,15,22,21,280;
            !(x':A#A->bool).
                ((x':A#A->bool) IN
                 (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                 (\((y:A),(p:A#A->bool)).
                      ((x:A),(y:A)) INSERT
                      ((y:A),(x:A)) INSERT
                      (p:A#A->bool))
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (s:A->bool) DELETE (y:A)}} INTER
                 (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
                 (\((y:A),(p:A#A->bool)).
                      let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                      ((x:A),(y:A)) INSERT
                      ((y:A),(z:A)) INSERT
                      ((p:A#A->bool) DELETE ((x:A),(z:A))))
                 {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                        (p:A#A->bool) IN
                                        {(p:A#A->bool) | 
                                        (p:A#A->bool) deranges
                                        (x:A) INSERT
                                        ((s:A->bool) DELETE (y:A))}}) =
                ((x':A#A->bool) IN {}) [282]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [NOT_IN_EMPTY; IN_INTER; TAUT (parse_term "~(a /\\ b) <=> a ==> ~b")]),16,15,22,21,281;
            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
            (\((y:A),(p:A#A->bool)).
                 ((x:A),(y:A)) INSERT
                 ((y:A),(x:A)) INSERT
                 (p:A#A->bool))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool) DELETE (y:A)}} INTER
            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
            (\((y:A),(p:A#A->bool)).
                 let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(y:A)) INSERT
                 ((y:A),(z:A)) INSERT
                 ((p:A#A->bool) DELETE ((x:A),(z:A))))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (x:A) INSERT
                                   ((s:A->bool) DELETE (y:A))}} =
            {} [283]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),16,15,22,21,282;
            (DISJOINT:((A#A->bool)->bool)->((A#A->bool)->bool)->bool)
            ((IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
             (\((y:A),(p:A#A->bool)).
                  ((x:A),(y:A)) INSERT
                  ((y:A),(x:A)) INSERT
                  (p:A#A->bool))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool) DELETE (y:A)}})
            ((IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
             (\((y:A),(p:A#A->bool)).
                  let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                  ((x:A),(y:A)) INSERT
                  ((y:A),(z:A)) INSERT
                  ((p:A#A->bool) DELETE ((x:A),(z:A))))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (x:A) INSERT
                                   ((s:A->bool) DELETE (y:A))}}) [284]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [DISJOINT]),16,15,22,21,283;
            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
            (\((y:A),(p:A#A->bool)).
                 ((x:A),(y:A)) INSERT
                 ((y:A),(x:A)) INSERT
                 (p:A#A->bool))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool) DELETE (y:A)}} HAS_SIZE
            ((n:num) + 1) * (derangements:num->num) (n:num) /\
            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
            (\((y:A),(p:A#A->bool)).
                 let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(y:A)) INSERT
                 ((y:A),(z:A)) INSERT
                 ((p:A#A->bool) DELETE ((x:A),(z:A))))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (x:A) INSERT
                                   ((s:A->bool) DELETE (y:A))}} HAS_SIZE
            ((n:num) + 1) * (derangements:num->num) ((n:num) + 1) /\
            (DISJOINT:((A#A->bool)->bool)->((A#A->bool)->bool)->bool)
            ((IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
             (\((y:A),(p:A#A->bool)).
                  ((x:A),(y:A)) INSERT
                  ((y:A),(x:A)) INSERT
                  (p:A#A->bool))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool) DELETE (y:A)}})
            ((IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
             (\((y:A),(p:A#A->bool)).
                  let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                  ((x:A),(y:A)) INSERT
                  ((y:A),(z:A)) INSERT
                  ((p:A#A->bool) DELETE ((x:A),(z:A))))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (x:A) INSERT
                                   ((s:A->bool) DELETE (y:A))}}) [285]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (REPEAT CONJ_TAC),16,15,22,21,144,215,284;
            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
            (\((y:A),(p:A#A->bool)).
                 ((x:A),(y:A)) INSERT
                 ((y:A),(x:A)) INSERT
                 (p:A#A->bool))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool) DELETE (y:A)}} UNION
            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
            (\((y:A),(p:A#A->bool)).
                 let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(y:A)) INSERT
                 ((y:A),(z:A)) INSERT
                 ((p:A#A->bool) DELETE ((x:A),(z:A))))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (x:A) INSERT
                                   ((s:A->bool) DELETE (y:A))}} HAS_SIZE
            ((n:num) + 1) * (derangements:num->num) (n:num) +
            ((n:num) + 1) * (derangements:num->num) ((n:num) + 1) [286]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_UNION),16,15,22,21,285;
            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
            (\((y:A),(p:A#A->bool)).
                 ((x:A),(y:A)) INSERT
                 ((y:A),(x:A)) INSERT
                 (p:A#A->bool))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (s:A->bool) DELETE (y:A)}} UNION
            (IMAGE:(A#(A#A->bool)->A#A->bool)->(A#(A#A->bool)->bool)->(A#A->bool)->bool)
            (\((y:A),(p:A#A->bool)).
                 let (z:A) = (@(z:A). (p:A#A->bool) ((x:A),(z:A))) in
                 ((x:A),(y:A)) INSERT
                 ((y:A),(z:A)) INSERT
                 ((p:A#A->bool) DELETE ((x:A),(z:A))))
            {(y:A),(p:A#A->bool) | (y:A) IN (s:A->bool) /\
                                   (p:A#A->bool) IN
                                   {(p:A#A->bool) | 
                                   (p:A#A->bool) deranges
                                   (x:A) INSERT
                                   ((s:A->bool) DELETE (y:A))}} HAS_SIZE
            ((n:num) + 1) *
            ((derangements:num->num) (n:num) +
             (derangements:num->num) ((n:num) + 1)) [287]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB]),16,15,22,21,286;
            {(p:A#A->bool) | (p:A#A->bool) deranges
                             (x:A) INSERT (s:A->bool)} HAS_SIZE
            ((n:num) + 1) *
            ((derangements:num->num) (n:num) +
             (derangements:num->num) ((n:num) + 1)) [288] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{p | p deranges (x:A INSERT s)} =\n        (IMAGE (\\(y,p). (x,y) INSERT (y,x) INSERT p)\n               {(y,p) | y IN s /\\ p IN {p | p deranges (s DELETE y)}}) UNION\n        (IMAGE (\\(y,p). let z = @z. p(x,z) in\n                        (x,y) INSERT (y,z) INSERT (p DELETE (x,z)))\n               {(y,p) | y IN s /\\\n                        p IN {p | p deranges (x INSERT (s DELETE y))}})")
  SUBST1_TAC),16,15,22,21,129,287;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),16,15,22,21,20,288;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),16,15,19;
        !(a:A) (t':A->bool).
            (t':A->bool) HAS_SIZE (n:num) + 1 /\
            ~((a:A) IN (t':A->bool)) /\
            (t:A->bool) = (a:A) INSERT (t':A->bool)
            ==> {(p:A#A->bool) | (p:A#A->bool) deranges (t:A->bool)} HAS_SIZE
                ((n:num) + 1) *
                ((derangements:num->num) (n:num) +
                 (derangements:num->num) ((n:num) + 1)) [289]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:A"; parse_term "s:A->bool"]),16,15,18;
        (?(a:A) (t':A->bool).
             (t':A->bool) HAS_SIZE (n:num) + 1 /\
             ~((a:A) IN (t':A->bool)) /\
             (t:A->bool) = (a:A) INSERT (t':A->bool))
        ==> {(p:A#A->bool) | (p:A#A->bool) deranges (t:A->bool)} HAS_SIZE
            ((n:num) + 1) *
            ((derangements:num->num) (n:num) +
             (derangements:num->num) ((n:num) + 1)) [290]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),16,15,289;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "n + 2 = SUC(n + 1)"); HAS_SIZE_CLAUSES]),16,15,290;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "t:A->bool")),16,15,17;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),14;
  (!(s:A->bool).
       (s:A->bool) HAS_SIZE 0
       ==> {(p:A#A->bool) | (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
           1) /\
  (!(s:A->bool).
       (s:A->bool) HAS_SIZE 1
       ==> {(p:A#A->bool) | (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
           0) /\
  (!(n:num).
       (!(s:A->bool).
            (s:A->bool) HAS_SIZE (n:num)
            ==> {(p:A#A->bool) | 
                (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
                (derangements:num->num) (n:num)) /\
       (!(s:A->bool).
            (s:A->bool) HAS_SIZE (n:num) + 1
            ==> {(p:A#A->bool) | 
                (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
                (derangements:num->num) ((n:num) + 1))
       ==> (!(s:A->bool).
                (s:A->bool) HAS_SIZE (n:num) + 2
                ==> {(p:A#A->bool) | 
                    (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
                    ((n:num) + 1) *
                    ((derangements:num->num) (n:num) +
                     (derangements:num->num) ((n:num) + 1)))) [291]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),7,12,13;
  (!(s:A->bool).
       (s:A->bool) HAS_SIZE 0
       ==> {(p:A#A->bool) | (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
           (derangements:num->num) 0) /\
  (!(s:A->bool).
       (s:A->bool) HAS_SIZE 1
       ==> {(p:A#A->bool) | (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
           (derangements:num->num) 1) /\
  (!(n:num).
       (!(s:A->bool).
            (s:A->bool) HAS_SIZE (n:num)
            ==> {(p:A#A->bool) | 
                (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
                (derangements:num->num) (n:num)) /\
       (!(s:A->bool).
            (s:A->bool) HAS_SIZE (n:num) + 1
            ==> {(p:A#A->bool) | 
                (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
                (derangements:num->num) ((n:num) + 1))
       ==> (!(s:A->bool).
                (s:A->bool) HAS_SIZE (n:num) + 2
                ==> {(p:A#A->bool) | 
                    (p:A#A->bool) deranges (s:A->bool)} HAS_SIZE
                    (derangements:num->num) ((n:num) + 2))) [292]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [derangements]),291;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DERANGEMENT_INDUCT),292;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Trivia.                                                                   *)
(* ------------------------------------------------------------------------- *)

let SUM_1 = Miz3_inline.prove
 (`sum(0..1) f = f 0 + f 1`,
  ("@binding:100/derangements.ml:487:4:SUM_1:0", {miz|parameter f be num->real;
sum (0..1) f = f 0 + f 1 by REWRITE_TAC [num_CONV `1`; SUM_CLAUSES_NUMSEG; LE_0];
|miz}));;

let SUM_2 = Miz3_inline.prove
 (`sum(0..2) f = f 0 + f 1 + f 2`,
  ("@binding:100/derangements.ml:491:4:SUM_2:0", {miz|parameter f be num->real;
sum (0..2) f = f 0 + f 1 + f 2 by SIMP_TAC
  [num_CONV `2`;
  num_CONV `1`;
  SUM_CLAUSES_NUMSEG;
  LE_0;
  REAL_ADD_AC];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The key result.                                                           *)
(* ------------------------------------------------------------------------- *)

let DERANGEMENTS = Miz3_inline.prove
 (`!n. ~(n = 0)
       ==> &(derangements n) =
           &(FACT n) * sum(0..n) (\k. --(&1) pow k / &(FACT k))`,
  ("@binding:100/derangements.ml:500:4:DERANGEMENTS:0", {miz|!n. (~(n = 0)
==> &(derangements n) =
    &(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)))
proof
  (~(0 = 0)
   ==> &(derangements 0) =
       &(FACT 0) * sum (0..0) (\k. -- &1 pow k / &(FACT k))) /\
  (~(1 = 0)
   ==> &(derangements 1) =
       &(FACT 1) * sum (0..1) (\k. -- &1 pow k / &(FACT k))) /\
  (forall n.
       (~(n = 0)
        ==> &(derangements n) =
            &(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k))) /\
       (~(n + 1 = 0)
        ==> &(derangements (n + 1)) =
            &(FACT (n + 1)) *
            sum (0..n + 1) (\k. -- &1 pow k / &(FACT k)))
       ==> ~(n + 2 = 0)
       ==> &(derangements (n + 2)) =
           &(FACT (n + 2)) * sum (0..n + 2) (\k. -- &1 pow k / &(FACT k))) [sufficient]
  proof
    &(derangements 1) =
    &(FACT 1) * sum (0..1) (\k. -- &1 pow k / &(FACT k)) /\
    (forall n.
         (~(n = 0)
          ==> &(derangements n) =
              &(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k))) /\
         &(derangements (n + 1)) =
         &(FACT (n + 1)) * sum (0..n + 1) (\k. -- &1 pow k / &(FACT k))
         ==> &(derangements (n + 2)) =
             &(FACT (n + 2)) * sum (0..n + 2) (\k. -- &1 pow k / &(FACT k))) [sufficient2]
    proof
      &0 = &(FACT 1) * (-- &1 pow 0 / &(FACT 0) + -- &1 pow 1 / &(FACT 1)) /\
      (forall n.
           (~(n = 0)
            ==> &(derangements n) =
                &(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k))) /\
           &(derangements (n + 1)) =
           &(FACT (n + 1)) * sum (0..n + 1) (\k. -- &1 pow k / &(FACT k))
           ==> &((n + 1) * (derangements n + derangements (n + 1))) =
               &(FACT (n + 2)) * sum (0..n + 2) (\k. -- &1 pow k / &(FACT k))) [sufficient3]
      proof
        &0 = &1 * (-- &1 pow 0 / &1 + -- &1 pow 1 / &1) /\
        (forall n.
             (~(n = 0)
              ==> &(derangements n) =
                  &(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k))) /\
             &(derangements (n + 1)) =
             &(FACT (n + 1)) * sum (0..n + 1) (\k. -- &1 pow k / &(FACT k))
             ==> &((n + 1) * (derangements n + derangements (n + 1))) =
                 &(FACT (n + 2)) * sum (0..n + 2) (\k. -- &1 pow k / &(FACT k))) [sufficient4]
        proof
          forall n.
              (~(n = 0)
               ==> &(derangements n) =
                   &(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k))) /\
              &(derangements (n + 1)) =
              &(FACT (n + 1)) * sum (0..n + 1) (\k. -- &1 pow k / &(FACT k))
              ==> &((n + 1) * (derangements n + derangements (n + 1))) =
                  &(FACT (n + 2)) * sum (0..n + 2) (\k. -- &1 pow k / &(FACT k)) [sufficient5]
          proof
            let n be num;
            cases;
            suppose n = 0 [case_hyp];
              &0 = &(FACT 1) * (-- &1 pow 0 / &(FACT 0) + -- &1 pow 1 / &(FACT 1))
              ==> &1 =
                  &(FACT 2) *
                  (-- &1 pow 0 / &(FACT 0) +
                   -- &1 pow 1 / &(FACT 1) +
                   -- &1 pow 2 / &(FACT 2)) [sufficient7] by (CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV), case_hyp;
              &(derangements (0 + 1)) =
              &(FACT (0 + 1)) * sum (0..0 + 1) (\k. -- &1 pow k / &(FACT k))
              ==> &((0 + 1) * (derangements 0 + derangements (0 + 1))) =
                  &(FACT (0 + 2)) * sum (0..0 + 2) (\k. -- &1 pow k / &(FACT k)) [sufficient6] by ASM_REWRITE_TAC [derangements; ARITH; SUM_2; SUM_1], case_hyp, sufficient7;
            qed by ASM_REWRITE_TAC [], case_hyp, sufficient6;
            suppose ~(n = 0) [case_hyp2];
              ~(n = 0)
              ==> 0 < FACT n
              ==> (&n + &1) *
                  (&(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                   ((&n + &1) * &(FACT n)) *
                   (sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                    (-- &1 * -- &1 pow n) / ((&n + &1) * &(FACT n)))) =
                  ((&n + &2) * (&n + &1) * &(FACT n)) *
                  ((sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                    (-- &1 * -- &1 pow n) / ((&n + &1) * &(FACT n))) +
                   (-- &1 * -- &1 * -- &1 pow n) /
                   ((&n + &2) * (&n + &1) * &(FACT n))) [sufficient18] by (REWRITE_TAC [GSYM LT_NZ; REAL_POW_NEG; GSYM REAL_OF_NUM_LT; REAL_POW_ONE] THEN CONV_TAC REAL_FIELD);
              0 < FACT n
              ==> (&n + &1) *
                  (&(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                   ((&n + &1) * &(FACT n)) *
                   (sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                    (-- &1 * -- &1 pow n) / ((&n + &1) * &(FACT n)))) =
                  ((&n + &2) * (&n + &1) * &(FACT n)) *
                  ((sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                    (-- &1 * -- &1 pow n) / ((&n + &1) * &(FACT n))) +
                   (-- &1 * -- &1 * -- &1 pow n) /
                   ((&n + &2) * (&n + &1) * &(FACT n))) [sufficient17] by MATCH_MP_TAC, sufficient18, case_hyp2;
              (&n + &1) *
              (&(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
               ((&n + &1) * &(FACT n)) *
               (sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                (-- &1 * -- &1 pow n) / ((&n + &1) * &(FACT n)))) =
              ((&n + &2) * (&n + &1) * &(FACT n)) *
              ((sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                (-- &1 * -- &1 pow n) / ((&n + &1) * &(FACT n))) +
               (-- &1 * -- &1 * -- &1 pow n) / ((&n + &2) * (&n + &1) * &(FACT n))) [sufficient16] by MP_TAC (SPEC `n:num` FACT_LT), case_hyp2, sufficient17;
              (&n + &1) *
              (&(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
               (&(SUC n) * &(FACT n)) *
               (sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                (-- &1 * -- &1 pow n) / (&(SUC n) * &(FACT n)))) =
              (&(n + 2) * &(SUC n) * &(FACT n)) *
              ((sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                (-- &1 * -- &1 pow n) / (&(SUC n) * &(FACT n))) +
               (-- &1 * -- &1 * -- &1 pow n) / (&(n + 2) * &(SUC n) * &(FACT n))) [sufficient15] by REWRITE_TAC [GSYM REAL_OF_NUM_SUC; GSYM REAL_OF_NUM_ADD], sufficient16;
              (&n + &1) *
              (&(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
               (&(SUC n) * &(FACT n)) *
               (sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                (-- &1 * -- &1 pow n) / (&(SUC n) * &(FACT n)))) =
              (&(SUC (SUC n)) * &(SUC n) * &(FACT n)) *
              ((sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                (-- &1 * -- &1 pow n) / (&(SUC n) * &(FACT n))) +
               (-- &1 * -- &1 * -- &1 pow n) /
               (&(SUC (SUC n)) * &(SUC n) * &(FACT n))) [sufficient14] by REWRITE_TAC [ARITH_RULE `SUC(SUC n) = n + 2`], sufficient15;
              (&n + &1) *
              (&(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
               (&(SUC n) * &(FACT n)) *
               (sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                -- &1 pow SUC n / (&(SUC n) * &(FACT n)))) =
              (&(SUC (SUC n)) * &(SUC n) * &(FACT n)) *
              ((sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                -- &1 pow SUC n / (&(SUC n) * &(FACT n))) +
               -- &1 pow SUC (SUC n) / (&(SUC (SUC n)) * &(SUC n) * &(FACT n))) [sufficient13] by REWRITE_TAC [real_pow], sufficient14;
              (&n + &1) *
              (&(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
               &(FACT (n + 1)) *
               (sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                -- &1 pow (n + 1) / &(FACT (n + 1)))) =
              &(FACT ((n + 1) + 1)) *
              ((sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
                -- &1 pow (n + 1) / &(FACT (n + 1))) +
               -- &1 pow ((n + 1) + 1) / &(FACT ((n + 1) + 1))) [sufficient12] by REWRITE_TAC [GSYM ADD1; FACT; GSYM REAL_OF_NUM_MUL], sufficient13;
              (&n + &1) *
              (&(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
               &(FACT (n + 1)) * sum (0..n + 1) (\k. -- &1 pow k / &(FACT k))) =
              &(FACT ((n + 1) + 1)) *
              sum (0..(n + 1) + 1) (\k. -- &1 pow k / &(FACT k)) [sufficient11] by SIMP_TAC [SUM_ADD_SPLIT; LE_0; SUM_SING_NUMSEG], case_hyp2, sufficient12;
              (&n + &1) *
              (&(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) +
               &(FACT (n + 1)) * sum (0..n + 1) (\k. -- &1 pow k / &(FACT k))) =
              &(FACT (n + 2)) * sum (0..n + 2) (\k. -- &1 pow k / &(FACT k)) [sufficient10] by REWRITE_TAC [ARITH_RULE `n + 2 = (n + 1) + 1`], sufficient11;
              &(derangements n) =
              &(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) /\
              &(derangements (n + 1)) =
              &(FACT (n + 1)) * sum (0..n + 1) (\k. -- &1 pow k / &(FACT k))
              ==> (&n + &1) * (&(derangements n) + &(derangements (n + 1))) =
                  &(FACT (n + 2)) * sum (0..n + 2) (\k. -- &1 pow k / &(FACT k)) [sufficient9] by DISCH_THEN (fun th -> REWRITE_TAC [th]), case_hyp2, sufficient10;
              &(derangements n) =
              &(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) /\
              &(derangements (n + 1)) =
              &(FACT (n + 1)) * sum (0..n + 1) (\k. -- &1 pow k / &(FACT k))
              ==> &((n + 1) * (derangements n + derangements (n + 1))) =
                  &(FACT (n + 2)) * sum (0..n + 2) (\k. -- &1 pow k / &(FACT k)) [sufficient8] by REWRITE_TAC [GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD], sufficient9;
            qed by ASM_REWRITE_TAC [], case_hyp2, sufficient8;
          end;
        qed by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient5;
      qed by CONV_TAC NUM_REDUCE_CONV, sufficient4;
    qed by REWRITE_TAC [derangements; SUM_1], sufficient3;
  qed by REWRITE_TAC [ADD_EQ_0; ARITH_EQ], sufficient2;
qed by MATCH_MP_TAC DERANGEMENT_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A more "explicit" formula. We could sharpen 1/2 to 0.3678794+epsilon      *)
(* ------------------------------------------------------------------------- *)

let DERANGEMENTS_EXP = Miz3_inline.prove
 (`!n. ~(n = 0)
       ==> let e = exp(&1) in
           abs(&(derangements n) - &(FACT n) / e) < &1 / &2`,
  ("@binding:100/derangements.ml:526:4:DERANGEMENTS_EXP:0", {miz|!n. (~(n = 0)
==> (let e = exp (&1) in
     abs (&(derangements n) - &(FACT n) / e) < &1 / &2))
proof
  let n be num;
  assume ~(n = 0) [hyp];
  abs
  (&(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) -
   &(FACT n) / exp (&1)) <
  &1 / &2 [sufficient]
  proof
    abs
    (&(FACT n) * sum (0..n) (\k. -- &1 pow k * inv (&(FACT k))) -
     &(FACT n) * exp (-- &1)) <
    &1 * inv (&2) [sufficient2]
    proof
      cases;
      suppose n < 5 [case_hyp];
        now [branch]
          assume ~(0 = 0) [hyp2];
          thus abs
          (&(FACT 0) * sum (0..0) (\k. -- &1 pow k * inv (&(FACT k))) -
           &(FACT 0) * exp (-- &1)) <
          &1 * inv (&2)
          proof
            ~(0 = 0)
            ==> abs
                (&(FACT 0) * sum (0..0) (\k. -- &1 pow k * inv (&(FACT k))) -
                 &(FACT 0) * exp (-- &1)) <
                &1 * inv (&2) [sufficient3] by REWRITE_TAC [ARITH];
          qed by MATCH_MP_TAC, sufficient3, hyp2;
        end;
        now [branch2]
          assume ~(1 = 0) [hyp3];
          thus abs
          (&(FACT 1) * sum (0..1) (\k. -- &1 pow k * inv (&(FACT k))) -
           &(FACT 1) * exp (-- &1)) <
          &1 * inv (&2)
          proof
            ~(1 = 0)
            ==> abs
                (&(FACT 1) * sum (0..1) (\k. -- &1 pow k * inv (&(FACT k))) -
                 &(FACT 1) * exp (-- &1)) <
                &1 * inv (&2) [sufficient4]
            proof
              abs
              (&(FACT 1) * sum (0..1) (\k. -- &1 pow k * inv (&(FACT k))) -
               &(FACT 1) * exp (-- &1)) <
              &1 * inv (&2) [sufficient5]
              proof
                abs
                (&(FACT (SUC 0)) *
                 sum (0..SUC 0) (\k. -- &(SUC 0) pow k * inv (&(FACT k))) -
                 &(FACT (SUC 0)) * exp (-- &(SUC 0))) <
                &(SUC 0) * inv (&(SUC (SUC 0))) [sufficient6]
                proof
                  abs
                  (&(FACT (SUC 0)) *
                   (if 0 <= SUC 0
                    then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                         -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                    else -- &(SUC 0) pow 0 * inv (&(FACT 0))) -
                   &(FACT (SUC 0)) * exp (-- &(SUC 0))) <
                  &(SUC 0) * inv (&(SUC (SUC 0))) [sufficient7]
                  proof
                    abs
                    (&1 * (-- &1 pow 0 * inv (&1) + -- &1 pow 1 * inv (&1)) -
                     &1 * exp (-- &1)) <
                    &1 * inv (&2) [sufficient8]
                    proof
                      abs (&0 - &1 * exp (-- &1)) < &1 / &2 [sufficient9]
                      proof
                        --(&1 / &2) < &0 - &1 * exp (-- &1) /\ &0 - &1 * exp (-- &1) < &1 / &2 [sufficient10]
                        proof
                          --(&1 / &2) < &0 + --(&1 * exp (-- &1)) /\
                          &0 + --(&1 * exp (-- &1)) < &1 / &2 [sufficient11]
                          proof
                            thus --(&1 / &2) < &0 + --(&1 * exp (-- &1)) by CONV_TAC REALCALC_REL_CONV;
                            thus &0 + --(&1 * exp (-- &1)) < &1 / &2 by CONV_TAC REALCALC_REL_CONV;
                          end;
                        qed by REWRITE_TAC [real_sub], sufficient11;
                      qed by REWRITE_TAC [REAL_ARITH `abs x < a <=> --a < x /\ x < a`], sufficient10;
                    qed by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient9;
                  qed by CONV_TAC NUM_REDUCE_CONV, sufficient8;
                qed by REWRITE_TAC [SUM_CLAUSES_NUMSEG], sufficient7;
              qed by REWRITE_TAC (map ((o) num_CONV mk_small_numeral) (1 -- 5)), sufficient6;
            qed by REWRITE_TAC [ARITH], sufficient5;
          qed by MATCH_MP_TAC, sufficient4, hyp3;
        end;
        now [branch3]
          assume ~(2 = 0) [hyp4];
          thus abs
          (&(FACT 2) * sum (0..2) (\k. -- &1 pow k * inv (&(FACT k))) -
           &(FACT 2) * exp (-- &1)) <
          &1 * inv (&2)
          proof
            ~(2 = 0)
            ==> abs
                (&(FACT 2) * sum (0..2) (\k. -- &1 pow k * inv (&(FACT k))) -
                 &(FACT 2) * exp (-- &1)) <
                &1 * inv (&2) [sufficient12]
            proof
              abs
              (&(FACT 2) * sum (0..2) (\k. -- &1 pow k * inv (&(FACT k))) -
               &(FACT 2) * exp (-- &1)) <
              &1 * inv (&2) [sufficient13]
              proof
                abs
                (&(FACT (SUC (SUC 0))) *
                 sum (0..SUC (SUC 0)) (\k. -- &(SUC 0) pow k * inv (&(FACT k))) -
                 &(FACT (SUC (SUC 0))) * exp (-- &(SUC 0))) <
                &(SUC 0) * inv (&(SUC (SUC 0))) [sufficient14]
                proof
                  abs
                  (&(FACT (SUC (SUC 0))) *
                   (if 0 <= SUC (SUC 0)
                    then (if 0 <= SUC 0
                          then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                               -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                          else -- &(SUC 0) pow 0 * inv (&(FACT 0))) +
                         -- &(SUC 0) pow SUC (SUC 0) * inv (&(FACT (SUC (SUC 0))))
                    else if 0 <= SUC 0
                         then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                              -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                         else -- &(SUC 0) pow 0 * inv (&(FACT 0))) -
                   &(FACT (SUC (SUC 0))) * exp (-- &(SUC 0))) <
                  &(SUC 0) * inv (&(SUC (SUC 0))) [sufficient15]
                  proof
                    abs
                    (&2 *
                     ((-- &1 pow 0 * inv (&1) + -- &1 pow 1 * inv (&1)) +
                      -- &1 pow 2 * inv (&2)) -
                     &2 * exp (-- &1)) <
                    &1 * inv (&2) [sufficient16]
                    proof
                      abs (&1 - &2 * exp (-- &1)) < &1 / &2 [sufficient17]
                      proof
                        --(&1 / &2) < &1 - &2 * exp (-- &1) /\ &1 - &2 * exp (-- &1) < &1 / &2 [sufficient18]
                        proof
                          --(&1 / &2) < &1 + --(&2 * exp (-- &1)) /\
                          &1 + --(&2 * exp (-- &1)) < &1 / &2 [sufficient19]
                          proof
                            thus --(&1 / &2) < &1 + --(&2 * exp (-- &1)) by CONV_TAC REALCALC_REL_CONV;
                            thus &1 + --(&2 * exp (-- &1)) < &1 / &2 by CONV_TAC REALCALC_REL_CONV;
                          end;
                        qed by REWRITE_TAC [real_sub], sufficient19;
                      qed by REWRITE_TAC [REAL_ARITH `abs x < a <=> --a < x /\ x < a`], sufficient18;
                    qed by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient17;
                  qed by CONV_TAC NUM_REDUCE_CONV, sufficient16;
                qed by REWRITE_TAC [SUM_CLAUSES_NUMSEG], sufficient15;
              qed by REWRITE_TAC (map ((o) num_CONV mk_small_numeral) (1 -- 5)), sufficient14;
            qed by REWRITE_TAC [ARITH], sufficient13;
          qed by MATCH_MP_TAC, sufficient12, hyp4;
        end;
        now [branch4]
          assume ~(3 = 0) [hyp5];
          thus abs
          (&(FACT 3) * sum (0..3) (\k. -- &1 pow k * inv (&(FACT k))) -
           &(FACT 3) * exp (-- &1)) <
          &1 * inv (&2)
          proof
            ~(3 = 0)
            ==> abs
                (&(FACT 3) * sum (0..3) (\k. -- &1 pow k * inv (&(FACT k))) -
                 &(FACT 3) * exp (-- &1)) <
                &1 * inv (&2) [sufficient20]
            proof
              abs
              (&(FACT 3) * sum (0..3) (\k. -- &1 pow k * inv (&(FACT k))) -
               &(FACT 3) * exp (-- &1)) <
              &1 * inv (&2) [sufficient21]
              proof
                abs
                (&(FACT (SUC (SUC (SUC 0)))) *
                 sum (0..SUC (SUC (SUC 0))) (\k. -- &(SUC 0) pow k * inv (&(FACT k))) -
                 &(FACT (SUC (SUC (SUC 0)))) * exp (-- &(SUC 0))) <
                &(SUC 0) * inv (&(SUC (SUC 0))) [sufficient22]
                proof
                  abs
                  (&(FACT (SUC (SUC (SUC 0)))) *
                   (if 0 <= SUC (SUC (SUC 0))
                    then (if 0 <= SUC (SUC 0)
                          then (if 0 <= SUC 0
                                then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                                     -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                                else -- &(SUC 0) pow 0 * inv (&(FACT 0))) +
                               -- &(SUC 0) pow SUC (SUC 0) * inv (&(FACT (SUC (SUC 0))))
                          else if 0 <= SUC 0
                               then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                                    -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                               else -- &(SUC 0) pow 0 * inv (&(FACT 0))) +
                         -- &(SUC 0) pow SUC (SUC (SUC 0)) *
                         inv (&(FACT (SUC (SUC (SUC 0)))))
                    else if 0 <= SUC (SUC 0)
                         then (if 0 <= SUC 0
                               then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                                    -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                               else -- &(SUC 0) pow 0 * inv (&(FACT 0))) +
                              -- &(SUC 0) pow SUC (SUC 0) * inv (&(FACT (SUC (SUC 0))))
                         else if 0 <= SUC 0
                              then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                                   -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                              else -- &(SUC 0) pow 0 * inv (&(FACT 0))) -
                   &(FACT (SUC (SUC (SUC 0)))) * exp (-- &(SUC 0))) <
                  &(SUC 0) * inv (&(SUC (SUC 0))) [sufficient23]
                  proof
                    abs
                    (&6 *
                     (((-- &1 pow 0 * inv (&1) + -- &1 pow 1 * inv (&1)) +
                       -- &1 pow 2 * inv (&2)) +
                      -- &1 pow 3 * inv (&6)) -
                     &6 * exp (-- &1)) <
                    &1 * inv (&2) [sufficient24]
                    proof
                      abs (&2 - &6 * exp (-- &1)) < &1 / &2 [sufficient25]
                      proof
                        --(&1 / &2) < &2 - &6 * exp (-- &1) /\ &2 - &6 * exp (-- &1) < &1 / &2 [sufficient26]
                        proof
                          --(&1 / &2) < &2 + --(&6 * exp (-- &1)) /\
                          &2 + --(&6 * exp (-- &1)) < &1 / &2 [sufficient27]
                          proof
                            thus --(&1 / &2) < &2 + --(&6 * exp (-- &1)) by CONV_TAC REALCALC_REL_CONV;
                            thus &2 + --(&6 * exp (-- &1)) < &1 / &2 by CONV_TAC REALCALC_REL_CONV;
                          end;
                        qed by REWRITE_TAC [real_sub], sufficient27;
                      qed by REWRITE_TAC [REAL_ARITH `abs x < a <=> --a < x /\ x < a`], sufficient26;
                    qed by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient25;
                  qed by CONV_TAC NUM_REDUCE_CONV, sufficient24;
                qed by REWRITE_TAC [SUM_CLAUSES_NUMSEG], sufficient23;
              qed by REWRITE_TAC (map ((o) num_CONV mk_small_numeral) (1 -- 5)), sufficient22;
            qed by REWRITE_TAC [ARITH], sufficient21;
          qed by MATCH_MP_TAC, sufficient20, hyp5;
        end;
        now [branch5]
          assume ~(4 = 0) [hyp6];
          thus abs
          (&(FACT 4) * sum (0..4) (\k. -- &1 pow k * inv (&(FACT k))) -
           &(FACT 4) * exp (-- &1)) <
          &1 * inv (&2)
          proof
            ~(4 = 0)
            ==> abs
                (&(FACT 4) * sum (0..4) (\k. -- &1 pow k * inv (&(FACT k))) -
                 &(FACT 4) * exp (-- &1)) <
                &1 * inv (&2) [sufficient28]
            proof
              abs
              (&(FACT 4) * sum (0..4) (\k. -- &1 pow k * inv (&(FACT k))) -
               &(FACT 4) * exp (-- &1)) <
              &1 * inv (&2) [sufficient29]
              proof
                abs
                (&(FACT (SUC (SUC (SUC (SUC 0))))) *
                 sum (0..SUC (SUC (SUC (SUC 0))))
                 (\k. -- &(SUC 0) pow k * inv (&(FACT k))) -
                 &(FACT (SUC (SUC (SUC (SUC 0))))) * exp (-- &(SUC 0))) <
                &(SUC 0) * inv (&(SUC (SUC 0))) [sufficient30]
                proof
                  abs
                  (&(FACT (SUC (SUC (SUC (SUC 0))))) *
                   (if 0 <= SUC (SUC (SUC (SUC 0)))
                    then (if 0 <= SUC (SUC (SUC 0))
                          then (if 0 <= SUC (SUC 0)
                                then (if 0 <= SUC 0
                                      then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                                           -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                                      else -- &(SUC 0) pow 0 * inv (&(FACT 0))) +
                                     -- &(SUC 0) pow SUC (SUC 0) *
                                     inv (&(FACT (SUC (SUC 0))))
                                else if 0 <= SUC 0
                                     then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                                          -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                                     else -- &(SUC 0) pow 0 * inv (&(FACT 0))) +
                               -- &(SUC 0) pow SUC (SUC (SUC 0)) *
                               inv (&(FACT (SUC (SUC (SUC 0)))))
                          else if 0 <= SUC (SUC 0)
                               then (if 0 <= SUC 0
                                     then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                                          -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                                     else -- &(SUC 0) pow 0 * inv (&(FACT 0))) +
                                    -- &(SUC 0) pow SUC (SUC 0) *
                                    inv (&(FACT (SUC (SUC 0))))
                               else if 0 <= SUC 0
                                    then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                                         -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                                    else -- &(SUC 0) pow 0 * inv (&(FACT 0))) +
                         -- &(SUC 0) pow SUC (SUC (SUC (SUC 0))) *
                         inv (&(FACT (SUC (SUC (SUC (SUC 0))))))
                    else if 0 <= SUC (SUC (SUC 0))
                         then (if 0 <= SUC (SUC 0)
                               then (if 0 <= SUC 0
                                     then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                                          -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                                     else -- &(SUC 0) pow 0 * inv (&(FACT 0))) +
                                    -- &(SUC 0) pow SUC (SUC 0) *
                                    inv (&(FACT (SUC (SUC 0))))
                               else if 0 <= SUC 0
                                    then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                                         -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                                    else -- &(SUC 0) pow 0 * inv (&(FACT 0))) +
                              -- &(SUC 0) pow SUC (SUC (SUC 0)) *
                              inv (&(FACT (SUC (SUC (SUC 0)))))
                         else if 0 <= SUC (SUC 0)
                              then (if 0 <= SUC 0
                                    then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                                         -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                                    else -- &(SUC 0) pow 0 * inv (&(FACT 0))) +
                                   -- &(SUC 0) pow SUC (SUC 0) *
                                   inv (&(FACT (SUC (SUC 0))))
                              else if 0 <= SUC 0
                                   then -- &(SUC 0) pow 0 * inv (&(FACT 0)) +
                                        -- &(SUC 0) pow SUC 0 * inv (&(FACT (SUC 0)))
                                   else -- &(SUC 0) pow 0 * inv (&(FACT 0))) -
                   &(FACT (SUC (SUC (SUC (SUC 0))))) * exp (-- &(SUC 0))) <
                  &(SUC 0) * inv (&(SUC (SUC 0))) [sufficient31]
                  proof
                    abs
                    (&24 *
                     ((((-- &1 pow 0 * inv (&1) + -- &1 pow 1 * inv (&1)) +
                        -- &1 pow 2 * inv (&2)) +
                       -- &1 pow 3 * inv (&6)) +
                      -- &1 pow 4 * inv (&24)) -
                     &24 * exp (-- &1)) <
                    &1 * inv (&2) [sufficient32]
                    proof
                      abs (&9 - &24 * exp (-- &1)) < &1 / &2 [sufficient33]
                      proof
                        --(&1 / &2) < &9 - &24 * exp (-- &1) /\
                        &9 - &24 * exp (-- &1) < &1 / &2 [sufficient34]
                        proof
                          --(&1 / &2) < &9 + --(&24 * exp (-- &1)) /\
                          &9 + --(&24 * exp (-- &1)) < &1 / &2 [sufficient35]
                          proof
                            thus --(&1 / &2) < &9 + --(&24 * exp (-- &1)) by CONV_TAC REALCALC_REL_CONV;
                            thus &9 + --(&24 * exp (-- &1)) < &1 / &2 by CONV_TAC REALCALC_REL_CONV;
                          end;
                        qed by REWRITE_TAC [real_sub], sufficient35;
                      qed by REWRITE_TAC [REAL_ARITH `abs x < a <=> --a < x /\ x < a`], sufficient34;
                    qed by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient33;
                  qed by CONV_TAC NUM_REDUCE_CONV, sufficient32;
                qed by REWRITE_TAC [SUM_CLAUSES_NUMSEG], sufficient31;
              qed by REWRITE_TAC (map ((o) num_CONV mk_small_numeral) (1 -- 5)), sufficient30;
            qed by REWRITE_TAC [ARITH], sufficient29;
          qed by MATCH_MP_TAC, sufficient28, hyp6;
        end;
      qed by FIRST_X_ASSUM
        ((o) (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)
           (MATCH_MP
              (ARITH_RULE
                 `n < 5 ==> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4`))), hyp, case_hyp, branch, branch2, branch3, branch4, branch5;
      suppose ~(n < 5) [case_hyp2];
        (exists t.
             abs t <= abs (-- &1) /\
             exp (-- &1) =
             sum (0,n + 1) (\m. -- &1 pow m / &(FACT m)) +
             exp t / &(FACT (n + 1)) * -- &1 pow (n + 1))
        ==> abs
            (&(FACT n) * sum (0..n) (\k. -- &1 pow k * inv (&(FACT k))) -
             &(FACT n) * exp (-- &1)) <
            &1 * inv (&2) [sufficient36]
        proof
          (exists t.
               abs t <= abs (-- &1) /\
               exp (-- &1) =
               sum (0..(0 + n + 1) - 1) (\m. -- &1 pow m / &(FACT m)) +
               exp t / &(FACT (n + 1)) * -- &1 pow (n + 1))
          ==> abs
              (&(FACT n) * sum (0..n) (\k. -- &1 pow k * inv (&(FACT k))) -
               &(FACT n) * exp (-- &1)) <
              &1 * inv (&2) [sufficient37]
          proof
            (exists t.
                 abs t <= abs (-- &1) /\
                 exp (-- &1) =
                 sum (0..n) (\m. -- &1 pow m / &(FACT m)) +
                 exp t / &(FACT (n + 1)) * -- &1 pow (n + 1))
            ==> abs
                (&(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) -
                 &(FACT n) * exp (-- &1)) <
                &1 / &2 [sufficient38]
            proof
              now [sufficient39]
                let u be real;
                assume abs u <= abs (-- &1) [hyp7];
                assume exp (-- &1) =
                sum (0..n) (\m. -- &1 pow m / &(FACT m)) +
                exp u / &(FACT (n + 1)) * -- &1 pow (n + 1) [hyp8];
                thus abs
                (&(FACT n) * sum (0..n) (\k. -- &1 pow k / &(FACT k)) -
                 &(FACT n) * exp (-- &1)) <
                &1 / &2
                proof
                  abs (&(FACT n) * exp u / &(FACT (n + 1)) * -- &1 pow (n + 1)) < &1 / &2 [sufficient40]
                  proof
                    abs (&(FACT n)) *
                    abs (exp u) / abs (&(FACT (n + 1))) *
                    abs (&1) pow (n + 1) <
                    &1 / &2 [sufficient41]
                    proof
                      &(FACT n) * abs (exp u) / &(FACT (n + 1)) < &1 / &2 [sufficient42]
                      proof
                        &(FACT n) * abs (exp u) / (&(SUC n) * &(FACT n)) < &1 / &2 [sufficient43]
                        proof
                          &(FACT n) * abs (exp u) / ((&n + &1) * &(FACT n)) < &1 / &2 [sufficient44]
                          proof
                            abs (exp u) / (&n + &1) < &1 / &2 [sufficient45]
                            proof
                              abs (exp u) < &1 / &2 * (&n + &1) [sufficient46]
                              proof
                                exp u < &1 / &2 * (&n + &1) [sufficient47]
                                proof
                                  exists y. exp u <= y /\ y < &1 / &2 * (&n + &1) [sufficient48]
                                  proof
                                    take exp (&1);
                                    thus exp u <= exp (&1)
                                    proof
                                      abs u <= abs (-- &1) ==> u <= &1 [sufficient52] by REAL_ARITH_TAC, hyp, case_hyp2, hyp8;
                                      u <= &1 [sufficient51] by MATCH_MP_TAC, sufficient52, hyp7;
                                    qed by REWRITE_TAC [REAL_EXP_MONO_LE], sufficient51;
                                    thus exp (&1) < &1 / &2 * (&n + &1)
                                    proof
                                      exists y. exp (&1) < y /\ y <= &1 / &2 * (&n + &1) [sufficient49]
                                      proof
                                        take &3;
                                        thus exp (&1) < &3 by CONV_TAC REALCALC_REL_CONV, hyp, case_hyp2, hyp7, hyp8;
                                        thus &3 <= &1 / &2 * (&n + &1)
                                        proof
                                          ~(n < 5) ==> &3 <= &1 / &2 * (&n + &1) [sufficient50] by (REWRITE_TAC [NOT_LT; GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC), hyp, hyp7, hyp8;
                                        qed by MATCH_MP_TAC, sufficient50, case_hyp2;
                                      end;
                                    qed by MATCH_MP_TAC REAL_LTE_TRANS, sufficient49;
                                  end;
                                qed by MATCH_MP_TAC REAL_LET_TRANS, sufficient48;
                              qed by REWRITE_TAC [real_abs; REAL_EXP_POS_LE], sufficient47;
                            qed by SIMP_TAC [REAL_LT_LDIV_EQ; REAL_ARITH `&0 < &n + &1`], hyp, case_hyp2, hyp7, hyp8, sufficient46;
                          qed by SIMP_TAC
                            [REAL_OF_NUM_LT;
                            FACT_LT;
                            REAL_FIELD
                              `&0 < a ==> a * b / ((&n + &1) * a) = b / (&n + &1)`], hyp, case_hyp2, hyp7, hyp8, sufficient45;
                        qed by REWRITE_TAC [GSYM REAL_OF_NUM_SUC], sufficient44;
                      qed by REWRITE_TAC [GSYM ADD1; FACT; GSYM REAL_OF_NUM_MUL], sufficient43;
                    qed by REWRITE_TAC [REAL_ABS_NUM; REAL_POW_ONE; REAL_MUL_RID], sufficient42;
                  qed by REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_POW; REAL_ABS_NEG], sufficient41;
                qed by ASM_REWRITE_TAC
                  [REAL_ARITH `abs(a * b - a * (b + c)) = abs(a * c)`], hyp, case_hyp2, hyp7, hyp8, sufficient40;
              end;
            qed by DISCH_THEN (X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC), hyp, case_hyp2, sufficient39;
          qed by REWRITE_TAC [ARITH_RULE `(0 + n + 1) - 1 = n`; GSYM real_div], sufficient38;
        qed by SIMP_TAC [PSUM_SUM_NUMSEG; ADD_EQ_0; ARITH_EQ], hyp, case_hyp2, sufficient37;
      qed by MP_TAC (SPECL [`-- &1`; `n + 1`] MCLAURIN_EXP_LE), hyp, case_hyp2, sufficient36;
    end;
  qed by REWRITE_TAC [real_div; GSYM REAL_EXP_NEG], sufficient2;
qed by ASM_SIMP_TAC [DERANGEMENTS; LET_DEF; LET_END_DEF], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the critical "rounding" property.                                   *)
(* ------------------------------------------------------------------------- *)

let round = new_definition
 `round x = @n. integer(n) /\ n - &1 / &2 <= x /\ x < n + &1 / &2`;;

let ROUND_WORKS = Miz3_inline.prove
 (`!x. integer(round x) /\ round x - &1 / &2 <= x /\ x < round x + &1 / &2`,
  ("@binding:100/derangements.ml:570:4:ROUND_WORKS:0", {miz|!x. (integer (round x) /\ round x - &1 / &2 <= x /\ x < round x + &1 / &2)
proof
  let x be real;
  integer (@n. integer n /\ n - &1 / &2 <= x /\ x < n + &1 / &2) /\
  (@n. integer n /\ n - &1 / &2 <= x /\ x < n + &1 / &2) - &1 / &2 <= x /\
  x < (@n. integer n /\ n - &1 / &2 <= x /\ x < n + &1 / &2) + &1 / &2 [sufficient]
  proof
    exists n. integer n /\ n - &1 / &2 <= x /\ x < n + &1 / &2 [sufficient2]
    proof
      take floor (x + &1 / &2);
      integer (floor (x + &1 / &2)) /\
      floor (x + &1 / &2) <= x + &1 / &2 /\
      x + &1 / &2 < floor (x + &1 / &2) + &1
      ==> integer (floor (x + &1 / &2)) /\
          floor (x + &1 / &2) - &1 / &2 <= x /\
          x < floor (x + &1 / &2) + &1 / &2 [sufficient3] by (SIMP_TAC [INTEGER_CLOSED] THEN REAL_ARITH_TAC);
    qed by MP_TAC (SPEC `x + &1 / &2` FLOOR), sufficient3;
  qed by CONV_TAC SELECT_CONV, sufficient2;
qed by REWRITE_TAC [round], sufficient;
|miz}));;

let DERANGEMENTS_EXP = Miz3_inline.prove
 (`!n. ~(n = 0)
       ==> let e = exp(&1) in &(derangements n) = round(&(FACT n) / e)`,
  ("@binding:100/derangements.ml:576:4:DERANGEMENTS_EXP:0", {miz|!n. (~(n = 0)
==> (let e = exp (&1) in &(derangements n) = round (&(FACT n) / e)))
proof
  let n be num;
  assume ~(n = 0) [hyp];
  now [sufficient]
    let e be real;
    assume exp (&1) = e [hyp2];
    thus &(derangements n) = round (&(FACT n) / e)
    proof
      (let e = exp (&1) in abs (&(derangements n) - &(FACT n) / e) < &1 / &2)
      ==> integer (round (&(FACT n) / e)) /\
          round (&(FACT n) / e) - &1 / &2 <= &(FACT n) / e /\
          &(FACT n) / e < round (&(FACT n) / e) + &1 / &2
      ==> abs (&(derangements n) - round (&(FACT n) / e)) < &1 [sufficient5] by (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF] THEN REAL_ARITH_TAC), hyp2;
      integer (round (&(FACT n) / e)) /\
      round (&(FACT n) / e) - &1 / &2 <= &(FACT n) / e /\
      &(FACT n) / e < round (&(FACT n) / e) + &1 / &2
      ==> abs (&(derangements n) - round (&(FACT n) / e)) < &1 [sufficient4] by FIRST_X_ASSUM
        ((o) MP_TAC
           (MATCH_MP
              (Miz3_import_facts.get
                 "@binding:100/derangements.ml:526:4:DERANGEMENTS_EXP:0"))), hyp, hyp2, sufficient5;
      abs (&(derangements n) - round (&(FACT n) / e)) < &1 [sufficient3] by MP_TAC (SPEC `&(FACT n) / e` ROUND_WORKS), hyp, hyp2, sufficient4;
      integer (&(derangements n)) /\
      integer (round (&(FACT n) / e)) /\
      abs (&(derangements n) - round (&(FACT n) / e)) < &1 [sufficient2] by REWRITE_TAC [INTEGER_CLOSED; ROUND_WORKS], sufficient3;
    qed by MATCH_MP_TAC REAL_EQ_INTEGERS_IMP, sufficient2;
  end;
qed by LET_TAC, hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Put them together.                                                        *)
(* ------------------------------------------------------------------------- *)

let THE_DERANGEMENTS_FORMULA = Miz3_inline.prove
 (`!n s. s HAS_SIZE n /\ ~(n = 0)
         ==> FINITE {p | p deranges s} /\
             let e = exp(&1) in
             &(CARD {p | p deranges s}) = round(&(FACT n) / e)`,
  ("@binding:100/derangements.ml:590:4:THE_DERANGEMENTS_FORMULA:0", {miz|!n s. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    ((((HAS_SIZE) :(?211570->bool)->num->bool) (s :?211570->bool))
     (n :num)))
   (((~) :bool->bool)
    ((((=) :num->num->bool) (n :num)) ((NUMERAL :num->num) (_0 :num))))))
 ((((/\) :bool->bool->bool)
   ((FINITE :((?211570#?211570->bool)->bool)->bool)
    ((GSPEC :((?211570#?211570->bool)->bool)->(?211570#?211570->bool)->bool)
     (\(v :?211570#?211570->bool).
      (((?) :((?211570#?211570->bool)->bool)->bool)
       (\(p :?211570#?211570->bool).
        ((((SETSPEC :(?211570#?211570->bool)->bool->(?211570#?211570->bool)->bool)
           (v :?211570#?211570->bool))
          ((((deranges) :(?211570#?211570->bool)->(?211570->bool)->bool)
            (p :?211570#?211570->bool)) (s :?211570->bool)))
         (p :?211570#?211570->bool))))))))
  (((LET :(real->bool)->real->bool)
    (\(e :real).
     ((LET_END :bool->bool)
      ((((=) :real->real->bool)
        ((real_of_num :num->real)
         ((CARD :((?211570#?211570->bool)->bool)->num)
          ((GSPEC :((?211570#?211570->bool)->bool)->(?211570#?211570->bool)->bool)
           (\(v :?211570#?211570->bool).
            (((?) :((?211570#?211570->bool)->bool)->bool)
             (\(p :?211570#?211570->bool).
              ((((SETSPEC :(?211570#?211570->bool)->bool->(?211570#?211570->bool)->bool)
                 (v :?211570#?211570->bool))
                ((((deranges) :(?211570#?211570->bool)->(?211570->bool)->bool)
                  (p :?211570#?211570->bool)) (s :?211570->bool)))
               (p :?211570#?211570->bool)))))))))
       ((round :real->real)
        (((real_div :real->real->real)
          ((real_of_num :num->real) ((FACT :num->num) (n :num))))
         (e :real)))))))
   ((exp :real->real)
    ((real_of_num :num->real)
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
proof
  now [first]
    let n be num;
    let s be ?211570->bool;
    assume s HAS_SIZE n [hyp];
    assume ~(n = 0) [hyp2];
    thus FINITE {p | p deranges s}
    proof
      ((((==>) :bool->bool->bool)
        ((((HAS_SIZE) :((?211570#?211570->bool)->bool)->num->bool)
          ((GSPEC :((?211570#?211570->bool)->bool)->(?211570#?211570->bool)->bool)
           (\(v :?211570#?211570->bool).
            (((?) :((?211570#?211570->bool)->bool)->bool)
             (\(p :?211570#?211570->bool).
              ((((SETSPEC :(?211570#?211570->bool)->bool->(?211570#?211570->bool)->bool)
                 (v :?211570#?211570->bool))
                ((((deranges) :(?211570#?211570->bool)->(?211570->bool)->bool)
                  (p :?211570#?211570->bool)) (s :?211570->bool)))
               (p :?211570#?211570->bool)))))))
         ((derangements :num->num) (n :num))))
       ((FINITE :((?211570#?211570->bool)->bool)->bool)
        ((GSPEC :((?211570#?211570->bool)->bool)->(?211570#?211570->bool)->bool)
         (\(v :?211570#?211570->bool).
          (((?) :((?211570#?211570->bool)->bool)->bool)
           (\(p :?211570#?211570->bool).
            ((((SETSPEC :(?211570#?211570->bool)->bool->(?211570#?211570->bool)->bool)
               (v :?211570#?211570->bool))
              ((((deranges) :(?211570#?211570->bool)->(?211570->bool)->bool)
                (p :?211570#?211570->bool)) (s :?211570->bool)))
             (p :?211570#?211570->bool)))))))) [sufficient] by ASM_SIMP_TAC [HAS_SIZE; DERANGEMENTS_EXP];
    qed by FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP NUMBER_OF_DERANGEMENTS)), hyp, hyp2, sufficient;
  end;
  now [second]
    let s be ?211570->bool;
    let n be num;
    assume s HAS_SIZE n [hyp3];
    assume ~(n = 0) [hyp4];
    thus let e = exp (&1) in &(CARD {p | p deranges s}) = round (&(FACT n) / e)
    proof
      ((((==>) :bool->bool->bool)
        ((((HAS_SIZE) :((?211570#?211570->bool)->bool)->num->bool)
          ((GSPEC :((?211570#?211570->bool)->bool)->(?211570#?211570->bool)->bool)
           (\(v :?211570#?211570->bool).
            (((?) :((?211570#?211570->bool)->bool)->bool)
             (\(p :?211570#?211570->bool).
              ((((SETSPEC :(?211570#?211570->bool)->bool->(?211570#?211570->bool)->bool)
                 (v :?211570#?211570->bool))
                ((((deranges) :(?211570#?211570->bool)->(?211570->bool)->bool)
                  (p :?211570#?211570->bool)) (s :?211570->bool)))
               (p :?211570#?211570->bool)))))))
         ((derangements :num->num) (n :num))))
       (((LET :(real->bool)->real->bool)
         (\(e :real).
          ((LET_END :bool->bool)
           ((((=) :real->real->bool)
             ((real_of_num :num->real)
              ((CARD :((?211570#?211570->bool)->bool)->num)
               ((GSPEC :((?211570#?211570->bool)->bool)->(?211570#?211570->bool)->bool)
                (\(v :?211570#?211570->bool).
                 (((?) :((?211570#?211570->bool)->bool)->bool)
                  (\(p :?211570#?211570->bool).
                   ((((SETSPEC :(?211570#?211570->bool)->bool->(?211570#?211570->bool)->bool)
                      (v :?211570#?211570->bool))
                     ((((deranges) :(?211570#?211570->bool)->(?211570->bool)->bool)
                       (p :?211570#?211570->bool)) (s :?211570->bool)))
                    (p :?211570#?211570->bool)))))))))
            ((round :real->real)
             (((real_div :real->real->real)
               ((real_of_num :num->real) ((FACT :num->num) (n :num))))
              (e :real)))))))
        ((exp :real->real)
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [sufficient2] by ASM_SIMP_TAC [HAS_SIZE; DERANGEMENTS_EXP], hyp4;
    qed by FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP NUMBER_OF_DERANGEMENTS)), hyp3, hyp4, sufficient2;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

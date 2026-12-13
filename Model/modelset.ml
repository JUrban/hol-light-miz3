(* ========================================================================= *)
(* Set-theoretic hierarchy for modelling HOL inside itself.                  *)
(* ========================================================================= *)

let INJ_LEMMA = Miz3_inline.prove
 (`(!x y. (f x = f y) ==> (x = y)) <=> (!x y. (f x = f y) <=> (x = y))`,
  ("@binding:Model/modelset.ml:5:4:INJ_LEMMA:0", {miz|parameter f be ?176746->?176741;
(forall x y. f x = f y ==> x = y) <=> (forall x y. f x = f y <=> x = y) by MESON_TAC [];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful to have a niceish "function update" notation.                      *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("|->",(12,"right"));;

let valmod = new_definition
  `(x |-> a) (v:A->B) = \y. if y = x then a else v(y)`;;

let VALMOD = Miz3_inline.prove
 (`!v x y a. ((x |-> y) v) a = if a = x then y else v(a)`,
  ("@binding:Model/modelset.ml:18:4:VALMOD:0", {miz|!(v:?176799->?176783) x y a. ((x |-> y) v a = (if a = x then y else v a)) by REWRITE_TAC [valmod];
|miz}));;

let VALMOD_BASIC = Miz3_inline.prove
 (`!v x y. (x |-> y) v x = y`,
  ("@binding:Model/modelset.ml:22:4:VALMOD_BASIC:0", {miz|!(v:?176816->?176813) x y. ((x |-> y) v x = y) by REWRITE_TAC [valmod];
|miz}));;

let VALMOD_VALMOD_BASIC = Miz3_inline.prove
 (`!v a b x. (x |-> a) ((x |-> b) v) = (x |-> a) v`,
  ("@binding:Model/modelset.ml:26:4:VALMOD_VALMOD_BASIC:0", {miz|!v (a :?176853) b (x :?176854).
    ((x :?176854) |-> (a :?176853)) (((x :?176854) |-> b) v) =
    ((x :?176854) |-> (a :?176853)) v [1]
proof
  !b (a :?176853) x (x' :?176854) v.
      (if (x' :?176854) = x
       then (a :?176853)
       else if (x' :?176854) = x then b else v (x' :?176854)) =
      (if (x' :?176854) = x then (a :?176853) else v (x' :?176854)) [2]
  proof
    let b a be ?176853;
    let x x' be ?176854;
    let v be ?176854->?176853;
    x' = x ==> a = (if T then a else v x') [3]
    proof
      assume x' = x [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~(x' = x) ==> (if F then b else v x') = (if F then a else v x') [5]
    proof
      assume ~(x' = x) [6];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  !v (a :?176853) b x (x' :?176854).
      (if (x' :?176854) = x
       then (a :?176853)
       else if (x' :?176854) = x then b else v (x' :?176854)) =
      (if (x' :?176854) = x then (a :?176853) else v (x' :?176854)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valmod; FUN_EQ_THM]),7;
|miz}));;

let VALMOD_REPEAT = Miz3_inline.prove
 (`!v x. (x |-> v(x)) v = v`,
  ("@binding:Model/modelset.ml:31:4:VALMOD_REPEAT:0", {miz|!(v:?176874->?176870) (x:?176874).
    ((x:?176874) |-> (v:?176874->?176870) (x:?176874))
    (v:?176874->?176870) =
    (v:?176874->?176870) [1]
proof
  !(v:?176874->?176870) (x:?176874) (x':?176874).
      (if (x':?176874) = (x:?176874)
       then (v:?176874->?176870) (x:?176874)
       else (v:?176874->?176870) (x':?176874)) =
      (v:?176874->?176870) (x':?176874) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valmod; FUN_EQ_THM]),2;
|miz}));;

let FORALL_VALMOD = Miz3_inline.prove
 (`!x. (!v a. P((x |-> a) v)) = (!v. P v)`,
  ("@binding:Model/modelset.ml:35:4:FORALL_VALMOD:0", {miz|parameter P be (?176894->?176893)->bool;
forall x. (forall v a. P ((x |-> a) v)) <=> (forall v. P v) by MESON_TAC [VALMOD_REPEAT];
|miz}));;

let VALMOD_SWAP = Miz3_inline.prove
 (`!v x y a b.
     ~(x = y) ==> ((x |-> a) ((y |-> b) v) = (y |-> b) ((x |-> a) v))`,
  ("@binding:Model/modelset.ml:39:4:VALMOD_SWAP:0", {miz|!(v:?176949->?176948) (x:?176949) (y:?176949) (a:?176948) (b:?176948).
    ~((x:?176949) = (y:?176949))
    ==> ((x:?176949) |-> (a:?176948))
        (((y:?176949) |-> (b:?176948)) (v:?176949->?176948)) =
        ((y:?176949) |-> (b:?176948))
        (((x:?176949) |-> (a:?176948)) (v:?176949->?176948)) [1]
proof
  !(v:?176949->?176948) (x:?176949) (y:?176949) (a:?176948) (b:?176948).
      ~((x:?176949) = (y:?176949))
      ==> (!(x':?176949).
               (if (x':?176949) = (x:?176949)
                then (a:?176948)
                else if (x':?176949) = (y:?176949)
                     then (b:?176948)
                     else (v:?176949->?176948) (x':?176949)) =
               (if (x':?176949) = (y:?176949)
                then (b:?176948)
                else if (x':?176949) = (x:?176949)
                     then (a:?176948)
                     else (v:?176949->?176948) (x':?176949))) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valmod; FUN_EQ_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A dummy finite type inadequately modelling ":ind".                        *)
(* ------------------------------------------------------------------------- *)

let ind_model_tybij_th =
  Miz3_inline.prove(`?x. x IN @s:num->bool. ~(s = {}) /\ FINITE s`,
         ("@binding:Model/modelset.ml:48:4:ind_model_tybij_th:0", {miz|exists x. x IN (@s. ~(s = ({} :num->bool)) /\ FINITE s) by MESON_TAC [MEMBER_NOT_EMPTY; IN_SING; FINITE_RULES];
|miz}));;

let ind_model_tybij =
  new_type_definition "ind_model" ("mk_ind","dest_ind") ind_model_tybij_th;;

(* ------------------------------------------------------------------------- *)
(* Introduce a type whose universe is "inaccessible" starting from           *)
(* "ind_model". Since "ind_model" is finite, we can just use any             *)
(* infinite set. In order to make "ind_model" infinite, we would need        *)
(* a new axiom. In order to keep things generic we try to deduce             *)
(* everything from this one uniform "axiom". Note that even in the           *)
(* infinite case, this can still be a small set in ZF terms, not a real      *)
(* inaccessible cardinal.                                                    *)
(* ------------------------------------------------------------------------- *)

(****** Here's what we'd do in the infinite case

 new_type("I",0);;

 let I_AXIOM = new_axiom
  `UNIV:ind_model->bool <_c UNIV:I->bool /\
   (!s:A->bool. s <_c UNIV:I->bool ==> {t | t SUBSET s} <_c UNIV:I->bool)`;;

 *******)

let inacc_tybij_th = Miz3_inline.prove
 (`?x:num. x IN UNIV`,("@binding:Model/modelset.ml:75:4:inacc_tybij_th:0", {miz|exists x. x IN (:num) by REWRITE_TAC [IN_UNIV];
|miz}));;

let inacc_tybij =
  new_type_definition "I" ("mk_I","dest_I") inacc_tybij_th;;

let I_AXIOM = Miz3_inline.prove
 (`UNIV:ind_model->bool <_c UNIV:I->bool /\
   (!s:A->bool. s <_c UNIV:I->bool ==> {t | t SUBSET s} <_c UNIV:I->bool)`,
  ("@binding:Model/modelset.ml:81:4:I_AXIOM:0", {miz|(:ind_model) <_c (:I) /\
(!(s :A->bool). s <_c (:I) ==> {t | t SUBSET s} <_c (:I))
proof
  (:ind_model) = IMAGE mk_ind (@s. ~(s = {}) /\ FINITE s) [first] by MESON_TAC [EXTENSION; IN_IMAGE; IN_UNIV; ind_model_tybij];
  FINITE (IMAGE mk_ind (@s. ~(s = {}) /\ FINITE s)) [second] by MESON_TAC [FINITE_IMAGE; NOT_INSERT_EMPTY; FINITE_RULES];
  FINITE (:ind_model) [sufficient] by SUBGOAL_THEN `UNIV = IMAGE mk_ind (@s. ~(s = {}) /\ FINITE s)`
    SUBST1_TAC, first, second;
qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"!s. s <_c UNIV:I->bool <=> FINITE s\"),\n      (then_\n         (then_\n            (then_\n               (then_ (then_ GEN_TAC (REWRITE_TAC [FINITE_CARD_LT]))\n                  (MATCH_MP_TAC CARD_LT_CONG)) (REWRITE_TAC [CARD_EQ_REFL]))\n            (REWRITE_TAC [GSYM CARD_LE_ANTISYM; le_c; IN_UNIV]))\n         (MESON_TAC [inacc_tybij; IN_UNIV]))) in\nREWRITE_TAC [lemma; FINITE_POWERSET]", sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* I is infinite and therefore admits an injective pairing.                  *)
(* ------------------------------------------------------------------------- *)

let I_INFINITE = Miz3_inline.prove
 (`INFINITE(UNIV:I->bool)`,
  ("@binding:Model/modelset.ml:100:4:I_INFINITE:0", {miz|INFINITE (:I)
proof
  now [sufficient2]
    assume FINITE (:I) [hyp];
    thus false
    proof
      ~(CARD (:I) = 0) [first] by ASM_SIMP_TAC [CARD_EQ_0; GSYM MEMBER_NOT_EMPTY; IN_UNIV], hyp;
      ~(CARD (:I) = 0)
      ==> ~(CARD (:I) - 1 < CARD (:I) ==> 2 EXP (CARD (:I) - 1) < CARD (:I)) [second]
      proof
        0 < 2 EXP 0 [base] by REWRITE_TAC [EXP; ARITH];
        now [step]
          let n be num;
          assume n < 2 EXP n [hyp2];
          thus SUC n < 2 EXP SUC n
          proof
            n < 2 EXP n ==> SUC n < 2 * 2 EXP n [sufficient11] by ARITH_TAC;
            SUC n < 2 * 2 EXP n [sufficient10] by MATCH_MP_TAC, sufficient11, hyp2;
          qed by REWRITE_TAC [EXP; ARITH], sufficient10;
        end;
        forall n. n < 2 EXP n [sufficient9] by INDUCT_TAC, base, step;
        forall n. n < 2 EXP n [sufficient8] by POP_ASSUM (K ALL_TAC), hyp, sufficient9;
        CARD (:I) - 1 < 2 EXP (CARD (:I) - 1) [sufficient7] by SPEC_TAC (`CARD(UNIV:I->bool) - 1`, `n:num`), hyp, sufficient8;
        ~(CARD (:I) = 0) ==> CARD (:I) <= 2 EXP (CARD (:I) - 1) [sufficient6] by MATCH_MP_TAC (ARITH_RULE `a - 1 < b ==> ~(a = 0) ==> a <= b`), sufficient7;
      qed by SIMP_TAC [ARITH_RULE `~(n = 0) ==> n - 1 < n`; NOT_LT], hyp, sufficient6;
      ~(CARD (:I) - 1 < CARD (:I) ==> 2 EXP (CARD (:I) - 1) < CARD (:I)) [sufficient5] by SUBGOAL_THEN `~(CARD(UNIV:I->bool) = 0)` MP_TAC, hyp, first, second;
      ~(CARD {n | n < CARD (:I) - 1} < CARD (:I)
        ==> CARD {t | t SUBSET {n | n < CARD (:I) - 1}} < CARD (:I)) [sufficient4] by SIMP_TAC [CARD_NUMSEG_LT; CARD_POWERSET; FINITE_NUMSEG_LT], hyp, sufficient5;
      ({n | n < CARD (:I) - 1} <_c (:I)
       ==> {t | t SUBSET {n | n < CARD (:I) - 1}} <_c (:I))
      ==> false [sufficient3] by ASM_SIMP_TAC [CARD_LT_CARD; FINITE_NUMSEG_LT; FINITE_POWERSET], hyp, sufficient4;
    qed by MP_TAC
      (ISPEC `{n | n < CARD(UNIV:I->bool) - 1}` (CONJUNCT2 I_AXIOM)), hyp, sufficient3;
  end;
  ~FINITE (:I) [sufficient] by DISCH_TAC, sufficient2;
qed by REWRITE_TAC [INFINITE], sufficient;
|miz}));;

let I_PAIR_EXISTS = Miz3_inline.prove
 (`?f:I#I->I. !x y. (f x = f y) ==> (x = y)`,
  ("@binding:Model/modelset.ml:114:4:I_PAIR_EXISTS:0", {miz|exists (f :I#I->I). forall x y. (f :I#I->I) x = (f :I#I->I) y ==> x = y
proof
  (:I#I) <=_c (:I) [first]
  proof
    (:I) *_c (:I) = (:I#I) [sufficient5] by (REWRITE_TAC [EXTENSION; mul_c; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC [PAIR]);
    ((=_c) :(I#I->bool)->(I->bool)->bool) ((:I) *_c (:I)) =
    ((=_c) :(I#I->bool)->(I->bool)->bool) (:I#I) [sufficient4] by AP_TERM_TAC, sufficient5;
    (:I) *_c (:I) =_c (:I) <=> (:I#I) =_c (:I) [sufficient3] by AP_THM_TAC, sufficient4;
    (:I) *_c (:I) =_c (:I) ==> (:I#I) =_c (:I) [sufficient2] by MATCH_MP_TAC (TAUT `(a = b) ==> a ==> b`), sufficient3;
    (:I#I) =_c (:I) [sufficient] by MP_TAC (MATCH_MP CARD_SQUARE_INFINITE I_INFINITE), sufficient2;
  qed by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient;
  (:I#I) <=_c (:I)
  ==> (exists (f :I#I->I).
           forall x y. (f :I#I->I) x = (f :I#I->I) y ==> x = y) [second] by REWRITE_TAC [le_c; IN_UNIV];
qed by SUBGOAL_THEN `UNIV:I#I->bool <=_c UNIV:I->bool` MP_TAC, first, second;
|miz}));;

let I_PAIR = REWRITE_RULE[INJ_LEMMA]
 (new_specification ["I_PAIR"] I_PAIR_EXISTS);;

(* ------------------------------------------------------------------------- *)
(* It also admits injections from "bool" and "ind_model".                    *)
(* ------------------------------------------------------------------------- *)

let CARD_BOOL_LT_I = Miz3_inline.prove
 (`UNIV:bool->bool <_c UNIV:I->bool`,
  ("@binding:Model/modelset.ml:131:4:CARD_BOOL_LT_I:0", {miz|(:bool) <_c (:I)
proof
  now [sufficient2]
    assume (:I) <=_c (:bool) [hyp];
    thus false
    proof
      (:bool) = {false, true} [first] by (REWRITE_TAC [EXTENSION; IN_UNIV; IN_INSERT] THEN MESON_TAC []), hyp;
      FINITE {false, true} [second] by SIMP_TAC [FINITE_RULES];
      FINITE (:bool) [sufficient5] by SUBGOAL_THEN (parse_term "UNIV:bool->bool = {F,T}") SUBST1_TAC, hyp, first, second;
      FINITE (:I) [sufficient4] by SUBGOAL_THEN (parse_term "FINITE(UNIV:bool->bool)")
        (fun th -> ASM_MESON_TAC [th; CARD_LE_FINITE]), hyp, sufficient5;
      INFINITE (:I) ==> false [sufficient3] by REWRITE_TAC [INFINITE], sufficient4;
    qed by MP_TAC I_INFINITE, hyp, sufficient3;
  end;
  ~((:I) <=_c (:bool)) [sufficient] by DISCH_TAC, sufficient2;
qed by REWRITE_TAC [GSYM CARD_NOT_LE], sufficient;
|miz}));;

let I_BOOL_EXISTS = Miz3_inline.prove
 (`?f:bool->I. !x y. (f x = f y) ==> (x = y)`,
  ("@binding:Model/modelset.ml:141:4:I_BOOL_EXISTS:0", {miz|?(f:bool->I).
    !(x:bool) (y:bool).
        (f:bool->I) (x:bool) = (f:bool->I) (y:bool)
        ==> (x:bool) = (y:bool) [1]
proof
  (:bool) <=_c (:I)
  ==> (?(f:bool->I).
           !(x:bool) (y:bool).
               (f:bool->I) (x:bool) = (f:bool->I) (y:bool)
               ==> (x:bool) = (y:bool)) [2]
    by SIMP_TAC [lt_c; le_c; IN_UNIV];
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (MATCH_MP CARD_LT_IMP_LE CARD_BOOL_LT_I)),2;
|miz}));;

let I_BOOL = REWRITE_RULE[INJ_LEMMA]
 (new_specification ["I_BOOL"] I_BOOL_EXISTS);;

let I_IND_EXISTS = Miz3_inline.prove
 (`?f:ind_model->I. !x y. (f x = f y) ==> (x = y)`,
  ("@binding:Model/modelset.ml:149:4:I_IND_EXISTS:0", {miz|?(f:ind_model->I).
    !(x:ind_model) (y:ind_model).
        (f:ind_model->I) (x:ind_model) = (f:ind_model->I) (y:ind_model)
        ==> (x:ind_model) = (y:ind_model) [1]
proof
  (:ind_model) <_c (:I)
  ==> (?(f:ind_model->I).
           !(x:ind_model) (y:ind_model).
               (f:ind_model->I) (x:ind_model) =
               (f:ind_model->I) (y:ind_model)
               ==> (x:ind_model) = (y:ind_model)) [2]
    by SIMP_TAC [lt_c; le_c; IN_UNIV];
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (CONJUNCT1 I_AXIOM)),2;
|miz}));;

let I_IND = REWRITE_RULE[INJ_LEMMA]
 (new_specification ["I_IND"] I_IND_EXISTS);;

(* ------------------------------------------------------------------------- *)
(* And the injection from powerset of any accessible set.                    *)
(* ------------------------------------------------------------------------- *)

let I_SET_EXISTS = Miz3_inline.prove
 (`!s:I->bool.
        s <_c UNIV:I->bool
        ==> ?f:(I->bool)->I. !t u. t SUBSET s /\ u SUBSET s /\ (f t = f u)
                                   ==> (t = u)`,
  ("@binding:Model/modelset.ml:160:4:I_SET_EXISTS:0", {miz|!(s:I->bool). (s <_c (:I)
==> (exists f.
         forall t u.
             t SUBSET s /\ u SUBSET s /\ (f t :I) = f u ==> t = u))
proof
  let s be I->bool;
  {t | t SUBSET s} <_c (:I)
  ==> (exists f.
           forall t u.
               t SUBSET s /\ u SUBSET s /\ (f t :I) = f u ==> t = u) [sufficient] by (DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_LT_IMP_LE)) THEN REWRITE_TAC [le_c; IN_UNIV; IN_ELIM_THM]);
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP (CONJUNCT2 I_AXIOM))), sufficient;
|miz}));;

let I_SET = new_specification ["I_SET"]
 (REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] I_SET_EXISTS);;

(* ------------------------------------------------------------------------- *)
(* Define a type for "levels" of our set theory.                             *)
(* ------------------------------------------------------------------------- *)

let setlevel_INDUCT,setlevel_RECURSION = define_type
 "setlevel = Ur_bool
           | Ur_ind
           | Powerset setlevel
           | Cartprod setlevel setlevel";;

let setlevel_DISTINCT = (Miz3_inline.theorem "@binding:Model/modelset.ml:182:4:setlevel_DISTINCT:0" {miz|~(Ur_bool = Ur_ind) /\
(!a'. ~(Ur_bool = Powerset a')) /\
(!a0' a1'. ~(Ur_bool = Cartprod a0' a1')) /\
(!a'. ~(Ur_ind = Powerset a')) /\
(!a0' a1'. ~(Ur_ind = Cartprod a0' a1')) /\
(!a a0' a1'. ~(Powerset a = Cartprod a0' a1')) [1] by ACCEPT_TAC (distinctness "setlevel");
|miz});;
let setlevel_INJ = (Miz3_inline.theorem "@binding:Model/modelset.ml:183:4:setlevel_INJ:0" {miz|(!a a'. (Powerset a = Powerset a') = a = a') /\
(!a0 a1 a0' a1'.
     (Cartprod a0 a1 = Cartprod a0' a1') = (a0 = a0' /\ a1 = a1')) [1] by ACCEPT_TAC (injectivity "setlevel");
|miz});;

(* ------------------------------------------------------------------------- *)
(* Now define a subset of I corresponding to each.                           *)
(* ------------------------------------------------------------------------- *)

let setlevel = new_recursive_definition setlevel_RECURSION
 `(setlevel Ur_bool = IMAGE I_BOOL UNIV) /\
  (setlevel Ur_ind = IMAGE I_IND UNIV) /\
  (setlevel (Cartprod l1 l2) =
           IMAGE I_PAIR {x,y | x IN setlevel l1 /\ y IN setlevel l2}) /\
  (setlevel (Powerset l) = IMAGE (I_SET (setlevel l))
                                 {s | s SUBSET (setlevel l)})`;;

(* ------------------------------------------------------------------------- *)
(* Show they all satisfy the cardinal limits.                                *)
(* ------------------------------------------------------------------------- *)

let SETLEVEL_CARD = Miz3_inline.prove
 (`!l. setlevel l <_c UNIV:I->bool`,
  ("@binding:Model/modelset.ml:201:4:SETLEVEL_CARD:0", {miz|!l. (setlevel l <_c (:I))
proof
  IMAGE I_BOOL (:bool) <_c (:I) [branch] by (TRANS_TAC CARD_LET_TRANS `UNIV:bool->bool` THEN REWRITE_TAC [CARD_LE_IMAGE; CARD_BOOL_LT_I]);
  IMAGE I_IND (:ind_model) <_c (:I) [branch2] by (TRANS_TAC CARD_LET_TRANS `UNIV:ind_model->bool` THEN REWRITE_TAC [CARD_LE_IMAGE; I_AXIOM]);
  forall a.
      setlevel a <_c (:I)
      ==> IMAGE (I_SET (setlevel a)) {s | s SUBSET setlevel a} <_c (:I) [branch3]
  proof
    now [sufficient3]
      let l be setlevel;
      thus setlevel l <_c (:I)
      ==> IMAGE (I_SET (setlevel l)) {s | s SUBSET setlevel l} <_c (:I)
      proof
        assume setlevel l <_c (:I) [hyp];
      qed by (TRANS_TAC CARD_LET_TRANS `{s | s SUBSET (setlevel l)}` THEN ASM_SIMP_TAC [I_AXIOM; CARD_LE_IMAGE]), hyp;
    end;
  qed by X_GEN_TAC `l:setlevel`, sufficient3;
  forall a0 a1.
      setlevel a0 <_c (:I) /\ setlevel a1 <_c (:I)
      ==> IMAGE I_PAIR {x,y | x IN setlevel a0 /\ y IN setlevel a1} <_c
          (:I) [branch4]
  proof
    now [sufficient4]
      let l1 l2 be setlevel;
      thus setlevel l1 <_c (:I) /\ setlevel l2 <_c (:I)
      ==> IMAGE I_PAIR {x,y | x IN setlevel l1 /\ y IN setlevel l2} <_c (:I)
      proof
        assume setlevel l1 <_c (:I) /\ setlevel l2 <_c (:I) [hyp2];
        IMAGE I_PAIR {x,y | x IN setlevel l1 /\ y IN setlevel l2} <=_c
        setlevel l1 *_c setlevel l2 /\
        setlevel l1 *_c setlevel l2 <_c (:I) [sufficient5] by ASM_SIMP_TAC [CARD_MUL_LT_INFINITE; I_INFINITE; GSYM mul_c; CARD_LE_IMAGE], hyp2;
      qed by TRANS_TAC CARD_LET_TRANS `setlevel l1 *_c setlevel l2`, hyp2, sufficient5;
    end;
  qed by MAP_EVERY X_GEN_TAC [`l1:setlevel`; `l2:setlevel`], sufficient4;
  IMAGE I_BOOL (:bool) <_c (:I) /\
  IMAGE I_IND (:ind_model) <_c (:I) /\
  (forall a.
       setlevel a <_c (:I)
       ==> IMAGE (I_SET (setlevel a)) {s | s SUBSET setlevel a} <_c (:I)) /\
  (forall a0 a1.
       setlevel a0 <_c (:I) /\ setlevel a1 <_c (:I)
       ==> IMAGE I_PAIR {x,y | x IN setlevel a0 /\ y IN setlevel a1} <_c
           (:I)) [sufficient2] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4;
  setlevel Ur_bool <_c (:I) /\
  setlevel Ur_ind <_c (:I) /\
  (forall a. setlevel a <_c (:I) ==> setlevel (Powerset a) <_c (:I)) /\
  (forall a0 a1.
       setlevel a0 <_c (:I) /\ setlevel a1 <_c (:I)
       ==> setlevel (Cartprod a0 a1) <_c (:I)) [sufficient] by REWRITE_TAC [setlevel], sufficient2;
qed by MATCH_MP_TAC setlevel_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the injectivity of the mapping from powerset.                       *)
(* ------------------------------------------------------------------------- *)

let I_SET_SETLEVEL = Miz3_inline.prove
 (`!l s t. s SUBSET setlevel l /\ t SUBSET setlevel l /\
          (I_SET (setlevel l) s = I_SET (setlevel l) t)
          ==> (s = t)`,
  ("@binding:Model/modelset.ml:221:4:I_SET_SETLEVEL:0", {miz|forall l s t.
    s SUBSET setlevel l /\
    t SUBSET setlevel l /\
    I_SET (setlevel l) s = I_SET (setlevel l) t
    ==> s = t by MESON_TAC [SETLEVEL_CARD; I_SET];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now our universe of sets and (ur)elements.                                *)
(* ------------------------------------------------------------------------- *)

let universe = new_definition
 `universe = {(t,x) | x IN setlevel t}`;;

(* ------------------------------------------------------------------------- *)
(* Define an actual type V.                                                  *)
(*                                                                           *)
(* This satisfies a suitable number of the ZF axioms. It isn't extensional   *)
(* but we could then construct a quotient structure if desired. Anyway it's  *)
(* only empty sets that aren't. A more significant difference is that we     *)
(* have urelements and the hierarchy levels are all distinct rather than     *)
(* being cumulative.                                                         *)
(* ------------------------------------------------------------------------- *)

let v_tybij_th = Miz3_inline.prove
 (`?a. a IN universe`,
  ("@binding:Model/modelset.ml:244:4:v_tybij_th:0", {miz|exists a. a IN universe
proof
  take Ur_bool,I_BOOL true;
  exists x. I_BOOL true = I_BOOL x [sufficient] by MESON_TAC [];
qed by REWRITE_TAC
  [universe;
  IN_ELIM_THM;
  PAIR_EQ;
  CONJ_ASSOC;
  ONCE_REWRITE_RULE [CONJ_SYM] UNWIND_THM1;
  setlevel;
  IN_IMAGE;
  IN_UNIV], sufficient;
|miz}));;

let v_tybij =
  new_type_definition "V" ("mk_V","dest_V") v_tybij_th;;

let V_TYBIJ = Miz3_inline.prove
 (`!l e. e IN setlevel l <=> (dest_V(mk_V(l,e)) = (l,e))`,
  ("@binding:Model/modelset.ml:255:4:V_TYBIJ:0", {miz|forall l e. e IN setlevel l <=> dest_V (mk_V (l,e)) = l,e
proof
  forall l e. e IN setlevel l <=> l,e IN universe [sufficient] by (REWRITE_TAC [IN_ELIM_THM; universe; FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC []);
qed by REWRITE_TAC [GSYM (CONJUNCT2 v_tybij)], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Drop a level; test if something is a set.                                 *)
(* ------------------------------------------------------------------------- *)

let droplevel = new_recursive_definition setlevel_RECURSION
  `droplevel(Powerset l) = l`;;

let isasetlevel = new_recursive_definition setlevel_RECURSION
 `(isasetlevel Ur_bool = F) /\
  (isasetlevel Ur_ind = F) /\
  (isasetlevel (Cartprod l1 l2) = F) /\
  (isasetlevel (Powerset l) = T)`;;

(* ------------------------------------------------------------------------- *)
(* Define some useful inversions.                                            *)
(* ------------------------------------------------------------------------- *)

let level = new_definition
 `level x = FST(dest_V x)`;;

let element = new_definition
 `element x = SND(dest_V x)`;;

let ELEMENT_IN_LEVEL = Miz3_inline.prove
 (`!x. (element x) IN setlevel(level x)`,
  ("@binding:Model/modelset.ml:284:4:ELEMENT_IN_LEVEL:0", {miz|!x. (element x IN setlevel (level x)) by REWRITE_TAC [V_TYBIJ; v_tybij; level; element; PAIR];
|miz}));;

let SET = Miz3_inline.prove
 (`!x. mk_V(level x,element x) = x`,
 ("@binding:Model/modelset.ml:288:4:SET:0", {miz|!x. (mk_V (level x,element x) = x) by REWRITE_TAC [level; element; PAIR; v_tybij];
|miz}));;

let set = new_definition
 `set x = @s. s SUBSET (setlevel(droplevel(level x))) /\
              (I_SET (setlevel(droplevel(level x))) s = element x)`;;

let isaset = new_definition
 `isaset x <=> ?l. level x = Powerset l`;;

(* ------------------------------------------------------------------------- *)
(* Now all the critical relations.                                           *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("<:",(11,"right"));;

let inset = new_definition
 `x <: s <=> (level s = Powerset(level x)) /\ (element x) IN (set s)`;;

parse_as_infix("<=:",(12,"right"));;

let subset_def = new_definition
 `s <=: t <=> (level s = level t) /\ !x. x <: s ==> x <: t`;;

(* ------------------------------------------------------------------------- *)
(* If something has members, it's a set.                                     *)
(* ------------------------------------------------------------------------- *)

let MEMBERS_ISASET = Miz3_inline.prove
 (`!x s. x <: s ==> isaset s`,
  ("@binding:Model/modelset.ml:317:4:MEMBERS_ISASET:0", {miz|!(x:V) (s:V). (x:V) <: (s:V) ==> (isaset:V->bool) (s:V) [1]
proof
  !(x:V) (s:V).
      (level:V->setlevel) (s:V) =
      (Powerset:setlevel->setlevel) ((level:V->setlevel) (x:V)) /\
      (element:V->I) (x:V) IN (set:V->I->bool) (s:V)
      ==> (?(l:setlevel).
               (level:V->setlevel) (s:V) =
               (Powerset:setlevel->setlevel) (l:setlevel)) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [inset; isaset]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Each level is nonempty.                                                   *)
(* ------------------------------------------------------------------------- *)

let LEVEL_NONEMPTY = Miz3_inline.prove
 (`!l. ?x. x IN setlevel l`,
  ("@binding:Model/modelset.ml:325:4:LEVEL_NONEMPTY:0", {miz|forall l. exists x. x IN setlevel l
proof
  (forall a.
       (exists x. x IN setlevel a)
       ==> (exists x. x IN {s | s SUBSET setlevel a})) /\
  (forall a0 a1.
       (exists x. x IN setlevel a0) /\ (exists x. x IN setlevel a1)
       ==> (exists x. x IN {x,y | x IN setlevel a0 /\ y IN setlevel a1})) [sufficient4] by (REWRITE_TAC [EXISTS_PAIR_THM; IN_ELIM_THM] THEN MESON_TAC [EMPTY_SUBSET]);
  ~((:bool) = {}) /\
  ~((:ind_model) = {}) /\
  (forall a. ~(setlevel a = {}) ==> ~({s | s SUBSET setlevel a} = {})) /\
  (forall a0 a1.
       ~(setlevel a0 = {}) /\ ~(setlevel a1 = {})
       ==> ~({x,y | x IN setlevel a0 /\ y IN setlevel a1} = {})) [sufficient3] by REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_UNIV], sufficient4;
  ~(setlevel Ur_bool = {}) /\
  ~(setlevel Ur_ind = {}) /\
  (forall a. ~(setlevel a = {}) ==> ~(setlevel (Powerset a) = {})) /\
  (forall a0 a1.
       ~(setlevel a0 = {}) /\ ~(setlevel a1 = {})
       ==> ~(setlevel (Cartprod a0 a1) = {})) [sufficient2] by REWRITE_TAC [setlevel; IMAGE_EQ_EMPTY], sufficient3;
  forall l. ~(setlevel l = {}) [sufficient] by MATCH_MP_TAC setlevel_INDUCT, sufficient2;
qed by REWRITE_TAC [MEMBER_NOT_EMPTY], sufficient;
|miz}));;

let LEVEL_SET_EXISTS = Miz3_inline.prove
 (`!l. ?s. level s = l`,
  ("@binding:Model/modelset.ml:333:4:LEVEL_SET_EXISTS:0", {miz|forall l. exists s. level s = l
proof
  forall l. (exists x. x IN setlevel l) ==> (exists s. level s = l) [sufficient2] by (REWRITE_TAC [level] THEN MESON_TAC [FST; PAIR; V_TYBIJ]);
  (forall l. exists x. x IN setlevel l)
  ==> (forall l. exists s. level s = l) [sufficient] by MATCH_MP_TAC MONO_FORALL, sufficient2;
qed by MP_TAC LEVEL_NONEMPTY, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Empty sets (or non-sets, of course) exist at all set levels.              *)
(* ------------------------------------------------------------------------- *)

let MK_V_CLAUSES = Miz3_inline.prove
 (`e IN setlevel l
   ==> (level(mk_V(l,e)) = l) /\ (element(mk_V(l,e)) = e)`,
  ("@binding:Model/modelset.ml:342:4:MK_V_CLAUSES:0", {miz|parameter l be setlevel;
parameter e be I;
e IN setlevel l ==> level (mk_V (l,e)) = l /\ element (mk_V (l,e)) = e by REWRITE_TAC [level; element; PAIR; GSYM PAIR_EQ; V_TYBIJ];
|miz}));;

let MK_V_SET = Miz3_inline.prove
 (`s SUBSET setlevel l
   ==> (set(mk_V(Powerset l,I_SET (setlevel l) s)) = s) /\
       (level(mk_V(Powerset l,I_SET (setlevel l) s)) = Powerset l) /\
       (element(mk_V(Powerset l,I_SET (setlevel l) s)) = I_SET (setlevel l) s)`,
  ("@binding:Model/modelset.ml:347:4:MK_V_SET:0", {miz|parameter l be setlevel;
parameter s be I->bool;
s SUBSET setlevel l
==> (set) (mk_V (Powerset l,I_SET (setlevel l) s)) = s /\
    level (mk_V (Powerset l,I_SET (setlevel l) s)) = Powerset l /\
    element (mk_V (Powerset l,I_SET (setlevel l) s)) =
    I_SET (setlevel l) s
proof
  assume s SUBSET setlevel l [hyp];
  I_SET (setlevel l) s IN setlevel (Powerset l) [fact] by (REWRITE_TAC [setlevel; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp;
  (@s'.
       s' SUBSET setlevel (droplevel (Powerset l)) /\
       I_SET (setlevel (droplevel (Powerset l))) s' =
       I_SET (setlevel l) s) =
  s [second]
  proof
    forall y.
        (\s'.
             s' SUBSET setlevel l /\
             I_SET (setlevel l) s' = I_SET (setlevel l) s)
        y <=>
        y = s [sufficient3] by (REWRITE_TAC [] THEN ASM_MESON_TAC [I_SET_SETLEVEL]), hyp, fact, fact;
    (@s'.
         s' SUBSET setlevel l /\
         I_SET (setlevel l) s' = I_SET (setlevel l) s) =
    s [sufficient2] by MATCH_MP_TAC SELECT_UNIQUE, sufficient3;
  qed by ASM_SIMP_TAC [MK_V_CLAUSES; droplevel], hyp, fact, fact, sufficient2;
  (@s'.
       s' SUBSET setlevel (droplevel (Powerset l)) /\
       I_SET (setlevel (droplevel (Powerset l))) s' =
       I_SET (setlevel l) s) =
  s [sufficient] by SUBGOAL_THEN `I_SET (setlevel l) s IN setlevel(Powerset l)`
    ASSUME_TAC, hyp, fact, fact, second;
qed by exec_tactic "ASM_SIMP_TAC [MK_V_CLAUSES; set]", hyp, fact, sufficient;
|miz}));;

let EMPTY_EXISTS = Miz3_inline.prove
 (`!l. ?s. (level s = l) /\ !x. ~(x <: s)`,
  ("@binding:Model/modelset.ml:364:4:EMPTY_EXISTS:0", {miz|!l. (exists s. level s = l /\ (forall x. ~(x <: s)))
proof
  exists s. level s = Ur_bool /\ (forall x. ~(x <: s)) [branch] by MESON_TAC [LEVEL_SET_EXISTS; MEMBERS_ISASET; isaset; setlevel_DISTINCT];
  exists s. level s = Ur_ind /\ (forall x. ~(x <: s)) [branch2] by MESON_TAC [LEVEL_SET_EXISTS; MEMBERS_ISASET; isaset; setlevel_DISTINCT];
  forall a.
      (exists s. level s = a /\ (forall x. ~(x <: s)))
      ==> (exists s. level s = Powerset a /\ (forall x. ~(x <: s))) [branch3]
  proof
    now [sufficient2]
      let l be setlevel;
      thus (exists s. level s = l /\ (forall x. ~(x <: s)))
      ==> (exists s. level s = Powerset l /\ (forall x. ~(x <: s)))
      proof
        exists s. level s = Powerset l /\ (forall x. ~(x <: s)) [sufficient3]
        proof
          take mk_V (Powerset l,I_SET (setlevel l) {});
        qed by SIMP_TAC [inset; MK_V_CLAUSES; MK_V_SET; EMPTY_SUBSET; NOT_IN_EMPTY];
      qed by DISCH_THEN (K ALL_TAC), sufficient3;
    end;
  qed by X_GEN_TAC `l:setlevel`, sufficient2;
  forall a0 a1.
      (exists s. level s = a0 /\ (forall x. ~(x <: s))) /\
      (exists s. level s = a1 /\ (forall x. ~(x <: s)))
      ==> (exists s. level s = Cartprod a0 a1 /\ (forall x. ~(x <: s))) [branch4] by MESON_TAC [LEVEL_SET_EXISTS; MEMBERS_ISASET; isaset; setlevel_DISTINCT];
  (exists s. level s = Ur_bool /\ (forall x. ~(x <: s))) /\
  (exists s. level s = Ur_ind /\ (forall x. ~(x <: s))) /\
  (forall a.
       (exists s. level s = a /\ (forall x. ~(x <: s)))
       ==> (exists s. level s = Powerset a /\ (forall x. ~(x <: s)))) /\
  (forall a0 a1.
       (exists s. level s = a0 /\ (forall x. ~(x <: s))) /\
       (exists s. level s = a1 /\ (forall x. ~(x <: s)))
       ==> (exists s. level s = Cartprod a0 a1 /\ (forall x. ~(x <: s)))) [sufficient] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4;
qed by MATCH_MP_TAC setlevel_INDUCT, sufficient;
|miz}));;

let EMPTY_SET = new_specification ["emptyset"]
        (REWRITE_RULE[SKOLEM_THM] EMPTY_EXISTS);;

(* ------------------------------------------------------------------------- *)
(* Comprehension principle, with no change of levels.                        *)
(* ------------------------------------------------------------------------- *)

let COMPREHENSION_EXISTS = Miz3_inline.prove
 (`!s p. ?t. (level t = level s) /\ !x. x <: t <=> x <: s /\ p x`,
  ("@binding:Model/modelset.ml:383:4:COMPREHENSION_EXISTS:0", {miz|!s p. ?t. level t = level s /\ (!x. (x <: t) = (x <: s /\ p x)) [1]
proof
  let s be V;
  let p be V->bool;
  isaset s
  ==> (?t. level t = level s /\ (!x. (x <: t) = (x <: s /\ p x))) [2]
  proof
    assume isaset s [3];
    !l.
    level s = Powerset l
    ==> (?t. level t = level s /\ (!x. (x <: t) = (x <: s /\ p x))) [4]
    proof
      let l be setlevel;
      assume level s = Powerset l [5];
      !u.
          u SUBSET setlevel l
          ==> element s = I_SET (setlevel l) u
          ==> (?t.
                   level t = Powerset l /\
                   (!x. (x <: t) = (x <: s /\ p x))) [6]
      proof
        let u be I->bool;
        assume u SUBSET setlevel l [7];
        assume element s = I_SET (setlevel l) u [8];
        !x. x IN u /\ p (mk_V (l,x)) ==> x IN setlevel l [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SUBSET]),5,8,7;
        {i | i IN u /\ p (mk_V (l,i))} SUBSET setlevel l [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),5,8,7,9;
        {i | i IN u /\ p (mk_V (l,i))} SUBSET setlevel l
        ==> level
            (mk_V
            (Powerset l,
             I_SET (setlevel l) {i | i IN u /\ p (mk_V (l,i))})) =
            Powerset l /\
            (!x.
                 (x <:
                  mk_V
                  (Powerset l,
                   I_SET (setlevel l) {i | i IN u /\ p (mk_V (l,i))})) =
                 (x <: s /\ p x)) [11]
        proof
          assume {i | i IN u /\ p (mk_V (l,i))} SUBSET setlevel l [12];
          !x.
              (Powerset l = Powerset (level x) /\
               element x IN {i | i IN u /\ p (mk_V (l,i))}) =
              ((Powerset l = Powerset (level x) /\
                element x IN (set) s) /\
               p x) [13]
          proof
            let x be V;
            (l = level x /\ element x IN u /\ p (mk_V (l,element x))) =
            ((l = level x /\ element x IN (set) s) /\ p x) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [SET; MK_V_SET]),5,8,7,12;
            (l = level x /\
             element x IN {i | i IN u /\ p (mk_V (l,i))}) =
            ((l = level x /\ element x IN (set) s) /\ p x) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,8,7,12,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [setlevel_INJ]),5,8,7,12,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [MK_V_SET; inset]),5,8,7,12,13;
        level
        (mk_V
        (Powerset l,I_SET (setlevel l) {i | i IN u /\ p (mk_V (l,i))})) =
        Powerset l /\
        (!x.
             (x <:
              mk_V
              (Powerset l,
               I_SET (setlevel l) {i | i IN u /\ p (mk_V (l,i))})) =
             (x <: s /\ p x)) [16] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "{i | i IN u /\\ p (mk_V (l,i))} SUBSET (setlevel l)")
  ASSUME_TAC),5,8,7,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "mk_V(Powerset l,\n                   I_SET(setlevel l)\n                   {i | i IN u /\\ p(mk_V(l,i))})")),5,8,7,16;
      (?x. element s = I_SET (setlevel l) x /\ x SUBSET setlevel l)
      ==> (?t.
               level t = Powerset l /\ (!x. (x <: t) = (x <: s /\ p x))) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:I->bool") STRIP_ASSUME_TAC)),5,6;
      element s IN setlevel (level s)
      ==> (?t. level t = level s /\ (!x. (x <: t) = (x <: s /\ p x))) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [setlevel; IN_IMAGE; IN_ELIM_THM]),5,17;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "s:V") ELEMENT_IN_LEVEL)),5,18;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "l:setlevel")) (REWRITE_RULE [isaset]))),3,4;
  ~isaset s
  ==> (?t. level t = level s /\ (!x. (x <: t) = (x <: s /\ p x))) [19]
  proof
    assume ~isaset s [20];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MEMBERS_ISASET]),20;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "isaset s")),2,19;
|miz}));;

parse_as_infix("suchthat",(21,"left"));;

let SUCHTHAT = new_specification ["suchthat"]
     (REWRITE_RULE[SKOLEM_THM] COMPREHENSION_EXISTS);;

(* ------------------------------------------------------------------------- *)
(* Each setlevel exists as a set.                                            *)
(* ------------------------------------------------------------------------- *)

let SETLEVEL_EXISTS = Miz3_inline.prove
 (`!l. ?s. (level s = Powerset l) /\
           !x. x <: s <=> (level x = l) /\ element(x) IN setlevel l`,
  ("@binding:Model/modelset.ml:411:4:SETLEVEL_EXISTS:0", {miz|!l. (exists s.
    level s = Powerset l /\
    (forall x. x <: s <=> level x = l /\ element x IN setlevel l))
proof
  let l be setlevel;
  take mk_V (Powerset l,I_SET (setlevel l) (setlevel l));
qed by (SIMP_TAC [MK_V_SET; SUBSET_REFL; inset; setlevel_INJ] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conversely, set(s) belongs in the appropriate level.                      *)
(* ------------------------------------------------------------------------- *)

let SET_DECOMP = Miz3_inline.prove
 (`!s. isaset s
       ==> (set s) SUBSET (setlevel(droplevel(level s))) /\
           (I_SET (setlevel(droplevel(level s))) (set s) = element s)`,
  ("@binding:Model/modelset.ml:422:4:SET_DECOMP:0", {miz|!s. (isaset s
==> (set) s SUBSET setlevel (droplevel (level s)) /\
    I_SET (setlevel (droplevel (level s))) ((set) s) = element s)
proof
  let s be V;
  (exists l. level s = Powerset l)
  ==> (set) s SUBSET setlevel (droplevel (level s)) /\
      I_SET (setlevel (droplevel (level s))) ((set) s) = element s [sufficient]
  proof
    assume exists l. level s = Powerset l [given];
    consider l such that level s = Powerset l [given_fact] by MESON_TAC, given;
    element s IN setlevel (level s)
    ==> (exists s'.
             s' SUBSET setlevel l /\ I_SET (setlevel l) s' = element s) [sufficient5] by (ASM_REWRITE_TAC [setlevel; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC []), given_fact;
    exists s'. s' SUBSET setlevel l /\ I_SET (setlevel l) s' = element s [sufficient4] by MP_TAC (SPEC `s:V` ELEMENT_IN_LEVEL), given_fact, sufficient5;
    exists s'.
        s' SUBSET setlevel (droplevel (level s)) /\
        I_SET (setlevel (droplevel (level s))) s' = element s [sufficient3] by ASM_REWRITE_TAC [setlevel; droplevel], given_fact, sufficient4;
    (@s'.
         s' SUBSET setlevel (droplevel (level s)) /\
         I_SET (setlevel (droplevel (level s))) s' = element s) SUBSET
    setlevel (droplevel (level s)) /\
    I_SET (setlevel (droplevel (level s)))
    (@s'.
         s' SUBSET setlevel (droplevel (level s)) /\
         I_SET (setlevel (droplevel (level s))) s' = element s) =
    element s [sufficient2] by CONV_TAC SELECT_CONV, given_fact, sufficient3;
  qed by exec_tactic "REWRITE_TAC [set]", given_fact, sufficient2;
qed by REWRITE_TAC [isaset], sufficient;
|miz}));;

let SET_SUBSET_SETLEVEL = Miz3_inline.prove
 (`!s. isaset s ==> set(s) SUBSET setlevel(droplevel(level s))`,
  ("@binding:Model/modelset.ml:434:4:SET_SUBSET_SETLEVEL:0", {miz|!s. (isaset s ==> (set) s SUBSET setlevel (droplevel (level s))) by MESON_TAC [SET_DECOMP];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Power set exists.                                                         *)
(* ------------------------------------------------------------------------- *)

let POWERSET_EXISTS = Miz3_inline.prove
 (`!s. ?t. (level t = Powerset(level s)) /\ !x. x <: t <=> x <=: s`,
  ("@binding:Model/modelset.ml:442:4:POWERSET_EXISTS:0", {miz|!s. ?t. level t = Powerset (level s) /\ (!x. (x <: t) = (x <=: s)) [1]
proof
  let s be V;
  isaset s
  ==> (?t. level t = Powerset (level s) /\ (!x. (x <: t) = (x <=: s))) [2]
  proof
    assume isaset s [3];
    !l.
    level s = Powerset l
    ==> (set) s SUBSET setlevel (droplevel (level s)) /\
    element s = I_SET (setlevel (droplevel (level s))) ((set) s)
    ==> (?t. level t = Powerset (level s) /\ (!x. (x <: t) = (x <=: s))) [4]
    proof
      let l be setlevel;
      assume level s = Powerset l [5];
      element s = I_SET (setlevel l) ((set) s)
      ==> (set) s SUBSET setlevel l
      ==> (?t.
               level t = Powerset (Powerset l) /\
               (!x. (x <: t) = (x <=: s))) [6]
      proof
        assume element s = I_SET (setlevel l) ((set) s) [7];
        assume (set) s SUBSET setlevel l [8];
        !t.
            (!x.
                 (x <: t) =
                 (level x = Powerset l /\
                  element x IN setlevel (Powerset l)))
            ==> level t = Powerset (Powerset l)
            ==> (?t.
                     level t = Powerset (Powerset l) /\
                     (!x. (x <: t) = (x <=: s))) [9]
        proof
          let t be V;
          assume !x.
                     (x <: t) =
                     (level x = Powerset l /\
                      element x IN setlevel (Powerset l)) [10];
          assume level t = Powerset (Powerset l) [11];
          !u.
              level u = level t /\
              (!x.
                   (x <: u) = (x <: t /\ (\v. !x. x <: v ==> x <: s) x))
              ==> level u = Powerset (Powerset l) /\
                  (!x. (x <: u) = (x <=: s)) [12]
          proof
            let u be V;
            (!x. (x <: u) = (x <: t /\ (\v. !x. x <: v ==> x <: s) x))
            ==> level u = level t
            ==> level u = Powerset (Powerset l) /\
                (!x. (x <: u) = (x <=: s)) [13]
            proof
              assume !x.
                         (x <: u) =
                         (x <: t /\ (\v. !x. x <: v ==> x <: s) x) [14];
              assume level u = level t [15];
              !x.
                  ((level x = Powerset l /\
                    element x IN setlevel (Powerset l)) /\
                   (!x'. x' <: x ==> x' <: s)) =
                  (level x = Powerset l /\ (!x'. x' <: x ==> x' <: s)) [16]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ELEMENT_IN_LEVEL])),3,5,8,7,11,10,15,14;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [subset_def])),3,5,8,7,11,10,15,14,16;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC)),3,5,8,7,11,10,13;
          !t'.
              level t' = level t /\
              (!x.
                   (x <: t') =
                   (x <: t /\ (\v. !x. x <: v ==> x <: s) x))
              ==> level t' = Powerset (Powerset l) /\
                  (!x. (x <: t') = (x <=: s)) [17]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:V"))),3,5,8,7,11,10,12;
          (?t'.
               level t' = level t /\
               (!x.
                    (x <: t') =
                    (x <: t /\ (\v. !x. x <: v ==> x <: s) x)))
          ==> (?t.
                   level t = Powerset (Powerset l) /\
                   (!x. (x <: t) = (x <=: s))) [18]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS)),3,5,8,7,11,10,17;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "t:V"; parse_term "\\v. !x. x <: v ==> x <: s"]
     COMPREHENSION_EXISTS)),3,5,8,7,11,10,18;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_CHOOSE_THEN (parse_term "t:V") STRIP_ASSUME_TAC
  (SPEC (parse_term "Powerset l") SETLEVEL_EXISTS)),3,5,8,7,9;
      (set) s SUBSET setlevel l /\
      element s = I_SET (setlevel l) ((set) s)
      ==> (?t.
               level t = Powerset (Powerset l) /\
               (!x. (x <: t) = (x <=: s))) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [droplevel]),3,5,19;
    (?l. level s = Powerset l)
    ==> (set) s SUBSET setlevel (droplevel (level s)) /\
    element s = I_SET (setlevel (droplevel (level s))) ((set) s)
    ==> (?t. level t = Powerset (level s) /\ (!x. (x <: t) = (x <=: s))) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "l:setlevel") STRIP_ASSUME_TAC)),3,4;
    (set) s SUBSET setlevel (droplevel (level s)) /\
    element s = I_SET (setlevel (droplevel (level s))) ((set) s)
    ==> (?t. level t = Powerset (level s) /\ (!x. (x <: t) = (x <=: s))) [21]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [isaset]))),3,20;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) ((o) MP_TAC GSYM) (MATCH_MP SET_DECOMP))),3,21;
  ~isaset s
  ==> (?t. level t = Powerset (level s) /\ (!x. (x <: t) = (x <=: s))) [22]
  proof
    assume ~isaset s [23];
    !t.
    level t = Powerset (level s) /\
    (!x. (x <: t) = (level x = level s /\ element x IN setlevel (level s)))
    ==> level t = Powerset (level s) /\ (!x. (x <: t) = (x <=: s)) [24]
    proof
      let t be V;
      (!x.
           (x <: t) =
           (level x = level s /\ element x IN setlevel (level s)))
      ==> level t = Powerset (level s)
      ==> level t = Powerset (level s) /\ (!x. (x <: t) = (x <=: s)) [25]
      proof
        assume !x.
                   (x <: t) =
                   (level x = level s /\
                    element x IN setlevel (level s)) [26];
        assume level t = Powerset (level s) [27];
        !x.
            (level x = level s /\ element x IN setlevel (level s)) =
            (level x = level s /\ (!x'. x' <: x ==> x' <: s)) [28]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ELEMENT_IN_LEVEL; MEMBERS_ISASET; isaset]),23,27,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [subset_def]),23,27,26,28;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),23,25;
    !s'.
    level s' = Powerset (level s) /\
    (!x. (x <: s') = (level x = level s /\ element x IN setlevel (level s)))
    ==> level s' = Powerset (level s) /\ (!x. (x <: s') = (x <=: s)) [29]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "t:V")),23,24;
    (?s'.
    level s' = Powerset (level s) /\
    (!x. (x <: s') = (level x = level s /\ element x IN setlevel (level s))))
    ==> (?t. level t = Powerset (level s) /\ (!x. (x <: t) = (x <=: s))) [30]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),23,29;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "level s") SETLEVEL_EXISTS)),23,30;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "isaset s")),2,22;
|miz}));;

let POWERSET = new_specification ["powerset"]
     (REWRITE_RULE[SKOLEM_THM] POWERSET_EXISTS);;

(* ------------------------------------------------------------------------- *)
(* Pairing operation.                                                        *)
(* ------------------------------------------------------------------------- *)

let pair = new_definition
 `pair x y =
        mk_V(Cartprod (level x) (level y),I_PAIR(element x,element y))`;;

let PAIR_IN_LEVEL = Miz3_inline.prove
 (`!x y l m. x IN setlevel l /\ y IN setlevel m
             ==> I_PAIR(x,y) IN setlevel (Cartprod l m)`,
  ("@binding:Model/modelset.ml:472:4:PAIR_IN_LEVEL:0", {miz|!(x:I) (y:I) (l:setlevel) (m:setlevel).
    (x:I) IN (setlevel:setlevel->I->bool) (l:setlevel) /\
    (y:I) IN (setlevel:setlevel->I->bool) (m:setlevel)
    ==> (I_PAIR:I#I->I) ((x:I),(y:I)) IN
        (setlevel:setlevel->I->bool)
        ((Cartprod:setlevel->setlevel->setlevel) (l:setlevel)
        (m:setlevel)) [1]
proof
  !(x:I) (y:I) (l:setlevel) (m:setlevel).
      (x:I) IN (setlevel:setlevel->I->bool) (l:setlevel) /\
      (y:I) IN (setlevel:setlevel->I->bool) (m:setlevel)
      ==> (?(x':I#I).
               (I_PAIR:I#I->I) ((x:I),(y:I)) = (I_PAIR:I#I->I) (x':I#I) /\
               (?(x:I) (y:I).
                    ((x:I) IN (setlevel:setlevel->I->bool) (l:setlevel) /\
                     (y:I) IN (setlevel:setlevel->I->bool) (m:setlevel)) /\
                    (x':I#I) = (x:I),(y:I))) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [setlevel; IN_IMAGE; IN_ELIM_THM]),2;
|miz}));;

let DEST_MK_PAIR = Miz3_inline.prove
 (`dest_V(mk_V(Cartprod (level x) (level y),I_PAIR(element x,element y))) =
        Cartprod (level x) (level y),I_PAIR(element x,element y)`,
  ("@binding:Model/modelset.ml:477:4:DEST_MK_PAIR:0", {miz|parameter x y be V;
(dest_V:V->setlevel#I)
((mk_V:setlevel#I->V)
((Cartprod:setlevel->setlevel->setlevel) ((level:V->setlevel) (x:V))
 ((level:V->setlevel) (y:V)),
 (I_PAIR:I#I->I) ((element:V->I) (x:V),(element:V->I) (y:V)))) =
(Cartprod:setlevel->setlevel->setlevel) ((level:V->setlevel) (x:V))
((level:V->setlevel) (y:V)),
(I_PAIR:I#I->I) ((element:V->I) (x:V),(element:V->I) (y:V)) [1]
proof
  (I_PAIR:I#I->I) ((element:V->I) (x:V),(element:V->I) (y:V)) IN
  (setlevel:setlevel->I->bool)
  ((Cartprod:setlevel->setlevel->setlevel) ((level:V->setlevel) (x:V))
  ((level:V->setlevel) (y:V))) [2]
    by SIMP_TAC [PAIR_IN_LEVEL; ELEMENT_IN_LEVEL];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM V_TYBIJ]),2;
|miz}));;

let PAIR_INJ = Miz3_inline.prove
 (`!x1 y1 x2 y2. (pair x1 y1 = pair x2 y2) <=> (x1 = x2) /\ (y1 = y2)`,
  ("@binding:Model/modelset.ml:482:4:PAIR_INJ:0", {miz|forall x1 y1 x2 y2. pair x1 y1 = pair x2 y2 <=> x1 = x2 /\ y1 = y2
proof
  let x1 y1 x2 y2 be V;
  pair x1 y1 = pair x2 y2 ==> x1 = x2 /\ y1 = y2 [forward]
  proof
    (level x1 = level x2 /\ level y1 = level y2) /\
    element x1 = element x2 /\
    element y1 = element y2
    ==> x1 = x2 /\ y1 = y2 [sufficient4] by (REWRITE_TAC [level; element] THEN MESON_TAC [PAIR; CONJUNCT1 v_tybij]);
    Cartprod (level x1) (level y1),I_PAIR (element x1,element y1) =
    Cartprod (level x2) (level y2),I_PAIR (element x2,element y2)
    ==> x1 = x2 /\ y1 = y2 [sufficient3] by REWRITE_TAC [setlevel_INJ; PAIR_EQ; I_PAIR], sufficient4;
    dest_V
    (mk_V (Cartprod (level x1) (level y1),I_PAIR (element x1,element y1))) =
    dest_V
    (mk_V (Cartprod (level x2) (level y2),I_PAIR (element x2,element y2)))
    ==> x1 = x2 /\ y1 = y2 [sufficient2] by REWRITE_TAC [DEST_MK_PAIR], sufficient3;
    mk_V (Cartprod (level x1) (level y1),I_PAIR (element x1,element y1)) =
    mk_V (Cartprod (level x2) (level y2),I_PAIR (element x2,element y2))
    ==> x1 = x2 /\ y1 = y2 [sufficient] by DISCH_THEN ((o) MP_TAC (AP_TERM `dest_V`)), sufficient2;
  qed by REWRITE_TAC [pair], sufficient;
  x1 = x2 /\ y1 = y2 ==> pair x1 y1 = pair x2 y2 [backward] by SIMP_TAC [];
qed by EQ_TAC, forward, backward;
|miz}));;

let LEVEL_PAIR = Miz3_inline.prove
 (`!x y. level(pair x y) = Cartprod (level x) (level y)`,
  ("@binding:Model/modelset.ml:490:4:LEVEL_PAIR:0", {miz|forall x y. level (pair x y) = Cartprod (level x) (level y) by REWRITE_TAC
  [level;
  REWRITE_RULE [DEST_MK_PAIR] (AP_TERM `dest_V` (SPEC_ALL pair))];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Decomposition functions.                                                  *)
(* ------------------------------------------------------------------------- *)

let fst_def = new_definition
  `fst p = @x. ?y. p = pair x y`;;

let snd_def = new_definition
  `snd p = @y. ?x. p = pair x y`;;

let PAIR_CLAUSES = Miz3_inline.prove
 (`!x y. (fst(pair x y) = x) /\ (snd(pair x y) = y)`,
  ("@binding:Model/modelset.ml:505:4:PAIR_CLAUSES:0", {miz|!(x:V) (y:V).
    (fst:V->V) ((pair:V->V->V) (x:V) (y:V)) = (x:V) /\
    (snd:V->V) ((pair:V->V->V) (x:V) (y:V)) = (y:V) [1]
proof
  !(x:V) (y:V).
      (@(x':V).
           ?(y':V).
               (pair:V->V->V) (x:V) (y:V) =
               (pair:V->V->V) (x':V) (y':V)) =
      (x:V) /\
      (@(y':V).
           ?(x':V).
               (pair:V->V->V) (x:V) (y:V) =
               (pair:V->V->V) (x':V) (y':V)) =
      (y:V) [2] by MESON_TAC [PAIR_INJ];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fst_def; snd_def]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And the Cartesian product space.                                          *)
(* ------------------------------------------------------------------------- *)

let CARTESIAN_EXISTS = Miz3_inline.prove
 (`!s t. ?u. (level u =
                  Powerset(Cartprod (droplevel(level s))
                                    (droplevel(level t)))) /\
                 !z. z <: u <=> ?x y. (z = pair x y) /\ x <: s /\ y <: t`,
  ("@binding:Model/modelset.ml:513:4:CARTESIAN_EXISTS:0", {miz|!s t.
    ?u.
        level u =
        Powerset (Cartprod (droplevel (level s)) (droplevel (level t))) /\
        (!z. (z <: u) = (?x y. z = pair x y /\ x <: s /\ y <: t)) [1]
proof
  let s t be V;
  isaset s
  ==> (?u.
           level u =
           Powerset
           (Cartprod (droplevel (level s)) (droplevel (level t))) /\
           (!z. (z <: u) = (?x y. z = pair x y /\ x <: s /\ y <: t))) [2]
  proof
    assume isaset s [3];
    ?l. level s = Powerset l [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [isaset]),3;
    !l.
    level s = Powerset l
    ==> (?u.
       level u =
       Powerset (Cartprod (droplevel (level s)) (droplevel (level t))) /\
       (!z. (z <: u) = (?x y. z = pair x y /\ x <: s /\ y <: t))) [5]
    proof
      let l be setlevel;
      assume level s = Powerset l [6];
      isaset t
      ==> (?u.
               level u =
               Powerset
               (Cartprod (droplevel (level s)) (droplevel (level t))) /\
               (!z.
                    (z <: u) = (?x y. z = pair x y /\ x <: s /\ y <: t))) [7]
      proof
        assume isaset t [8];
        ?m. level t = Powerset m [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [isaset]),3,6,8;
        !m.
            level t = Powerset m
            ==> (?u.
                     level u =
                     Powerset
                     (Cartprod (droplevel (level s))
                     (droplevel (level t))) /\
                     (!z.
                          (z <: u) =
                          (?x y. z = pair x y /\ x <: s /\ y <: t))) [10]
        proof
          let m be setlevel;
          assume level t = Powerset m [11];
          !u.
              (!x.
                   (x <: u) =
                   (level x = Cartprod l m /\
                    element x IN setlevel (Cartprod l m)))
              ==> level u = Powerset (Cartprod l m)
              ==> (?u.
                       level u = Powerset (Cartprod l m) /\
                       (!z.
                            (z <: u) =
                            (?x y. z = pair x y /\ x <: s /\ y <: t))) [12]
          proof
            let u be V;
            assume !x.
                       (x <: u) =
                       (level x = Cartprod l m /\
                        element x IN setlevel (Cartprod l m)) [13];
            assume level u = Powerset (Cartprod l m) [14];
            !w.
                level w = level u /\
                (!x.
                     (x <: w) =
                     (x <: u /\
                      (\z. ?x y. z = pair x y /\ x <: s /\ y <: t) x))
                ==> level w = Powerset (Cartprod l m) /\
                    (!z.
                         (z <: w) =
                         (?x y. z = pair x y /\ x <: s /\ y <: t)) [15]
            proof
              let w be V;
              (!x.
                   (x <: w) =
                   (x <: u /\
                    (\z. ?x y. z = pair x y /\ x <: s /\ y <: t) x))
              ==> level w = level u
              ==> level w = Powerset (Cartprod l m) /\
                  (!z.
                       (z <: w) =
                       (?x y. z = pair x y /\ x <: s /\ y <: t)) [16]
              proof
                assume !x.
                           (x <: w) =
                           (x <: u /\
                            (\z.
                                 ?x y. z = pair x y /\ x <: s /\ y <: t)
                            x) [17];
                assume level w = level u [18];
                !z.
                    ((level z = Cartprod l m /\
                      element z IN setlevel (Cartprod l m)) /\
                     (?x y. z = pair x y /\ x <: s /\ y <: t)) =
                    (?x y. z = pair x y /\ x <: s /\ y <: t) [19]
                proof
                  let z be V;
                  level z = Cartprod l m
                  ==> element z IN setlevel (Cartprod l m) [20]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [ELEMENT_IN_LEVEL])),3,6,8,11,14,13,18,17;
                  !x y.
                      y <: t
                      ==> x <: s
                      ==> z = pair x y
                      ==> level z = Cartprod l m [21]
                  proof
                    let x y be V;
                    assume y <: t [22];
                    assume x <: s [23];
                    assume z = pair x y [24];
                    level x = l [25]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [inset; setlevel_INJ])),3,6,8,11,14,13,18,17,24,23,22;
                    level y = m [26]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [inset; setlevel_INJ])),3,6,8,11,14,13,18,17,24,23,22;
                    Cartprod (level x) (level y) = Cartprod l m [27]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (BINOP_TAC)),3,6,8,11,14,13,18,17,24,23,22,25,26;
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEVEL_PAIR])),3,6,8,11,14,13,18,17,24,23,22,27;
                  (?x y. z = pair x y /\ x <: s /\ y <: t)
                  ==> level z = Cartprod l m [28]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC)),3,6,8,11,14,13,18,17,21;
                  (level z = Cartprod l m
                   ==> element z IN setlevel (Cartprod l m)) /\
                  ((?x y. z = pair x y /\ x <: s /\ y <: t)
                   ==> level z = Cartprod l m) [29]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),3,6,8,11,14,13,18,17,20,28;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> b) /\\ (c ==> a) ==> ((a /\\ b) /\\ c <=> c)")))),3,6,8,11,14,13,18,17,29;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),3,6,8,11,14,13,18,17,19;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC)),3,6,8,11,14,13,16;
            !t'.
                level t' = level u /\
                (!x.
                     (x <: t') =
                     (x <: u /\
                      (\z. ?x y. z = pair x y /\ x <: s /\ y <: t) x))
                ==> level t' = Powerset (Cartprod l m) /\
                    (!z.
                         (z <: t') =
                         (?x y. z = pair x y /\ x <: s /\ y <: t)) [30]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:V"))),3,6,8,11,14,13,15;
            (?t'.
                 level t' = level u /\
                 (!x.
                      (x <: t') =
                      (x <: u /\
                       (\z. ?x y. z = pair x y /\ x <: s /\ y <: t) x)))
            ==> (?u.
                     level u = Powerset (Cartprod l m) /\
                     (!z.
                          (z <: u) =
                          (?x y. z = pair x y /\ x <: s /\ y <: t))) [31]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS)),3,6,8,11,14,13,30;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "u:V";
     parse_term "\\z. ?x y. (z = pair x y) /\\ x <: s /\\ y <: t"]
     COMPREHENSION_EXISTS)),3,6,8,11,14,13,31;
          (?s.
               level s = Powerset (Cartprod l m) /\
               (!x.
                    (x <: s) =
                    (level x = Cartprod l m /\
                     element x IN setlevel (Cartprod l m))))
          ==> (?u.
                   level u = Powerset (Cartprod l m) /\
                   (!z.
                        (z <: u) =
                        (?x y. z = pair x y /\ x <: s /\ y <: t))) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:V") STRIP_ASSUME_TAC)),3,6,8,11,12;
          (?s.
               level s = Powerset (Cartprod l m) /\
               (!x.
                    (x <: s) =
                    (level x = Cartprod l m /\
                     element x IN setlevel (Cartprod l m))))
          ==> (?u.
                   level u =
                   Powerset
                   (Cartprod (droplevel (level s))
                   (droplevel (level t))) /\
                   (!z.
                        (z <: u) =
                        (?x y. z = pair x y /\ x <: s /\ y <: t))) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [droplevel]),3,6,8,11,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "Cartprod l m") SETLEVEL_EXISTS)),3,6,8,11,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?m. (level t = Powerset m)") CHOOSE_TAC),3,6,8,9,10;
      ~isaset t
      ==> (?u.
               level u =
               Powerset
               (Cartprod (droplevel (level s)) (droplevel (level t))) /\
               (!z.
                    (z <: u) = (?x y. z = pair x y /\ x <: s /\ y <: t))) [34]
      proof
        assume ~isaset t [35];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [EMPTY_EXISTS; MEMBERS_ISASET]),3,6,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "isaset t")),3,6,7,34;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "?l. (level s = Powerset l)") CHOOSE_TAC),3,4,5;
  ~isaset s
  ==> (?u.
           level u =
           Powerset
           (Cartprod (droplevel (level s)) (droplevel (level t))) /\
           (!z. (z <: u) = (?x y. z = pair x y /\ x <: s /\ y <: t))) [36]
  proof
    assume ~isaset s [37];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [EMPTY_EXISTS; MEMBERS_ISASET]),37;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "isaset s")),2,36;
|miz}));;

let CARTPRODUCT = new_specification ["cartproduct"]
       (REWRITE_RULE[SKOLEM_THM] CARTESIAN_EXISTS);;

(* ------------------------------------------------------------------------- *)
(* Extensionality for sets at the same level.                                *)
(* ------------------------------------------------------------------------- *)

let IN_SET_ELEMENT = Miz3_inline.prove
 (`!s. isaset s /\ e IN set(s)
       ==> ?x. (e = element x) /\ (level s = Powerset(level x)) /\ x <: s`,
  ("@binding:Model/modelset.ml:547:4:IN_SET_ELEMENT:0", {miz|parameter e be I;
!s. (isaset s /\ e IN (set) s
==> (exists x. e = element x /\ level s = Powerset (level x) /\ x <: s))
proof
  let s be V;
  assume isaset s /\ e IN (set) s [hyp];
  isaset s [part] by MESON_TAC, hyp;
  e IN (set) s [part2] by MESON_TAC, hyp;
  now [sufficient]
    let l be setlevel;
    assume level s = Powerset l [hyp2];
    thus exists x. e = element x /\ level s = Powerset (level x) /\ x <: s
    proof
      take mk_V (l,e);
      e IN setlevel l [sufficient3] by ASM_MESON_TAC [SET_SUBSET_SETLEVEL; SUBSET; droplevel], part, part2, hyp2;
      e = element (mk_V (l,e)) /\
      level s = Powerset (level (mk_V (l,e))) /\
      level s = Powerset (level (mk_V (l,e))) /\
      element (mk_V (l,e)) IN (set) s [sufficient2] by SUBGOAL_THEN `e IN setlevel l`
        (fun t -> ASM_SIMP_TAC [t; MK_V_CLAUSES]), part, part2, hyp2, sufficient3;
    qed by REWRITE_TAC [inset], sufficient2;
  end;
qed by FIRST_ASSUM
  ((o) (X_CHOOSE_TAC `l:setlevel`) (REWRITE_RULE [isaset])), part, part2, sufficient;
|miz}));;

let SUBSET_ALT = Miz3_inline.prove
 (`isaset s /\ isaset t
   ==> (s <=: t <=> (level s = level t) /\ set(s) SUBSET set(t))`,
  ("@binding:Model/modelset.ml:556:4:SUBSET_ALT:0", {miz|parameter s t be V;
isaset s /\ isaset t
==> (s <=: t) = (level s = level t /\ (set) s SUBSET (set) t) [1]
proof
  level s = level t
  ==> isaset s /\ isaset t
  ==> (level s = level t /\
       (!x.
            level s = Powerset (level x) /\ element x IN (set) s
            ==> level t = Powerset (level x) /\ element x IN (set) t)) =
      (level s = level t /\ (set) s SUBSET (set) t) [2]
  proof
    assume level s = level t [3];
    isaset t
    ==> isaset s
    ==> (!x.
    level t = Powerset (level x) /\ element x IN (set) s
    ==> level t = Powerset (level x) /\ element x IN (set) t) =
    (!x. x IN (set) s ==> x IN (set) t) [4]
    proof
      assume isaset t [5];
      assume isaset s [6];
      (!x.
           level t = Powerset (level x) /\ element x IN (set) s
           ==> level t = Powerset (level x) /\ element x IN (set) t)
      ==> (!x. x IN (set) s ==> x IN (set) t) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [IN_SET_ELEMENT]),3,6,5;
      (!x. x IN (set) s ==> x IN (set) t)
      ==> (!x.
               level t = Powerset (level x) /\ element x IN (set) s
               ==> level t = Powerset (level x) /\ element x IN (set) t) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),3,6,5;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),3,6,5,7,8;
    isaset s /\ isaset t
    ==> (!x.
    level t = Powerset (level x) /\ element x IN (set) s
    ==> level t = Powerset (level x) /\ element x IN (set) t) =
    (!x. x IN (set) s ==> x IN (set) t) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SUBSET]),3,9;
  ~(level s = level t)
  ==> isaset s /\ isaset t
  ==> (level s = level t /\
       (!x.
            level s = Powerset (level x) /\ element x IN (set) s
            ==> level t = Powerset (level x) /\ element x IN (set) t)) =
      (level s = level t /\ (set) s SUBSET (set) t) [10]
  proof
    assume ~(level s = level t) [11];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SUBSET]),11;
  isaset s /\ isaset t
  ==> (level s = level t /\
       (!x.
            level s = Powerset (level x) /\ element x IN (set) s
            ==> level t = Powerset (level x) /\ element x IN (set) t)) =
      (level s = level t /\ (set) s SUBSET (set) t) [12]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "level s = level t")),2,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [subset_def; inset]),12;
|miz}));;

let SUBSET_ANTISYM_LEVEL = Miz3_inline.prove
 (`!s t. isaset s /\ isaset t /\ s <=: t /\ t <=: s ==> (s = t)`,
  ("@binding:Model/modelset.ml:564:4:SUBSET_ANTISYM_LEVEL:0", {miz|!s t. isaset s /\ isaset t /\ s <=: t /\ t <=: s ==> s = t [1]
proof
  let s t be V;
  isaset t ==> isaset s ==> s <=: t /\ t <=: s ==> s = t [2]
  proof
    assume isaset t [3];
    assume isaset s [4];
    (set) t SUBSET (set) s
    ==> level t = level s
    ==> (set) s SUBSET (set) t
    ==> level s = level t
    ==> element t = I_SET (setlevel (droplevel (level t))) ((set) t)
    ==> (set) t SUBSET setlevel (droplevel (level t))
    ==> element s = I_SET (setlevel (droplevel (level s))) ((set) s)
    ==> (set) s SUBSET setlevel (droplevel (level s))
    ==> s = t [5]
    proof
      assume (set) t SUBSET (set) s [6];
      assume level t = level s [7];
      assume (set) s SUBSET (set) t [8];
      assume level s = level t [9];
      assume element t =
             I_SET (setlevel (droplevel (level t))) ((set) t) [10];
      assume (set) t SUBSET setlevel (droplevel (level t)) [11];
      assume element s =
             I_SET (setlevel (droplevel (level s))) ((set) s) [12];
      assume (set) s SUBSET setlevel (droplevel (level s)) [13];
      element s = element t [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET_ANTISYM]),4,3,13,12,11,10,9,8,7,6;
      level s,element s = level t,element t [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (BINOP_TAC),4,3,13,12,11,10,9,8,7,6,9,14;
      mk_V (level s,element s) = mk_V (level t,element t) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,13,12,11,10,9,8,7,6,15;
      mk_V (level t,element t) = t
      ==> mk_V (level s,element s) = s
      ==> s = t [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN ((o) SUBST1_TAC SYM))),4,3,13,12,11,10,9,8,7,6,16;
      mk_V (level s,element s) = s ==> s = t [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "t:V") SET)),4,3,13,12,11,10,9,8,7,6,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "s:V") SET)),4,3,13,12,11,10,9,8,7,6,18;
    (set) s SUBSET setlevel (droplevel (level s)) /\
    element s = I_SET (setlevel (droplevel (level s))) ((set) s)
    ==> (set) t SUBSET setlevel (droplevel (level t)) /\
    element t = I_SET (setlevel (droplevel (level t))) ((set) t)
    ==> (level s = level t /\ (set) s SUBSET (set) t) /\
    level t = level s /\
    (set) t SUBSET (set) s
    ==> s = t [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,3,5;
    (level s = level t /\ (set) s SUBSET (set) t) /\
    level t = level s /\
    (set) t SUBSET (set) s
    ==> s = t [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EVERY_ASSUM ((o) ((o) MP_TAC GSYM) (MATCH_MP SET_DECOMP))),4,3,19;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [SUBSET_ALT]),4,3,20;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 2 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),2;
|miz}));;

let EXTENSIONALITY_LEVEL = Miz3_inline.prove
 (`!s t. isaset s /\ isaset t /\ (level s = level t) /\ (!x. x <: s <=> x <: t)
         ==> (s = t)`,
  ("@binding:Model/modelset.ml:575:4:EXTENSIONALITY_LEVEL:0", {miz|!s t. (isaset s /\
isaset t /\
level s = level t /\
(forall x. x <: s <=> x <: t)
==> s = t) by MESON_TAC [SUBSET_ANTISYM_LEVEL; subset_def];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And hence for any nonempty sets.                                          *)
(* ------------------------------------------------------------------------- *)

let EXTENSIONALITY_NONEMPTY = Miz3_inline.prove
 (`!s t. (?x. x <: s) /\ (?x. x <: t) /\ (!x. x <: s <=> x <: t)
         ==> (s = t)`,
  ("@binding:Model/modelset.ml:584:4:EXTENSIONALITY_NONEMPTY:0", {miz|!s t. ((exists x. x <: s) /\
(exists x. x <: t) /\
(forall x. x <: s <=> x <: t)
==> s = t)
proof
  now [sufficient]
    let x' x s t be V;
    assume x <: s [hyp];
    assume x' <: t [hyp2];
    assume forall x. x <: s <=> x <: t [hyp3];
    thus s = t
    proof
      isaset s /\
      isaset t /\
      level s = level t /\
      (forall x. x <: s <=> x <: t) [sufficient2] by ASM_MESON_TAC [MEMBERS_ISASET; inset], hyp, hyp2, hyp3;
    qed by MATCH_MP_TAC EXTENSIONALITY_LEVEL, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Union set exists. I don't need this but if might be a sanity check.       *)
(* ------------------------------------------------------------------------- *)

let UNION_EXISTS = Miz3_inline.prove
 (`!s. ?t. (level t = droplevel(level s)) /\
           !x. x <: t <=> ?u. x <: u /\ u <: s`,
  ("@binding:Model/modelset.ml:594:4:UNION_EXISTS:0", {miz|!s.
    ?t.
        level t = droplevel (level s) /\
        (!x. (x <: t) = (?u. x <: u /\ u <: s)) [1]
proof
  let s be V;
  isaset s
  ==> (?t.
           level t = droplevel (level s) /\
           (!x. (x <: t) = (?u. x <: u /\ u <: s))) [2]
  proof
    assume isaset s [3];
    !l.
    level s = Powerset l
    ==> (?t.
       level t = droplevel (level s) /\
       (!x. (x <: t) = (?u. x <: u /\ u <: s))) [4]
    proof
      let l be setlevel;
      assume level s = Powerset l [5];
      (?m. l = Powerset m)
      ==> (?t. level t = l /\ (!x. (x <: t) = (?u. x <: u /\ u <: s))) [6]
      proof
        assume ?m. l = Powerset m [7];
        !m.
            level s = Powerset (Powerset m)
            ==> (?t.
                     level t = Powerset m /\
                     (!x. (x <: t) = (?u. x <: u /\ u <: s))) [8]
        proof
          let m be setlevel;
          assume level s = Powerset (Powerset m) [9];
          !t.
              (!x. (x <: t) = (level x = m /\ element x IN setlevel m))
              ==> level t = Powerset m
              ==> (?t.
                       level t = Powerset m /\
                       (!x. (x <: t) = (?u. x <: u /\ u <: s))) [10]
          proof
            let t be V;
            assume !x.
                       (x <: t) =
                       (level x = m /\ element x IN setlevel m) [11];
            assume level t = Powerset m [12];
            !t'.
                level t' = level t /\
                (!x.
                     (x <: t') =
                     (x <: t /\ (\x. ?u. x <: u /\ u <: s) x))
                ==> level t' = Powerset m /\
                    (!x. (x <: t') = (?u. x <: u /\ u <: s)) [13]
            proof
              let t' be V;
              (!x.
                   (x <: t') = (x <: t /\ (\x. ?u. x <: u /\ u <: s) x))
              ==> level t' = level t
              ==> level t' = Powerset m /\
                  (!x. (x <: t') = (?u. x <: u /\ u <: s)) [14]
              proof
                assume !x.
                           (x <: t') =
                           (x <: t /\ (\x. ?u. x <: u /\ u <: s) x) [15];
                assume level t' = level t [16];
                !x.
                    ((level x = m /\ element x IN setlevel m) /\
                     (?u. x <: u /\ u <: s)) =
                    (?u. x <: u /\ u <: s) [17]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [inset; ELEMENT_IN_LEVEL; setlevel_INJ])),3,9,12,11,16,15;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),3,9,12,11,16,15,17;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC)),3,9,12,11,14;
            (?t'.
                 level t' = level t /\
                 (!x.
                      (x <: t') =
                      (x <: t /\ (\x. ?u. x <: u /\ u <: s) x)))
            ==> (?t.
                     level t = Powerset m /\
                     (!x. (x <: t) = (?u. x <: u /\ u <: s))) [18]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS)),3,9,12,11,13;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "t:V"; parse_term "\\x. ?u. x <: u /\\ u <: s"]
     COMPREHENSION_EXISTS)),3,9,12,11,18;
          (?s.
               level s = Powerset m /\
               (!x.
                    (x <: s) = (level x = m /\ element x IN setlevel m)))
          ==> (?t.
                   level t = Powerset m /\
                   (!x. (x <: t) = (?u. x <: u /\ u <: s))) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:V") STRIP_ASSUME_TAC)),3,9,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "m:setlevel") SETLEVEL_EXISTS)),3,9,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "m:setlevel") SUBST_ALL_TAC)),3,5,7,8;
      ~(?m. l = Powerset m)
      ==> (?t. level t = l /\ (!x. (x <: t) = (?u. x <: u /\ u <: s))) [20]
      proof
        assume ~(?m. l = Powerset m) [21];
        !s'. (!x. ~(x <: s')) ==> level s' = l ==> level s' = l [22]
        proof
          let s' be V;
          assume !x. ~(x <: s') [23];
          assume level s' = l [24];
        qed by ACCEPT_TAC,24;
        !s' x.
            (!x. ~(x <: s'))
            ==> level s' = l
            ==> (x <: s') = (?u. x <: u /\ u <: s) [25]
        proof
          let s' x be V;
          assume !x. ~(x <: s') [26];
          assume level s' = l [27];
          ~(?u.
                (level u = Powerset (level x) /\ element x IN (set) u) /\
                level s = Powerset (level u) /\
                element u IN (set) s) [28]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [setlevel_INJ]),3,5,21,27,26;
          ~(?u. x <: u /\ u <: s) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [inset]),3,5,21,27,26,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,21,27,26,29;
        !s'.
            level s' = l /\ (!x. ~(x <: s'))
            ==> level s' = l /\
                (!x. (x <: s') = (?u. x <: u /\ u <: s)) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),3,5,21,22,25;
        (?s. level s = l /\ (!x. ~(x <: s)))
        ==> (?t.
                 level t = l /\ (!x. (x <: t) = (?u. x <: u /\ u <: s))) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,5,21,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "l:setlevel") EMPTY_EXISTS)),3,5,21,31;
      ?t. level t = l /\ (!x. (x <: t) = (?u. x <: u /\ u <: s)) [32]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "?m. l = Powerset m")),3,5,6,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [droplevel]),3,5,32;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "l:setlevel")) (REWRITE_RULE [isaset]))),3,4;
  ~isaset s
  ==> (?t.
           level t = droplevel (level s) /\
           (!x. (x <: t) = (?u. x <: u /\ u <: s))) [33]
  proof
    assume ~isaset s [34];
    !s'.
    level s' = droplevel (level s) /\ (!x. ~(x <: s'))
    ==> level s' = droplevel (level s) /\
    (!x. (x <: s') = (?u. x <: u /\ u <: s)) [35]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MEMBERS_ISASET]),34;
    (?s'. level s' = droplevel (level s) /\ (!x. ~(x <: s')))
    ==> (?t.
    level t = droplevel (level s) /\
    (!x. (x <: t) = (?u. x <: u /\ u <: s))) [36]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),34,35;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "droplevel(level s)") EMPTY_EXISTS)),34,36;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "isaset s")),2,33;
|miz}));;

let SETUNION = new_specification ["setunion"]
        (REWRITE_RULE[SKOLEM_THM] UNION_EXISTS);;

(* ------------------------------------------------------------------------- *)
(* Boolean stuff.                                                            *)
(* ------------------------------------------------------------------------- *)

let true_def = new_definition
 `True = mk_V(Ur_bool,I_BOOL T)`;;

let false_def = new_definition
 `False = mk_V(Ur_bool,I_BOOL F)`;;

let boolset = new_definition
 `boolset =
     mk_V(Powerset Ur_bool,I_SET (setlevel Ur_bool) (setlevel Ur_bool))`;;

let IN_BOOL = Miz3_inline.prove
 (`!x. x <: boolset <=> (x = True) \/ (x = False)`,
  ("@binding:Model/modelset.ml:634:4:IN_BOOL:0", {miz|!x. (x <: boolset <=> x = True \/ x = False)
proof
  IMAGE I_BOOL (:bool) = {I_BOOL false, I_BOOL true} [first] by (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC [I_BOOL]);
  forall x.
      Ur_bool = level x /\ element x IN {I_BOOL false, I_BOOL true} <=>
      x = mk_V (Ur_bool,I_BOOL true) \/ x = mk_V (Ur_bool,I_BOOL false) [second]
  proof
    let x be V;
    forall b. I_BOOL b IN setlevel Ur_bool [fact] by (REWRITE_TAC [setlevel; IN_IMAGE; IN_UNIV] THEN MESON_TAC []);
    Ur_bool = level x /\
    (element x = I_BOOL false \/ element x = I_BOOL true) <=>
    mk_V (level x,element x) = mk_V (Ur_bool,I_BOOL true) \/
    mk_V (level x,element x) = mk_V (Ur_bool,I_BOOL false) [sufficient5] by ASM_MESON_TAC [V_TYBIJ; ELEMENT_IN_LEVEL; PAIR_EQ], fact;
    Ur_bool = level x /\ element x IN {I_BOOL false, I_BOOL true} <=>
    mk_V (level x,element x) = mk_V (Ur_bool,I_BOOL true) \/
    mk_V (level x,element x) = mk_V (Ur_bool,I_BOOL false) [sufficient4] by REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY], sufficient5;
  qed by GEN_REWRITE_TAC ((o) ((o) RAND_CONV BINOP_CONV) LAND_CONV) [GSYM SET], sufficient4;
  forall x.
      Ur_bool = level x /\ element x IN IMAGE I_BOOL (:bool) <=>
      x = mk_V (Ur_bool,I_BOOL true) \/ x = mk_V (Ur_bool,I_BOOL false) [sufficient3] by SUBGOAL_THEN (parse_term "IMAGE I_BOOL UNIV = {I_BOOL F,I_BOOL T}")
    SUBST1_TAC, first, second;
  forall x.
      Powerset Ur_bool = Powerset (level x) /\
      element x IN setlevel Ur_bool <=>
      x = mk_V (Ur_bool,I_BOOL true) \/ x = mk_V (Ur_bool,I_BOOL false) [sufficient2] by REWRITE_TAC [setlevel_INJ; setlevel], sufficient3;
  forall x.
      level
      (mk_V
      (Powerset Ur_bool,I_SET (setlevel Ur_bool) (setlevel Ur_bool))) =
      Powerset (level x) /\
      element x IN
      (set)
      (mk_V
      (Powerset Ur_bool,I_SET (setlevel Ur_bool) (setlevel Ur_bool))) <=>
      x = mk_V (Ur_bool,I_BOOL true) \/ x = mk_V (Ur_bool,I_BOOL false) [sufficient] by SIMP_TAC [MK_V_SET; SUBSET_REFL], sufficient2;
qed by REWRITE_TAC [inset; boolset; true_def; false_def], sufficient;
|miz}));;

let TRUE_NE_FALSE = Miz3_inline.prove
 (`~(True = False)`,
  ("@binding:Model/modelset.ml:650:4:TRUE_NE_FALSE:0", {miz|~(True = False)
proof
  forall b. I_BOOL b IN setlevel Ur_bool [fact] by (REWRITE_TAC [setlevel; IN_IMAGE; IN_UNIV] THEN MESON_TAC []);
  dest_V (mk_V (Ur_bool,I_BOOL true)) =
  dest_V (mk_V (Ur_bool,I_BOOL false))
  ==> false [sufficient2] by ASM_MESON_TAC [V_TYBIJ; I_BOOL; PAIR_EQ], fact;
  ~(mk_V (Ur_bool,I_BOOL true) = mk_V (Ur_bool,I_BOOL false)) [sufficient] by DISCH_THEN ((o) MP_TAC (AP_TERM `dest_V`)), sufficient2;
qed by REWRITE_TAC [true_def; false_def], sufficient;
|miz}));;

let BOOLEAN_EQ = Miz3_inline.prove
 (`!x y. x <: boolset /\ y <: boolset /\
         ((x = True) <=> (y = True))
         ==> (x = y)`,
  ("@binding:Model/modelset.ml:658:4:BOOLEAN_EQ:0", {miz|!x y. (x <: boolset /\ y <: boolset /\ (x = True <=> y = True) ==> x = y) by MESON_TAC [TRUE_NE_FALSE; IN_BOOL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Ind stuff.                                                                *)
(* ------------------------------------------------------------------------- *)

let indset = new_definition
 `indset = mk_V(Powerset Ur_ind,I_SET (setlevel Ur_ind) (setlevel Ur_ind))`;;

let INDSET_IND_MODEL = Miz3_inline.prove
 (`?f. (!i:ind_model. f(i) <: indset) /\ (!i j. (f i = f j) ==> (i = j))`,
  ("@binding:Model/modelset.ml:671:4:INDSET_IND_MODEL:0", {miz|exists f.
    (forall (i :ind_model). f (i :ind_model) <: indset) /\
    (forall (i :ind_model) j.
         f (i :ind_model) = f j ==> (i :ind_model) = j)
proof
  take \i. mk_V (Ur_ind,I_IND i);
  forall i. I_IND i IN setlevel Ur_ind [fact] by (REWRITE_TAC [setlevel; IN_IMAGE; IN_UNIV] THEN MESON_TAC []);
  (forall i. mk_V (Ur_ind,I_IND i) <: indset) /\
  (forall i j. mk_V (Ur_ind,I_IND i) = mk_V (Ur_ind,I_IND j) ==> i = j) [sufficient] by (ASM_SIMP_TAC [MK_V_SET; SUBSET_REFL; inset; indset; MK_V_CLAUSES] THEN ASM_MESON_TAC [V_TYBIJ; I_IND; ELEMENT_IN_LEVEL; PAIR_EQ]), fact;
qed by REWRITE_TAC [], sufficient;
|miz}));;

let INDSET_INHABITED = Miz3_inline.prove
 (`?x. x <: indset`,
  ("@binding:Model/modelset.ml:679:4:INDSET_INHABITED:0", {miz|exists x. x <: indset by MESON_TAC [INDSET_IND_MODEL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom of choice (this is trivially so in HOL anyway, but...)              *)
(* ------------------------------------------------------------------------- *)

let ch =
  let th = Miz3_inline.prove
   (`?ch. !s. (?x. x <: s) ==> ch(s) <: s`,
    ("@binding:Model/modelset.ml:688:11:__miz3_local_29626:0", {miz|exists ch. forall s. (exists x. x <: s) ==> ch s <: s by (REWRITE_TAC [GSYM SKOLEM_THM] THEN MESON_TAC []);
|miz})) in
  new_specification ["ch"] th;;

(* ------------------------------------------------------------------------- *)
(* Sanity check lemmas.                                                      *)
(* ------------------------------------------------------------------------- *)

let IN_POWERSET = Miz3_inline.prove
 (`!x s. x <: powerset s <=> x <=: s`,
  ("@binding:Model/modelset.ml:697:4:IN_POWERSET:0", {miz|!x s. (x <: powerset s <=> x <=: s) by MESON_TAC [POWERSET];
|miz}));;

let IN_CARTPRODUCT = Miz3_inline.prove
 (`!z s t. z <: cartproduct s t <=> ?x y. (z = pair x y) /\ x <: s /\ y <: t`,
  ("@binding:Model/modelset.ml:701:4:IN_CARTPRODUCT:0", {miz|!z s t. (z <: cartproduct s t <=> (exists x y. z = pair x y /\ x <: s /\ y <: t)) by MESON_TAC [CARTPRODUCT];
|miz}));;

let IN_COMPREHENSION = Miz3_inline.prove
 (`!p s x. x <: s suchthat p <=> x <: s /\ p x`,
  ("@binding:Model/modelset.ml:705:4:IN_COMPREHENSION:0", {miz|!p s x. (x <: s suchthat p <=> x <: s /\ p x) by MESON_TAC [SUCHTHAT];
|miz}));;

let CARTPRODUCT_INHABITED = Miz3_inline.prove
 (`(?x. x <: s) /\ (?y. y <: t) ==> ?z. z <: cartproduct s t`,
  ("@binding:Model/modelset.ml:709:4:CARTPRODUCT_INHABITED:0", {miz|parameter s t be V;
(exists x. x <: s) /\ (exists y. y <: t)
==> (exists z. z <: cartproduct s t) by MESON_TAC [IN_CARTPRODUCT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of function space.                                             *)
(* ------------------------------------------------------------------------- *)

let funspace = new_definition
  `funspace s t =
      powerset(cartproduct s t) suchthat
      (\u. !x. x <: s ==> ?!y. pair x y <: u)`;;

let apply_def = new_definition
  `apply f x = @y. pair x y <: f`;;

let abstract = new_definition
  `abstract s t f =
        (cartproduct s t) suchthat (\z. !x y. (pair x y = z) ==> (y = f x))`;;

let APPLY_ABSTRACT = Miz3_inline.prove
 (`!x s t. x <: s /\ f(x) <: t ==> (apply(abstract s t f) x = f(x))`,
  ("@binding:Model/modelset.ml:729:4:APPLY_ABSTRACT:0", {miz|parameter f be V->V;
!x s t. (x <: s /\ f x <: t ==> apply (abstract s t f) x = f x)
proof
  let x s t be V;
  assume x <: s /\ f x <: t [hyp];
  forall y.
      (\y.
           (exists x' y'. pair x y = pair x' y' /\ x' <: s /\ y' <: t) /\
           (forall x' y'. pair x' y' = pair x y ==> y' = f x'))
      y <=>
      y = f x [sufficient2] by (REWRITE_TAC [PAIR_INJ] THEN ASM_MESON_TAC []), hyp;
  (@y.
       (exists x' y'. pair x y = pair x' y' /\ x' <: s /\ y' <: t) /\
       (forall x' y'. pair x' y' = pair x y ==> y' = f x')) =
  f x [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [apply_def; abstract; IN_CARTPRODUCT; SUCHTHAT], sufficient;
|miz}));;

let APPLY_IN_RANSPACE = Miz3_inline.prove
 (`!f x s t. x <: s /\ f <: funspace s t ==> apply f x <: t`,
  ("@binding:Model/modelset.ml:736:4:APPLY_IN_RANSPACE:0", {miz|!f x s t. (x <: s /\ f <: funspace s t ==> apply f x <: t)
proof
  forall f x s t.
      x <: s /\
      (level f = level (cartproduct s t) /\
       (forall x.
            x <: f ==> (exists x' y. x = pair x' y /\ x' <: s /\ y <: t))) /\
      (forall x. x <: s ==> (existsunique y. pair x y <: f))
      ==> apply f x <: t [sufficient] by (REWRITE_TAC [apply_def] THEN MESON_TAC [PAIR_INJ]);
qed by REWRITE_TAC [funspace; SUCHTHAT; IN_POWERSET; IN_CARTPRODUCT; subset_def], sufficient;
|miz}));;

let ABSTRACT_IN_FUNSPACE = Miz3_inline.prove
 (`!f x s t. (!x. x <: s ==> f(x) <: t)
             ==> abstract s t f <: funspace s t`,
  ("@binding:Model/modelset.ml:741:4:ABSTRACT_IN_FUNSPACE:0", {miz|!f (x:?179146) s t. ((forall x. x <: s ==> f x <: t) ==> abstract s t f <: funspace s t)
proof
  forall f s t.
      (forall x. x <: s ==> f x <: t)
      ==> (forall x.
               x <: s
               ==> (existsunique y.
                        (exists x'.
                             x = x' /\
                             (exists y'. y = y' /\ x' <: s /\ y' <: t)) /\
                        ((exists x'. x' = x /\ (exists y'. y' = y))
                         ==> y = f x))) [sufficient2] by (REWRITE_TAC [UNWIND_THM1; EXISTS_REFL] THEN MESON_TAC []);
  forall f s t.
      (forall x. x <: s ==> f x <: t)
      ==> (forall x.
               (exists x' y. x = pair x' y /\ x' <: s /\ y <: t) /\
               (forall x' y. pair x' y = x ==> y = f x')
               ==> (exists x' y. x = pair x' y /\ x' <: s /\ y <: t)) /\
          (forall x.
               x <: s
               ==> (existsunique y.
                        (exists x' y'.
                             (x = x' /\ y = y') /\ x' <: s /\ y' <: t) /\
                        (forall x' y'. x' = x /\ y' = y ==> y' = f x'))) [sufficient] by SIMP_TAC [LEFT_FORALL_IMP_THM; GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM], sufficient2;
qed by REWRITE_TAC
  [funspace;
  abstract;
  SUCHTHAT;
  IN_POWERSET;
  IN_CARTPRODUCT;
  subset_def;
  PAIR_INJ], sufficient;
|miz}));;

let FUNSPACE_INHABITED = Miz3_inline.prove
 (`!s t. ((?x. x <: s) ==> (?y. y <: t)) ==> ?f. f <: funspace s t`,
  ("@binding:Model/modelset.ml:749:4:FUNSPACE_INHABITED:0", {miz|!s t. (((exists x. x <: s) ==> (exists y. y <: t))
==> (exists f. f <: funspace s t))
proof
  let s t be V;
  assume (exists x. x <: s) ==> (exists y. y <: t) [hyp];
  take abstract s t (\x. @y. y <: t);
  forall x. x <: s ==> (\x. @y. y <: t) x <: t [sufficient] by ASM_MESON_TAC [], hyp;
qed by MATCH_MP_TAC ABSTRACT_IN_FUNSPACE, sufficient;
|miz}));;

let ABSTRACT_EQ = Miz3_inline.prove
 (`!s t1 t2 f g.
        (?x. x <: s) /\
        (!x. x <: s ==> f(x) <: t1 /\ g(x) <: t2 /\ (f x = g x))
        ==> (abstract s t1 f = abstract s t2 g)`,
  ("@binding:Model/modelset.ml:755:4:ABSTRACT_EQ:0", {miz|!s t1 t2 f g. ((exists x. x <: s) /\
(forall x. x <: s ==> f x <: t1 /\ g x <: t2 /\ f x = g x)
==> abstract s t1 f = abstract s t2 g)
proof
  now [sufficient2]
    let x t1 s t2 be V;
    let f g be V->V;
    assume x <: s [hyp];
    assume forall x. x <: s ==> f x <: t1 /\ g x <: t2 /\ f x = g x [hyp2];
    thus cartproduct s t1 suchthat (\z. forall x y. pair x y = z ==> y = f x) =
    cartproduct s t2 suchthat (\z. forall x y. pair x y = z ==> y = g x)
    proof
      exists x.
          (exists x' y. x = pair x' y /\ x' <: s /\ y <: t1) /\
          (forall x' y. pair x' y = x ==> y = f x') [branch]
      proof
        exists x x' y.
            ~(x = pair x' y
              ==> x' <: s /\ y <: t1
              ==> ~(forall x'' y'. x'' = x' /\ y' = y ==> y' = f x'')) [sufficient7] by (SIMP_TAC [LEFT_FORALL_IMP_THM] THEN ASM_MESON_TAC []), hyp, hyp2;
        exists x x' y.
            ~(x = pair x' y
              ==> x' <: s /\ y <: t1
              ==> ~(forall x'' y'. pair x'' y' = pair x' y ==> y' = f x'')) [sufficient6] by REWRITE_TAC [PAIR_INJ], sufficient7;
        exists x x' y.
            (x = pair x' y /\ x' <: s /\ y <: t1) /\
            (forall x' y. pair x' y = x ==> y = f x') [sufficient5] by SIMP_TAC
          [TAUT `(a /\ b /\ c) /\ d <=> ~(a ==> b /\ c ==> ~d)`], hyp, hyp2, sufficient6;
      qed by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient5;
      exists x.
          (exists x' y. x = pair x' y /\ x' <: s /\ y <: t2) /\
          (forall x' y. pair x' y = x ==> y = g x') [branch2]
      proof
        exists x x' y.
            ~(x = pair x' y
              ==> x' <: s /\ y <: t2
              ==> ~(forall x'' y'. x'' = x' /\ y' = y ==> y' = g x'')) [sufficient10] by (SIMP_TAC [LEFT_FORALL_IMP_THM] THEN ASM_MESON_TAC []), hyp, hyp2;
        exists x x' y.
            ~(x = pair x' y
              ==> x' <: s /\ y <: t2
              ==> ~(forall x'' y'. pair x'' y' = pair x' y ==> y' = g x'')) [sufficient9] by REWRITE_TAC [PAIR_INJ], sufficient10;
        exists x x' y.
            (x = pair x' y /\ x' <: s /\ y <: t2) /\
            (forall x' y. pair x' y = x ==> y = g x') [sufficient8] by SIMP_TAC
          [TAUT `(a /\ b /\ c) /\ d <=> ~(a ==> b /\ c ==> ~d)`], hyp, hyp2, sufficient9;
      qed by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient8;
      forall x.
          (exists x' y. x = pair x' y /\ x' <: s /\ y <: t1) /\
          (forall x' y. pair x' y = x ==> y = f x') <=>
          (exists x' y. x = pair x' y /\ x' <: s /\ y <: t2) /\
          (forall x' y. pair x' y = x ==> y = g x') [branch3]
      proof
        now [sufficient17]
          let x' be V;
          thus (exists x'' y. x' = pair x'' y /\ (x'' <: s /\ y <: t1) /\ y = f x'') <=>
          (exists x'' y. x' = pair x'' y /\ (x'' <: s /\ y <: t2) /\ y = g x'')
          proof
            (exists x'' y. x' = pair x'' y /\ (x'' <: s /\ y <: t1) /\ y = f x'')
            ==> (exists x'' y.
                     x' = pair x'' y /\ (x'' <: s /\ y <: t2) /\ y = g x'') [forward]
            proof
              now [sufficient18]
                let x'' y be V;
                assume x' = pair x'' y [hyp3];
                assume x'' <: s [hyp4];
                assume y <: t1 [hyp5];
                assume y = f x'' [hyp6];
                thus exists x'' y. x' = pair x'' y /\ (x'' <: s /\ y <: t2) /\ y = g x'' by (ASM_REWRITE_TAC [PAIR_INJ] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
              end;
            qed by STRIP_TAC, hyp, hyp2, sufficient18;
            (exists x'' y. x' = pair x'' y /\ (x'' <: s /\ y <: t2) /\ y = g x'')
            ==> (exists x'' y.
                     x' = pair x'' y /\ (x'' <: s /\ y <: t1) /\ y = f x'') [backward]
            proof
              now [sufficient19]
                let x'' y be V;
                assume x' = pair x'' y [hyp7];
                assume x'' <: s [hyp8];
                assume y <: t2 [hyp9];
                assume y = g x'' [hyp10];
                thus exists x'' y. x' = pair x'' y /\ (x'' <: s /\ y <: t1) /\ y = f x'' by (ASM_REWRITE_TAC [PAIR_INJ] THEN ASM_MESON_TAC []), hyp, hyp2, hyp7, hyp8, hyp9, hyp10;
              end;
            qed by STRIP_TAC, hyp, hyp2, sufficient19;
          qed by EQ_TAC, forward, backward;
        end;
        forall x.
            (exists x' y. x = pair x' y /\ (x' <: s /\ y <: t1) /\ y = f x') <=>
            (exists x' y. x = pair x' y /\ (x' <: s /\ y <: t2) /\ y = g x') [sufficient16] by GEN_TAC, hyp, hyp2, sufficient17;
        forall x.
            (exists x' y.
                 ~(x = pair x' y ==> x' <: s /\ y <: t1 ==> ~(y = f x'))) <=>
            (exists x' y.
                 ~(x = pair x' y ==> x' <: s /\ y <: t2 ==> ~(y = g x'))) [sufficient15] by REWRITE_TAC [NOT_IMP], sufficient16;
        forall x.
            (exists x' y.
                 ~(x = pair x' y
                   ==> x' <: s /\ y <: t1
                   ==> ~((exists x'' y'. x'' = x' /\ y' = y) ==> y = f x'))) <=>
            (exists x' y.
                 ~(x = pair x' y
                   ==> x' <: s /\ y <: t2
                   ==> ~((exists x'' y'. x'' = x' /\ y' = y) ==> y = g x'))) [sufficient14] by REWRITE_TAC [RIGHT_EXISTS_AND_THM; EXISTS_REFL], sufficient15;
        forall x.
            (exists x' y.
                 ~(x = pair x' y
                   ==> x' <: s /\ y <: t1
                   ==> ~(forall x'' y'. x'' = x' /\ y' = y ==> y' = f x''))) <=>
            (exists x' y.
                 ~(x = pair x' y
                   ==> x' <: s /\ y <: t2
                   ==> ~(forall x'' y'. x'' = x' /\ y' = y ==> y' = g x''))) [sufficient13] by SIMP_TAC [LEFT_FORALL_IMP_THM], hyp, hyp2, sufficient14;
        forall x.
            (exists x' y.
                 ~(x = pair x' y
                   ==> x' <: s /\ y <: t1
                   ==> ~(forall x'' y'. pair x'' y' = pair x' y ==> y' = f x''))) <=>
            (exists x' y.
                 ~(x = pair x' y
                   ==> x' <: s /\ y <: t2
                   ==> ~(forall x'' y'. pair x'' y' = pair x' y ==> y' = g x''))) [sufficient12] by REWRITE_TAC [PAIR_INJ], sufficient13;
        forall x.
            (exists x' y.
                 (x = pair x' y /\ x' <: s /\ y <: t1) /\
                 (forall x' y. pair x' y = x ==> y = f x')) <=>
            (exists x' y.
                 (x = pair x' y /\ x' <: s /\ y <: t2) /\
                 (forall x' y. pair x' y = x ==> y = g x')) [sufficient11] by SIMP_TAC
          [TAUT `(a /\ b /\ c) /\ d <=> ~(a ==> b /\ c ==> ~d)`], hyp, hyp2, sufficient12;
      qed by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient11;
      (exists x.
           (exists x' y. x = pair x' y /\ x' <: s /\ y <: t1) /\
           (forall x' y. pair x' y = x ==> y = f x')) /\
      (exists x.
           (exists x' y. x = pair x' y /\ x' <: s /\ y <: t2) /\
           (forall x' y. pair x' y = x ==> y = g x')) /\
      (forall x.
           (exists x' y. x = pair x' y /\ x' <: s /\ y <: t1) /\
           (forall x' y. pair x' y = x ==> y = f x') <=>
           (exists x' y. x = pair x' y /\ x' <: s /\ y <: t2) /\
           (forall x' y. pair x' y = x ==> y = g x')) [sufficient4] by REPEAT CONJ_TAC, hyp, hyp2, branch, branch2, branch3;
      (exists x.
           x <:
           cartproduct s t1 suchthat
           (\z. forall x y. pair x y = z ==> y = f x)) /\
      (exists x.
           x <:
           cartproduct s t2 suchthat
           (\z. forall x y. pair x y = z ==> y = g x)) /\
      (forall x.
           x <:
           cartproduct s t1 suchthat
           (\z. forall x y. pair x y = z ==> y = f x) <=>
           x <:
           cartproduct s t2 suchthat
           (\z. forall x y. pair x y = z ==> y = g x)) [sufficient3] by REWRITE_TAC [SUCHTHAT; IN_CARTPRODUCT], sufficient4;
    qed by MATCH_MP_TAC EXTENSIONALITY_NONEMPTY, sufficient3;
  end;
  forall s t1 t2 f g.
      (exists x. x <: s) /\
      (forall x. x <: s ==> f x <: t1 /\ g x <: t2 /\ f x = g x)
      ==> cartproduct s t1 suchthat
          (\z. forall x y. pair x y = z ==> y = f x) =
          cartproduct s t2 suchthat
          (\z. forall x y. pair x y = z ==> y = g x) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [abstract], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Special case of treating a Boolean function as a set.                     *)
(* ------------------------------------------------------------------------- *)

let boolean = new_definition
  `boolean b = if b then True else False`;;

let holds = new_definition
  `holds s x <=> (apply s x = True)`;;

let BOOLEAN_IN_BOOLSET = Miz3_inline.prove
 (`!b. boolean b <: boolset`,
  ("@binding:Model/modelset.ml:782:4:BOOLEAN_IN_BOOLSET:0", {miz|!(b:bool). (boolean:bool->V) (b:bool) <: (boolset:V) [1]
proof
  !(b:bool). (if (b:bool) then (True:V) else (False:V)) <: (boolset:V) [2]
    by MESON_TAC [IN_BOOL];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [boolean]),2;
|miz}));;

let BOOLEAN_EQ_TRUE = Miz3_inline.prove
 (`!b. (boolean b = True) <=> b`,
  ("@binding:Model/modelset.ml:786:4:BOOLEAN_EQ_TRUE:0", {miz|!(b:bool). ((boolean:bool->V) (b:bool) = (True:V)) = (b:bool) [1]
proof
  !(b:bool).
      ((if (b:bool) then (True:V) else (False:V)) = (True:V)) =
      (b:bool) [2] by MESON_TAC [TRUE_NE_FALSE];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [boolean]),2;
|miz}));;

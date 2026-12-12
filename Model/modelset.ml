(* ========================================================================= *)
(* Set-theoretic hierarchy for modelling HOL inside itself.                  *)
(* ========================================================================= *)

let INJ_LEMMA = Miz3_inline.prove
 (`(!x y. (f x = f y) ==> (x = y)) <=> (!x y. (f x = f y) <=> (x = y))`,
  ("@binding:Model/modelset.ml:5:4:INJ_LEMMA:0", {miz|parameter f be ?176746->?176741;
(!(x:?176746) (y:?176746).
     (f:?176746->?176741) (x:?176746) =
     (f:?176746->?176741) (y:?176746)
     ==> (x:?176746) = (y:?176746)) =
(!(x:?176746) (y:?176746).
     ((f:?176746->?176741) (x:?176746) =
      (f:?176746->?176741) (y:?176746)) =
     (x:?176746) =
     (y:?176746)) [1] by MESON_TAC [];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful to have a niceish "function update" notation.                      *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("|->",(12,"right"));;

let valmod = new_definition
  `(x |-> a) (v:A->B) = \y. if y = x then a else v(y)`;;

let VALMOD = Miz3_inline.prove
 (`!v x y a. ((x |-> y) v) a = if a = x then y else v(a)`,
  ("@binding:Model/modelset.ml:18:4:VALMOD:0", {miz|!(v:?176799->?176783) (x:?176799) (y:?176783) (a:?176799).
    ((x:?176799) |-> (y:?176783)) (v:?176799->?176783) (a:?176799) =
    (if (a:?176799) = (x:?176799)
     then (y:?176783)
     else (v:?176799->?176783) (a:?176799)) [1] by REWRITE_TAC [valmod];
|miz}));;

let VALMOD_BASIC = Miz3_inline.prove
 (`!v x y. (x |-> y) v x = y`,
  ("@binding:Model/modelset.ml:22:4:VALMOD_BASIC:0", {miz|!(v:?176816->?176813) (x:?176816) (y:?176813).
    ((x:?176816) |-> (y:?176813)) (v:?176816->?176813) (x:?176816) =
    (y:?176813) [1] by REWRITE_TAC [valmod];
|miz}));;

let VALMOD_VALMOD_BASIC = Miz3_inline.prove
 (`!v a b x. (x |-> a) ((x |-> b) v) = (x |-> a) v`,
  ("@binding:Model/modelset.ml:26:4:VALMOD_VALMOD_BASIC:0", {miz|!(v:?176854->?176853) (a:?176853) (b:?176853) (x:?176854).
    ((x:?176854) |-> (a:?176853))
    (((x:?176854) |-> (b:?176853)) (v:?176854->?176853)) =
    ((x:?176854) |-> (a:?176853)) (v:?176854->?176853) [1]
proof
  !(b:?176853) (a:?176853) (x:?176854) (x':?176854) (v:?176854->?176853).
      (if (x':?176854) = (x:?176854)
       then (a:?176853)
       else if (x':?176854) = (x:?176854)
            then (b:?176853)
            else (v:?176854->?176853) (x':?176854)) =
      (if (x':?176854) = (x:?176854)
       then (a:?176853)
       else (v:?176854->?176853) (x':?176854)) [2]
  proof
    let b a be ?176853;
    let x x' be ?176854;
    let v be ?176854->?176853;
    (x':?176854) = (x:?176854)
    ==> (a:?176853) =
        (if (T:bool)
         then (a:?176853)
         else (v:?176854->?176853) (x':?176854)) [3]
    proof
      assume (x':?176854) = (x:?176854) [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~((x':?176854) = (x:?176854))
    ==> (if (F:bool)
         then (b:?176853)
         else (v:?176854->?176853) (x':?176854)) =
        (if (F:bool)
         then (a:?176853)
         else (v:?176854->?176853) (x':?176854)) [5]
    proof
      assume ~((x':?176854) = (x:?176854)) [6];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  !(v:?176854->?176853) (a:?176853) (b:?176853) (x:?176854) 
      (x':?176854).
      (if (x':?176854) = (x:?176854)
       then (a:?176853)
       else if (x':?176854) = (x:?176854)
            then (b:?176853)
            else (v:?176854->?176853) (x':?176854)) =
      (if (x':?176854) = (x:?176854)
       then (a:?176853)
       else (v:?176854->?176853) (x':?176854)) [7]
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
!(x:?176894).
    (!(v:?176894->?176893) (a:?176893).
         (P:(?176894->?176893)->bool)
         (((x:?176894) |-> (a:?176893)) (v:?176894->?176893))) =
    (!(v:?176894->?176893).
         (P:(?176894->?176893)->bool) (v:?176894->?176893)) [1] by MESON_TAC [VALMOD_REPEAT];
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
         ("@binding:Model/modelset.ml:48:4:ind_model_tybij_th:0", {miz|?(x:num).
    (x:num) IN
    (@(s:num->bool).
         ~((s:num->bool) = {}) /\
         (FINITE:(num->bool)->bool) (s:num->bool)) [1] by MESON_TAC [MEMBER_NOT_EMPTY; IN_SING; FINITE_RULES];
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
 (`?x:num. x IN UNIV`,("@binding:Model/modelset.ml:75:4:inacc_tybij_th:0", {miz|?(x:num). (x:num) IN (:num) [1] by REWRITE_TAC [IN_UNIV];
|miz}));;

let inacc_tybij =
  new_type_definition "I" ("mk_I","dest_I") inacc_tybij_th;;

let I_AXIOM = Miz3_inline.prove
 (`UNIV:ind_model->bool <_c UNIV:I->bool /\
   (!s:A->bool. s <_c UNIV:I->bool ==> {t | t SUBSET s} <_c UNIV:I->bool)`,
  ("@binding:Model/modelset.ml:81:4:I_AXIOM:0", {miz|(:ind_model) <_c (:I) /\
(!(s:A->bool).
     (s:A->bool) <_c (:I)
     ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)} <_c (:I)) [1]
proof
  (:ind_model) =
  (IMAGE:(num->ind_model)->(num->bool)->ind_model->bool)
  (mk_ind:num->ind_model)
  (@(s:num->bool).
       ~((s:num->bool) = {}) /\
       (FINITE:(num->bool)->bool) (s:num->bool)) [2]
    by MESON_TAC [EXTENSION; IN_IMAGE; IN_UNIV; ind_model_tybij];
  (FINITE:(ind_model->bool)->bool)
  ((IMAGE:(num->ind_model)->(num->bool)->ind_model->bool)
   (mk_ind:num->ind_model)
  (@(s:num->bool).
       ~((s:num->bool) = {}) /\
       (FINITE:(num->bool)->bool) (s:num->bool))) [3]
    from MESON_TAC [FINITE_IMAGE; NOT_INSERT_EMPTY; FINITE_RULES];
  (FINITE:(ind_model->bool)->bool) (:ind_model) [4] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "UNIV = IMAGE mk_ind (@s. ~(s = {}) /\\ FINITE s)")
  SUBST1_TAC),2,3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"!s. s <_c UNIV:I->bool <=> FINITE s\"),\n      (then_\n         (then_\n            (then_\n               (then_ (then_ GEN_TAC (REWRITE_TAC [FINITE_CARD_LT]))\n                  (MATCH_MP_TAC CARD_LT_CONG)) (REWRITE_TAC [CARD_EQ_REFL]))\n            (REWRITE_TAC [GSYM CARD_LE_ANTISYM; le_c; IN_UNIV]))\n         (MESON_TAC [inacc_tybij; IN_UNIV]))) in\nREWRITE_TAC [lemma; FINITE_POWERSET]"),4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* I is infinite and therefore admits an injective pairing.                  *)
(* ------------------------------------------------------------------------- *)

let I_INFINITE = Miz3_inline.prove
 (`INFINITE(UNIV:I->bool)`,
  ("@binding:Model/modelset.ml:100:4:I_INFINITE:0", {miz|(INFINITE:(I->bool)->bool) (:I) [1]
proof
  (FINITE:(I->bool)->bool) (:I) ==> (F:bool) [2]
  proof
    assume (FINITE:(I->bool)->bool) (:I) [3];
    ~((CARD:(I->bool)->num) (:I) = 0) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [CARD_EQ_0; GSYM MEMBER_NOT_EMPTY; IN_UNIV]),3;
    0 < 2 EXP 0 [5] from REWRITE_TAC [EXP; ARITH];
    !(n:num).
        (n:num) < 2 EXP (n:num)
        ==> (SUC:num->num) (n:num) < 2 EXP (SUC:num->num) (n:num) [6]
    proof
      let n be num;
      assume (n:num) < 2 EXP (n:num) [7];
      (n:num) < 2 EXP (n:num)
      ==> (SUC:num->num) (n:num) < 2 * 2 EXP (n:num) [8] from ARITH_TAC;
      (SUC:num->num) (n:num) < 2 * 2 EXP (n:num) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),7,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP; ARITH]),7,9;
    !(n:num). (n:num) < 2 EXP (n:num) [10]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),5,6;
    (CARD:(I->bool)->num) (:I) - 1 <
    2 EXP ((CARD:(I->bool)->num) (:I) - 1) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "CARD(UNIV:I->bool) - 1"), (parse_term "n:num"))),3,10;
    ~((CARD:(I->bool)->num) (:I) = 0)
    ==> (CARD:(I->bool)->num) (:I) <=
        2 EXP ((CARD:(I->bool)->num) (:I) - 1) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "a - 1 < b ==> ~(a = 0) ==> a <= b"))),3,11;
    ~((CARD:(I->bool)->num) (:I) = 0)
    ==> ~((CARD:(I->bool)->num) (:I) - 1 < (CARD:(I->bool)->num) (:I)
          ==> 2 EXP ((CARD:(I->bool)->num) (:I) - 1) <
              (CARD:(I->bool)->num) (:I)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [ARITH_RULE (parse_term "~(n = 0) ==> n - 1 < n"); NOT_LT]),3,12;
    ~((CARD:(I->bool)->num) (:I) - 1 < (CARD:(I->bool)->num) (:I)
      ==> 2 EXP ((CARD:(I->bool)->num) (:I) - 1) <
          (CARD:(I->bool)->num) (:I)) [14]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "~(CARD(UNIV:I->bool) = 0)") MP_TAC),3,4,13;
    (((~) :bool->bool)
    ((((==>) :bool->bool->bool)
     ((((<) :num->num->bool)
       ((CARD :(num->bool)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(n :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((<) :num->num->bool) (n :num))
               ((((-) :num->num->num)
                 ((CARD :(I->bool)->num) (UNIV :I->bool)))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (n :num)))))))) ((CARD :(I->bool)->num) (UNIV :I->bool))))
    ((((<) :num->num->bool)
      ((CARD :((num->bool)->bool)->num)
       ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
        (\(v :num->bool).
         (((?) :((num->bool)->bool)->bool)
          (\(t :num->bool).
           ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
              (v :num->bool))
             ((((SUBSET) :(num->bool)->(num->bool)->bool)
               (t :num->bool))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(n :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((<) :num->num->bool) (n :num))
                     ((((-) :num->num->num)
                       ((CARD :(I->bool)->num) (UNIV :I->bool)))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (n :num))))))))
            (t :num->bool))))))))
     ((CARD :(I->bool)->num) (UNIV :I->bool))))) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [CARD_NUMSEG_LT; CARD_POWERSET; FINITE_NUMSEG_LT]),3,14;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((<_c) :(num->bool)->(I->bool)->bool)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(n :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((<) :num->num->bool) (n :num))
                 ((((-) :num->num->num)
                   ((CARD :(I->bool)->num) (UNIV :I->bool)))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               (n :num))))))) (UNIV :I->bool)))
       ((((<_c) :((num->bool)->bool)->(I->bool)->bool)
         ((GSPEC :((num->bool)->bool)->(num->bool)->bool)
          (\(v :num->bool).
           (((?) :((num->bool)->bool)->bool)
            (\(t :num->bool).
             ((((SETSPEC :(num->bool)->bool->(num->bool)->bool)
                (v :num->bool))
               ((((SUBSET) :(num->bool)->(num->bool)->bool)
                 (t :num->bool))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(n :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((<) :num->num->bool) (n :num))
                       ((((-) :num->num->num)
                         ((CARD :(I->bool)->num) (UNIV :I->bool)))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))) (n :num))))))))
              (t :num->bool))))))) (UNIV :I->bool)))) (F :bool)) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [CARD_LT_CARD; FINITE_NUMSEG_LT; FINITE_POWERSET]),3,15;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPEC (parse_term "{n | n < CARD(UNIV:I->bool) - 1}") (CONJUNCT2 I_AXIOM))),3,16;
  ~(FINITE:(I->bool)->bool) (:I) [17]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INFINITE]),17;
|miz}));;

let I_PAIR_EXISTS = Miz3_inline.prove
 (`?f:I#I->I. !x y. (f x = f y) ==> (x = y)`,
  ("@binding:Model/modelset.ml:114:4:I_PAIR_EXISTS:0", {miz|?(f:I#I->I).
    !(x:I#I) (y:I#I).
        (f:I#I->I) (x:I#I) = (f:I#I->I) (y:I#I) ==> (x:I#I) = (y:I#I) [1]
proof
  !(x:I#I). ?(x':I) (y:I). (x:I#I) = (x':I),(y:I) [2]
    by MESON_TAC [PAIR];
  (:I) *_c (:I) = (:I#I) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; mul_c; IN_ELIM_THM; IN_UNIV]),2;
  ((=_c):(I#I->bool)->(I->bool)->bool) ((:I) *_c (:I)) =
  ((=_c):(I#I->bool)->(I->bool)->bool) (:I#I) [4]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),3;
  ((:I) *_c (:I) =_c (:I)) = ((:I#I) =_c (:I)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),4;
  (:I) *_c (:I) =_c (:I) ==> (:I#I) =_c (:I) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(a = b) ==> a ==> b"))),5;
  (:I#I) =_c (:I) [7]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (MATCH_MP CARD_SQUARE_INFINITE I_INFINITE)),6;
  (:I#I) <=_c (:I) [8]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CARD_EQ_IMP_LE),7;
  (:I#I) <=_c (:I)
  ==> (?(f:I#I->I).
           !(x:I#I) (y:I#I).
               (f:I#I->I) (x:I#I) = (f:I#I->I) (y:I#I)
               ==> (x:I#I) = (y:I#I)) [9]
    from REWRITE_TAC [le_c; IN_UNIV];
qed
  by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "UNIV:I#I->bool <=_c UNIV:I->bool") MP_TAC),8,9;
|miz}));;

let I_PAIR = REWRITE_RULE[INJ_LEMMA]
 (new_specification ["I_PAIR"] I_PAIR_EXISTS);;

(* ------------------------------------------------------------------------- *)
(* It also admits injections from "bool" and "ind_model".                    *)
(* ------------------------------------------------------------------------- *)

let CARD_BOOL_LT_I = Miz3_inline.prove
 (`UNIV:bool->bool <_c UNIV:I->bool`,
  ("@binding:Model/modelset.ml:131:4:CARD_BOOL_LT_I:0", {miz|(:bool) <_c (:I) [1]
proof
  (:I) <=_c (:bool) ==> (F:bool) [2]
  proof
    assume (:I) <=_c (:bool) [3];
    !(x:bool). ~(x:bool) \/ (x:bool) \/ (x:bool) IN {} [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),3;
    (:bool) = {(F:bool), (T:bool)} [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_UNIV; IN_INSERT]),3,4;
    (FINITE:(bool->bool)->bool) {(F:bool), (T:bool)} [6]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [FINITE_RULES]),3;
    (FINITE:(bool->bool)->bool) (:bool) [7]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "UNIV:bool->bool = {F,T}") SUBST1_TAC),3,5,6;
    (FINITE:(I->bool)->bool) (:I) [8] by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN (parse_term "FINITE(UNIV:bool->bool)")
  (fun th -> ASM_MESON_TAC [th; CARD_LE_FINITE])),3,7;
    (INFINITE:(I->bool)->bool) (:I) ==> (F:bool) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INFINITE]),3,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC I_INFINITE),3,9;
  ~((:I) <=_c (:bool)) [10] by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM CARD_NOT_LE]),10;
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
  ("@binding:Model/modelset.ml:160:4:I_SET_EXISTS:0", {miz|!(s:I->bool).
    (s:I->bool) <_c (:I)
    ==> (?(f:(I->bool)->I).
             !(t:I->bool) (u:I->bool).
                 (t:I->bool) SUBSET (s:I->bool) /\
                 (u:I->bool) SUBSET (s:I->bool) /\
                 (f:(I->bool)->I) (t:I->bool) =
                 (f:(I->bool)->I) (u:I->bool)
                 ==> (t:I->bool) = (u:I->bool)) [1]
proof
  let s be I->bool;
  {(t:I->bool) | (t:I->bool) SUBSET (s:I->bool)} <=_c (:I)
  ==> (?(f:(I->bool)->I).
           !(t:I->bool) (u:I->bool).
               (t:I->bool) SUBSET (s:I->bool) /\
               (u:I->bool) SUBSET (s:I->bool) /\
               (f:(I->bool)->I) (t:I->bool) =
               (f:(I->bool)->I) (u:I->bool)
               ==> (t:I->bool) = (u:I->bool)) [2]
    by REWRITE_TAC [le_c; IN_UNIV; IN_ELIM_THM];
  {(t:I->bool) | (t:I->bool) SUBSET (s:I->bool)} <_c (:I)
  ==> (?(f:(I->bool)->I).
           !(t:I->bool) (u:I->bool).
               (t:I->bool) SUBSET (s:I->bool) /\
               (u:I->bool) SUBSET (s:I->bool) /\
               (f:(I->bool)->I) (t:I->bool) =
               (f:(I->bool)->I) (u:I->bool)
               ==> (t:I->bool) = (u:I->bool)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_LT_IMP_LE))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP (CONJUNCT2 I_AXIOM)))),3;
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

let setlevel_DISTINCT = (Miz3_inline.theorem "@binding:Model/modelset.ml:182:4:setlevel_DISTINCT:0" {miz|~((Ur_bool:setlevel) = (Ur_ind:setlevel)) /\
(!(a':setlevel).
     ~((Ur_bool:setlevel) =
       (Powerset:setlevel->setlevel) (a':setlevel))) /\
(!(a0':setlevel) (a1':setlevel).
     ~((Ur_bool:setlevel) =
       (Cartprod:setlevel->setlevel->setlevel) (a0':setlevel)
       (a1':setlevel))) /\
(!(a':setlevel).
     ~((Ur_ind:setlevel) = (Powerset:setlevel->setlevel) (a':setlevel))) /\
(!(a0':setlevel) (a1':setlevel).
     ~((Ur_ind:setlevel) =
       (Cartprod:setlevel->setlevel->setlevel) (a0':setlevel)
       (a1':setlevel))) /\
(!(a:setlevel) (a0':setlevel) (a1':setlevel).
     ~((Powerset:setlevel->setlevel) (a:setlevel) =
       (Cartprod:setlevel->setlevel->setlevel) (a0':setlevel)
       (a1':setlevel))) [1] by ACCEPT_TAC (distinctness "setlevel");
|miz});;
let setlevel_INJ = (Miz3_inline.theorem "@binding:Model/modelset.ml:183:4:setlevel_INJ:0" {miz|(!(a:setlevel) (a':setlevel).
     ((Powerset:setlevel->setlevel) (a:setlevel) =
      (Powerset:setlevel->setlevel) (a':setlevel)) =
     (a:setlevel) =
     (a':setlevel)) /\
(!(a0:setlevel) (a1:setlevel) (a0':setlevel) (a1':setlevel).
     ((Cartprod:setlevel->setlevel->setlevel) (a0:setlevel)
      (a1:setlevel) =
      (Cartprod:setlevel->setlevel->setlevel) (a0':setlevel)
      (a1':setlevel)) =
     ((a0:setlevel) = (a0':setlevel) /\ (a1:setlevel) = (a1':setlevel))) [1] by ACCEPT_TAC (injectivity "setlevel");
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
  ("@binding:Model/modelset.ml:201:4:SETLEVEL_CARD:0", {miz|!(l:setlevel). (setlevel:setlevel->I->bool) (l:setlevel) <_c (:I) [1]
proof
  (IMAGE:(bool->I)->(bool->bool)->I->bool) (I_BOOL:bool->I) (:bool) <=_c
  (:bool) /\
  (:bool) <_c (:I) [2] by REWRITE_TAC [CARD_LE_IMAGE; CARD_BOOL_LT_I];
  (IMAGE:(bool->I)->(bool->bool)->I->bool) (I_BOOL:bool->I) (:bool) <_c
  (:I) [3]
    by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC CARD_LET_TRANS (parse_term "UNIV:bool->bool")),2;
  (IMAGE:(ind_model->I)->(ind_model->bool)->I->bool)
  (I_IND:ind_model->I)
  (:ind_model) <=_c
  (:ind_model) /\
  (:ind_model) <_c (:I) [4] from REWRITE_TAC [CARD_LE_IMAGE; I_AXIOM];
  (IMAGE:(ind_model->I)->(ind_model->bool)->I->bool)
  (I_IND:ind_model->I)
  (:ind_model) <_c
  (:I) [5]
    by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC CARD_LET_TRANS (parse_term "UNIV:ind_model->bool")),4;
  !(l:setlevel).
      (setlevel:setlevel->I->bool) (l:setlevel) <_c (:I)
      ==> (IMAGE:((I->bool)->I)->((I->bool)->bool)->I->bool)
          ((I_SET:(I->bool)->(I->bool)->I)
          ((setlevel:setlevel->I->bool) (l:setlevel)))
          {(s:I->bool) | (s:I->bool) SUBSET
                         (setlevel:setlevel->I->bool) (l:setlevel)} <_c
          (:I) [6]
  proof
    let l be setlevel;
    (setlevel:setlevel->I->bool) (l:setlevel) <_c (:I)
    ==> (IMAGE:((I->bool)->I)->((I->bool)->bool)->I->bool)
        ((I_SET:(I->bool)->(I->bool)->I)
        ((setlevel:setlevel->I->bool) (l:setlevel)))
        {(s:I->bool) | (s:I->bool) SUBSET
                       (setlevel:setlevel->I->bool) (l:setlevel)} <_c
        (:I) [7]
    proof
      assume (setlevel:setlevel->I->bool) (l:setlevel) <_c (:I) [8];
      ((((/\) :bool->bool->bool)
        ((((<=_c) :(I->bool)->((I->bool)->bool)->bool)
          (((IMAGE :((I->bool)->I)->((I->bool)->bool)->I->bool)
            ((I_SET :(I->bool)->(I->bool)->I)
             ((setlevel :setlevel->I->bool) (l :setlevel))))
           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
            (\(v :I->bool).
             (((?) :((I->bool)->bool)->bool)
              (\(s :I->bool).
               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                  (v :I->bool))
                 ((((SUBSET) :(I->bool)->(I->bool)->bool) (s :I->bool))
                  ((setlevel :setlevel->I->bool) (l :setlevel))))
                (s :I->bool))))))))
         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
          (\(v :I->bool).
           (((?) :((I->bool)->bool)->bool)
            (\(s :I->bool).
             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                (v :I->bool))
               ((((SUBSET) :(I->bool)->(I->bool)->bool) (s :I->bool))
                ((setlevel :setlevel->I->bool) (l :setlevel))))
              (s :I->bool))))))))
       ((((<_c) :((I->bool)->bool)->(I->bool)->bool)
         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
          (\(v :I->bool).
           (((?) :((I->bool)->bool)->bool)
            (\(s :I->bool).
             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                (v :I->bool))
               ((((SUBSET) :(I->bool)->(I->bool)->bool) (s :I->bool))
                ((setlevel :setlevel->I->bool) (l :setlevel))))
              (s :I->bool))))))) (UNIV :I->bool))) [9]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [I_AXIOM; CARD_LE_IMAGE]),8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (TRANS_TAC CARD_LET_TRANS (parse_term "{s | s SUBSET (setlevel l)}")),8,9;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),7;
  !(a:setlevel).
      (setlevel:setlevel->I->bool) (a:setlevel) <_c (:I)
      ==> (IMAGE:((I->bool)->I)->((I->bool)->bool)->I->bool)
          ((I_SET:(I->bool)->(I->bool)->I)
          ((setlevel:setlevel->I->bool) (a:setlevel)))
          {(s:I->bool) | (s:I->bool) SUBSET
                         (setlevel:setlevel->I->bool) (a:setlevel)} <_c
          (:I) [10]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "l:setlevel")),6;
  !(l1:setlevel) (l2:setlevel).
      (setlevel:setlevel->I->bool) (l1:setlevel) <_c (:I) /\
      (setlevel:setlevel->I->bool) (l2:setlevel) <_c (:I)
      ==> (IMAGE:(I#I->I)->(I#I->bool)->I->bool) (I_PAIR:I#I->I)
          {(x:I),(y:I) | (x:I) IN
                         (setlevel:setlevel->I->bool) (l1:setlevel) /\
                         (y:I) IN
                         (setlevel:setlevel->I->bool) (l2:setlevel)} <_c
          (:I) [11]
  proof
    let l1 l2 be setlevel;
    (setlevel:setlevel->I->bool) (l2:setlevel) <_c (:I)
    ==> (setlevel:setlevel->I->bool) (l1:setlevel) <_c (:I)
    ==> (IMAGE:(I#I->I)->(I#I->bool)->I->bool) (I_PAIR:I#I->I)
        {(x:I),(y:I) | (x:I) IN
                       (setlevel:setlevel->I->bool) (l1:setlevel) /\
                       (y:I) IN
                       (setlevel:setlevel->I->bool) (l2:setlevel)} <_c
        (:I) [12]
    proof
      assume (setlevel:setlevel->I->bool) (l2:setlevel) <_c (:I) [13];
      assume (setlevel:setlevel->I->bool) (l1:setlevel) <_c (:I) [14];
      (IMAGE:(I#I->I)->(I#I->bool)->I->bool) (I_PAIR:I#I->I)
      {(x:I),(y:I) | (x:I) IN
                     (setlevel:setlevel->I->bool) (l1:setlevel) /\
                     (y:I) IN
                     (setlevel:setlevel->I->bool) (l2:setlevel)} <=_c
      (setlevel:setlevel->I->bool) (l1:setlevel) *_c
      (setlevel:setlevel->I->bool) (l2:setlevel) /\
      (setlevel:setlevel->I->bool) (l1:setlevel) *_c
      (setlevel:setlevel->I->bool) (l2:setlevel) <_c
      (:I) [15]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [CARD_MUL_LT_INFINITE; I_INFINITE; GSYM mul_c; CARD_LE_IMAGE]),14,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC CARD_LET_TRANS (parse_term "setlevel l1 *_c setlevel l2")),14,13,15;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),12;
  !(a0:setlevel) (a1:setlevel).
      (setlevel:setlevel->I->bool) (a0:setlevel) <_c (:I) /\
      (setlevel:setlevel->I->bool) (a1:setlevel) <_c (:I)
      ==> (IMAGE:(I#I->I)->(I#I->bool)->I->bool) (I_PAIR:I#I->I)
          {(x:I),(y:I) | (x:I) IN
                         (setlevel:setlevel->I->bool) (a0:setlevel) /\
                         (y:I) IN
                         (setlevel:setlevel->I->bool) (a1:setlevel)} <_c
          (:I) [16]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "l1:setlevel"; parse_term "l2:setlevel"]),11;
  (IMAGE:(bool->I)->(bool->bool)->I->bool) (I_BOOL:bool->I) (:bool) <_c
  (:I) /\
  (IMAGE:(ind_model->I)->(ind_model->bool)->I->bool)
  (I_IND:ind_model->I)
  (:ind_model) <_c
  (:I) /\
  (!(a:setlevel).
       (setlevel:setlevel->I->bool) (a:setlevel) <_c (:I)
       ==> (IMAGE:((I->bool)->I)->((I->bool)->bool)->I->bool)
           ((I_SET:(I->bool)->(I->bool)->I)
           ((setlevel:setlevel->I->bool) (a:setlevel)))
           {(s:I->bool) | (s:I->bool) SUBSET
                          (setlevel:setlevel->I->bool) (a:setlevel)} <_c
           (:I)) /\
  (!(a0:setlevel) (a1:setlevel).
       (setlevel:setlevel->I->bool) (a0:setlevel) <_c (:I) /\
       (setlevel:setlevel->I->bool) (a1:setlevel) <_c (:I)
       ==> (IMAGE:(I#I->I)->(I#I->bool)->I->bool) (I_PAIR:I#I->I)
           {(x:I),(y:I) | (x:I) IN
                          (setlevel:setlevel->I->bool) (a0:setlevel) /\
                          (y:I) IN
                          (setlevel:setlevel->I->bool) (a1:setlevel)} <_c
           (:I)) [17]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),3,5,10,16;
  (setlevel:setlevel->I->bool) (Ur_bool:setlevel) <_c (:I) /\
  (setlevel:setlevel->I->bool) (Ur_ind:setlevel) <_c (:I) /\
  (!(a:setlevel).
       (setlevel:setlevel->I->bool) (a:setlevel) <_c (:I)
       ==> (setlevel:setlevel->I->bool)
           ((Powerset:setlevel->setlevel) (a:setlevel)) <_c
           (:I)) /\
  (!(a0:setlevel) (a1:setlevel).
       (setlevel:setlevel->I->bool) (a0:setlevel) <_c (:I) /\
       (setlevel:setlevel->I->bool) (a1:setlevel) <_c (:I)
       ==> (setlevel:setlevel->I->bool)
           ((Cartprod:setlevel->setlevel->setlevel) (a0:setlevel)
           (a1:setlevel)) <_c
           (:I)) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [setlevel]),17;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC setlevel_INDUCT),18;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the injectivity of the mapping from powerset.                       *)
(* ------------------------------------------------------------------------- *)

let I_SET_SETLEVEL = Miz3_inline.prove
 (`!l s t. s SUBSET setlevel l /\ t SUBSET setlevel l /\
          (I_SET (setlevel l) s = I_SET (setlevel l) t)
          ==> (s = t)`,
  ("@binding:Model/modelset.ml:221:4:I_SET_SETLEVEL:0", {miz|!(l:setlevel) (s:I->bool) (t:I->bool).
    (s:I->bool) SUBSET (setlevel:setlevel->I->bool) (l:setlevel) /\
    (t:I->bool) SUBSET (setlevel:setlevel->I->bool) (l:setlevel) /\
    (I_SET:(I->bool)->(I->bool)->I)
    ((setlevel:setlevel->I->bool) (l:setlevel))
    (s:I->bool) =
    (I_SET:(I->bool)->(I->bool)->I)
    ((setlevel:setlevel->I->bool) (l:setlevel))
    (t:I->bool)
    ==> (s:I->bool) = (t:I->bool) [1] by MESON_TAC [SETLEVEL_CARD; I_SET];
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
  ("@binding:Model/modelset.ml:244:4:v_tybij_th:0", {miz|?(a:setlevel#I). (a:setlevel#I) IN (universe:setlevel#I->bool) [1]
proof
  ?(x:bool). (I_BOOL:bool->I) (T:bool) = (I_BOOL:bool->I) (x:bool) [2]
    by MESON_TAC [];
  (Ur_bool:setlevel),(I_BOOL:bool->I) (T:bool) IN
  (universe:setlevel#I->bool) [3] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [universe;
  IN_ELIM_THM;
  PAIR_EQ;
  CONJ_ASSOC;
  ONCE_REWRITE_RULE [CONJ_SYM] UNWIND_THM1;
  setlevel;
  IN_IMAGE;
  IN_UNIV]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Ur_bool,I_BOOL T")),3;
|miz}));;

let v_tybij =
  new_type_definition "V" ("mk_V","dest_V") v_tybij_th;;

let V_TYBIJ = Miz3_inline.prove
 (`!l e. e IN setlevel l <=> (dest_V(mk_V(l,e)) = (l,e))`,
  ("@binding:Model/modelset.ml:255:4:V_TYBIJ:0", {miz|!(l:setlevel) (e:I).
    ((e:I) IN (setlevel:setlevel->I->bool) (l:setlevel)) =
    (dest_V:V->setlevel#I) ((mk_V:setlevel#I->V) ((l:setlevel),(e:I))) =
    (l:setlevel),(e:I) [1]
proof
  !(l:setlevel) (e:I).
      ((e:I) IN (setlevel:setlevel->I->bool) (l:setlevel)) =
      (?(t:setlevel) (x:I).
           (x:I) IN (setlevel:setlevel->I->bool) (t:setlevel) /\
           (l:setlevel) = (t:setlevel) /\
           (e:I) = (x:I)) [2] by MESON_TAC [];
  !(l:setlevel) (e:I).
      ((e:I) IN (setlevel:setlevel->I->bool) (l:setlevel)) =
      ((l:setlevel),(e:I) IN (universe:setlevel#I->bool)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; universe; FORALL_PAIR_THM; PAIR_EQ]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM (CONJUNCT2 v_tybij)]),3;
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
  ("@binding:Model/modelset.ml:284:4:ELEMENT_IN_LEVEL:0", {miz|!(x:V).
    (element:V->I) (x:V) IN
    (setlevel:setlevel->I->bool) ((level:V->setlevel) (x:V)) [1] by REWRITE_TAC [V_TYBIJ; v_tybij; level; element; PAIR];
|miz}));;

let SET = Miz3_inline.prove
 (`!x. mk_V(level x,element x) = x`,
 ("@binding:Model/modelset.ml:288:4:SET:0", {miz|!(x:V).
    (mk_V:setlevel#I->V)
    ((level:V->setlevel) (x:V),(element:V->I) (x:V)) =
    (x:V) [1] by REWRITE_TAC [level; element; PAIR; v_tybij];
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
  ("@binding:Model/modelset.ml:325:4:LEVEL_NONEMPTY:0", {miz|!(l:setlevel).
    ?(x:I). (x:I) IN (setlevel:setlevel->I->bool) (l:setlevel) [1]
proof
  (!(a:setlevel).
       (?(x:I). (x:I) IN (setlevel:setlevel->I->bool) (a:setlevel))
       ==> (?(x:I->bool).
                (x:I->bool) SUBSET
                (setlevel:setlevel->I->bool) (a:setlevel))) /\
  (!(a0:setlevel) (a1:setlevel).
       (?(x:I). (x:I) IN (setlevel:setlevel->I->bool) (a0:setlevel)) /\
       (?(x:I). (x:I) IN (setlevel:setlevel->I->bool) (a1:setlevel))
       ==> (?(p1:I) (p2:I) (x:I) (y:I).
                ((x:I) IN (setlevel:setlevel->I->bool) (a0:setlevel) /\
                 (y:I) IN (setlevel:setlevel->I->bool) (a1:setlevel)) /\
                (p1:I),(p2:I) = (x:I),(y:I))) [2]
    by MESON_TAC [EMPTY_SUBSET];
  (!(a:setlevel).
       (?(x:I). (x:I) IN (setlevel:setlevel->I->bool) (a:setlevel))
       ==> (?(x:I->bool).
                (x:I->bool) IN
                {(s:I->bool) | (s:I->bool) SUBSET
                               (setlevel:setlevel->I->bool)
                               (a:setlevel)})) /\
  (!(a0:setlevel) (a1:setlevel).
       (?(x:I). (x:I) IN (setlevel:setlevel->I->bool) (a0:setlevel)) /\
       (?(x:I). (x:I) IN (setlevel:setlevel->I->bool) (a1:setlevel))
       ==> (?(x:I#I).
                (x:I#I) IN
                {(x:I),(y:I) | (x:I) IN
                               (setlevel:setlevel->I->bool)
                               (a0:setlevel) /\
                               (y:I) IN
                               (setlevel:setlevel->I->bool)
                               (a1:setlevel)})) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_PAIR_THM; IN_ELIM_THM]),2;
  ~((:bool) = {}) /\
  ~((:ind_model) = {}) /\
  (!(a:setlevel).
       ~((setlevel:setlevel->I->bool) (a:setlevel) = {})
       ==> ~({(s:I->bool) | (s:I->bool) SUBSET
                            (setlevel:setlevel->I->bool) (a:setlevel)} =
             {})) /\
  (!(a0:setlevel) (a1:setlevel).
       ~((setlevel:setlevel->I->bool) (a0:setlevel) = {}) /\
       ~((setlevel:setlevel->I->bool) (a1:setlevel) = {})
       ==> ~({(x:I),(y:I) | (x:I) IN
                            (setlevel:setlevel->I->bool) (a0:setlevel) /\
                            (y:I) IN
                            (setlevel:setlevel->I->bool) (a1:setlevel)} =
             {})) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_UNIV]),3;
  ~((setlevel:setlevel->I->bool) (Ur_bool:setlevel) = {}) /\
  ~((setlevel:setlevel->I->bool) (Ur_ind:setlevel) = {}) /\
  (!(a:setlevel).
       ~((setlevel:setlevel->I->bool) (a:setlevel) = {})
       ==> ~((setlevel:setlevel->I->bool)
             ((Powerset:setlevel->setlevel) (a:setlevel)) =
             {})) /\
  (!(a0:setlevel) (a1:setlevel).
       ~((setlevel:setlevel->I->bool) (a0:setlevel) = {}) /\
       ~((setlevel:setlevel->I->bool) (a1:setlevel) = {})
       ==> ~((setlevel:setlevel->I->bool)
             ((Cartprod:setlevel->setlevel->setlevel) (a0:setlevel)
             (a1:setlevel)) =
             {})) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [setlevel; IMAGE_EQ_EMPTY]),4;
  !(l:setlevel). ~((setlevel:setlevel->I->bool) (l:setlevel) = {}) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC setlevel_INDUCT),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEMBER_NOT_EMPTY]),6;
|miz}));;

let LEVEL_SET_EXISTS = Miz3_inline.prove
 (`!l. ?s. level s = l`,
  ("@binding:Model/modelset.ml:333:4:LEVEL_SET_EXISTS:0", {miz|!(l:setlevel). ?(s:V). (level:V->setlevel) (s:V) = (l:setlevel) [1]
proof
  !(l:setlevel).
      (?(x:I). (x:I) IN (setlevel:setlevel->I->bool) (l:setlevel))
      ==> (?(s:V).
               (FST:setlevel#I->setlevel)
               ((dest_V:V->setlevel#I) (s:V)) =
               (l:setlevel)) [2] by MESON_TAC [FST; PAIR; V_TYBIJ];
  !(l:setlevel).
      (?(x:I). (x:I) IN (setlevel:setlevel->I->bool) (l:setlevel))
      ==> (?(s:V). (level:V->setlevel) (s:V) = (l:setlevel)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [level]),2;
  (!(l:setlevel).
       ?(x:I). (x:I) IN (setlevel:setlevel->I->bool) (l:setlevel))
  ==> (!(l:setlevel). ?(s:V). (level:V->setlevel) (s:V) = (l:setlevel)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_FORALL),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC LEVEL_NONEMPTY),4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Empty sets (or non-sets, of course) exist at all set levels.              *)
(* ------------------------------------------------------------------------- *)

let MK_V_CLAUSES = Miz3_inline.prove
 (`e IN setlevel l
   ==> (level(mk_V(l,e)) = l) /\ (element(mk_V(l,e)) = e)`,
  ("@binding:Model/modelset.ml:342:4:MK_V_CLAUSES:0", {miz|parameter l be setlevel;
parameter e be I;
(e:I) IN (setlevel:setlevel->I->bool) (l:setlevel)
==> (level:V->setlevel) ((mk_V:setlevel#I->V) ((l:setlevel),(e:I))) =
    (l:setlevel) /\
    (element:V->I) ((mk_V:setlevel#I->V) ((l:setlevel),(e:I))) = (e:I) [1] by REWRITE_TAC [level; element; PAIR; GSYM PAIR_EQ; V_TYBIJ];
|miz}));;

let MK_V_SET = Miz3_inline.prove
 (`s SUBSET setlevel l
   ==> (set(mk_V(Powerset l,I_SET (setlevel l) s)) = s) /\
       (level(mk_V(Powerset l,I_SET (setlevel l) s)) = Powerset l) /\
       (element(mk_V(Powerset l,I_SET (setlevel l) s)) = I_SET (setlevel l) s)`,
  ("@binding:Model/modelset.ml:347:4:MK_V_SET:0", {miz|parameter l be setlevel;
parameter s be I->bool;
(s:I->bool) SUBSET (setlevel:setlevel->I->bool) (l:setlevel)
==> (set:V->I->bool)
    ((mk_V:setlevel#I->V)
    ((Powerset:setlevel->setlevel) (l:setlevel),
     (I_SET:(I->bool)->(I->bool)->I)
     ((setlevel:setlevel->I->bool) (l:setlevel))
     (s:I->bool))) =
    (s:I->bool) /\
    (level:V->setlevel)
    ((mk_V:setlevel#I->V)
    ((Powerset:setlevel->setlevel) (l:setlevel),
     (I_SET:(I->bool)->(I->bool)->I)
     ((setlevel:setlevel->I->bool) (l:setlevel))
     (s:I->bool))) =
    (Powerset:setlevel->setlevel) (l:setlevel) /\
    (element:V->I)
    ((mk_V:setlevel#I->V)
    ((Powerset:setlevel->setlevel) (l:setlevel),
     (I_SET:(I->bool)->(I->bool)->I)
     ((setlevel:setlevel->I->bool) (l:setlevel))
     (s:I->bool))) =
    (I_SET:(I->bool)->(I->bool)->I)
    ((setlevel:setlevel->I->bool) (l:setlevel))
    (s:I->bool) [1]
proof
  assume (s:I->bool) SUBSET (setlevel:setlevel->I->bool) (l:setlevel) [2];
  ?(x:I->bool).
      (I_SET:(I->bool)->(I->bool)->I)
      ((setlevel:setlevel->I->bool) (l:setlevel))
      (s:I->bool) =
      (I_SET:(I->bool)->(I->bool)->I)
      ((setlevel:setlevel->I->bool) (l:setlevel))
      (x:I->bool) /\
      (x:I->bool) SUBSET (setlevel:setlevel->I->bool) (l:setlevel) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),2;
  (I_SET:(I->bool)->(I->bool)->I)
  ((setlevel:setlevel->I->bool) (l:setlevel))
  (s:I->bool) IN
  (setlevel:setlevel->I->bool)
  ((Powerset:setlevel->setlevel) (l:setlevel)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [setlevel; IN_IMAGE; IN_ELIM_THM]),2,3;
  (I_SET:(I->bool)->(I->bool)->I)
  ((setlevel:setlevel->I->bool) (l:setlevel))
  (s:I->bool) IN
  (setlevel:setlevel->I->bool)
  ((Powerset:setlevel->setlevel) (l:setlevel))
  ==> (set:V->I->bool)
      ((mk_V:setlevel#I->V)
      ((Powerset:setlevel->setlevel) (l:setlevel),
       (I_SET:(I->bool)->(I->bool)->I)
       ((setlevel:setlevel->I->bool) (l:setlevel))
       (s:I->bool))) =
      (s:I->bool) /\
      (level:V->setlevel)
      ((mk_V:setlevel#I->V)
      ((Powerset:setlevel->setlevel) (l:setlevel),
       (I_SET:(I->bool)->(I->bool)->I)
       ((setlevel:setlevel->I->bool) (l:setlevel))
       (s:I->bool))) =
      (Powerset:setlevel->setlevel) (l:setlevel) /\
      (element:V->I)
      ((mk_V:setlevel#I->V)
      ((Powerset:setlevel->setlevel) (l:setlevel),
       (I_SET:(I->bool)->(I->bool)->I)
       ((setlevel:setlevel->I->bool) (l:setlevel))
       (s:I->bool))) =
      (I_SET:(I->bool)->(I->bool)->I)
      ((setlevel:setlevel->I->bool) (l:setlevel))
      (s:I->bool) [5]
  proof
    assume (I_SET:(I->bool)->(I->bool)->I)
           ((setlevel:setlevel->I->bool) (l:setlevel))
           (s:I->bool) IN
           (setlevel:setlevel->I->bool)
           ((Powerset:setlevel->setlevel) (l:setlevel)) [6];
    !(y:I->bool).
        ((y:I->bool) SUBSET (setlevel:setlevel->I->bool) (l:setlevel) /\
         (I_SET:(I->bool)->(I->bool)->I)
         ((setlevel:setlevel->I->bool) (l:setlevel))
         (y:I->bool) =
         (I_SET:(I->bool)->(I->bool)->I)
         ((setlevel:setlevel->I->bool) (l:setlevel))
         (s:I->bool)) =
        (y:I->bool) =
        (s:I->bool) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [I_SET_SETLEVEL]),2,6,6;
    !(y:I->bool).
        (\(s':I->bool).
             (s':I->bool) SUBSET
             (setlevel:setlevel->I->bool) (l:setlevel) /\
             (I_SET:(I->bool)->(I->bool)->I)
             ((setlevel:setlevel->I->bool) (l:setlevel))
             (s':I->bool) =
             (I_SET:(I->bool)->(I->bool)->I)
             ((setlevel:setlevel->I->bool) (l:setlevel))
             (s:I->bool))
        (y:I->bool) =
        (y:I->bool) =
        (s:I->bool) [8]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),2,6,6,7;
    (@(s':I->bool).
         (s':I->bool) SUBSET (setlevel:setlevel->I->bool) (l:setlevel) /\
         (I_SET:(I->bool)->(I->bool)->I)
         ((setlevel:setlevel->I->bool) (l:setlevel))
         (s':I->bool) =
         (I_SET:(I->bool)->(I->bool)->I)
         ((setlevel:setlevel->I->bool) (l:setlevel))
         (s:I->bool)) =
    (s:I->bool) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),2,6,6,8;
    (@(s':I->bool).
         (s':I->bool) SUBSET
         (setlevel:setlevel->I->bool)
         ((droplevel:setlevel->setlevel)
         ((Powerset:setlevel->setlevel) (l:setlevel))) /\
         (I_SET:(I->bool)->(I->bool)->I)
         ((setlevel:setlevel->I->bool)
         ((droplevel:setlevel->setlevel)
         ((Powerset:setlevel->setlevel) (l:setlevel))))
         (s':I->bool) =
         (I_SET:(I->bool)->(I->bool)->I)
         ((setlevel:setlevel->I->bool) (l:setlevel))
         (s:I->bool)) =
    (s:I->bool) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [MK_V_CLAUSES; droplevel]),2,6,6,9;
    (set:V->I->bool)
    ((mk_V:setlevel#I->V)
    ((Powerset:setlevel->setlevel) (l:setlevel),
     (I_SET:(I->bool)->(I->bool)->I)
     ((setlevel:setlevel->I->bool) (l:setlevel))
     (s:I->bool))) =
    (s:I->bool) /\
    (level:V->setlevel)
    ((mk_V:setlevel#I->V)
    ((Powerset:setlevel->setlevel) (l:setlevel),
     (I_SET:(I->bool)->(I->bool)->I)
     ((setlevel:setlevel->I->bool) (l:setlevel))
     (s:I->bool))) =
    (Powerset:setlevel->setlevel) (l:setlevel) /\
    (element:V->I)
    ((mk_V:setlevel#I->V)
    ((Powerset:setlevel->setlevel) (l:setlevel),
     (I_SET:(I->bool)->(I->bool)->I)
     ((setlevel:setlevel->I->bool) (l:setlevel))
     (s:I->bool))) =
    (I_SET:(I->bool)->(I->bool)->I)
    ((setlevel:setlevel->I->bool) (l:setlevel))
    (s:I->bool) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "ASM_SIMP_TAC [MK_V_CLAUSES; set]"),2,6,10;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),2,6,11;
qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "I_SET (setlevel l) s IN setlevel(Powerset l)")
  ASSUME_TAC),2,4,5;
|miz}));;

let EMPTY_EXISTS = Miz3_inline.prove
 (`!l. ?s. (level s = l) /\ !x. ~(x <: s)`,
  ("@binding:Model/modelset.ml:364:4:EMPTY_EXISTS:0", {miz|!(l:setlevel).
    ?(s:V).
        (level:V->setlevel) (s:V) = (l:setlevel) /\
        (!(x:V). ~((x:V) <: (s:V))) [1]
proof
  ?(s:V).
      (level:V->setlevel) (s:V) = (Ur_bool:setlevel) /\
      (!(x:V). ~((x:V) <: (s:V))) [2]
    by MESON_TAC [LEVEL_SET_EXISTS; MEMBERS_ISASET; isaset; setlevel_DISTINCT];
  ?(s:V).
      (level:V->setlevel) (s:V) = (Ur_ind:setlevel) /\
      (!(x:V). ~((x:V) <: (s:V))) [3]
    from MESON_TAC [LEVEL_SET_EXISTS; MEMBERS_ISASET; isaset; setlevel_DISTINCT];
  !(l:setlevel).
      (?(s:V).
           (level:V->setlevel) (s:V) = (l:setlevel) /\
           (!(x:V). ~((x:V) <: (s:V))))
      ==> (?(s:V).
               (level:V->setlevel) (s:V) =
               (Powerset:setlevel->setlevel) (l:setlevel) /\
               (!(x:V). ~((x:V) <: (s:V)))) [4]
  proof
    let l be setlevel;
    (level:V->setlevel)
    ((mk_V:setlevel#I->V)
    ((Powerset:setlevel->setlevel) (l:setlevel),
    (I_SET:(I->bool)->(I->bool)->I)
    ((setlevel:setlevel->I->bool) (l:setlevel))
    {})) =
    (Powerset:setlevel->setlevel) (l:setlevel) /\
    (!(x:V).
       ~((x:V) <:
         (mk_V:setlevel#I->V)
         ((Powerset:setlevel->setlevel) (l:setlevel),
          (I_SET:(I->bool)->(I->bool)->I)
          ((setlevel:setlevel->I->bool) (l:setlevel))
          {}))) [5]
      from SIMP_TAC [inset; MK_V_CLAUSES; MK_V_SET; EMPTY_SUBSET; NOT_IN_EMPTY];
    ?(s:V).
        (level:V->setlevel) (s:V) =
        (Powerset:setlevel->setlevel) (l:setlevel) /\
        (!(x:V). ~((x:V) <: (s:V))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "mk_V(Powerset l,I_SET (setlevel l) {})")),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),6;
  !(a:setlevel).
      (?(s:V).
           (level:V->setlevel) (s:V) = (a:setlevel) /\
           (!(x:V). ~((x:V) <: (s:V))))
      ==> (?(s:V).
               (level:V->setlevel) (s:V) =
               (Powerset:setlevel->setlevel) (a:setlevel) /\
               (!(x:V). ~((x:V) <: (s:V)))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "l:setlevel")),4;
  !(a0:setlevel) (a1:setlevel).
      (?(s:V).
           (level:V->setlevel) (s:V) = (a0:setlevel) /\
           (!(x:V). ~((x:V) <: (s:V)))) /\
      (?(s:V).
           (level:V->setlevel) (s:V) = (a1:setlevel) /\
           (!(x:V). ~((x:V) <: (s:V))))
      ==> (?(s:V).
               (level:V->setlevel) (s:V) =
               (Cartprod:setlevel->setlevel->setlevel) (a0:setlevel)
               (a1:setlevel) /\
               (!(x:V). ~((x:V) <: (s:V)))) [8]
    from MESON_TAC [LEVEL_SET_EXISTS; MEMBERS_ISASET; isaset; setlevel_DISTINCT];
  (?(s:V).
       (level:V->setlevel) (s:V) = (Ur_bool:setlevel) /\
       (!(x:V). ~((x:V) <: (s:V)))) /\
  (?(s:V).
       (level:V->setlevel) (s:V) = (Ur_ind:setlevel) /\
       (!(x:V). ~((x:V) <: (s:V)))) /\
  (!(a:setlevel).
       (?(s:V).
            (level:V->setlevel) (s:V) = (a:setlevel) /\
            (!(x:V). ~((x:V) <: (s:V))))
       ==> (?(s:V).
                (level:V->setlevel) (s:V) =
                (Powerset:setlevel->setlevel) (a:setlevel) /\
                (!(x:V). ~((x:V) <: (s:V))))) /\
  (!(a0:setlevel) (a1:setlevel).
       (?(s:V).
            (level:V->setlevel) (s:V) = (a0:setlevel) /\
            (!(x:V). ~((x:V) <: (s:V)))) /\
       (?(s:V).
            (level:V->setlevel) (s:V) = (a1:setlevel) /\
            (!(x:V). ~((x:V) <: (s:V))))
       ==> (?(s:V).
                (level:V->setlevel) (s:V) =
                (Cartprod:setlevel->setlevel->setlevel) (a0:setlevel)
                (a1:setlevel) /\
                (!(x:V). ~((x:V) <: (s:V))))) [9]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),2,3,7,8;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC setlevel_INDUCT),9;
|miz}));;

let EMPTY_SET = new_specification ["emptyset"]
        (REWRITE_RULE[SKOLEM_THM] EMPTY_EXISTS);;

(* ------------------------------------------------------------------------- *)
(* Comprehension principle, with no change of levels.                        *)
(* ------------------------------------------------------------------------- *)

let COMPREHENSION_EXISTS = Miz3_inline.prove
 (`!s p. ?t. (level t = level s) /\ !x. x <: t <=> x <: s /\ p x`,
  ("@binding:Model/modelset.ml:383:4:COMPREHENSION_EXISTS:0", {miz|!(s:V) (p:V->bool).
    ?(t:V).
        (level:V->setlevel) (t:V) = (level:V->setlevel) (s:V) /\
        (!(x:V).
             ((x:V) <: (t:V)) = ((x:V) <: (s:V) /\ (p:V->bool) (x:V))) [1]
proof
  let s be V;
  let p be V->bool;
  (isaset:V->bool) (s:V)
  ==> (?(t:V).
           (level:V->setlevel) (t:V) = (level:V->setlevel) (s:V) /\
           (!(x:V).
                ((x:V) <: (t:V)) =
                ((x:V) <: (s:V) /\ (p:V->bool) (x:V)))) [2]
  proof
    assume (isaset:V->bool) (s:V) [3];
    !(l:setlevel).
        (level:V->setlevel) (s:V) =
        (Powerset:setlevel->setlevel) (l:setlevel)
        ==> (?(t:V).
                 (level:V->setlevel) (t:V) = (level:V->setlevel) (s:V) /\
                 (!(x:V).
                      ((x:V) <: (t:V)) =
                      ((x:V) <: (s:V) /\ (p:V->bool) (x:V)))) [4]
    proof
      let l be setlevel;
      assume (level:V->setlevel) (s:V) =
             (Powerset:setlevel->setlevel) (l:setlevel) [5];
      !(u:I->bool).
          (u:I->bool) SUBSET (setlevel:setlevel->I->bool) (l:setlevel)
          ==> (element:V->I) (s:V) =
              (I_SET:(I->bool)->(I->bool)->I)
              ((setlevel:setlevel->I->bool) (l:setlevel))
              (u:I->bool)
          ==> (?(t:V).
                   (level:V->setlevel) (t:V) =
                   (Powerset:setlevel->setlevel) (l:setlevel) /\
                   (!(x:V).
                        ((x:V) <: (t:V)) =
                        ((x:V) <: (s:V) /\ (p:V->bool) (x:V)))) [6]
      proof
        let u be I->bool;
        assume (u:I->bool) SUBSET
               (setlevel:setlevel->I->bool) (l:setlevel) [7];
        assume (element:V->I) (s:V) =
               (I_SET:(I->bool)->(I->bool)->I)
               ((setlevel:setlevel->I->bool) (l:setlevel))
               (u:I->bool) [8];
        !(x:I).
            (x:I) IN (u:I->bool) /\
            (p:V->bool) ((mk_V:setlevel#I->V) ((l:setlevel),(x:I)))
            ==> (x:I) IN (setlevel:setlevel->I->bool) (l:setlevel) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SUBSET]),5,8,7;
        {(i:I) | (i:I) IN (u:I->bool) /\
                 (p:V->bool)
                 ((mk_V:setlevel#I->V) ((l:setlevel),(i:I)))} SUBSET
        (setlevel:setlevel->I->bool) (l:setlevel) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),5,8,7,9;
        ((((==>) :bool->bool->bool)
          ((((SUBSET) :(I->bool)->(I->bool)->bool)
            ((GSPEC :(I->bool)->I->bool)
             (\(v :I).
              (((?) :(I->bool)->bool)
               (\(i :I).
                ((((SETSPEC :I->bool->I->bool) (v :I))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :I->(I->bool)->bool) (i :I)) (u :I->bool)))
                   ((p :V->bool)
                    ((mk_V :setlevel#I->V)
                     ((((,) :setlevel->I->setlevel#I) (l :setlevel))
                      (i :I)))))) (i :I)))))))
           ((setlevel :setlevel->I->bool) (l :setlevel))))
         ((((/\) :bool->bool->bool)
           ((((=) :setlevel->setlevel->bool)
             ((level :V->setlevel)
              ((mk_V :setlevel#I->V)
               ((((,) :setlevel->I->setlevel#I)
                 ((Powerset :setlevel->setlevel) (l :setlevel)))
                (((I_SET :(I->bool)->(I->bool)->I)
                  ((setlevel :setlevel->I->bool) (l :setlevel)))
                 ((GSPEC :(I->bool)->I->bool)
                  (\(v :I).
                   (((?) :(I->bool)->bool)
                    (\(i :I).
                     ((((SETSPEC :I->bool->I->bool) (v :I))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :I->(I->bool)->bool) (i :I))
                          (u :I->bool)))
                        ((p :V->bool)
                         ((mk_V :setlevel#I->V)
                          ((((,) :setlevel->I->setlevel#I)
                            (l :setlevel)) (i :I)))))) (i :I)))))))))))
            ((Powerset :setlevel->setlevel) (l :setlevel))))
          (((!) :(V->bool)->bool)
           (\(x :V).
            ((((=) :bool->bool->bool)
              ((((<:) :V->V->bool) (x :V))
               ((mk_V :setlevel#I->V)
                ((((,) :setlevel->I->setlevel#I)
                  ((Powerset :setlevel->setlevel) (l :setlevel)))
                 (((I_SET :(I->bool)->(I->bool)->I)
                   ((setlevel :setlevel->I->bool) (l :setlevel)))
                  ((GSPEC :(I->bool)->I->bool)
                   (\(v :I).
                    (((?) :(I->bool)->bool)
                     (\(i :I).
                      ((((SETSPEC :I->bool->I->bool) (v :I))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :I->(I->bool)->bool) (i :I))
                           (u :I->bool)))
                         ((p :V->bool)
                          ((mk_V :setlevel#I->V)
                           ((((,) :setlevel->I->setlevel#I)
                             (l :setlevel)) (i :I)))))) (i :I)))))))))))
             ((((/\) :bool->bool->bool)
               ((((<:) :V->V->bool) (x :V)) (s :V)))
              ((p :V->bool) (x :V)))))))) [11]
        proof
          assume {(i:I) | (i:I) IN (u:I->bool) /\
                          (p:V->bool)
                          ((mk_V:setlevel#I->V) ((l:setlevel),(i:I)))} SUBSET
                 (setlevel:setlevel->I->bool) (l:setlevel) [12];
          !(x:V).
              ((Powerset:setlevel->setlevel) (l:setlevel) =
               (Powerset:setlevel->setlevel)
               ((level:V->setlevel) (x:V)) /\
               (element:V->I) (x:V) IN
               {(i:I) | (i:I) IN (u:I->bool) /\
                        (p:V->bool)
                        ((mk_V:setlevel#I->V) ((l:setlevel),(i:I)))}) =
              (((Powerset:setlevel->setlevel) (l:setlevel) =
                (Powerset:setlevel->setlevel)
                ((level:V->setlevel) (x:V)) /\
                (element:V->I) (x:V) IN (set:V->I->bool) (s:V)) /\
               (p:V->bool) (x:V)) [13]
          proof
            let x be V;
            ((l:setlevel) = (level:V->setlevel) (x:V) /\
             (element:V->I) (x:V) IN (u:I->bool) /\
             (p:V->bool)
             ((mk_V:setlevel#I->V) ((l:setlevel),(element:V->I) (x:V)))) =
            (((l:setlevel) = (level:V->setlevel) (x:V) /\
              (element:V->I) (x:V) IN (set:V->I->bool) (s:V)) /\
             (p:V->bool) (x:V)) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [SET; MK_V_SET]),5,8,7,12;
            ((l:setlevel) = (level:V->setlevel) (x:V) /\
             (element:V->I) (x:V) IN
             {(i:I) | (i:I) IN (u:I->bool) /\
                      (p:V->bool)
                      ((mk_V:setlevel#I->V) ((l:setlevel),(i:I)))}) =
            (((l:setlevel) = (level:V->setlevel) (x:V) /\
              (element:V->I) (x:V) IN (set:V->I->bool) (s:V)) /\
             (p:V->bool) (x:V)) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,8,7,12,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [setlevel_INJ]),5,8,7,12,15;
          ((((/\) :bool->bool->bool)
            ((((=) :setlevel->setlevel->bool)
              ((level :V->setlevel)
               ((mk_V :setlevel#I->V)
                ((((,) :setlevel->I->setlevel#I)
                  ((Powerset :setlevel->setlevel) (l :setlevel)))
                 (((I_SET :(I->bool)->(I->bool)->I)
                   ((setlevel :setlevel->I->bool) (l :setlevel)))
                  ((GSPEC :(I->bool)->I->bool)
                   (\(v :I).
                    (((?) :(I->bool)->bool)
                     (\(i :I).
                      ((((SETSPEC :I->bool->I->bool) (v :I))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :I->(I->bool)->bool) (i :I))
                           (u :I->bool)))
                         ((p :V->bool)
                          ((mk_V :setlevel#I->V)
                           ((((,) :setlevel->I->setlevel#I)
                             (l :setlevel)) (i :I)))))) (i :I)))))))))))
             ((Powerset :setlevel->setlevel) (l :setlevel))))
           (((!) :(V->bool)->bool)
            (\(x :V).
             ((((=) :bool->bool->bool)
               ((((<:) :V->V->bool) (x :V))
                ((mk_V :setlevel#I->V)
                 ((((,) :setlevel->I->setlevel#I)
                   ((Powerset :setlevel->setlevel) (l :setlevel)))
                  (((I_SET :(I->bool)->(I->bool)->I)
                    ((setlevel :setlevel->I->bool) (l :setlevel)))
                   ((GSPEC :(I->bool)->I->bool)
                    (\(v :I).
                     (((?) :(I->bool)->bool)
                      (\(i :I).
                       ((((SETSPEC :I->bool->I->bool) (v :I))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :I->(I->bool)->bool) (i :I))
                            (u :I->bool)))
                          ((p :V->bool)
                           ((mk_V :setlevel#I->V)
                            ((((,) :setlevel->I->setlevel#I)
                              (l :setlevel)) (i :I)))))) (i :I)))))))))))
              ((((/\) :bool->bool->bool)
                ((((<:) :V->V->bool) (x :V)) (s :V)))
               ((p :V->bool) (x :V))))))) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [MK_V_SET; inset]),5,8,7,12,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),5,8,7,12,16;
        ((((/\) :bool->bool->bool)
          ((((=) :setlevel->setlevel->bool)
            ((level :V->setlevel)
             ((mk_V :setlevel#I->V)
              ((((,) :setlevel->I->setlevel#I)
                ((Powerset :setlevel->setlevel) (l :setlevel)))
               (((I_SET :(I->bool)->(I->bool)->I)
                 ((setlevel :setlevel->I->bool) (l :setlevel)))
                ((GSPEC :(I->bool)->I->bool)
                 (\(v :I).
                  (((?) :(I->bool)->bool)
                   (\(i :I).
                    ((((SETSPEC :I->bool->I->bool) (v :I))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :I->(I->bool)->bool) (i :I))
                         (u :I->bool)))
                       ((p :V->bool)
                        ((mk_V :setlevel#I->V)
                         ((((,) :setlevel->I->setlevel#I)
                           (l :setlevel)) (i :I)))))) (i :I)))))))))))
           ((Powerset :setlevel->setlevel) (l :setlevel))))
         (((!) :(V->bool)->bool)
          (\(x :V).
           ((((=) :bool->bool->bool)
             ((((<:) :V->V->bool) (x :V))
              ((mk_V :setlevel#I->V)
               ((((,) :setlevel->I->setlevel#I)
                 ((Powerset :setlevel->setlevel) (l :setlevel)))
                (((I_SET :(I->bool)->(I->bool)->I)
                  ((setlevel :setlevel->I->bool) (l :setlevel)))
                 ((GSPEC :(I->bool)->I->bool)
                  (\(v :I).
                   (((?) :(I->bool)->bool)
                    (\(i :I).
                     ((((SETSPEC :I->bool->I->bool) (v :I))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :I->(I->bool)->bool) (i :I))
                          (u :I->bool)))
                        ((p :V->bool)
                         ((mk_V :setlevel#I->V)
                          ((((,) :setlevel->I->setlevel#I)
                            (l :setlevel)) (i :I)))))) (i :I)))))))))))
            ((((/\) :bool->bool->bool)
              ((((<:) :V->V->bool) (x :V)) (s :V)))
             ((p :V->bool) (x :V))))))) [17] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "{i | i IN u /\\ p (mk_V (l,i))} SUBSET (setlevel l)")
  ASSUME_TAC),5,8,7,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "mk_V(Powerset l,\n                   I_SET(setlevel l)\n                   {i | i IN u /\\ p(mk_V(l,i))})")),5,8,7,17;
      (?(x:I->bool).
           (element:V->I) (s:V) =
           (I_SET:(I->bool)->(I->bool)->I)
           ((setlevel:setlevel->I->bool) (l:setlevel))
           (x:I->bool) /\
           (x:I->bool) SUBSET (setlevel:setlevel->I->bool) (l:setlevel))
      ==> (?(t:V).
               (level:V->setlevel) (t:V) =
               (Powerset:setlevel->setlevel) (l:setlevel) /\
               (!(x:V).
                    ((x:V) <: (t:V)) =
                    ((x:V) <: (s:V) /\ (p:V->bool) (x:V)))) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:I->bool") STRIP_ASSUME_TAC)),5,6;
      (element:V->I) (s:V) IN
      (setlevel:setlevel->I->bool) ((level:V->setlevel) (s:V))
      ==> (?(t:V).
               (level:V->setlevel) (t:V) = (level:V->setlevel) (s:V) /\
               (!(x:V).
                    ((x:V) <: (t:V)) =
                    ((x:V) <: (s:V) /\ (p:V->bool) (x:V)))) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [setlevel; IN_IMAGE; IN_ELIM_THM]),5,18;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "s:V") ELEMENT_IN_LEVEL)),5,19;
    ?(t:V).
        (level:V->setlevel) (t:V) = (level:V->setlevel) (s:V) /\
        (!(x:V).
             ((x:V) <: (t:V)) = ((x:V) <: (s:V) /\ (p:V->bool) (x:V))) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "l:setlevel")) (REWRITE_RULE [isaset]))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),3,20;
  ~(isaset:V->bool) (s:V)
  ==> (?(t:V).
           (level:V->setlevel) (t:V) = (level:V->setlevel) (s:V) /\
           (!(x:V).
                ((x:V) <: (t:V)) =
                ((x:V) <: (s:V) /\ (p:V->bool) (x:V)))) [21]
  proof
    assume ~(isaset:V->bool) (s:V) [22];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MEMBERS_ISASET]),22;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "isaset s")),2,21;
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
  ("@binding:Model/modelset.ml:411:4:SETLEVEL_EXISTS:0", {miz|!(l:setlevel).
    ?(s:V).
        (level:V->setlevel) (s:V) =
        (Powerset:setlevel->setlevel) (l:setlevel) /\
        (!(x:V).
             ((x:V) <: (s:V)) =
             ((level:V->setlevel) (x:V) = (l:setlevel) /\
              (element:V->I) (x:V) IN
              (setlevel:setlevel->I->bool) (l:setlevel))) [1]
proof
  let l be setlevel;
  !(x:V).
      ((l:setlevel) = (level:V->setlevel) (x:V) /\
       (element:V->I) (x:V) IN
       (setlevel:setlevel->I->bool) (l:setlevel)) =
      ((level:V->setlevel) (x:V) = (l:setlevel) /\
       (element:V->I) (x:V) IN
       (setlevel:setlevel->I->bool) (l:setlevel)) [2] by MESON_TAC [];
  (level:V->setlevel)
  ((mk_V:setlevel#I->V)
  ((Powerset:setlevel->setlevel) (l:setlevel),
   (I_SET:(I->bool)->(I->bool)->I)
   ((setlevel:setlevel->I->bool) (l:setlevel))
   ((setlevel:setlevel->I->bool) (l:setlevel)))) =
  (Powerset:setlevel->setlevel) (l:setlevel) /\
  (!(x:V).
       ((x:V) <:
        (mk_V:setlevel#I->V)
        ((Powerset:setlevel->setlevel) (l:setlevel),
         (I_SET:(I->bool)->(I->bool)->I)
         ((setlevel:setlevel->I->bool) (l:setlevel))
         ((setlevel:setlevel->I->bool) (l:setlevel)))) =
       ((level:V->setlevel) (x:V) = (l:setlevel) /\
        (element:V->I) (x:V) IN
        (setlevel:setlevel->I->bool) (l:setlevel))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MK_V_SET; SUBSET_REFL; inset; setlevel_INJ]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "mk_V(Powerset l,I_SET (setlevel l) (setlevel l))")),3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conversely, set(s) belongs in the appropriate level.                      *)
(* ------------------------------------------------------------------------- *)

let SET_DECOMP = Miz3_inline.prove
 (`!s. isaset s
       ==> (set s) SUBSET (setlevel(droplevel(level s))) /\
           (I_SET (setlevel(droplevel(level s))) (set s) = element s)`,
  ("@binding:Model/modelset.ml:422:4:SET_DECOMP:0", {miz|!(s:V).
    (isaset:V->bool) (s:V)
    ==> (set:V->I->bool) (s:V) SUBSET
        (setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))) /\
        (I_SET:(I->bool)->(I->bool)->I)
        ((setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))))
        ((set:V->I->bool) (s:V)) =
        (element:V->I) (s:V) [1]
proof
  let s be V;
  !(l:setlevel).
      (level:V->setlevel) (s:V) =
      (Powerset:setlevel->setlevel) (l:setlevel)
      ==> (set:V->I->bool) (s:V) SUBSET
          (setlevel:setlevel->I->bool)
          ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))) /\
          (I_SET:(I->bool)->(I->bool)->I)
          ((setlevel:setlevel->I->bool)
          ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))))
          ((set:V->I->bool) (s:V)) =
          (element:V->I) (s:V) [2]
  proof
    let l be setlevel;
    assume (level:V->setlevel) (s:V) =
           (Powerset:setlevel->setlevel) (l:setlevel) [3];
    (?(x:I->bool).
         (element:V->I) (s:V) =
         (I_SET:(I->bool)->(I->bool)->I)
         ((setlevel:setlevel->I->bool) (l:setlevel))
         (x:I->bool) /\
         (x:I->bool) SUBSET (setlevel:setlevel->I->bool) (l:setlevel))
    ==> (?(s':I->bool).
             (s':I->bool) SUBSET
             (setlevel:setlevel->I->bool) (l:setlevel) /\
             (I_SET:(I->bool)->(I->bool)->I)
             ((setlevel:setlevel->I->bool) (l:setlevel))
             (s':I->bool) =
             (element:V->I) (s:V)) [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),3;
    (element:V->I) (s:V) IN
    (setlevel:setlevel->I->bool) ((level:V->setlevel) (s:V))
    ==> (?(s':I->bool).
             (s':I->bool) SUBSET
             (setlevel:setlevel->I->bool) (l:setlevel) /\
             (I_SET:(I->bool)->(I->bool)->I)
             ((setlevel:setlevel->I->bool) (l:setlevel))
             (s':I->bool) =
             (element:V->I) (s:V)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [setlevel; IN_IMAGE; IN_ELIM_THM]),3,4;
    ?(s':I->bool).
        (s':I->bool) SUBSET (setlevel:setlevel->I->bool) (l:setlevel) /\
        (I_SET:(I->bool)->(I->bool)->I)
        ((setlevel:setlevel->I->bool) (l:setlevel))
        (s':I->bool) =
        (element:V->I) (s:V) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "s:V") ELEMENT_IN_LEVEL)),3,5;
    ?(s':I->bool).
        (s':I->bool) SUBSET
        (setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))) /\
        (I_SET:(I->bool)->(I->bool)->I)
        ((setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))))
        (s':I->bool) =
        (element:V->I) (s:V) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [setlevel; droplevel]),3,6;
    (@(s':I->bool).
         (s':I->bool) SUBSET
         (setlevel:setlevel->I->bool)
         ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))) /\
         (I_SET:(I->bool)->(I->bool)->I)
         ((setlevel:setlevel->I->bool)
         ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))))
         (s':I->bool) =
         (element:V->I) (s:V)) SUBSET
    (setlevel:setlevel->I->bool)
    ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))) /\
    (I_SET:(I->bool)->(I->bool)->I)
    ((setlevel:setlevel->I->bool)
    ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))))
    (@(s':I->bool).
         (s':I->bool) SUBSET
         (setlevel:setlevel->I->bool)
         ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))) /\
         (I_SET:(I->bool)->(I->bool)->I)
         ((setlevel:setlevel->I->bool)
         ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))))
         (s':I->bool) =
         (element:V->I) (s:V)) =
    (element:V->I) (s:V) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SELECT_CONV),3,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "REWRITE_TAC [set]"),3,8;
  (?(l:setlevel).
       (level:V->setlevel) (s:V) =
       (Powerset:setlevel->setlevel) (l:setlevel))
  ==> (set:V->I->bool) (s:V) SUBSET
      (setlevel:setlevel->I->bool)
      ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))) /\
      (I_SET:(I->bool)->(I->bool)->I)
      ((setlevel:setlevel->I->bool)
      ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))))
      ((set:V->I->bool) (s:V)) =
      (element:V->I) (s:V) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "l:setlevel"))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [isaset]),9;
|miz}));;

let SET_SUBSET_SETLEVEL = Miz3_inline.prove
 (`!s. isaset s ==> set(s) SUBSET setlevel(droplevel(level s))`,
  ("@binding:Model/modelset.ml:434:4:SET_SUBSET_SETLEVEL:0", {miz|!(s:V).
    (isaset:V->bool) (s:V)
    ==> (set:V->I->bool) (s:V) SUBSET
        (setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))) [1] by MESON_TAC [SET_DECOMP];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Power set exists.                                                         *)
(* ------------------------------------------------------------------------- *)

let POWERSET_EXISTS = Miz3_inline.prove
 (`!s. ?t. (level t = Powerset(level s)) /\ !x. x <: t <=> x <=: s`,
  ("@binding:Model/modelset.ml:442:4:POWERSET_EXISTS:0", {miz|!(s:V).
    ?(t:V).
        (level:V->setlevel) (t:V) =
        (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
        (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V))) [1]
proof
  let s be V;
  (isaset:V->bool) (s:V)
  ==> (?(t:V).
           (level:V->setlevel) (t:V) =
           (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
           (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V)))) [2]
  proof
    assume (isaset:V->bool) (s:V) [3];
    !(l:setlevel).
        (level:V->setlevel) (s:V) =
        (Powerset:setlevel->setlevel) (l:setlevel)
        ==> (set:V->I->bool) (s:V) SUBSET
            (setlevel:setlevel->I->bool)
            ((droplevel:setlevel->setlevel)
            ((level:V->setlevel) (s:V))) /\
            (element:V->I) (s:V) =
            (I_SET:(I->bool)->(I->bool)->I)
            ((setlevel:setlevel->I->bool)
            ((droplevel:setlevel->setlevel)
            ((level:V->setlevel) (s:V))))
            ((set:V->I->bool) (s:V))
        ==> (?(t:V).
                 (level:V->setlevel) (t:V) =
                 (Powerset:setlevel->setlevel)
                 ((level:V->setlevel) (s:V)) /\
                 (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V)))) [4]
    proof
      let l be setlevel;
      assume (level:V->setlevel) (s:V) =
             (Powerset:setlevel->setlevel) (l:setlevel) [5];
      (element:V->I) (s:V) =
      (I_SET:(I->bool)->(I->bool)->I)
      ((setlevel:setlevel->I->bool) (l:setlevel))
      ((set:V->I->bool) (s:V))
      ==> (set:V->I->bool) (s:V) SUBSET
          (setlevel:setlevel->I->bool) (l:setlevel)
      ==> (?(t:V).
               (level:V->setlevel) (t:V) =
               (Powerset:setlevel->setlevel)
               ((Powerset:setlevel->setlevel) (l:setlevel)) /\
               (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V)))) [6]
      proof
        assume (element:V->I) (s:V) =
               (I_SET:(I->bool)->(I->bool)->I)
               ((setlevel:setlevel->I->bool) (l:setlevel))
               ((set:V->I->bool) (s:V)) [7];
        assume (set:V->I->bool) (s:V) SUBSET
               (setlevel:setlevel->I->bool) (l:setlevel) [8];
        !(t:V).
            (!(x:V).
                 ((x:V) <: (t:V)) =
                 ((level:V->setlevel) (x:V) =
                  (Powerset:setlevel->setlevel) (l:setlevel) /\
                  (element:V->I) (x:V) IN
                  (setlevel:setlevel->I->bool)
                  ((Powerset:setlevel->setlevel) (l:setlevel))))
            ==> (level:V->setlevel) (t:V) =
                (Powerset:setlevel->setlevel)
                ((Powerset:setlevel->setlevel) (l:setlevel))
            ==> (?(t:V).
                     (level:V->setlevel) (t:V) =
                     (Powerset:setlevel->setlevel)
                     ((Powerset:setlevel->setlevel) (l:setlevel)) /\
                     (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V)))) [9]
        proof
          let t be V;
          assume !(x:V).
                     ((x:V) <: (t:V)) =
                     ((level:V->setlevel) (x:V) =
                      (Powerset:setlevel->setlevel) (l:setlevel) /\
                      (element:V->I) (x:V) IN
                      (setlevel:setlevel->I->bool)
                      ((Powerset:setlevel->setlevel) (l:setlevel))) [10];
          assume (level:V->setlevel) (t:V) =
                 (Powerset:setlevel->setlevel)
                 ((Powerset:setlevel->setlevel) (l:setlevel)) [11];
          !(u:V).
              (level:V->setlevel) (u:V) = (level:V->setlevel) (t:V) /\
              (!(x:V).
                   ((x:V) <: (u:V)) =
                   ((x:V) <: (t:V) /\
                    (\(v:V). !(x:V). (x:V) <: (v:V) ==> (x:V) <: (s:V))
                    (x:V)))
              ==> (level:V->setlevel) (u:V) =
                  (Powerset:setlevel->setlevel)
                  ((Powerset:setlevel->setlevel) (l:setlevel)) /\
                  (!(x:V). ((x:V) <: (u:V)) = ((x:V) <=: (s:V))) [12]
          proof
            let u be V;
            (!(x:V).
                 ((x:V) <: (u:V)) =
                 ((x:V) <: (t:V) /\
                  (\(v:V). !(x:V). (x:V) <: (v:V) ==> (x:V) <: (s:V))
                  (x:V)))
            ==> (level:V->setlevel) (u:V) = (level:V->setlevel) (t:V)
            ==> (level:V->setlevel) (u:V) =
                (Powerset:setlevel->setlevel)
                ((Powerset:setlevel->setlevel) (l:setlevel)) /\
                (!(x:V). ((x:V) <: (u:V)) = ((x:V) <=: (s:V))) [13]
            proof
              assume !(x:V).
                         ((x:V) <: (u:V)) =
                         ((x:V) <: (t:V) /\
                          (\(v:V).
                               !(x:V).
                                   (x:V) <: (v:V) ==> (x:V) <: (s:V))
                          (x:V)) [14];
              assume (level:V->setlevel) (u:V) = (level:V->setlevel) (t:V) [15];
              !(x:V).
                  (((level:V->setlevel) (x:V) =
                    (Powerset:setlevel->setlevel) (l:setlevel) /\
                    (element:V->I) (x:V) IN
                    (setlevel:setlevel->I->bool)
                    ((Powerset:setlevel->setlevel) (l:setlevel))) /\
                   (!(x':V). (x':V) <: (x:V) ==> (x':V) <: (s:V))) =
                  ((level:V->setlevel) (x:V) =
                   (Powerset:setlevel->setlevel) (l:setlevel) /\
                   (!(x':V). (x':V) <: (x:V) ==> (x':V) <: (s:V))) [16]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ELEMENT_IN_LEVEL])),3,5,8,7,11,10,15,14;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [subset_def])),3,5,8,7,11,10,15,14,16;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC)),3,5,8,7,11,10,13;
          !(t':V).
              (level:V->setlevel) (t':V) = (level:V->setlevel) (t:V) /\
              (!(x:V).
                   ((x:V) <: (t':V)) =
                   ((x:V) <: (t:V) /\
                    (\(v:V). !(x:V). (x:V) <: (v:V) ==> (x:V) <: (s:V))
                    (x:V)))
              ==> (level:V->setlevel) (t':V) =
                  (Powerset:setlevel->setlevel)
                  ((Powerset:setlevel->setlevel) (l:setlevel)) /\
                  (!(x:V). ((x:V) <: (t':V)) = ((x:V) <=: (s:V))) [17]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:V"))),3,5,8,7,11,10,12;
          (?(t':V).
               (level:V->setlevel) (t':V) = (level:V->setlevel) (t:V) /\
               (!(x:V).
                    ((x:V) <: (t':V)) =
                    ((x:V) <: (t:V) /\
                     (\(v:V).
                          !(x:V). (x:V) <: (v:V) ==> (x:V) <: (s:V))
                     (x:V))))
          ==> (?(t:V).
                   (level:V->setlevel) (t:V) =
                   (Powerset:setlevel->setlevel)
                   ((Powerset:setlevel->setlevel) (l:setlevel)) /\
                   (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V)))) [18]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS)),3,5,8,7,11,10,17;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "t:V"; parse_term "\\v. !x. x <: v ==> x <: s"]
     COMPREHENSION_EXISTS)),3,5,8,7,11,10,18;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_CHOOSE_THEN (parse_term "t:V") STRIP_ASSUME_TAC
  (SPEC (parse_term "Powerset l") SETLEVEL_EXISTS)),3,5,8,7,9;
      (set:V->I->bool) (s:V) SUBSET
      (setlevel:setlevel->I->bool) (l:setlevel) /\
      (element:V->I) (s:V) =
      (I_SET:(I->bool)->(I->bool)->I)
      ((setlevel:setlevel->I->bool) (l:setlevel))
      ((set:V->I->bool) (s:V))
      ==> (?(t:V).
               (level:V->setlevel) (t:V) =
               (Powerset:setlevel->setlevel)
               ((Powerset:setlevel->setlevel) (l:setlevel)) /\
               (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V)))) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [droplevel]),3,5,19;
    (?(l:setlevel).
         (level:V->setlevel) (s:V) =
         (Powerset:setlevel->setlevel) (l:setlevel))
    ==> (set:V->I->bool) (s:V) SUBSET
        (setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))) /\
        (element:V->I) (s:V) =
        (I_SET:(I->bool)->(I->bool)->I)
        ((setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))))
        ((set:V->I->bool) (s:V))
    ==> (?(t:V).
             (level:V->setlevel) (t:V) =
             (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
             (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V)))) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "l:setlevel") STRIP_ASSUME_TAC)),3,4;
    (set:V->I->bool) (s:V) SUBSET
    (setlevel:setlevel->I->bool)
    ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))) /\
    (element:V->I) (s:V) =
    (I_SET:(I->bool)->(I->bool)->I)
    ((setlevel:setlevel->I->bool)
    ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))))
    ((set:V->I->bool) (s:V))
    ==> (?(t:V).
             (level:V->setlevel) (t:V) =
             (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
             (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V)))) [21]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [isaset]))),3,20;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) ((o) MP_TAC GSYM) (MATCH_MP SET_DECOMP))),3,21;
  ~(isaset:V->bool) (s:V)
  ==> (?(t:V).
           (level:V->setlevel) (t:V) =
           (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
           (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V)))) [22]
  proof
    assume ~(isaset:V->bool) (s:V) [23];
    !(t:V).
        (level:V->setlevel) (t:V) =
        (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
        (!(x:V).
             ((x:V) <: (t:V)) =
             ((level:V->setlevel) (x:V) = (level:V->setlevel) (s:V) /\
              (element:V->I) (x:V) IN
              (setlevel:setlevel->I->bool) ((level:V->setlevel) (s:V))))
        ==> (level:V->setlevel) (t:V) =
            (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
            (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V))) [24]
    proof
      let t be V;
      (!(x:V).
           ((x:V) <: (t:V)) =
           ((level:V->setlevel) (x:V) = (level:V->setlevel) (s:V) /\
            (element:V->I) (x:V) IN
            (setlevel:setlevel->I->bool) ((level:V->setlevel) (s:V))))
      ==> (level:V->setlevel) (t:V) =
          (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V))
      ==> (level:V->setlevel) (t:V) =
          (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
          (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V))) [25]
      proof
        assume !(x:V).
                   ((x:V) <: (t:V)) =
                   ((level:V->setlevel) (x:V) =
                    (level:V->setlevel) (s:V) /\
                    (element:V->I) (x:V) IN
                    (setlevel:setlevel->I->bool)
                    ((level:V->setlevel) (s:V))) [26];
        assume (level:V->setlevel) (t:V) =
               (Powerset:setlevel->setlevel)
               ((level:V->setlevel) (s:V)) [27];
        !(x:V).
            ((level:V->setlevel) (x:V) = (level:V->setlevel) (s:V) /\
             (element:V->I) (x:V) IN
             (setlevel:setlevel->I->bool) ((level:V->setlevel) (s:V))) =
            ((level:V->setlevel) (x:V) = (level:V->setlevel) (s:V) /\
             (!(x':V). (x':V) <: (x:V) ==> (x':V) <: (s:V))) [28]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ELEMENT_IN_LEVEL; MEMBERS_ISASET; isaset]),23,27,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [subset_def]),23,27,26,28;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),23,25;
    !(s':V).
        (level:V->setlevel) (s':V) =
        (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
        (!(x:V).
             ((x:V) <: (s':V)) =
             ((level:V->setlevel) (x:V) = (level:V->setlevel) (s:V) /\
              (element:V->I) (x:V) IN
              (setlevel:setlevel->I->bool) ((level:V->setlevel) (s:V))))
        ==> (level:V->setlevel) (s':V) =
            (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
            (!(x:V). ((x:V) <: (s':V)) = ((x:V) <=: (s:V))) [29]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "t:V")),23,24;
    (?(s':V).
         (level:V->setlevel) (s':V) =
         (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
         (!(x:V).
              ((x:V) <: (s':V)) =
              ((level:V->setlevel) (x:V) = (level:V->setlevel) (s:V) /\
               (element:V->I) (x:V) IN
               (setlevel:setlevel->I->bool) ((level:V->setlevel) (s:V)))))
    ==> (?(t:V).
             (level:V->setlevel) (t:V) =
             (Powerset:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
             (!(x:V). ((x:V) <: (t:V)) = ((x:V) <=: (s:V)))) [30]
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
  ("@binding:Model/modelset.ml:482:4:PAIR_INJ:0", {miz|!(x1:V) (y1:V) (x2:V) (y2:V).
    ((pair:V->V->V) (x1:V) (y1:V) = (pair:V->V->V) (x2:V) (y2:V)) =
    ((x1:V) = (x2:V) /\ (y1:V) = (y2:V)) [1]
proof
  !(x1:V) (x2:V) (y1:V) (y2:V).
      ((pair:V->V->V) (x1:V) (y1:V) = (pair:V->V->V) (x2:V) (y2:V)) =
      ((x1:V) = (x2:V) /\ (y1:V) = (y2:V)) [2]
  proof
    let x1 x2 y1 y2 be V;
    ((FST:setlevel#I->setlevel) ((dest_V:V->setlevel#I) (x1:V)) =
    (FST:setlevel#I->setlevel) ((dest_V:V->setlevel#I) (x2:V)) /\
    (FST:setlevel#I->setlevel) ((dest_V:V->setlevel#I) (y1:V)) =
    (FST:setlevel#I->setlevel) ((dest_V:V->setlevel#I) (y2:V))) /\
    (SND:setlevel#I->I) ((dest_V:V->setlevel#I) (x1:V)) =
    (SND:setlevel#I->I) ((dest_V:V->setlevel#I) (x2:V)) /\
    (SND:setlevel#I->I) ((dest_V:V->setlevel#I) (y1:V)) =
    (SND:setlevel#I->I) ((dest_V:V->setlevel#I) (y2:V))
    ==> (x1:V) = (x2:V) /\ (y1:V) = (y2:V) [3]
      by MESON_TAC [PAIR; CONJUNCT1 v_tybij];
    ((level:V->setlevel) (x1:V) = (level:V->setlevel) (x2:V) /\
     (level:V->setlevel) (y1:V) = (level:V->setlevel) (y2:V)) /\
    (element:V->I) (x1:V) = (element:V->I) (x2:V) /\
    (element:V->I) (y1:V) = (element:V->I) (y2:V)
    ==> (x1:V) = (x2:V) /\ (y1:V) = (y2:V) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [level; element]),3;
    (Cartprod:setlevel->setlevel->setlevel)
    ((level:V->setlevel) (x1:V))
    ((level:V->setlevel) (y1:V)),
    (I_PAIR:I#I->I) ((element:V->I) (x1:V),(element:V->I) (y1:V)) =
    (Cartprod:setlevel->setlevel->setlevel)
    ((level:V->setlevel) (x2:V))
    ((level:V->setlevel) (y2:V)),
    (I_PAIR:I#I->I) ((element:V->I) (x2:V),(element:V->I) (y2:V))
    ==> (x1:V) = (x2:V) /\ (y1:V) = (y2:V) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [setlevel_INJ; PAIR_EQ; I_PAIR]),4;
    (dest_V:V->setlevel#I)
    ((mk_V:setlevel#I->V)
    ((Cartprod:setlevel->setlevel->setlevel)
     ((level:V->setlevel) (x1:V))
     ((level:V->setlevel) (y1:V)),
     (I_PAIR:I#I->I) ((element:V->I) (x1:V),(element:V->I) (y1:V)))) =
    (dest_V:V->setlevel#I)
    ((mk_V:setlevel#I->V)
    ((Cartprod:setlevel->setlevel->setlevel)
     ((level:V->setlevel) (x2:V))
     ((level:V->setlevel) (y2:V)),
     (I_PAIR:I#I->I) ((element:V->I) (x2:V),(element:V->I) (y2:V))))
    ==> (x1:V) = (x2:V) /\ (y1:V) = (y2:V) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DEST_MK_PAIR]),5;
    (mk_V:setlevel#I->V)
    ((Cartprod:setlevel->setlevel->setlevel)
     ((level:V->setlevel) (x1:V))
     ((level:V->setlevel) (y1:V)),
     (I_PAIR:I#I->I) ((element:V->I) (x1:V),(element:V->I) (y1:V))) =
    (mk_V:setlevel#I->V)
    ((Cartprod:setlevel->setlevel->setlevel)
     ((level:V->setlevel) (x2:V))
     ((level:V->setlevel) (y2:V)),
     (I_PAIR:I#I->I) ((element:V->I) (x2:V),(element:V->I) (y2:V)))
    ==> (x1:V) = (x2:V) /\ (y1:V) = (y2:V) [7]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "dest_V")))),6;
    (pair:V->V->V) (x1:V) (y1:V) = (pair:V->V->V) (x2:V) (y2:V)
    ==> (x1:V) = (x2:V) /\ (y1:V) = (y2:V) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pair]),7;
    (x1:V) = (x2:V) /\ (y1:V) = (y2:V)
    ==> (pair:V->V->V) (x1:V) (y1:V) = (pair:V->V->V) (x2:V) (y2:V) [9]
      from SIMP_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),8,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let LEVEL_PAIR = Miz3_inline.prove
 (`!x y. level(pair x y) = Cartprod (level x) (level y)`,
  ("@binding:Model/modelset.ml:490:4:LEVEL_PAIR:0", {miz|!(x:V) (y:V).
    (level:V->setlevel) ((pair:V->V->V) (x:V) (y:V)) =
    (Cartprod:setlevel->setlevel->setlevel) ((level:V->setlevel) (x:V))
    ((level:V->setlevel) (y:V)) [1] by REWRITE_TAC
  [level;
  REWRITE_RULE [DEST_MK_PAIR] (AP_TERM (parse_term "dest_V") (SPEC_ALL pair))];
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
  ("@binding:Model/modelset.ml:513:4:CARTESIAN_EXISTS:0", {miz|!(s:V) (t:V).
    ?(u:V).
        (level:V->setlevel) (u:V) =
        (Powerset:setlevel->setlevel)
        ((Cartprod:setlevel->setlevel->setlevel)
         ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V)))
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (t:V)))) /\
        (!(z:V).
             ((z:V) <: (u:V)) =
             (?(x:V) (y:V).
                  (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                  (x:V) <: (s:V) /\
                  (y:V) <: (t:V))) [1]
proof
  let s t be V;
  (isaset:V->bool) (s:V)
  ==> (?(u:V).
           (level:V->setlevel) (u:V) =
           (Powerset:setlevel->setlevel)
           ((Cartprod:setlevel->setlevel->setlevel)
            ((droplevel:setlevel->setlevel)
            ((level:V->setlevel) (s:V)))
           ((droplevel:setlevel->setlevel) ((level:V->setlevel) (t:V)))) /\
           (!(z:V).
                ((z:V) <: (u:V)) =
                (?(x:V) (y:V).
                     (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                     (x:V) <: (s:V) /\
                     (y:V) <: (t:V)))) [2]
  proof
    assume (isaset:V->bool) (s:V) [3];
    ?(l:setlevel).
        (level:V->setlevel) (s:V) =
        (Powerset:setlevel->setlevel) (l:setlevel) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [isaset]),3;
    !(l:setlevel).
        (level:V->setlevel) (s:V) =
        (Powerset:setlevel->setlevel) (l:setlevel)
        ==> (?(u:V).
                 (level:V->setlevel) (u:V) =
                 (Powerset:setlevel->setlevel)
                 ((Cartprod:setlevel->setlevel->setlevel)
                  ((droplevel:setlevel->setlevel)
                  ((level:V->setlevel) (s:V)))
                 ((droplevel:setlevel->setlevel)
                 ((level:V->setlevel) (t:V)))) /\
                 (!(z:V).
                      ((z:V) <: (u:V)) =
                      (?(x:V) (y:V).
                           (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                           (x:V) <: (s:V) /\
                           (y:V) <: (t:V)))) [5]
    proof
      let l be setlevel;
      assume (level:V->setlevel) (s:V) =
             (Powerset:setlevel->setlevel) (l:setlevel) [6];
      (isaset:V->bool) (t:V)
      ==> (?(u:V).
               (level:V->setlevel) (u:V) =
               (Powerset:setlevel->setlevel)
               ((Cartprod:setlevel->setlevel->setlevel)
                ((droplevel:setlevel->setlevel)
                ((level:V->setlevel) (s:V)))
               ((droplevel:setlevel->setlevel)
               ((level:V->setlevel) (t:V)))) /\
               (!(z:V).
                    ((z:V) <: (u:V)) =
                    (?(x:V) (y:V).
                         (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                         (x:V) <: (s:V) /\
                         (y:V) <: (t:V)))) [7]
      proof
        assume (isaset:V->bool) (t:V) [8];
        ?(m:setlevel).
            (level:V->setlevel) (t:V) =
            (Powerset:setlevel->setlevel) (m:setlevel) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [isaset]),3,6,8;
        !(m:setlevel).
            (level:V->setlevel) (t:V) =
            (Powerset:setlevel->setlevel) (m:setlevel)
            ==> (?(u:V).
                     (level:V->setlevel) (u:V) =
                     (Powerset:setlevel->setlevel)
                     ((Cartprod:setlevel->setlevel->setlevel)
                      ((droplevel:setlevel->setlevel)
                      ((level:V->setlevel) (s:V)))
                     ((droplevel:setlevel->setlevel)
                     ((level:V->setlevel) (t:V)))) /\
                     (!(z:V).
                          ((z:V) <: (u:V)) =
                          (?(x:V) (y:V).
                               (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                               (x:V) <: (s:V) /\
                               (y:V) <: (t:V)))) [10]
        proof
          let m be setlevel;
          assume (level:V->setlevel) (t:V) =
                 (Powerset:setlevel->setlevel) (m:setlevel) [11];
          !(u:V).
              (!(x:V).
                   ((x:V) <: (u:V)) =
                   ((level:V->setlevel) (x:V) =
                    (Cartprod:setlevel->setlevel->setlevel)
                    (l:setlevel)
                    (m:setlevel) /\
                    (element:V->I) (x:V) IN
                    (setlevel:setlevel->I->bool)
                    ((Cartprod:setlevel->setlevel->setlevel)
                     (l:setlevel)
                    (m:setlevel))))
              ==> (level:V->setlevel) (u:V) =
                  (Powerset:setlevel->setlevel)
                  ((Cartprod:setlevel->setlevel->setlevel) (l:setlevel)
                  (m:setlevel))
              ==> (?(u:V).
                       (level:V->setlevel) (u:V) =
                       (Powerset:setlevel->setlevel)
                       ((Cartprod:setlevel->setlevel->setlevel)
                        (l:setlevel)
                       (m:setlevel)) /\
                       (!(z:V).
                            ((z:V) <: (u:V)) =
                            (?(x:V) (y:V).
                                 (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                                 (x:V) <: (s:V) /\
                                 (y:V) <: (t:V)))) [12]
          proof
            let u be V;
            assume !(x:V).
                       ((x:V) <: (u:V)) =
                       ((level:V->setlevel) (x:V) =
                        (Cartprod:setlevel->setlevel->setlevel)
                        (l:setlevel)
                        (m:setlevel) /\
                        (element:V->I) (x:V) IN
                        (setlevel:setlevel->I->bool)
                        ((Cartprod:setlevel->setlevel->setlevel)
                         (l:setlevel)
                        (m:setlevel))) [13];
            assume (level:V->setlevel) (u:V) =
                   (Powerset:setlevel->setlevel)
                   ((Cartprod:setlevel->setlevel->setlevel)
                    (l:setlevel)
                   (m:setlevel)) [14];
            !(w:V).
                (level:V->setlevel) (w:V) = (level:V->setlevel) (u:V) /\
                (!(x:V).
                     ((x:V) <: (w:V)) =
                     ((x:V) <: (u:V) /\
                      (\(z:V).
                           ?(x:V) (y:V).
                               (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                               (x:V) <: (s:V) /\
                               (y:V) <: (t:V))
                      (x:V)))
                ==> (level:V->setlevel) (w:V) =
                    (Powerset:setlevel->setlevel)
                    ((Cartprod:setlevel->setlevel->setlevel)
                     (l:setlevel)
                    (m:setlevel)) /\
                    (!(z:V).
                         ((z:V) <: (w:V)) =
                         (?(x:V) (y:V).
                              (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                              (x:V) <: (s:V) /\
                              (y:V) <: (t:V))) [15]
            proof
              let w be V;
              (!(x:V).
                   ((x:V) <: (w:V)) =
                   ((x:V) <: (u:V) /\
                    (\(z:V).
                         ?(x:V) (y:V).
                             (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                             (x:V) <: (s:V) /\
                             (y:V) <: (t:V))
                    (x:V)))
              ==> (level:V->setlevel) (w:V) = (level:V->setlevel) (u:V)
              ==> (level:V->setlevel) (w:V) =
                  (Powerset:setlevel->setlevel)
                  ((Cartprod:setlevel->setlevel->setlevel) (l:setlevel)
                  (m:setlevel)) /\
                  (!(z:V).
                       ((z:V) <: (w:V)) =
                       (?(x:V) (y:V).
                            (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                            (x:V) <: (s:V) /\
                            (y:V) <: (t:V))) [16]
              proof
                assume !(x:V).
                           ((x:V) <: (w:V)) =
                           ((x:V) <: (u:V) /\
                            (\(z:V).
                                 ?(x:V) (y:V).
                                     (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                                     (x:V) <: (s:V) /\
                                     (y:V) <: (t:V))
                            (x:V)) [17];
                assume (level:V->setlevel) (w:V) =
                       (level:V->setlevel) (u:V) [18];
                !(z:V).
                    (((level:V->setlevel) (z:V) =
                      (Cartprod:setlevel->setlevel->setlevel)
                      (l:setlevel)
                      (m:setlevel) /\
                      (element:V->I) (z:V) IN
                      (setlevel:setlevel->I->bool)
                      ((Cartprod:setlevel->setlevel->setlevel)
                       (l:setlevel)
                      (m:setlevel))) /\
                     (?(x:V) (y:V).
                          (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                          (x:V) <: (s:V) /\
                          (y:V) <: (t:V))) =
                    (?(x:V) (y:V).
                         (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                         (x:V) <: (s:V) /\
                         (y:V) <: (t:V)) [19]
                proof
                  let z be V;
                  (level:V->setlevel) (z:V) =
                  (Cartprod:setlevel->setlevel->setlevel) (l:setlevel)
                  (m:setlevel)
                  ==> (element:V->I) (z:V) IN
                      (setlevel:setlevel->I->bool)
                      ((Cartprod:setlevel->setlevel->setlevel)
                       (l:setlevel)
                      (m:setlevel)) [20]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [ELEMENT_IN_LEVEL])),3,6,8,11,14,13,18,17;
                  !(x:V) (y:V).
                      (y:V) <: (t:V)
                      ==> (x:V) <: (s:V)
                      ==> (z:V) = (pair:V->V->V) (x:V) (y:V)
                      ==> (level:V->setlevel) (z:V) =
                          (Cartprod:setlevel->setlevel->setlevel)
                          (l:setlevel)
                          (m:setlevel) [21]
                  proof
                    let x y be V;
                    assume (y:V) <: (t:V) [22];
                    assume (x:V) <: (s:V) [23];
                    assume (z:V) = (pair:V->V->V) (x:V) (y:V) [24];
                    (level:V->setlevel) (x:V) = (l:setlevel) [25]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [inset; setlevel_INJ])),3,6,8,11,14,13,18,17,24,23,22;
                    (level:V->setlevel) (y:V) = (m:setlevel) [26]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [inset; setlevel_INJ])),3,6,8,11,14,13,18,17,24,23,22;
                    (Cartprod:setlevel->setlevel->setlevel)
                    ((level:V->setlevel) (x:V))
                    ((level:V->setlevel) (y:V)) =
                    (Cartprod:setlevel->setlevel->setlevel)
                    (l:setlevel)
                    (m:setlevel) [27]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (BINOP_TAC)),3,6,8,11,14,13,18,17,24,23,22,25,26;
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEVEL_PAIR])),3,6,8,11,14,13,18,17,24,23,22,27;
                  (?(x:V) (y:V).
                       (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                       (x:V) <: (s:V) /\
                       (y:V) <: (t:V))
                  ==> (level:V->setlevel) (z:V) =
                      (Cartprod:setlevel->setlevel->setlevel)
                      (l:setlevel)
                      (m:setlevel) [28]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC)),3,6,8,11,14,13,18,17,21;
                  ((level:V->setlevel) (z:V) =
                   (Cartprod:setlevel->setlevel->setlevel) (l:setlevel)
                   (m:setlevel)
                   ==> (element:V->I) (z:V) IN
                       (setlevel:setlevel->I->bool)
                       ((Cartprod:setlevel->setlevel->setlevel)
                        (l:setlevel)
                       (m:setlevel))) /\
                  ((?(x:V) (y:V).
                        (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                        (x:V) <: (s:V) /\
                        (y:V) <: (t:V))
                   ==> (level:V->setlevel) (z:V) =
                       (Cartprod:setlevel->setlevel->setlevel)
                       (l:setlevel)
                       (m:setlevel)) [29]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),3,6,8,11,14,13,18,17,20,28;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> b) /\\ (c ==> a) ==> ((a /\\ b) /\\ c <=> c)")))),3,6,8,11,14,13,18,17,29;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),3,6,8,11,14,13,18,17,19;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC)),3,6,8,11,14,13,16;
            !(t':V).
                (level:V->setlevel) (t':V) = (level:V->setlevel) (u:V) /\
                (!(x:V).
                     ((x:V) <: (t':V)) =
                     ((x:V) <: (u:V) /\
                      (\(z:V).
                           ?(x:V) (y:V).
                               (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                               (x:V) <: (s:V) /\
                               (y:V) <: (t:V))
                      (x:V)))
                ==> (level:V->setlevel) (t':V) =
                    (Powerset:setlevel->setlevel)
                    ((Cartprod:setlevel->setlevel->setlevel)
                     (l:setlevel)
                    (m:setlevel)) /\
                    (!(z:V).
                         ((z:V) <: (t':V)) =
                         (?(x:V) (y:V).
                              (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                              (x:V) <: (s:V) /\
                              (y:V) <: (t:V))) [30]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:V"))),3,6,8,11,14,13,15;
            (?(t':V).
                 (level:V->setlevel) (t':V) = (level:V->setlevel) (u:V) /\
                 (!(x:V).
                      ((x:V) <: (t':V)) =
                      ((x:V) <: (u:V) /\
                       (\(z:V).
                            ?(x:V) (y:V).
                                (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                                (x:V) <: (s:V) /\
                                (y:V) <: (t:V))
                       (x:V))))
            ==> (?(u:V).
                     (level:V->setlevel) (u:V) =
                     (Powerset:setlevel->setlevel)
                     ((Cartprod:setlevel->setlevel->setlevel)
                      (l:setlevel)
                     (m:setlevel)) /\
                     (!(z:V).
                          ((z:V) <: (u:V)) =
                          (?(x:V) (y:V).
                               (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                               (x:V) <: (s:V) /\
                               (y:V) <: (t:V)))) [31]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS)),3,6,8,11,14,13,30;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "u:V";
     parse_term "\\z. ?x y. (z = pair x y) /\\ x <: s /\\ y <: t"]
     COMPREHENSION_EXISTS)),3,6,8,11,14,13,31;
          (?(s:V).
               (level:V->setlevel) (s:V) =
               (Powerset:setlevel->setlevel)
               ((Cartprod:setlevel->setlevel->setlevel) (l:setlevel)
               (m:setlevel)) /\
               (!(x:V).
                    ((x:V) <: (s:V)) =
                    ((level:V->setlevel) (x:V) =
                     (Cartprod:setlevel->setlevel->setlevel)
                     (l:setlevel)
                     (m:setlevel) /\
                     (element:V->I) (x:V) IN
                     (setlevel:setlevel->I->bool)
                     ((Cartprod:setlevel->setlevel->setlevel)
                      (l:setlevel)
                     (m:setlevel)))))
          ==> (?(u:V).
                   (level:V->setlevel) (u:V) =
                   (Powerset:setlevel->setlevel)
                   ((Cartprod:setlevel->setlevel->setlevel)
                    (l:setlevel)
                   (m:setlevel)) /\
                   (!(z:V).
                        ((z:V) <: (u:V)) =
                        (?(x:V) (y:V).
                             (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                             (x:V) <: (s:V) /\
                             (y:V) <: (t:V)))) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:V") STRIP_ASSUME_TAC)),3,6,8,11,12;
          (?(s:V).
               (level:V->setlevel) (s:V) =
               (Powerset:setlevel->setlevel)
               ((Cartprod:setlevel->setlevel->setlevel) (l:setlevel)
               (m:setlevel)) /\
               (!(x:V).
                    ((x:V) <: (s:V)) =
                    ((level:V->setlevel) (x:V) =
                     (Cartprod:setlevel->setlevel->setlevel)
                     (l:setlevel)
                     (m:setlevel) /\
                     (element:V->I) (x:V) IN
                     (setlevel:setlevel->I->bool)
                     ((Cartprod:setlevel->setlevel->setlevel)
                      (l:setlevel)
                     (m:setlevel)))))
          ==> (?(u:V).
                   (level:V->setlevel) (u:V) =
                   (Powerset:setlevel->setlevel)
                   ((Cartprod:setlevel->setlevel->setlevel)
                    ((droplevel:setlevel->setlevel)
                    ((level:V->setlevel) (s:V)))
                   ((droplevel:setlevel->setlevel)
                   ((level:V->setlevel) (t:V)))) /\
                   (!(z:V).
                        ((z:V) <: (u:V)) =
                        (?(x:V) (y:V).
                             (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                             (x:V) <: (s:V) /\
                             (y:V) <: (t:V)))) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [droplevel]),3,6,8,11,32;
          ?(u:V).
              (level:V->setlevel) (u:V) =
              (Powerset:setlevel->setlevel)
              ((Cartprod:setlevel->setlevel->setlevel)
               ((droplevel:setlevel->setlevel)
               ((level:V->setlevel) (s:V)))
              ((droplevel:setlevel->setlevel)
              ((level:V->setlevel) (t:V)))) /\
              (!(z:V).
                   ((z:V) <: (u:V)) =
                   (?(x:V) (y:V).
                        (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                        (x:V) <: (s:V) /\
                        (y:V) <: (t:V))) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "Cartprod l m") SETLEVEL_EXISTS)),3,6,8,11,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),3,6,8,11,34;
        ?(u:V).
            (level:V->setlevel) (u:V) =
            (Powerset:setlevel->setlevel)
            ((Cartprod:setlevel->setlevel->setlevel)
             ((droplevel:setlevel->setlevel)
             ((level:V->setlevel) (s:V)))
            ((droplevel:setlevel->setlevel)
            ((level:V->setlevel) (t:V)))) /\
            (!(z:V).
                 ((z:V) <: (u:V)) =
                 (?(x:V) (y:V).
                      (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                      (x:V) <: (s:V) /\
                      (y:V) <: (t:V))) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?m. (level t = Powerset m)") CHOOSE_TAC),3,6,8,9,10;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,6,8,35;
      ~(isaset:V->bool) (t:V)
      ==> (?(u:V).
               (level:V->setlevel) (u:V) =
               (Powerset:setlevel->setlevel)
               ((Cartprod:setlevel->setlevel->setlevel)
                ((droplevel:setlevel->setlevel)
                ((level:V->setlevel) (s:V)))
               ((droplevel:setlevel->setlevel)
               ((level:V->setlevel) (t:V)))) /\
               (!(z:V).
                    ((z:V) <: (u:V)) =
                    (?(x:V) (y:V).
                         (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                         (x:V) <: (s:V) /\
                         (y:V) <: (t:V)))) [36]
      proof
        assume ~(isaset:V->bool) (t:V) [37];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [EMPTY_EXISTS; MEMBERS_ISASET]),3,6,37;
      ?(u:V).
          (level:V->setlevel) (u:V) =
          (Powerset:setlevel->setlevel)
          ((Cartprod:setlevel->setlevel->setlevel)
           ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V)))
          ((droplevel:setlevel->setlevel) ((level:V->setlevel) (t:V)))) /\
          (!(z:V).
               ((z:V) <: (u:V)) =
               (?(x:V) (y:V).
                    (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                    (x:V) <: (s:V) /\
                    (y:V) <: (t:V))) [38]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "isaset t")),3,6,7,36;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,6,38;
    ?(u:V).
        (level:V->setlevel) (u:V) =
        (Powerset:setlevel->setlevel)
        ((Cartprod:setlevel->setlevel->setlevel)
         ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V)))
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (t:V)))) /\
        (!(z:V).
             ((z:V) <: (u:V)) =
             (?(x:V) (y:V).
                  (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                  (x:V) <: (s:V) /\
                  (y:V) <: (t:V))) [39]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "?l. (level s = Powerset l)") CHOOSE_TAC),3,4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),3,39;
  ~(isaset:V->bool) (s:V)
  ==> (?(u:V).
           (level:V->setlevel) (u:V) =
           (Powerset:setlevel->setlevel)
           ((Cartprod:setlevel->setlevel->setlevel)
            ((droplevel:setlevel->setlevel)
            ((level:V->setlevel) (s:V)))
           ((droplevel:setlevel->setlevel) ((level:V->setlevel) (t:V)))) /\
           (!(z:V).
                ((z:V) <: (u:V)) =
                (?(x:V) (y:V).
                     (z:V) = (pair:V->V->V) (x:V) (y:V) /\
                     (x:V) <: (s:V) /\
                     (y:V) <: (t:V)))) [40]
  proof
    assume ~(isaset:V->bool) (s:V) [41];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [EMPTY_EXISTS; MEMBERS_ISASET]),41;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "isaset s")),2,40;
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
!(s:V).
    (isaset:V->bool) (s:V) /\ (e:I) IN (set:V->I->bool) (s:V)
    ==> (?(x:V).
             (e:I) = (element:V->I) (x:V) /\
             (level:V->setlevel) (s:V) =
             (Powerset:setlevel->setlevel) ((level:V->setlevel) (x:V)) /\
             (x:V) <: (s:V)) [1]
proof
  !(s:V).
      (e:I) IN (set:V->I->bool) (s:V)
      ==> (isaset:V->bool) (s:V)
      ==> (?(x:V).
               (e:I) = (element:V->I) (x:V) /\
               (level:V->setlevel) (s:V) =
               (Powerset:setlevel->setlevel)
               ((level:V->setlevel) (x:V)) /\
               (x:V) <: (s:V)) [2]
  proof
    let s be V;
    assume (e:I) IN (set:V->I->bool) (s:V) [3];
    assume (isaset:V->bool) (s:V) [4];
    !(l:setlevel).
        (level:V->setlevel) (s:V) =
        (Powerset:setlevel->setlevel) (l:setlevel)
        ==> (?(x:V).
                 (e:I) = (element:V->I) (x:V) /\
                 (level:V->setlevel) (s:V) =
                 (Powerset:setlevel->setlevel)
                 ((level:V->setlevel) (x:V)) /\
                 (x:V) <: (s:V)) [5]
    proof
      let l be setlevel;
      assume (level:V->setlevel) (s:V) =
             (Powerset:setlevel->setlevel) (l:setlevel) [6];
      (e:I) IN (setlevel:setlevel->I->bool) (l:setlevel) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SET_SUBSET_SETLEVEL; SUBSET; droplevel]),4,3,6;
      (e:I) =
      (element:V->I) ((mk_V:setlevel#I->V) ((l:setlevel),(e:I))) /\
      (level:V->setlevel) (s:V) =
      (Powerset:setlevel->setlevel)
      ((level:V->setlevel) ((mk_V:setlevel#I->V) ((l:setlevel),(e:I)))) /\
      (level:V->setlevel) (s:V) =
      (Powerset:setlevel->setlevel)
      ((level:V->setlevel) ((mk_V:setlevel#I->V) ((l:setlevel),(e:I)))) /\
      (element:V->I) ((mk_V:setlevel#I->V) ((l:setlevel),(e:I))) IN
      (set:V->I->bool) (s:V) [8] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN (parse_term "e IN setlevel l")
  (fun t -> ASM_SIMP_TAC [t; MK_V_CLAUSES])),4,3,6,7;
      (e:I) =
      (element:V->I) ((mk_V:setlevel#I->V) ((l:setlevel),(e:I))) /\
      (level:V->setlevel) (s:V) =
      (Powerset:setlevel->setlevel)
      ((level:V->setlevel) ((mk_V:setlevel#I->V) ((l:setlevel),(e:I)))) /\
      (mk_V:setlevel#I->V) ((l:setlevel),(e:I)) <: (s:V) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [inset]),4,3,6,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "mk_V(l,e)")),4,3,6,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "l:setlevel")) (REWRITE_RULE [isaset]))),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SUBSET_ALT = Miz3_inline.prove
 (`isaset s /\ isaset t
   ==> (s <=: t <=> (level s = level t) /\ set(s) SUBSET set(t))`,
  ("@binding:Model/modelset.ml:556:4:SUBSET_ALT:0", {miz|parameter s t be V;
(isaset:V->bool) (s:V) /\ (isaset:V->bool) (t:V)
==> ((s:V) <=: (t:V)) =
    ((level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) /\
     (set:V->I->bool) (s:V) SUBSET (set:V->I->bool) (t:V)) [1]
proof
  (level:V->setlevel) (s:V) = (level:V->setlevel) (t:V)
  ==> (isaset:V->bool) (s:V) /\ (isaset:V->bool) (t:V)
  ==> ((level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) /\
       (!(x:V).
            (level:V->setlevel) (s:V) =
            (Powerset:setlevel->setlevel) ((level:V->setlevel) (x:V)) /\
            (element:V->I) (x:V) IN (set:V->I->bool) (s:V)
            ==> (level:V->setlevel) (t:V) =
                (Powerset:setlevel->setlevel)
                ((level:V->setlevel) (x:V)) /\
                (element:V->I) (x:V) IN (set:V->I->bool) (t:V))) =
      ((level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) /\
       (set:V->I->bool) (s:V) SUBSET (set:V->I->bool) (t:V)) [2]
  proof
    assume (level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) [3];
    (isaset:V->bool) (t:V)
    ==> (isaset:V->bool) (s:V)
    ==> (!(x:V).
             (level:V->setlevel) (t:V) =
             (Powerset:setlevel->setlevel) ((level:V->setlevel) (x:V)) /\
             (element:V->I) (x:V) IN (set:V->I->bool) (s:V)
             ==> (level:V->setlevel) (t:V) =
                 (Powerset:setlevel->setlevel)
                 ((level:V->setlevel) (x:V)) /\
                 (element:V->I) (x:V) IN (set:V->I->bool) (t:V)) =
        (!(x:I).
             (x:I) IN (set:V->I->bool) (s:V)
             ==> (x:I) IN (set:V->I->bool) (t:V)) [4]
    proof
      assume (isaset:V->bool) (t:V) [5];
      assume (isaset:V->bool) (s:V) [6];
      (!(x:V).
           (level:V->setlevel) (t:V) =
           (Powerset:setlevel->setlevel) ((level:V->setlevel) (x:V)) /\
           (element:V->I) (x:V) IN (set:V->I->bool) (s:V)
           ==> (level:V->setlevel) (t:V) =
               (Powerset:setlevel->setlevel)
               ((level:V->setlevel) (x:V)) /\
               (element:V->I) (x:V) IN (set:V->I->bool) (t:V))
      ==> (!(x:I).
               (x:I) IN (set:V->I->bool) (s:V)
               ==> (x:I) IN (set:V->I->bool) (t:V)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [IN_SET_ELEMENT]),3,6,5;
      (!(x:I).
           (x:I) IN (set:V->I->bool) (s:V)
           ==> (x:I) IN (set:V->I->bool) (t:V))
      ==> (!(x:V).
               (level:V->setlevel) (t:V) =
               (Powerset:setlevel->setlevel)
               ((level:V->setlevel) (x:V)) /\
               (element:V->I) (x:V) IN (set:V->I->bool) (s:V)
               ==> (level:V->setlevel) (t:V) =
                   (Powerset:setlevel->setlevel)
                   ((level:V->setlevel) (x:V)) /\
                   (element:V->I) (x:V) IN (set:V->I->bool) (t:V)) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),3,6,5;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),3,6,5,7,8;
    (isaset:V->bool) (s:V) /\ (isaset:V->bool) (t:V)
    ==> (!(x:V).
             (level:V->setlevel) (t:V) =
             (Powerset:setlevel->setlevel) ((level:V->setlevel) (x:V)) /\
             (element:V->I) (x:V) IN (set:V->I->bool) (s:V)
             ==> (level:V->setlevel) (t:V) =
                 (Powerset:setlevel->setlevel)
                 ((level:V->setlevel) (x:V)) /\
                 (element:V->I) (x:V) IN (set:V->I->bool) (t:V)) =
        (!(x:I).
             (x:I) IN (set:V->I->bool) (s:V)
             ==> (x:I) IN (set:V->I->bool) (t:V)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SUBSET]),3,9;
  ~((level:V->setlevel) (s:V) = (level:V->setlevel) (t:V))
  ==> (isaset:V->bool) (s:V) /\ (isaset:V->bool) (t:V)
  ==> ((level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) /\
       (!(x:V).
            (level:V->setlevel) (s:V) =
            (Powerset:setlevel->setlevel) ((level:V->setlevel) (x:V)) /\
            (element:V->I) (x:V) IN (set:V->I->bool) (s:V)
            ==> (level:V->setlevel) (t:V) =
                (Powerset:setlevel->setlevel)
                ((level:V->setlevel) (x:V)) /\
                (element:V->I) (x:V) IN (set:V->I->bool) (t:V))) =
      ((level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) /\
       (set:V->I->bool) (s:V) SUBSET (set:V->I->bool) (t:V)) [10]
  proof
    assume ~((level:V->setlevel) (s:V) = (level:V->setlevel) (t:V)) [11];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SUBSET]),11;
  (isaset:V->bool) (s:V) /\ (isaset:V->bool) (t:V)
  ==> ((level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) /\
       (!(x:V).
            (level:V->setlevel) (s:V) =
            (Powerset:setlevel->setlevel) ((level:V->setlevel) (x:V)) /\
            (element:V->I) (x:V) IN (set:V->I->bool) (s:V)
            ==> (level:V->setlevel) (t:V) =
                (Powerset:setlevel->setlevel)
                ((level:V->setlevel) (x:V)) /\
                (element:V->I) (x:V) IN (set:V->I->bool) (t:V))) =
      ((level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) /\
       (set:V->I->bool) (s:V) SUBSET (set:V->I->bool) (t:V)) [12]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "level s = level t")),2,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [subset_def; inset]),12;
|miz}));;

let SUBSET_ANTISYM_LEVEL = Miz3_inline.prove
 (`!s t. isaset s /\ isaset t /\ s <=: t /\ t <=: s ==> (s = t)`,
  ("@binding:Model/modelset.ml:564:4:SUBSET_ANTISYM_LEVEL:0", {miz|!(s:V) (t:V).
    (isaset:V->bool) (s:V) /\
    (isaset:V->bool) (t:V) /\
    (s:V) <=: (t:V) /\
    (t:V) <=: (s:V)
    ==> (s:V) = (t:V) [1]
proof
  let s t be V;
  (isaset:V->bool) (t:V)
  ==> (isaset:V->bool) (s:V)
  ==> (s:V) <=: (t:V) /\ (t:V) <=: (s:V)
  ==> (s:V) = (t:V) [2]
  proof
    assume (isaset:V->bool) (t:V) [3];
    assume (isaset:V->bool) (s:V) [4];
    (set:V->I->bool) (t:V) SUBSET (set:V->I->bool) (s:V)
    ==> (level:V->setlevel) (t:V) = (level:V->setlevel) (s:V)
    ==> (set:V->I->bool) (s:V) SUBSET (set:V->I->bool) (t:V)
    ==> (level:V->setlevel) (s:V) = (level:V->setlevel) (t:V)
    ==> (element:V->I) (t:V) =
        (I_SET:(I->bool)->(I->bool)->I)
        ((setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (t:V))))
        ((set:V->I->bool) (t:V))
    ==> (set:V->I->bool) (t:V) SUBSET
        (setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (t:V)))
    ==> (element:V->I) (s:V) =
        (I_SET:(I->bool)->(I->bool)->I)
        ((setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))))
        ((set:V->I->bool) (s:V))
    ==> (set:V->I->bool) (s:V) SUBSET
        (setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V)))
    ==> (s:V) = (t:V) [5]
    proof
      assume (set:V->I->bool) (t:V) SUBSET (set:V->I->bool) (s:V) [6];
      assume (level:V->setlevel) (t:V) = (level:V->setlevel) (s:V) [7];
      assume (set:V->I->bool) (s:V) SUBSET (set:V->I->bool) (t:V) [8];
      assume (level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) [9];
      assume (element:V->I) (t:V) =
             (I_SET:(I->bool)->(I->bool)->I)
             ((setlevel:setlevel->I->bool)
             ((droplevel:setlevel->setlevel)
             ((level:V->setlevel) (t:V))))
             ((set:V->I->bool) (t:V)) [10];
      assume (set:V->I->bool) (t:V) SUBSET
             (setlevel:setlevel->I->bool)
             ((droplevel:setlevel->setlevel)
             ((level:V->setlevel) (t:V))) [11];
      assume (element:V->I) (s:V) =
             (I_SET:(I->bool)->(I->bool)->I)
             ((setlevel:setlevel->I->bool)
             ((droplevel:setlevel->setlevel)
             ((level:V->setlevel) (s:V))))
             ((set:V->I->bool) (s:V)) [12];
      assume (set:V->I->bool) (s:V) SUBSET
             (setlevel:setlevel->I->bool)
             ((droplevel:setlevel->setlevel)
             ((level:V->setlevel) (s:V))) [13];
      (element:V->I) (s:V) = (element:V->I) (t:V) [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET_ANTISYM]),4,3,13,12,11,10,9,8,7,6;
      (level:V->setlevel) (s:V),(element:V->I) (s:V) =
      (level:V->setlevel) (t:V),(element:V->I) (t:V) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (BINOP_TAC),4,3,13,12,11,10,9,8,7,6,9,14;
      (mk_V:setlevel#I->V)
      ((level:V->setlevel) (s:V),(element:V->I) (s:V)) =
      (mk_V:setlevel#I->V)
      ((level:V->setlevel) (t:V),(element:V->I) (t:V)) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,13,12,11,10,9,8,7,6,15;
      (mk_V:setlevel#I->V)
      ((level:V->setlevel) (t:V),(element:V->I) (t:V)) =
      (t:V)
      ==> (mk_V:setlevel#I->V)
          ((level:V->setlevel) (s:V),(element:V->I) (s:V)) =
          (s:V)
      ==> (s:V) = (t:V) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN ((o) SUBST1_TAC SYM))),4,3,13,12,11,10,9,8,7,6,16;
      (mk_V:setlevel#I->V)
      ((level:V->setlevel) (s:V),(element:V->I) (s:V)) =
      (s:V)
      ==> (s:V) = (t:V) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "t:V") SET)),4,3,13,12,11,10,9,8,7,6,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "s:V") SET)),4,3,13,12,11,10,9,8,7,6,18;
    (set:V->I->bool) (s:V) SUBSET
    (setlevel:setlevel->I->bool)
    ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))) /\
    (element:V->I) (s:V) =
    (I_SET:(I->bool)->(I->bool)->I)
    ((setlevel:setlevel->I->bool)
    ((droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V))))
    ((set:V->I->bool) (s:V))
    ==> (set:V->I->bool) (t:V) SUBSET
        (setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (t:V))) /\
        (element:V->I) (t:V) =
        (I_SET:(I->bool)->(I->bool)->I)
        ((setlevel:setlevel->I->bool)
        ((droplevel:setlevel->setlevel) ((level:V->setlevel) (t:V))))
        ((set:V->I->bool) (t:V))
    ==> ((level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) /\
         (set:V->I->bool) (s:V) SUBSET (set:V->I->bool) (t:V)) /\
        (level:V->setlevel) (t:V) = (level:V->setlevel) (s:V) /\
        (set:V->I->bool) (t:V) SUBSET (set:V->I->bool) (s:V)
    ==> (s:V) = (t:V) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,3,5;
    ((level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) /\
     (set:V->I->bool) (s:V) SUBSET (set:V->I->bool) (t:V)) /\
    (level:V->setlevel) (t:V) = (level:V->setlevel) (s:V) /\
    (set:V->I->bool) (t:V) SUBSET (set:V->I->bool) (s:V)
    ==> (s:V) = (t:V) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EVERY_ASSUM ((o) ((o) MP_TAC GSYM) (MATCH_MP SET_DECOMP))),4,3,19;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [SUBSET_ALT]),4,3,20;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 2 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),2;
|miz}));;

let EXTENSIONALITY_LEVEL = Miz3_inline.prove
 (`!s t. isaset s /\ isaset t /\ (level s = level t) /\ (!x. x <: s <=> x <: t)
         ==> (s = t)`,
  ("@binding:Model/modelset.ml:575:4:EXTENSIONALITY_LEVEL:0", {miz|!(s:V) (t:V).
    (isaset:V->bool) (s:V) /\
    (isaset:V->bool) (t:V) /\
    (level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) /\
    (!(x:V). ((x:V) <: (s:V)) = ((x:V) <: (t:V)))
    ==> (s:V) = (t:V) [1] by MESON_TAC [SUBSET_ANTISYM_LEVEL; subset_def];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And hence for any nonempty sets.                                          *)
(* ------------------------------------------------------------------------- *)

let EXTENSIONALITY_NONEMPTY = Miz3_inline.prove
 (`!s t. (?x. x <: s) /\ (?x. x <: t) /\ (!x. x <: s <=> x <: t)
         ==> (s = t)`,
  ("@binding:Model/modelset.ml:584:4:EXTENSIONALITY_NONEMPTY:0", {miz|!(s:V) (t:V).
    (?(x:V). (x:V) <: (s:V)) /\
    (?(x:V). (x:V) <: (t:V)) /\
    (!(x:V). ((x:V) <: (s:V)) = ((x:V) <: (t:V)))
    ==> (s:V) = (t:V) [1]
proof
  !(x':V) (x:V) (s:V) (t:V).
      (!(x:V). ((x:V) <: (s:V)) = ((x:V) <: (t:V)))
      ==> (x':V) <: (t:V)
      ==> (x:V) <: (s:V)
      ==> (s:V) = (t:V) [2]
  proof
    let x' x s t be V;
    assume !(x:V). ((x:V) <: (s:V)) = ((x:V) <: (t:V)) [3];
    assume (x':V) <: (t:V) [4];
    assume (x:V) <: (s:V) [5];
    (isaset:V->bool) (s:V) /\
    (isaset:V->bool) (t:V) /\
    (level:V->setlevel) (s:V) = (level:V->setlevel) (t:V) /\
    (!(x:V). ((x:V) <: (s:V)) = ((x:V) <: (t:V))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [MEMBERS_ISASET; inset]),5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EXTENSIONALITY_LEVEL),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Union set exists. I don't need this but if might be a sanity check.       *)
(* ------------------------------------------------------------------------- *)

let UNION_EXISTS = Miz3_inline.prove
 (`!s. ?t. (level t = droplevel(level s)) /\
           !x. x <: t <=> ?u. x <: u /\ u <: s`,
  ("@binding:Model/modelset.ml:594:4:UNION_EXISTS:0", {miz|!(s:V).
    ?(t:V).
        (level:V->setlevel) (t:V) =
        (droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
        (!(x:V).
             ((x:V) <: (t:V)) =
             (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V))) [1]
proof
  let s be V;
  (isaset:V->bool) (s:V)
  ==> (?(t:V).
           (level:V->setlevel) (t:V) =
           (droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
           (!(x:V).
                ((x:V) <: (t:V)) =
                (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)))) [2]
  proof
    assume (isaset:V->bool) (s:V) [3];
    !(l:setlevel).
        (level:V->setlevel) (s:V) =
        (Powerset:setlevel->setlevel) (l:setlevel)
        ==> (?(t:V).
                 (level:V->setlevel) (t:V) =
                 (droplevel:setlevel->setlevel)
                 ((level:V->setlevel) (s:V)) /\
                 (!(x:V).
                      ((x:V) <: (t:V)) =
                      (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)))) [4]
    proof
      let l be setlevel;
      assume (level:V->setlevel) (s:V) =
             (Powerset:setlevel->setlevel) (l:setlevel) [5];
      (?(m:setlevel).
           (l:setlevel) = (Powerset:setlevel->setlevel) (m:setlevel))
      ==> (?(t:V).
               (level:V->setlevel) (t:V) = (l:setlevel) /\
               (!(x:V).
                    ((x:V) <: (t:V)) =
                    (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)))) [6]
      proof
        assume ?(m:setlevel).
                   (l:setlevel) =
                   (Powerset:setlevel->setlevel) (m:setlevel) [7];
        !(m:setlevel).
            (level:V->setlevel) (s:V) =
            (Powerset:setlevel->setlevel)
            ((Powerset:setlevel->setlevel) (m:setlevel))
            ==> (?(t:V).
                     (level:V->setlevel) (t:V) =
                     (Powerset:setlevel->setlevel) (m:setlevel) /\
                     (!(x:V).
                          ((x:V) <: (t:V)) =
                          (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)))) [8]
        proof
          let m be setlevel;
          assume (level:V->setlevel) (s:V) =
                 (Powerset:setlevel->setlevel)
                 ((Powerset:setlevel->setlevel) (m:setlevel)) [9];
          !(t:V).
              (!(x:V).
                   ((x:V) <: (t:V)) =
                   ((level:V->setlevel) (x:V) = (m:setlevel) /\
                    (element:V->I) (x:V) IN
                    (setlevel:setlevel->I->bool) (m:setlevel)))
              ==> (level:V->setlevel) (t:V) =
                  (Powerset:setlevel->setlevel) (m:setlevel)
              ==> (?(t:V).
                       (level:V->setlevel) (t:V) =
                       (Powerset:setlevel->setlevel) (m:setlevel) /\
                       (!(x:V).
                            ((x:V) <: (t:V)) =
                            (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)))) [10]
          proof
            let t be V;
            assume !(x:V).
                       ((x:V) <: (t:V)) =
                       ((level:V->setlevel) (x:V) = (m:setlevel) /\
                        (element:V->I) (x:V) IN
                        (setlevel:setlevel->I->bool) (m:setlevel)) [11];
            assume (level:V->setlevel) (t:V) =
                   (Powerset:setlevel->setlevel) (m:setlevel) [12];
            !(t':V).
                (level:V->setlevel) (t':V) = (level:V->setlevel) (t:V) /\
                (!(x:V).
                     ((x:V) <: (t':V)) =
                     ((x:V) <: (t:V) /\
                      (\(x:V).
                           ?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V))
                      (x:V)))
                ==> (level:V->setlevel) (t':V) =
                    (Powerset:setlevel->setlevel) (m:setlevel) /\
                    (!(x:V).
                         ((x:V) <: (t':V)) =
                         (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V))) [13]
            proof
              let t' be V;
              (!(x:V).
                   ((x:V) <: (t':V)) =
                   ((x:V) <: (t:V) /\
                    (\(x:V). ?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V))
                    (x:V)))
              ==> (level:V->setlevel) (t':V) =
                  (level:V->setlevel) (t:V)
              ==> (level:V->setlevel) (t':V) =
                  (Powerset:setlevel->setlevel) (m:setlevel) /\
                  (!(x:V).
                       ((x:V) <: (t':V)) =
                       (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V))) [14]
              proof
                assume !(x:V).
                           ((x:V) <: (t':V)) =
                           ((x:V) <: (t:V) /\
                            (\(x:V).
                                 ?(u:V).
                                     (x:V) <: (u:V) /\ (u:V) <: (s:V))
                            (x:V)) [15];
                assume (level:V->setlevel) (t':V) =
                       (level:V->setlevel) (t:V) [16];
                !(x:V).
                    (((level:V->setlevel) (x:V) = (m:setlevel) /\
                      (element:V->I) (x:V) IN
                      (setlevel:setlevel->I->bool) (m:setlevel)) /\
                     (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V))) =
                    (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)) [17]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [inset; ELEMENT_IN_LEVEL; setlevel_INJ])),3,9,12,11,16,15;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),3,9,12,11,16,15,17;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC)),3,9,12,11,14;
            (?(t':V).
                 (level:V->setlevel) (t':V) = (level:V->setlevel) (t:V) /\
                 (!(x:V).
                      ((x:V) <: (t':V)) =
                      ((x:V) <: (t:V) /\
                       (\(x:V).
                            ?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V))
                       (x:V))))
            ==> (?(t:V).
                     (level:V->setlevel) (t:V) =
                     (Powerset:setlevel->setlevel) (m:setlevel) /\
                     (!(x:V).
                          ((x:V) <: (t:V)) =
                          (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)))) [18]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS)),3,9,12,11,13;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "t:V"; parse_term "\\x. ?u. x <: u /\\ u <: s"]
     COMPREHENSION_EXISTS)),3,9,12,11,18;
          (?(s:V).
               (level:V->setlevel) (s:V) =
               (Powerset:setlevel->setlevel) (m:setlevel) /\
               (!(x:V).
                    ((x:V) <: (s:V)) =
                    ((level:V->setlevel) (x:V) = (m:setlevel) /\
                     (element:V->I) (x:V) IN
                     (setlevel:setlevel->I->bool) (m:setlevel))))
          ==> (?(t:V).
                   (level:V->setlevel) (t:V) =
                   (Powerset:setlevel->setlevel) (m:setlevel) /\
                   (!(x:V).
                        ((x:V) <: (t:V)) =
                        (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)))) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:V") STRIP_ASSUME_TAC)),3,9,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "m:setlevel") SETLEVEL_EXISTS)),3,9,19;
        ?(t:V).
            (level:V->setlevel) (t:V) = (l:setlevel) /\
            (!(x:V).
                 ((x:V) <: (t:V)) =
                 (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V))) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "m:setlevel") SUBST_ALL_TAC)),3,5,7,8;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,5,7,20;
      ~(?(m:setlevel).
            (l:setlevel) = (Powerset:setlevel->setlevel) (m:setlevel))
      ==> (?(t:V).
               (level:V->setlevel) (t:V) = (l:setlevel) /\
               (!(x:V).
                    ((x:V) <: (t:V)) =
                    (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)))) [21]
      proof
        assume ~(?(m:setlevel).
                     (l:setlevel) =
                     (Powerset:setlevel->setlevel) (m:setlevel)) [22];
        !(s':V).
            (!(x:V). ~((x:V) <: (s':V)))
            ==> (level:V->setlevel) (s':V) = (l:setlevel)
            ==> (level:V->setlevel) (s':V) = (l:setlevel) [23]
        proof
          let s' be V;
          assume !(x:V). ~((x:V) <: (s':V)) [24];
          assume (level:V->setlevel) (s':V) = (l:setlevel) [25];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,5,22,25,24;
        !(s':V) (x:V).
            (!(x:V). ~((x:V) <: (s':V)))
            ==> (level:V->setlevel) (s':V) = (l:setlevel)
            ==> ((x:V) <: (s':V)) =
                (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)) [26]
        proof
          let s' x be V;
          assume !(x:V). ~((x:V) <: (s':V)) [27];
          assume (level:V->setlevel) (s':V) = (l:setlevel) [28];
          ~(?(u:V).
                ((level:V->setlevel) (u:V) =
                 (Powerset:setlevel->setlevel)
                 ((level:V->setlevel) (x:V)) /\
                 (element:V->I) (x:V) IN (set:V->I->bool) (u:V)) /\
                (level:V->setlevel) (s:V) =
                (Powerset:setlevel->setlevel)
                ((level:V->setlevel) (u:V)) /\
                (element:V->I) (u:V) IN (set:V->I->bool) (s:V)) [29]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [setlevel_INJ]),3,5,22,28,27;
          ~(?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [inset]),3,5,22,28,27,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,22,28,27,30;
        !(s':V).
            (level:V->setlevel) (s':V) = (l:setlevel) /\
            (!(x:V). ~((x:V) <: (s':V)))
            ==> (level:V->setlevel) (s':V) = (l:setlevel) /\
                (!(x:V).
                     ((x:V) <: (s':V)) =
                     (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V))) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),3,5,22,23,26;
        (?(s:V).
             (level:V->setlevel) (s:V) = (l:setlevel) /\
             (!(x:V). ~((x:V) <: (s:V))))
        ==> (?(t:V).
                 (level:V->setlevel) (t:V) = (l:setlevel) /\
                 (!(x:V).
                      ((x:V) <: (t:V)) =
                      (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)))) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,5,22,31;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "l:setlevel") EMPTY_EXISTS)),3,5,22,32;
      ?(t:V).
          (level:V->setlevel) (t:V) = (l:setlevel) /\
          (!(x:V).
               ((x:V) <: (t:V)) =
               (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V))) [33]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "?m. l = Powerset m")),3,5,6,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [droplevel]),3,5,33;
    ?(t:V).
        (level:V->setlevel) (t:V) =
        (droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
        (!(x:V).
             ((x:V) <: (t:V)) =
             (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V))) [34]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "l:setlevel")) (REWRITE_RULE [isaset]))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),3,34;
  ~(isaset:V->bool) (s:V)
  ==> (?(t:V).
           (level:V->setlevel) (t:V) =
           (droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
           (!(x:V).
                ((x:V) <: (t:V)) =
                (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)))) [35]
  proof
    assume ~(isaset:V->bool) (s:V) [36];
    !(s':V).
        (level:V->setlevel) (s':V) =
        (droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
        (!(x:V). ~((x:V) <: (s':V)))
        ==> (level:V->setlevel) (s':V) =
            (droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
            (!(x:V).
                 ((x:V) <: (s':V)) =
                 (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V))) [37]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MEMBERS_ISASET]),36;
    (?(s':V).
         (level:V->setlevel) (s':V) =
         (droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
         (!(x:V). ~((x:V) <: (s':V))))
    ==> (?(t:V).
             (level:V->setlevel) (t:V) =
             (droplevel:setlevel->setlevel) ((level:V->setlevel) (s:V)) /\
             (!(x:V).
                  ((x:V) <: (t:V)) =
                  (?(u:V). (x:V) <: (u:V) /\ (u:V) <: (s:V)))) [38]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),36,37;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "droplevel(level s)") EMPTY_EXISTS)),36,38;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "isaset s")),2,35;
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
  ("@binding:Model/modelset.ml:634:4:IN_BOOL:0", {miz|!(x:V).
    ((x:V) <: (boolset:V)) = ((x:V) = (True:V) \/ (x:V) = (False:V)) [1]
proof
  !(x:I).
      (?(x':bool). (x:I) = (I_BOOL:bool->I) (x':bool)) =
      ((x:I) = (I_BOOL:bool->I) (F:bool) \/
       (x:I) = (I_BOOL:bool->I) (T:bool)) [2] by MESON_TAC [I_BOOL];
  (IMAGE:(bool->I)->(bool->bool)->I->bool) (I_BOOL:bool->I) (:bool) =
  {(I_BOOL:bool->I) (F:bool), (I_BOOL:bool->I) (T:bool)} [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_UNIV; IN_INSERT; NOT_IN_EMPTY]),2;
  !(x:V).
      ((Ur_bool:setlevel) = (level:V->setlevel) (x:V) /\
       (element:V->I) (x:V) IN
       {(I_BOOL:bool->I) (F:bool), (I_BOOL:bool->I) (T:bool)}) =
      ((x:V) =
       (mk_V:setlevel#I->V)
       ((Ur_bool:setlevel),(I_BOOL:bool->I) (T:bool)) \/
       (x:V) =
       (mk_V:setlevel#I->V)
       ((Ur_bool:setlevel),(I_BOOL:bool->I) (F:bool))) [4]
  proof
    let x be V;
    !(b:bool).
        ?(x:bool).
            (I_BOOL:bool->I) (b:bool) = (I_BOOL:bool->I) (x:bool) [5]
      from MESON_TAC [];
    !(b:bool).
        (I_BOOL:bool->I) (b:bool) IN
        (setlevel:setlevel->I->bool) (Ur_bool:setlevel) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [setlevel; IN_IMAGE; IN_UNIV]),5;
    (!(b:bool).
         (I_BOOL:bool->I) (b:bool) IN
         (setlevel:setlevel->I->bool) (Ur_bool:setlevel))
    ==> ((Ur_bool:setlevel) = (level:V->setlevel) (x:V) /\
         ((element:V->I) (x:V) = (I_BOOL:bool->I) (F:bool) \/
          (element:V->I) (x:V) = (I_BOOL:bool->I) (T:bool))) =
        ((mk_V:setlevel#I->V)
         ((level:V->setlevel) (x:V),(element:V->I) (x:V)) =
         (mk_V:setlevel#I->V)
         ((Ur_bool:setlevel),(I_BOOL:bool->I) (T:bool)) \/
         (mk_V:setlevel#I->V)
         ((level:V->setlevel) (x:V),(element:V->I) (x:V)) =
         (mk_V:setlevel#I->V)
         ((Ur_bool:setlevel),(I_BOOL:bool->I) (F:bool))) [7]
    proof
      assume !(b:bool).
             (I_BOOL:bool->I) (b:bool) IN
             (setlevel:setlevel->I->bool) (Ur_bool:setlevel) [8];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [V_TYBIJ; ELEMENT_IN_LEVEL; PAIR_EQ]),8;
    ((Ur_bool:setlevel) = (level:V->setlevel) (x:V) /\
     ((element:V->I) (x:V) = (I_BOOL:bool->I) (F:bool) \/
      (element:V->I) (x:V) = (I_BOOL:bool->I) (T:bool))) =
    ((mk_V:setlevel#I->V)
     ((level:V->setlevel) (x:V),(element:V->I) (x:V)) =
     (mk_V:setlevel#I->V)
     ((Ur_bool:setlevel),(I_BOOL:bool->I) (T:bool)) \/
     (mk_V:setlevel#I->V)
     ((level:V->setlevel) (x:V),(element:V->I) (x:V)) =
     (mk_V:setlevel#I->V)
     ((Ur_bool:setlevel),(I_BOOL:bool->I) (F:bool))) [9]
      by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "!b. (I_BOOL b) IN setlevel Ur_bool") ASSUME_TAC),6,7;
    ((Ur_bool:setlevel) = (level:V->setlevel) (x:V) /\
     (element:V->I) (x:V) IN
     {(I_BOOL:bool->I) (F:bool), (I_BOOL:bool->I) (T:bool)}) =
    ((mk_V:setlevel#I->V)
     ((level:V->setlevel) (x:V),(element:V->I) (x:V)) =
     (mk_V:setlevel#I->V)
     ((Ur_bool:setlevel),(I_BOOL:bool->I) (T:bool)) \/
     (mk_V:setlevel#I->V)
     ((level:V->setlevel) (x:V),(element:V->I) (x:V)) =
     (mk_V:setlevel#I->V)
     ((Ur_bool:setlevel),(I_BOOL:bool->I) (F:bool))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),9;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV BINOP_CONV) LAND_CONV) [GSYM SET]),10;
  !(x:V).
      ((Ur_bool:setlevel) = (level:V->setlevel) (x:V) /\
       (element:V->I) (x:V) IN
       (IMAGE:(bool->I)->(bool->bool)->I->bool) (I_BOOL:bool->I)
       (:bool)) =
      ((x:V) =
       (mk_V:setlevel#I->V)
       ((Ur_bool:setlevel),(I_BOOL:bool->I) (T:bool)) \/
       (x:V) =
       (mk_V:setlevel#I->V)
       ((Ur_bool:setlevel),(I_BOOL:bool->I) (F:bool))) [11] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "IMAGE I_BOOL UNIV = {I_BOOL F,I_BOOL T}")
  SUBST1_TAC),3,4;
  !(x:V).
      ((Powerset:setlevel->setlevel) (Ur_bool:setlevel) =
       (Powerset:setlevel->setlevel) ((level:V->setlevel) (x:V)) /\
       (element:V->I) (x:V) IN
       (setlevel:setlevel->I->bool) (Ur_bool:setlevel)) =
      ((x:V) =
       (mk_V:setlevel#I->V)
       ((Ur_bool:setlevel),(I_BOOL:bool->I) (T:bool)) \/
       (x:V) =
       (mk_V:setlevel#I->V)
       ((Ur_bool:setlevel),(I_BOOL:bool->I) (F:bool))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [setlevel_INJ; setlevel]),11;
  !(x:V).
      ((level:V->setlevel)
       ((mk_V:setlevel#I->V)
       ((Powerset:setlevel->setlevel) (Ur_bool:setlevel),
        (I_SET:(I->bool)->(I->bool)->I)
        ((setlevel:setlevel->I->bool) (Ur_bool:setlevel))
        ((setlevel:setlevel->I->bool) (Ur_bool:setlevel)))) =
       (Powerset:setlevel->setlevel) ((level:V->setlevel) (x:V)) /\
       (element:V->I) (x:V) IN
       (set:V->I->bool)
       ((mk_V:setlevel#I->V)
       ((Powerset:setlevel->setlevel) (Ur_bool:setlevel),
        (I_SET:(I->bool)->(I->bool)->I)
        ((setlevel:setlevel->I->bool) (Ur_bool:setlevel))
        ((setlevel:setlevel->I->bool) (Ur_bool:setlevel))))) =
      ((x:V) =
       (mk_V:setlevel#I->V)
       ((Ur_bool:setlevel),(I_BOOL:bool->I) (T:bool)) \/
       (x:V) =
       (mk_V:setlevel#I->V)
       ((Ur_bool:setlevel),(I_BOOL:bool->I) (F:bool))) [13]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MK_V_SET; SUBSET_REFL]),12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [inset; boolset; true_def; false_def]),13;
|miz}));;

let TRUE_NE_FALSE = Miz3_inline.prove
 (`~(True = False)`,
  ("@binding:Model/modelset.ml:650:4:TRUE_NE_FALSE:0", {miz|~((True:V) = (False:V)) [1]
proof
  !(b:bool).
      ?(x:bool). (I_BOOL:bool->I) (b:bool) = (I_BOOL:bool->I) (x:bool) [2]
    by MESON_TAC [];
  !(b:bool).
      (I_BOOL:bool->I) (b:bool) IN
      (setlevel:setlevel->I->bool) (Ur_bool:setlevel) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [setlevel; IN_IMAGE; IN_UNIV]),2;
  (!(b:bool).
       (I_BOOL:bool->I) (b:bool) IN
       (setlevel:setlevel->I->bool) (Ur_bool:setlevel))
  ==> (dest_V:V->setlevel#I)
      ((mk_V:setlevel#I->V)
      ((Ur_bool:setlevel),(I_BOOL:bool->I) (T:bool))) =
      (dest_V:V->setlevel#I)
      ((mk_V:setlevel#I->V)
      ((Ur_bool:setlevel),(I_BOOL:bool->I) (F:bool)))
  ==> (F:bool) [4]
  proof
    assume !(b:bool).
               (I_BOOL:bool->I) (b:bool) IN
               (setlevel:setlevel->I->bool) (Ur_bool:setlevel) [5];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [V_TYBIJ; I_BOOL; PAIR_EQ]),5;
  (dest_V:V->setlevel#I)
  ((mk_V:setlevel#I->V) ((Ur_bool:setlevel),(I_BOOL:bool->I) (T:bool))) =
  (dest_V:V->setlevel#I)
  ((mk_V:setlevel#I->V) ((Ur_bool:setlevel),(I_BOOL:bool->I) (F:bool)))
  ==> (F:bool) [6]
    by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "!b. (I_BOOL b) IN setlevel Ur_bool") ASSUME_TAC),3,4;
  ~((mk_V:setlevel#I->V) ((Ur_bool:setlevel),(I_BOOL:bool->I) (T:bool)) =
    (mk_V:setlevel#I->V) ((Ur_bool:setlevel),(I_BOOL:bool->I) (F:bool))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "dest_V")))),6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [true_def; false_def]),7;
|miz}));;

let BOOLEAN_EQ = Miz3_inline.prove
 (`!x y. x <: boolset /\ y <: boolset /\
         ((x = True) <=> (y = True))
         ==> (x = y)`,
  ("@binding:Model/modelset.ml:658:4:BOOLEAN_EQ:0", {miz|!(x:V) (y:V).
    (x:V) <: (boolset:V) /\
    (y:V) <: (boolset:V) /\
    ((x:V) = (True:V)) = (y:V) = (True:V)
    ==> (x:V) = (y:V) [1] by MESON_TAC [TRUE_NE_FALSE; IN_BOOL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Ind stuff.                                                                *)
(* ------------------------------------------------------------------------- *)

let indset = new_definition
 `indset = mk_V(Powerset Ur_ind,I_SET (setlevel Ur_ind) (setlevel Ur_ind))`;;

let INDSET_IND_MODEL = Miz3_inline.prove
 (`?f. (!i:ind_model. f(i) <: indset) /\ (!i j. (f i = f j) ==> (i = j))`,
  ("@binding:Model/modelset.ml:671:4:INDSET_IND_MODEL:0", {miz|?(f:ind_model->V).
    (!(i:ind_model). (f:ind_model->V) (i:ind_model) <: (indset:V)) /\
    (!(i:ind_model) (j:ind_model).
         (f:ind_model->V) (i:ind_model) =
         (f:ind_model->V) (j:ind_model)
         ==> (i:ind_model) = (j:ind_model)) [1]
proof
  !(i:ind_model).
      ?(x:ind_model).
          (I_IND:ind_model->I) (i:ind_model) =
          (I_IND:ind_model->I) (x:ind_model) [2] by MESON_TAC [];
  !(i:ind_model).
      (I_IND:ind_model->I) (i:ind_model) IN
      (setlevel:setlevel->I->bool) (Ur_ind:setlevel) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [setlevel; IN_IMAGE; IN_UNIV]),2;
  (!(i:ind_model).
       (I_IND:ind_model->I) (i:ind_model) IN
       (setlevel:setlevel->I->bool) (Ur_ind:setlevel))
  ==> (!(i:ind_model).
           (mk_V:setlevel#I->V)
           ((Ur_ind:setlevel),(I_IND:ind_model->I) (i:ind_model)) <:
           (indset:V)) /\
      (!(i:ind_model) (j:ind_model).
           (mk_V:setlevel#I->V)
           ((Ur_ind:setlevel),(I_IND:ind_model->I) (i:ind_model)) =
           (mk_V:setlevel#I->V)
           ((Ur_ind:setlevel),(I_IND:ind_model->I) (j:ind_model))
           ==> (i:ind_model) = (j:ind_model)) [4]
  proof
    assume !(i:ind_model).
               (I_IND:ind_model->I) (i:ind_model) IN
               (setlevel:setlevel->I->bool) (Ur_ind:setlevel) [5];
    !(i:ind_model) (j:ind_model).
        (mk_V:setlevel#I->V)
        ((Ur_ind:setlevel),(I_IND:ind_model->I) (i:ind_model)) =
        (mk_V:setlevel#I->V)
        ((Ur_ind:setlevel),(I_IND:ind_model->I) (j:ind_model))
        ==> (i:ind_model) = (j:ind_model) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [V_TYBIJ; I_IND; ELEMENT_IN_LEVEL; PAIR_EQ]),5;
    (!(i:ind_model).
         (mk_V:setlevel#I->V)
         ((Ur_ind:setlevel),(I_IND:ind_model->I) (i:ind_model)) <:
         (indset:V)) /\
    (!(i:ind_model) (j:ind_model).
         (mk_V:setlevel#I->V)
         ((Ur_ind:setlevel),(I_IND:ind_model->I) (i:ind_model)) =
         (mk_V:setlevel#I->V)
         ((Ur_ind:setlevel),(I_IND:ind_model->I) (j:ind_model))
         ==> (i:ind_model) = (j:ind_model)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [MK_V_SET; SUBSET_REFL; inset; indset; MK_V_CLAUSES]),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),5,7;
  (!(i:ind_model).
       (mk_V:setlevel#I->V)
       ((Ur_ind:setlevel),(I_IND:ind_model->I) (i:ind_model)) <:
       (indset:V)) /\
  (!(i:ind_model) (j:ind_model).
       (mk_V:setlevel#I->V)
       ((Ur_ind:setlevel),(I_IND:ind_model->I) (i:ind_model)) =
       (mk_V:setlevel#I->V)
       ((Ur_ind:setlevel),(I_IND:ind_model->I) (j:ind_model))
       ==> (i:ind_model) = (j:ind_model)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "!i. (I_IND i) IN setlevel Ur_ind") ASSUME_TAC),3,4;
  (!(i:ind_model).
       (\(i:ind_model).
            (mk_V:setlevel#I->V)
            ((Ur_ind:setlevel),(I_IND:ind_model->I) (i:ind_model)))
       (i:ind_model) <:
       (indset:V)) /\
  (!(i:ind_model) (j:ind_model).
       (\(i:ind_model).
            (mk_V:setlevel#I->V)
            ((Ur_ind:setlevel),(I_IND:ind_model->I) (i:ind_model)))
       (i:ind_model) =
       (\(i:ind_model).
            (mk_V:setlevel#I->V)
            ((Ur_ind:setlevel),(I_IND:ind_model->I) (i:ind_model)))
       (j:ind_model)
       ==> (i:ind_model) = (j:ind_model)) [9]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),8;
qed
  by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\i. mk_V(Ur_ind,I_IND i)")),9;
|miz}));;

let INDSET_INHABITED = Miz3_inline.prove
 (`?x. x <: indset`,
  ("@binding:Model/modelset.ml:679:4:INDSET_INHABITED:0", {miz|?(x:V). (x:V) <: (indset:V) [1] by MESON_TAC [INDSET_IND_MODEL];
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
  ("@binding:Model/modelset.ml:697:4:IN_POWERSET:0", {miz|!(x:V) (s:V). ((x:V) <: (powerset:V->V) (s:V)) = ((x:V) <=: (s:V)) [1] by MESON_TAC [POWERSET];
|miz}));;

let IN_CARTPRODUCT = Miz3_inline.prove
 (`!z s t. z <: cartproduct s t <=> ?x y. (z = pair x y) /\ x <: s /\ y <: t`,
  ("@binding:Model/modelset.ml:701:4:IN_CARTPRODUCT:0", {miz|!(z:V) (s:V) (t:V).
    ((z:V) <: (cartproduct:V->V->V) (s:V) (t:V)) =
    (?(x:V) (y:V).
         (z:V) = (pair:V->V->V) (x:V) (y:V) /\
         (x:V) <: (s:V) /\
         (y:V) <: (t:V)) [1] by MESON_TAC [CARTPRODUCT];
|miz}));;

let IN_COMPREHENSION = Miz3_inline.prove
 (`!p s x. x <: s suchthat p <=> x <: s /\ p x`,
  ("@binding:Model/modelset.ml:705:4:IN_COMPREHENSION:0", {miz|!(p:V->bool) (s:V) (x:V).
    ((x:V) <: (s:V) suchthat (p:V->bool)) =
    ((x:V) <: (s:V) /\ (p:V->bool) (x:V)) [1] by MESON_TAC [SUCHTHAT];
|miz}));;

let CARTPRODUCT_INHABITED = Miz3_inline.prove
 (`(?x. x <: s) /\ (?y. y <: t) ==> ?z. z <: cartproduct s t`,
  ("@binding:Model/modelset.ml:709:4:CARTPRODUCT_INHABITED:0", {miz|parameter s t be V;
(?(x:V). (x:V) <: (s:V)) /\ (?(y:V). (y:V) <: (t:V))
==> (?(z:V). (z:V) <: (cartproduct:V->V->V) (s:V) (t:V)) [1] by MESON_TAC [IN_CARTPRODUCT];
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
!(x:V) (s:V) (t:V).
    (x:V) <: (s:V) /\ (f:V->V) (x:V) <: (t:V)
    ==> (apply:V->V->V)
        ((abstract:V->V->(V->V)->V) (s:V) (t:V) (f:V->V))
        (x:V) =
        (f:V->V) (x:V) [1]
proof
  !(s:V) (t:V) (x:V).
      (f:V->V) (x:V) <: (t:V)
      ==> (x:V) <: (s:V)
      ==> (apply:V->V->V)
          ((abstract:V->V->(V->V)->V) (s:V) (t:V) (f:V->V))
          (x:V) =
          (f:V->V) (x:V) [2]
  proof
    let s t x be V;
    assume (f:V->V) (x:V) <: (t:V) [3];
    assume (x:V) <: (s:V) [4];
    !(y:V).
        ((?(x':V) (y':V).
              ((x:V) = (x':V) /\ (y:V) = (y':V)) /\
              (x':V) <: (s:V) /\
              (y':V) <: (t:V)) /\
         (!(x':V) (y':V).
              (x':V) = (x:V) /\ (y':V) = (y:V)
              ==> (y':V) = (f:V->V) (x':V))) =
        (y:V) =
        (f:V->V) (x:V) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    !(y:V).
        (\(y:V).
             (?(x':V) (y':V).
                  (pair:V->V->V) (x:V) (y:V) =
                  (pair:V->V->V) (x':V) (y':V) /\
                  (x':V) <: (s:V) /\
                  (y':V) <: (t:V)) /\
             (!(x':V) (y':V).
                  (pair:V->V->V) (x':V) (y':V) =
                  (pair:V->V->V) (x:V) (y:V)
                  ==> (y':V) = (f:V->V) (x':V)))
        (y:V) =
        (y:V) =
        (f:V->V) (x:V) [6]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PAIR_INJ])),4,3,5;
    (@(y:V).
         (?(x':V) (y':V).
              (pair:V->V->V) (x:V) (y:V) = (pair:V->V->V) (x':V) (y':V) /\
              (x':V) <: (s:V) /\
              (y':V) <: (t:V)) /\
         (!(x':V) (y':V).
              (pair:V->V->V) (x':V) (y':V) = (pair:V->V->V) (x:V) (y:V)
              ==> (y':V) = (f:V->V) (x':V))) =
    (f:V->V) (x:V) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [apply_def; abstract; IN_CARTPRODUCT; SUCHTHAT]),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let APPLY_IN_RANSPACE = Miz3_inline.prove
 (`!f x s t. x <: s /\ f <: funspace s t ==> apply f x <: t`,
  ("@binding:Model/modelset.ml:736:4:APPLY_IN_RANSPACE:0", {miz|!(f:V) (x:V) (s:V) (t:V).
    (x:V) <: (s:V) /\ (f:V) <: (funspace:V->V->V) (s:V) (t:V)
    ==> (apply:V->V->V) (f:V) (x:V) <: (t:V) [1]
proof
  !(f:V) (x:V) (s:V) (t:V).
      (x:V) <: (s:V) /\
      ((level:V->setlevel) (f:V) =
       (level:V->setlevel) ((cartproduct:V->V->V) (s:V) (t:V)) /\
       (!(x:V).
            (x:V) <: (f:V)
            ==> (?(x':V) (y:V).
                     (x:V) = (pair:V->V->V) (x':V) (y:V) /\
                     (x':V) <: (s:V) /\
                     (y:V) <: (t:V)))) /\
      (!(x:V).
           (x:V) <: (s:V)
           ==> (?!(y:V). (pair:V->V->V) (x:V) (y:V) <: (f:V)))
      ==> (@(y:V). (pair:V->V->V) (x:V) (y:V) <: (f:V)) <: (t:V) [2]
    by MESON_TAC [PAIR_INJ];
  !(f:V) (x:V) (s:V) (t:V).
      (x:V) <: (s:V) /\
      ((level:V->setlevel) (f:V) =
       (level:V->setlevel) ((cartproduct:V->V->V) (s:V) (t:V)) /\
       (!(x:V).
            (x:V) <: (f:V)
            ==> (?(x':V) (y:V).
                     (x:V) = (pair:V->V->V) (x':V) (y:V) /\
                     (x':V) <: (s:V) /\
                     (y:V) <: (t:V)))) /\
      (!(x:V).
           (x:V) <: (s:V)
           ==> (?!(y:V). (pair:V->V->V) (x:V) (y:V) <: (f:V)))
      ==> (apply:V->V->V) (f:V) (x:V) <: (t:V) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [apply_def]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [funspace; SUCHTHAT; IN_POWERSET; IN_CARTPRODUCT; subset_def]),3;
|miz}));;

let ABSTRACT_IN_FUNSPACE = Miz3_inline.prove
 (`!f x s t. (!x. x <: s ==> f(x) <: t)
             ==> abstract s t f <: funspace s t`,
  ("@binding:Model/modelset.ml:741:4:ABSTRACT_IN_FUNSPACE:0", {miz|!(f:V->V) (x:?179146) (s:V) (t:V).
    (!(x:V). (x:V) <: (s:V) ==> (f:V->V) (x:V) <: (t:V))
    ==> (abstract:V->V->(V->V)->V) (s:V) (t:V) (f:V->V) <:
        (funspace:V->V->V) (s:V) (t:V) [1]
proof
  !(f:V->V) (s:V) (t:V).
      (!(x:V). (x:V) <: (s:V) ==> (f:V->V) (x:V) <: (t:V))
      ==> (!(x:V).
               (x:V) <: (s:V)
               ==> (?!(y:V).
                        ((x:V) <: (s:V) /\ (y:V) <: (t:V)) /\
                        (y:V) = (f:V->V) (x:V))) [2] by MESON_TAC [];
  !(f:V->V) (s:V) (t:V).
      (!(x:V). (x:V) <: (s:V) ==> (f:V->V) (x:V) <: (t:V))
      ==> (!(x:V).
               (x:V) <: (s:V)
               ==> (?!(y:V).
                        (?(x':V).
                             (x:V) = (x':V) /\
                             (?(y':V).
                                  (y:V) = (y':V) /\
                                  (x':V) <: (s:V) /\
                                  (y':V) <: (t:V))) /\
                        ((?(x':V).
                              (x':V) = (x:V) /\
                              (?(y':V). (y':V) = (y:V)))
                         ==> (y:V) = (f:V->V) (x:V)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNWIND_THM1; EXISTS_REFL]),2;
  !(f:V->V) (s:V) (t:V).
      (!(x:V). (x:V) <: (s:V) ==> (f:V->V) (x:V) <: (t:V))
      ==> (!(x:V).
               (?(x':V) (y:V).
                    (x:V) = (pair:V->V->V) (x':V) (y:V) /\
                    (x':V) <: (s:V) /\
                    (y:V) <: (t:V)) /\
               (!(x':V) (y:V).
                    (pair:V->V->V) (x':V) (y:V) = (x:V)
                    ==> (y:V) = (f:V->V) (x':V))
               ==> (?(x':V) (y:V).
                        (x:V) = (pair:V->V->V) (x':V) (y:V) /\
                        (x':V) <: (s:V) /\
                        (y:V) <: (t:V))) /\
          (!(x:V).
               (x:V) <: (s:V)
               ==> (?!(y:V).
                        (?(x':V) (y':V).
                             ((x:V) = (x':V) /\ (y:V) = (y':V)) /\
                             (x':V) <: (s:V) /\
                             (y':V) <: (t:V)) /\
                        (!(x':V) (y':V).
                             (x':V) = (x:V) /\ (y':V) = (y:V)
                             ==> (y':V) = (f:V->V) (x':V)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LEFT_FORALL_IMP_THM; GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [funspace;
  abstract;
  SUCHTHAT;
  IN_POWERSET;
  IN_CARTPRODUCT;
  subset_def;
  PAIR_INJ]),4;
|miz}));;

let FUNSPACE_INHABITED = Miz3_inline.prove
 (`!s t. ((?x. x <: s) ==> (?y. y <: t)) ==> ?f. f <: funspace s t`,
  ("@binding:Model/modelset.ml:749:4:FUNSPACE_INHABITED:0", {miz|!(s:V) (t:V).
    ((?(x:V). (x:V) <: (s:V)) ==> (?(y:V). (y:V) <: (t:V)))
    ==> (?(f:V). (f:V) <: (funspace:V->V->V) (s:V) (t:V)) [1]
proof
  let s t be V;
  assume (?(x:V). (x:V) <: (s:V)) ==> (?(y:V). (y:V) <: (t:V)) [2];
  !(x:V).
      (x:V) <: (s:V)
      ==> (\(x:V). @(y:V). (y:V) <: (t:V)) (x:V) <: (t:V) [3]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [])),2;
  (abstract:V->V->(V->V)->V) (s:V) (t:V)
  (\(x:V). @(y:V). (y:V) <: (t:V)) <:
  (funspace:V->V->V) (s:V) (t:V) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC ABSTRACT_IN_FUNSPACE),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "abstract s t (\\x. @y. y <: t)")),2,4;
|miz}));;

let ABSTRACT_EQ = Miz3_inline.prove
 (`!s t1 t2 f g.
        (?x. x <: s) /\
        (!x. x <: s ==> f(x) <: t1 /\ g(x) <: t2 /\ (f x = g x))
        ==> (abstract s t1 f = abstract s t2 g)`,
  ("@binding:Model/modelset.ml:755:4:ABSTRACT_EQ:0", {miz|!(s:V) (t1:V) (t2:V) (f:V->V) (g:V->V).
    (?(x:V). (x:V) <: (s:V)) /\
    (!(x:V).
         (x:V) <: (s:V)
         ==> (f:V->V) (x:V) <: (t1:V) /\
             (g:V->V) (x:V) <: (t2:V) /\
             (f:V->V) (x:V) = (g:V->V) (x:V))
    ==> (abstract:V->V->(V->V)->V) (s:V) (t1:V) (f:V->V) =
        (abstract:V->V->(V->V)->V) (s:V) (t2:V) (g:V->V) [1]
proof
  !(x:V) (t1:V) (s:V) (t2:V) (f:V->V) (g:V->V).
      (!(x:V).
           (x:V) <: (s:V)
           ==> (f:V->V) (x:V) <: (t1:V) /\
               (g:V->V) (x:V) <: (t2:V) /\
               (f:V->V) (x:V) = (g:V->V) (x:V))
      ==> (x:V) <: (s:V)
      ==> (cartproduct:V->V->V) (s:V) (t1:V) suchthat
          (\(z:V).
               !(x:V) (y:V).
                   (pair:V->V->V) (x:V) (y:V) = (z:V)
                   ==> (y:V) = (f:V->V) (x:V)) =
          (cartproduct:V->V->V) (s:V) (t2:V) suchthat
          (\(z:V).
               !(x:V) (y:V).
                   (pair:V->V->V) (x:V) (y:V) = (z:V)
                   ==> (y:V) = (g:V->V) (x:V)) [2]
  proof
    let x t1 s t2 be V;
    let f g be V->V;
    assume !(x:V).
               (x:V) <: (s:V)
               ==> (f:V->V) (x:V) <: (t1:V) /\
                   (g:V->V) (x:V) <: (t2:V) /\
                   (f:V->V) (x:V) = (g:V->V) (x:V) [3];
    assume (x:V) <: (s:V) [4];
    ?(x:V) (x':V) (y:V).
        ~((x:V) = (pair:V->V->V) (x':V) (y:V)
          ==> (x':V) <: (s:V) /\ (y:V) <: (t1:V)
          ==> ~((?(x'':V) (y':V). (x'':V) = (x':V) /\ (y':V) = (y:V))
                ==> (y:V) = (f:V->V) (x':V))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    ?(x:V) (x':V) (y:V).
        ~((x:V) = (pair:V->V->V) (x':V) (y:V)
          ==> (x':V) <: (s:V) /\ (y:V) <: (t1:V)
          ==> ~(!(x'':V) (y':V).
                    (x'':V) = (x':V) /\ (y':V) = (y:V)
                    ==> (y':V) = (f:V->V) (x'':V))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [LEFT_FORALL_IMP_THM]),4,3,5;
    ?(x:V) (x':V) (y:V).
        ~((x:V) = (pair:V->V->V) (x':V) (y:V)
          ==> (x':V) <: (s:V) /\ (y:V) <: (t1:V)
          ==> ~(!(x'':V) (y':V).
                    (pair:V->V->V) (x'':V) (y':V) =
                    (pair:V->V->V) (x':V) (y:V)
                    ==> (y':V) = (f:V->V) (x'':V))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PAIR_INJ]),4,3,6;
    ?(x:V) (x':V) (y:V).
        ((x:V) = (pair:V->V->V) (x':V) (y:V) /\
         (x':V) <: (s:V) /\
         (y:V) <: (t1:V)) /\
        (!(x':V) (y:V).
             (pair:V->V->V) (x':V) (y:V) = (x:V)
             ==> (y:V) = (f:V->V) (x':V)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [TAUT (parse_term "(a /\\ b /\\ c) /\\ d <=> ~(a ==> b /\\ c ==> ~d)")]),4,3,7;
    ?(x:V).
        (?(x':V) (y:V).
             (x:V) = (pair:V->V->V) (x':V) (y:V) /\
             (x':V) <: (s:V) /\
             (y:V) <: (t1:V)) /\
        (!(x':V) (y:V).
             (pair:V->V->V) (x':V) (y:V) = (x:V)
             ==> (y:V) = (f:V->V) (x':V)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),4,3,8;
    ?(x:V) (x':V) (y:V).
        ~((x:V) = (pair:V->V->V) (x':V) (y:V)
          ==> (x':V) <: (s:V) /\ (y:V) <: (t2:V)
          ==> ~((?(x'':V) (y':V). (x'':V) = (x':V) /\ (y':V) = (y:V))
                ==> (y:V) = (g:V->V) (x':V))) [10]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    ?(x:V) (x':V) (y:V).
        ~((x:V) = (pair:V->V->V) (x':V) (y:V)
          ==> (x':V) <: (s:V) /\ (y:V) <: (t2:V)
          ==> ~(!(x'':V) (y':V).
                    (x'':V) = (x':V) /\ (y':V) = (y:V)
                    ==> (y':V) = (g:V->V) (x'':V))) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [LEFT_FORALL_IMP_THM]),4,3,10;
    ?(x:V) (x':V) (y:V).
        ~((x:V) = (pair:V->V->V) (x':V) (y:V)
          ==> (x':V) <: (s:V) /\ (y:V) <: (t2:V)
          ==> ~(!(x'':V) (y':V).
                    (pair:V->V->V) (x'':V) (y':V) =
                    (pair:V->V->V) (x':V) (y:V)
                    ==> (y':V) = (g:V->V) (x'':V))) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PAIR_INJ]),4,3,11;
    ?(x:V) (x':V) (y:V).
        ((x:V) = (pair:V->V->V) (x':V) (y:V) /\
         (x':V) <: (s:V) /\
         (y:V) <: (t2:V)) /\
        (!(x':V) (y:V).
             (pair:V->V->V) (x':V) (y:V) = (x:V)
             ==> (y:V) = (g:V->V) (x':V)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [TAUT (parse_term "(a /\\ b /\\ c) /\\ d <=> ~(a ==> b /\\ c ==> ~d)")]),4,3,12;
    ?(x:V).
        (?(x':V) (y:V).
             (x:V) = (pair:V->V->V) (x':V) (y:V) /\
             (x':V) <: (s:V) /\
             (y:V) <: (t2:V)) /\
        (!(x':V) (y:V).
             (pair:V->V->V) (x':V) (y:V) = (x:V)
             ==> (y:V) = (g:V->V) (x':V)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),4,3,13;
    !(x':V).
        (?(x'':V) (y:V).
             (x':V) = (pair:V->V->V) (x'':V) (y:V) /\
             ((x'':V) <: (s:V) /\ (y:V) <: (t1:V)) /\
             (y:V) = (f:V->V) (x'':V)) =
        (?(x'':V) (y:V).
             (x':V) = (pair:V->V->V) (x'':V) (y:V) /\
             ((x'':V) <: (s:V) /\ (y:V) <: (t2:V)) /\
             (y:V) = (g:V->V) (x'':V)) [15]
    proof
      let x' be V;
      !(x'':V) (y:V).
          (y:V) = (f:V->V) (x'':V)
          ==> (y:V) <: (t1:V)
          ==> (x'':V) <: (s:V)
          ==> (x':V) = (pair:V->V->V) (x'':V) (y:V)
          ==> (?(x'':V) (y:V).
                   (x':V) = (pair:V->V->V) (x'':V) (y:V) /\
                   ((x'':V) <: (s:V) /\ (y:V) <: (t2:V)) /\
                   (y:V) = (g:V->V) (x'':V)) [16]
      proof
        let x'' y be V;
        assume (y:V) = (f:V->V) (x'':V) [17];
        assume (y:V) <: (t1:V) [18];
        assume (x'':V) <: (s:V) [19];
        assume (x':V) = (pair:V->V->V) (x'':V) (y:V) [20];
        ?(x''':V) (y:V).
            ((x'':V) = (x''':V) /\ (f:V->V) (x'':V) = (y:V)) /\
            ((x''':V) <: (s:V) /\ (y:V) <: (t2:V)) /\
            (y:V) = (g:V->V) (x''':V) [21]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,20,19,18,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PAIR_INJ]),4,3,20,19,18,17,21;
      (?(x'':V) (y:V).
           (x':V) = (pair:V->V->V) (x'':V) (y:V) /\
           ((x'':V) <: (s:V) /\ (y:V) <: (t1:V)) /\
           (y:V) = (f:V->V) (x'':V))
      ==> (?(x'':V) (y:V).
               (x':V) = (pair:V->V->V) (x'':V) (y:V) /\
               ((x'':V) <: (s:V) /\ (y:V) <: (t2:V)) /\
               (y:V) = (g:V->V) (x'':V)) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,16;
      !(x'':V) (y:V).
          (y:V) = (g:V->V) (x'':V)
          ==> (y:V) <: (t2:V)
          ==> (x'':V) <: (s:V)
          ==> (x':V) = (pair:V->V->V) (x'':V) (y:V)
          ==> (?(x'':V) (y:V).
                   (x':V) = (pair:V->V->V) (x'':V) (y:V) /\
                   ((x'':V) <: (s:V) /\ (y:V) <: (t1:V)) /\
                   (y:V) = (f:V->V) (x'':V)) [23]
      proof
        let x'' y be V;
        assume (y:V) = (g:V->V) (x'':V) [24];
        assume (y:V) <: (t2:V) [25];
        assume (x'':V) <: (s:V) [26];
        assume (x':V) = (pair:V->V->V) (x'':V) (y:V) [27];
        ?(x''':V) (y:V).
            ((x'':V) = (x''':V) /\ (g:V->V) (x'':V) = (y:V)) /\
            ((x''':V) <: (s:V) /\ (y:V) <: (t1:V)) /\
            (y:V) = (f:V->V) (x''':V) [28]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,27,26,25,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PAIR_INJ]),4,3,27,26,25,24,28;
      (?(x'':V) (y:V).
           (x':V) = (pair:V->V->V) (x'':V) (y:V) /\
           ((x'':V) <: (s:V) /\ (y:V) <: (t2:V)) /\
           (y:V) = (g:V->V) (x'':V))
      ==> (?(x'':V) (y:V).
               (x':V) = (pair:V->V->V) (x'':V) (y:V) /\
               ((x'':V) <: (s:V) /\ (y:V) <: (t1:V)) /\
               (y:V) = (f:V->V) (x'':V)) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,23;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,22,29;
    !(x:V).
        (?(x':V) (y:V).
             (x:V) = (pair:V->V->V) (x':V) (y:V) /\
             ((x':V) <: (s:V) /\ (y:V) <: (t1:V)) /\
             (y:V) = (f:V->V) (x':V)) =
        (?(x':V) (y:V).
             (x:V) = (pair:V->V->V) (x':V) (y:V) /\
             ((x':V) <: (s:V) /\ (y:V) <: (t2:V)) /\
             (y:V) = (g:V->V) (x':V)) [30]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),4,3,15;
    !(x:V).
        (?(x':V) (y:V).
             ~((x:V) = (pair:V->V->V) (x':V) (y:V)
               ==> (x':V) <: (s:V) /\ (y:V) <: (t1:V)
               ==> ~((y:V) = (f:V->V) (x':V)))) =
        (?(x':V) (y:V).
             ~((x:V) = (pair:V->V->V) (x':V) (y:V)
               ==> (x':V) <: (s:V) /\ (y:V) <: (t2:V)
               ==> ~((y:V) = (g:V->V) (x':V)))) [31]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_IMP]),4,3,30;
    !(x:V).
        (?(x':V) (y:V).
             ~((x:V) = (pair:V->V->V) (x':V) (y:V)
               ==> (x':V) <: (s:V) /\ (y:V) <: (t1:V)
               ==> ~((?(x'':V) (y':V).
                          (x'':V) = (x':V) /\ (y':V) = (y:V))
                     ==> (y:V) = (f:V->V) (x':V)))) =
        (?(x':V) (y:V).
             ~((x:V) = (pair:V->V->V) (x':V) (y:V)
               ==> (x':V) <: (s:V) /\ (y:V) <: (t2:V)
               ==> ~((?(x'':V) (y':V).
                          (x'':V) = (x':V) /\ (y':V) = (y:V))
                     ==> (y:V) = (g:V->V) (x':V)))) [32]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; EXISTS_REFL]),4,3,31;
    !(x:V).
        (?(x':V) (y:V).
             ~((x:V) = (pair:V->V->V) (x':V) (y:V)
               ==> (x':V) <: (s:V) /\ (y:V) <: (t1:V)
               ==> ~(!(x'':V) (y':V).
                         (x'':V) = (x':V) /\ (y':V) = (y:V)
                         ==> (y':V) = (f:V->V) (x'':V)))) =
        (?(x':V) (y:V).
             ~((x:V) = (pair:V->V->V) (x':V) (y:V)
               ==> (x':V) <: (s:V) /\ (y:V) <: (t2:V)
               ==> ~(!(x'':V) (y':V).
                         (x'':V) = (x':V) /\ (y':V) = (y:V)
                         ==> (y':V) = (g:V->V) (x'':V)))) [33]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [LEFT_FORALL_IMP_THM]),4,3,32;
    !(x:V).
        (?(x':V) (y:V).
             ~((x:V) = (pair:V->V->V) (x':V) (y:V)
               ==> (x':V) <: (s:V) /\ (y:V) <: (t1:V)
               ==> ~(!(x'':V) (y':V).
                         (pair:V->V->V) (x'':V) (y':V) =
                         (pair:V->V->V) (x':V) (y:V)
                         ==> (y':V) = (f:V->V) (x'':V)))) =
        (?(x':V) (y:V).
             ~((x:V) = (pair:V->V->V) (x':V) (y:V)
               ==> (x':V) <: (s:V) /\ (y:V) <: (t2:V)
               ==> ~(!(x'':V) (y':V).
                         (pair:V->V->V) (x'':V) (y':V) =
                         (pair:V->V->V) (x':V) (y:V)
                         ==> (y':V) = (g:V->V) (x'':V)))) [34]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PAIR_INJ]),4,3,33;
    !(x:V).
        (?(x':V) (y:V).
             ((x:V) = (pair:V->V->V) (x':V) (y:V) /\
              (x':V) <: (s:V) /\
              (y:V) <: (t1:V)) /\
             (!(x':V) (y:V).
                  (pair:V->V->V) (x':V) (y:V) = (x:V)
                  ==> (y:V) = (f:V->V) (x':V))) =
        (?(x':V) (y:V).
             ((x:V) = (pair:V->V->V) (x':V) (y:V) /\
              (x':V) <: (s:V) /\
              (y:V) <: (t2:V)) /\
             (!(x':V) (y:V).
                  (pair:V->V->V) (x':V) (y:V) = (x:V)
                  ==> (y:V) = (g:V->V) (x':V))) [35]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [TAUT (parse_term "(a /\\ b /\\ c) /\\ d <=> ~(a ==> b /\\ c ==> ~d)")]),4,3,34;
    !(x:V).
        ((?(x':V) (y:V).
              (x:V) = (pair:V->V->V) (x':V) (y:V) /\
              (x':V) <: (s:V) /\
              (y:V) <: (t1:V)) /\
         (!(x':V) (y:V).
              (pair:V->V->V) (x':V) (y:V) = (x:V)
              ==> (y:V) = (f:V->V) (x':V))) =
        ((?(x':V) (y:V).
              (x:V) = (pair:V->V->V) (x':V) (y:V) /\
              (x':V) <: (s:V) /\
              (y:V) <: (t2:V)) /\
         (!(x':V) (y:V).
              (pair:V->V->V) (x':V) (y:V) = (x:V)
              ==> (y:V) = (g:V->V) (x':V))) [36]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),4,3,35;
    (?(x:V).
         (?(x':V) (y:V).
              (x:V) = (pair:V->V->V) (x':V) (y:V) /\
              (x':V) <: (s:V) /\
              (y:V) <: (t1:V)) /\
         (!(x':V) (y:V).
              (pair:V->V->V) (x':V) (y:V) = (x:V)
              ==> (y:V) = (f:V->V) (x':V))) /\
    (?(x:V).
         (?(x':V) (y:V).
              (x:V) = (pair:V->V->V) (x':V) (y:V) /\
              (x':V) <: (s:V) /\
              (y:V) <: (t2:V)) /\
         (!(x':V) (y:V).
              (pair:V->V->V) (x':V) (y:V) = (x:V)
              ==> (y:V) = (g:V->V) (x':V))) /\
    (!(x:V).
         ((?(x':V) (y:V).
               (x:V) = (pair:V->V->V) (x':V) (y:V) /\
               (x':V) <: (s:V) /\
               (y:V) <: (t1:V)) /\
          (!(x':V) (y:V).
               (pair:V->V->V) (x':V) (y:V) = (x:V)
               ==> (y:V) = (f:V->V) (x':V))) =
         ((?(x':V) (y:V).
               (x:V) = (pair:V->V->V) (x':V) (y:V) /\
               (x':V) <: (s:V) /\
               (y:V) <: (t2:V)) /\
          (!(x':V) (y:V).
               (pair:V->V->V) (x':V) (y:V) = (x:V)
               ==> (y:V) = (g:V->V) (x':V)))) [37]
      by MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT CONJ_TAC),4,3,9,14,36;
    (?(x:V).
         (x:V) <:
         (cartproduct:V->V->V) (s:V) (t1:V) suchthat
         (\(z:V).
              !(x:V) (y:V).
                  (pair:V->V->V) (x:V) (y:V) = (z:V)
                  ==> (y:V) = (f:V->V) (x:V))) /\
    (?(x:V).
         (x:V) <:
         (cartproduct:V->V->V) (s:V) (t2:V) suchthat
         (\(z:V).
              !(x:V) (y:V).
                  (pair:V->V->V) (x:V) (y:V) = (z:V)
                  ==> (y:V) = (g:V->V) (x:V))) /\
    (!(x:V).
         ((x:V) <:
          (cartproduct:V->V->V) (s:V) (t1:V) suchthat
          (\(z:V).
               !(x:V) (y:V).
                   (pair:V->V->V) (x:V) (y:V) = (z:V)
                   ==> (y:V) = (f:V->V) (x:V))) =
         ((x:V) <:
          (cartproduct:V->V->V) (s:V) (t2:V) suchthat
          (\(z:V).
               !(x:V) (y:V).
                   (pair:V->V->V) (x:V) (y:V) = (z:V)
                   ==> (y:V) = (g:V->V) (x:V)))) [38]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUCHTHAT; IN_CARTPRODUCT]),4,3,37;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EXTENSIONALITY_NONEMPTY),4,3,38;
  !(s:V) (t1:V) (t2:V) (f:V->V) (g:V->V).
      (?(x:V). (x:V) <: (s:V)) /\
      (!(x:V).
           (x:V) <: (s:V)
           ==> (f:V->V) (x:V) <: (t1:V) /\
               (g:V->V) (x:V) <: (t2:V) /\
               (f:V->V) (x:V) = (g:V->V) (x:V))
      ==> (cartproduct:V->V->V) (s:V) (t1:V) suchthat
          (\(z:V).
               !(x:V) (y:V).
                   (pair:V->V->V) (x:V) (y:V) = (z:V)
                   ==> (y:V) = (f:V->V) (x:V)) =
          (cartproduct:V->V->V) (s:V) (t2:V) suchthat
          (\(z:V).
               !(x:V) (y:V).
                   (pair:V->V->V) (x:V) (y:V) = (z:V)
                   ==> (y:V) = (g:V->V) (x:V)) [39]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [abstract]),39;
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

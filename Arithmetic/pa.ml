(* ========================================================================= *)
(* The full Peano arithmetic axiom system.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* We define PA as an "inductive" predicate because the pattern-matching     *)
(* is a bit nicer, but of course we could just define the term explicitly.   *)
(* In effect, the returned PA_CASES would be our explicit definition.        *)
(*                                                                           *)
(* The induction axiom is done a little strangely in order to avoid using    *)
(* substitution as a primitive concept.                                      *)
(* ------------------------------------------------------------------------- *)

let PA_RULES,PA_INDUCT,PA_CASES = new_inductive_definition
 `PA(!!1 (Not (Z === Suc(V 1)))) /\
  PA(!!0 (!!1 (Suc(V 0) === Suc(V 1) --> V 0 === V 1))) /\
  PA(!!1 (V 1 ++ Z === V 1)) /\
  PA(!!0 (!!1 (V 0 ++ Suc(V 1) === Suc(V 0 ++ V 1)))) /\
  PA(!!1 (V 1 ** Z === Z)) /\
  PA(!!0 (!!1 (V 0 ** Suc(V 1) === V 0 ** V 1 ++ V 0))) /\
  PA(!!0 (!!1 (V 0 <<= V 1 <-> ??2 (V 0 ++ V 2 === V 1)))) /\
  PA(!!0 (!!1 (V 0 << V 1 <-> Suc(V 0) <<= V 1))) /\
  (!i j p. ~(j IN FV(p))
           ==> PA
                ((??i (V i === Z && p)) &&
                 (!!j (??i (V i === V j && p)
                           --> ??i (V i === Suc(V j) && p)))
                 --> !!i p))`;;

let PA_SOUND = Miz3_inline.prove
 (`!A p. (!a. a IN A ==> arithtrue a) /\ (PA UNION A) |-- p ==> arithtrue p`,
  ("@binding:Arithmetic/pa.ml:30:4:PA_SOUND:0", {miz|forall A p.
    (forall a. a IN A ==> arithtrue a) /\ PA UNION A |-- p
    ==> arithtrue p
proof
  let A be form->bool;
  let p be form;
  assume (forall a. a IN A ==> arithtrue a) /\ PA UNION A |-- p [hyp];
  exists A. (forall q. q IN A ==> arithtrue q) /\ A |-- p [sufficient]
  proof
    take PA UNION A;
    ((((((((forall v a. ~(0 = SUC ((1 |-> a) v 1))) /\
           (forall v a a'.
                SUC ((1 |-> a') ((0 |-> a) v) 0) =
                SUC ((1 |-> a') ((0 |-> a) v) 1)
                ==> (1 |-> a') ((0 |-> a) v) 0 = (1 |-> a') ((0 |-> a) v) 1)) /\
          (forall v a. (1 |-> a) v 1 + 0 = (1 |-> a) v 1)) /\
         (forall v a a'.
              (1 |-> a') ((0 |-> a) v) 0 + SUC ((1 |-> a') ((0 |-> a) v) 1) =
              SUC ((1 |-> a') ((0 |-> a) v) 0 + (1 |-> a') ((0 |-> a) v) 1))) /\
        (forall v a. (1 |-> a) v 1 * 0 = 0)) /\
       (forall v a a'.
            (1 |-> a') ((0 |-> a) v) 0 * SUC ((1 |-> a') ((0 |-> a) v) 1) =
            (1 |-> a') ((0 |-> a) v) 0 * (1 |-> a') ((0 |-> a) v) 1 +
            (1 |-> a') ((0 |-> a) v) 0)) /\
      (forall v a a'.
           (1 |-> a') ((0 |-> a) v) 0 <= (1 |-> a') ((0 |-> a) v) 1 <=>
           (exists a''.
                (2 |-> a'') ((1 |-> a') ((0 |-> a) v)) 0 +
                (2 |-> a'') ((1 |-> a') ((0 |-> a) v)) 2 =
                (2 |-> a'') ((1 |-> a') ((0 |-> a) v)) 1))) /\
     (forall v a a'.
          (1 |-> a') ((0 |-> a) v) 0 < (1 |-> a') ((0 |-> a) v) 1 <=>
          SUC ((1 |-> a') ((0 |-> a) v) 0) <= (1 |-> a') ((0 |-> a) v) 1)) /\
    (forall i j p.
         ~(j IN FV p)
         ==> (forall v.
                  (exists a. (i |-> a) v i = 0 /\ holds ((i |-> a) v) p) /\
                  (forall a.
                       (exists a'.
                            (i |-> a') ((j |-> a) v) i =
                            (i |-> a') ((j |-> a) v) j /\
                            holds ((i |-> a') ((j |-> a) v)) p)
                       ==> (exists a'.
                                (i |-> a') ((j |-> a) v) i =
                                SUC ((i |-> a') ((j |-> a) v) j) /\
                                holds ((i |-> a') ((j |-> a) v)) p))
                  ==> (forall a. holds ((i |-> a) v) p))) [sufficient6]
    proof
      thus (((((((forall v a. ~(0 = SUC ((1 |-> a) v 1))) /\
            (forall v a a'.
                 SUC ((1 |-> a') ((0 |-> a) v) 0) =
                 SUC ((1 |-> a') ((0 |-> a) v) 1)
                 ==> (1 |-> a') ((0 |-> a) v) 0 = (1 |-> a') ((0 |-> a) v) 1)) /\
           (forall v a. (1 |-> a) v 1 + 0 = (1 |-> a) v 1)) /\
          (forall v a a'.
               (1 |-> a') ((0 |-> a) v) 0 + SUC ((1 |-> a') ((0 |-> a) v) 1) =
               SUC ((1 |-> a') ((0 |-> a) v) 0 + (1 |-> a') ((0 |-> a) v) 1))) /\
         (forall v a. (1 |-> a) v 1 * 0 = 0)) /\
        (forall v a a'.
             (1 |-> a') ((0 |-> a) v) 0 * SUC ((1 |-> a') ((0 |-> a) v) 1) =
             (1 |-> a') ((0 |-> a) v) 0 * (1 |-> a') ((0 |-> a) v) 1 +
             (1 |-> a') ((0 |-> a) v) 0)) /\
       (forall v a a'.
            (1 |-> a') ((0 |-> a) v) 0 <= (1 |-> a') ((0 |-> a) v) 1 <=>
            (exists a''.
                 (2 |-> a'') ((1 |-> a') ((0 |-> a) v)) 0 +
                 (2 |-> a'') ((1 |-> a') ((0 |-> a) v)) 2 =
                 (2 |-> a'') ((1 |-> a') ((0 |-> a) v)) 1))) /\
      (forall v a a'.
           (1 |-> a') ((0 |-> a) v) 0 < (1 |-> a') ((0 |-> a) v) 1 <=>
           SUC ((1 |-> a') ((0 |-> a) v) 0) <= (1 |-> a') ((0 |-> a) v) 1)
      proof
        (forall a a'. a + a * a' = a * a' + a) /\
        (forall a a'. a < a' <=> SUC a <= a') [sufficient12] by ARITH_TAC, hyp;
      qed by SIMP_TAC
        [ADD_CLAUSES;
        MULT_CLAUSES;
        EXP;
        SUC_INJ;
        NOT_SUC;
        valmod;
        ARITH_EQ;
        MESON [LE_EXISTS] `(?d. m + d = n) <=> m <= n`], hyp, sufficient12;
      thus forall i j p.
          ~(j IN FV p)
          ==> (forall v.
                   (exists a. (i |-> a) v i = 0 /\ holds ((i |-> a) v) p) /\
                   (forall a.
                        (exists a'.
                             (i |-> a') ((j |-> a) v) i =
                             (i |-> a') ((j |-> a) v) j /\
                             holds ((i |-> a') ((j |-> a) v)) p)
                        ==> (exists a'.
                                 (i |-> a') ((j |-> a) v) i =
                                 SUC ((i |-> a') ((j |-> a) v) j) /\
                                 holds ((i |-> a') ((j |-> a) v)) p))
                   ==> (forall a. holds ((i |-> a) v) p))
      proof
        now [sufficient7]
          let j i be num;
          let q be form;
          thus ~(j IN FV q)
          ==> (forall v.
                   (exists a. (i |-> a) v i = 0 /\ holds ((i |-> a) v) q) /\
                   (forall a.
                        (exists a'.
                             (i |-> a') ((j |-> a) v) i =
                             (i |-> a') ((j |-> a) v) j /\
                             holds ((i |-> a') ((j |-> a) v)) q)
                        ==> (exists a'.
                                 (i |-> a') ((j |-> a) v) i =
                                 SUC ((i |-> a') ((j |-> a) v) j) /\
                                 holds ((i |-> a') ((j |-> a) v)) q))
                   ==> (forall a. holds ((i |-> a) v) q))
          proof
            cases;
            suppose j = i [case_hyp];
              ~(i IN FV q)
              ==> (forall v.
                       (exists a. a = 0 /\ holds ((i |-> a) v) q) /\
                       ((exists a'. holds ((i |-> a') v) q)
                        ==> (exists a'. a' = SUC a' /\ holds ((i |-> a') v) q))
                       ==> (forall a. holds ((i |-> a) v) q)) [sufficient8] by (SIMP_TAC [HOLDS_VALMOD_OTHER] THEN MESON_TAC []), hyp, case_hyp;
            qed by ASM_REWRITE_TAC [VALMOD; VALMOD_VALMOD_BASIC], hyp, case_hyp, sufficient8;
            suppose ~(j = i) [case_hyp2];
              ~(j IN FV q)
              ==> (forall v.
                       holds ((i |-> 0) v) q /\
                       (forall a.
                            holds ((i |-> a) ((j |-> a) v)) q
                            ==> holds ((i |-> SUC a) ((j |-> a) v)) q)
                       ==> (forall a. holds ((i |-> a) v) q)) [sufficient10]
              proof
                assume ~(j IN FV q) [hyp2];
                forall a b v.
                    holds ((i |-> a) ((j |-> b) v)) q <=> holds ((i |-> a) v) q [first]
                proof
                  let a b be num;
                  let v be num->num;
                  forall x. x IN FV q ==> (i |-> a) ((j |-> b) v) x = (i |-> a) v x [sufficient11] by (ASM_REWRITE_TAC [valmod] THEN ASM_MESON_TAC []), hyp, case_hyp2, hyp2;
                qed by MATCH_MP_TAC HOLDS_VALUATION, sufficient11;
                forall v.
                    holds ((i |-> 0) v) q /\
                    (forall a. holds ((i |-> a) v) q ==> holds ((i |-> SUC a) v) q)
                    ==> (forall a. holds ((i |-> a) v) q) [second]
                proof
                  let v be num->num;
                  assume holds ((i |-> 0) v) q /\
                  (forall a. holds ((i |-> a) v) q ==> holds ((i |-> SUC a) v) q) [hyp3];
                  now [step]
                    let a be num;
                    assume holds ((i |-> a) v) q [hyp4];
                    thus holds ((i |-> SUC a) v) q by ASM_SIMP_TAC [], hyp, case_hyp2, hyp2, hyp3, hyp4;
                  end;
                qed by INDUCT_TAC, hyp3, step;
              qed by SUBGOAL_THEN
                `!a b v. holds ((i |-> a) ((j |-> b) v)) q <=> holds ((i |-> a) v) q`
                (fun th -> REWRITE_TAC [th]), hyp, case_hyp2, hyp2, first, second;
              ~(j IN FV q)
              ==> (forall v.
                       (exists a. a = 0 /\ holds ((i |-> a) v) q) /\
                       (forall a.
                            (exists a'. a' = a /\ holds ((i |-> a') ((j |-> a) v)) q)
                            ==> (exists a'.
                                     a' = SUC a /\ holds ((i |-> a') ((j |-> a) v)) q))
                       ==> (forall a. holds ((i |-> a) v) q)) [sufficient9] by REWRITE_TAC [UNWIND_THM2], sufficient10;
            qed by ASM_REWRITE_TAC [VALMOD; VALMOD_VALMOD_BASIC], hyp, case_hyp2, sufficient9;
          end;
        end;
      qed by MAP_EVERY X_GEN_TAC
        [`i:num`; `j:num`; `q:form`], hyp, sufficient7;
    end;
    (forall v a. ~(0 = SUC ((1 |-> a) v 1))) /\
    (forall v a a'.
         SUC ((1 |-> a') ((0 |-> a) v) 0) =
         SUC ((1 |-> a') ((0 |-> a) v) 1)
         ==> (1 |-> a') ((0 |-> a) v) 0 = (1 |-> a') ((0 |-> a) v) 1) /\
    (forall v a. (1 |-> a) v 1 + 0 = (1 |-> a) v 1) /\
    (forall v a a'.
         (1 |-> a') ((0 |-> a) v) 0 + SUC ((1 |-> a') ((0 |-> a) v) 1) =
         SUC ((1 |-> a') ((0 |-> a) v) 0 + (1 |-> a') ((0 |-> a) v) 1)) /\
    (forall v a. (1 |-> a) v 1 * 0 = 0) /\
    (forall v a a'.
         (1 |-> a') ((0 |-> a) v) 0 * SUC ((1 |-> a') ((0 |-> a) v) 1) =
         (1 |-> a') ((0 |-> a) v) 0 * (1 |-> a') ((0 |-> a) v) 1 +
         (1 |-> a') ((0 |-> a) v) 0) /\
    (forall v a a'.
         (1 |-> a') ((0 |-> a) v) 0 <= (1 |-> a') ((0 |-> a) v) 1 <=>
         (exists a''.
              (2 |-> a'') ((1 |-> a') ((0 |-> a) v)) 0 +
              (2 |-> a'') ((1 |-> a') ((0 |-> a) v)) 2 =
              (2 |-> a'') ((1 |-> a') ((0 |-> a) v)) 1)) /\
    (forall v a a'.
         (1 |-> a') ((0 |-> a) v) 0 < (1 |-> a') ((0 |-> a) v) 1 <=>
         SUC ((1 |-> a') ((0 |-> a) v) 0) <= (1 |-> a') ((0 |-> a) v) 1) /\
    (forall i j p.
         ~(j IN FV p)
         ==> (forall v.
                  (exists a. (i |-> a) v i = 0 /\ holds ((i |-> a) v) p) /\
                  (forall a.
                       (exists a'.
                            (i |-> a') ((j |-> a) v) i =
                            (i |-> a') ((j |-> a) v) j /\
                            holds ((i |-> a') ((j |-> a) v)) p)
                       ==> (exists a'.
                                (i |-> a') ((j |-> a) v) i =
                                SUC ((i |-> a') ((j |-> a) v) j) /\
                                holds ((i |-> a') ((j |-> a) v)) p))
                  ==> (forall a. holds ((i |-> a) v) p))) [sufficient5] by REWRITE_TAC [CONJ_ASSOC], sufficient6;
    arithtrue (!! 1 (Not (Z === Suc (V 1)))) /\
    arithtrue (!! 0 (!! 1 (Suc (V 0) === Suc (V 1) --> V 0 === V 1))) /\
    arithtrue (!! 1 (V 1 ++ Z === V 1)) /\
    arithtrue (!! 0 (!! 1 (V 0 ++ Suc (V 1) === Suc (V 0 ++ V 1)))) /\
    arithtrue (!! 1 (V 1 ** Z === Z)) /\
    arithtrue (!! 0 (!! 1 (V 0 ** Suc (V 1) === V 0 ** V 1 ++ V 0))) /\
    arithtrue (!! 0 (!! 1 (V 0 <<= V 1 <-> ?? 2 (V 0 ++ V 2 === V 1)))) /\
    arithtrue (!! 0 (!! 1 (V 0 << V 1 <-> Suc (V 0) <<= V 1))) /\
    (forall i j p.
         ~(j IN FV p)
         ==> arithtrue
             (?? i (V i === Z && p) &&
              !! j
              (?? i (V i === V j && p) --> ?? i (V i === Suc (V j) && p)) -->
              !! i p)) [sufficient4] by REWRITE_TAC [arithtrue; holds; termval], sufficient5;
    forall q. PA q ==> arithtrue q [sufficient3] by MATCH_MP_TAC PA_INDUCT, sufficient4;
    forall q. q IN PA ==> arithtrue q [sufficient2] by REWRITE_TAC [IN], sufficient3;
  qed by ASM_SIMP_TAC
    [IN_UNION; TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`], hyp, sufficient2;
qed by MATCH_MP_TAC THEOREMS_TRUE, sufficient;
|miz}));;

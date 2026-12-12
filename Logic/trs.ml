(* ========================================================================= *)
(* Basic definitions for and theorems about term rewriting.                  *)
(* ========================================================================= *)

let TRS_RULES,TRS_INDUCT,TRS_CASES = new_inductive_definition
  `(!i l r.
         (l,r) IN rws ==> TRS rws (termsubst i l) (termsubst i r)) /\
   (!s t f largs rargs.
         TRS rws s t ==> TRS rws (Fn f (APPEND largs (CONS s rargs)))
                                 (Fn f (APPEND largs (CONS t rargs))))`;;

(* ------------------------------------------------------------------------- *)
(* Nice general result justfying both deletion and right-simplification.     *)
(* ------------------------------------------------------------------------- *)

let CONVERGENT_MODIFY_LEMMA = Miz3_inline.prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x y. S x y ==> TC R x y) /\
         (!x y. R x y ==> ?y'. S x y')
         ==> !y:A. NORMAL(R) y ==> !x. RTC R x y ==> RTC S x y`,
  ("@binding:Logic/trs.ml:16:4:CONVERGENT_MODIFY_LEMMA:0", {miz|!(R:A->A->bool) S. (SN R /\
CR (RTC R) /\
(forall x y. S x y ==> TC R x y) /\
(forall x y. R x y ==> (exists y'. S x y'))
==> (forall y. NORMAL R y ==> (forall x. RTC R x y ==> RTC S x y)))
proof
  let R S be A->A->bool;
  (forall P.
       (forall x. (forall y. TC R x y ==> P y) ==> P x)
       ==> (forall x. P x)) /\
  CR (RTC R) /\
  (forall x y. S x y ==> TC R x y) /\
  (forall x y. R x y ==> (exists y'. S x y'))
  ==> (forall y. NORMAL R y ==> (forall x. RTC R x y ==> RTC S x y)) [sufficient2]
  proof
    assume (forall P.
         (forall x. (forall y. TC R x y ==> P y) ==> P x)
         ==> (forall x. P x)) /\
    CR (RTC R) /\
    (forall x y. S x y ==> TC R x y) /\
    (forall x y. R x y ==> (exists y'. S x y')) [hyp];
    forall P.
        (forall x. (forall y. TC R x y ==> P y) ==> P x)
        ==> (forall x. P x) [part] by MESON_TAC, hyp;
    CR (RTC R) [part2] by MESON_TAC, hyp;
    forall x y. S x y ==> TC R x y [part3] by MESON_TAC, hyp;
    forall x y. R x y ==> (exists y'. S x y') [part4] by MESON_TAC, hyp;
    let y be A;
    (forall y'. ~R y y') ==> (forall x. RTC R x y ==> RTC S x y) [sufficient3]
    proof
      assume forall y'. ~R y y' [hyp2];
      forall x.
          (forall y'. TC R x y' ==> RTC R y' y ==> RTC S y' y)
          ==> RTC R x y
          ==> RTC S x y [sufficient4]
      proof
        let x be A;
        assume forall y'. TC R x y' ==> RTC R y' y ==> RTC S y' y [hyp3];
        RTC S y y [first] by REWRITE_TAC [RTC_REFL];
        (exists y'. R x y' /\ RTC R y' y) ==> RTC S x y [second]
        proof
          now [sufficient6]
            let u be A;
            assume R x u [hyp4];
            assume RTC R u y [hyp5];
            thus RTC S x y
            proof
              (exists y'. S x y') ==> RTC S x y [sufficient9]
              proof
                assume exists y'. S x y' [given2];
                consider v such that S x v [given_fact] by MESON_TAC, given2;
                S x v ==> TC R x v [fact] by SPECL [`x:A`; `v:A`], part3;
                TC R x v ==> RTC S x y [sufficient11]
                proof
                  assume TC R x v [hyp6];
                  RTC R x y /\ RTC R x v [first2] by ASM_MESON_TAC [RTC_CASES_R; TC_RTC_CASES_R], part, part2, hyp2, hyp3, hyp4, hyp5, given_fact, hyp6;
                  (exists z. RTC R y z /\ RTC R v z) ==> RTC S x y [second2]
                  proof
                    now [sufficient14]
                      let z be A;
                      assume RTC R y z [hyp7];
                      assume RTC R v z [hyp8];
                      thus RTC S x y
                      proof
                        z = y [first3] by ASM_MESON_TAC [RTC_CASES_R], part, part2, hyp2, hyp3, hyp4, hyp5, given_fact, hyp6, hyp7, hyp8;
                        now [second3]
                          assume RTC R y y [hyp9];
                          assume RTC R v y [hyp10];
                          thus RTC S x y by ASM_MESON_TAC [RTC_CASES_R], part, part2, hyp2, hyp3, hyp4, hyp5, given_fact, hyp6, hyp9, hyp10;
                        end;
                      qed by SUBGOAL_THEN `z:A = y` SUBST_ALL_TAC, part, part2, hyp2, hyp3, hyp4, hyp5, given_fact, hyp6, hyp7, hyp8, first3, second3;
                    end;
                  qed by DISCH_THEN (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC), part, part2, hyp2, hyp3, hyp4, hyp5, given_fact, hyp6, sufficient14;
                  (RTC R x y /\ RTC R x v ==> (exists z. RTC R y z /\ RTC R v z))
                  ==> RTC S x y [sufficient13] by ANTS_TAC, part, part2, hyp2, hyp3, hyp4, hyp5, given_fact, hyp6, first2, second2;
                  (forall x y1 y2.
                       RTC R x y1 /\ RTC R x y2 ==> (exists z. RTC R y1 z /\ RTC R y2 z))
                  ==> RTC S x y [sufficient12] by DISCH_THEN
                    ((o) MP_TAC (SPECL [`x:A`; `y:A`; `v:A`])), part, part2, hyp2, hyp3, hyp4, hyp5, given_fact, hyp6, sufficient13;
                qed by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CR])), part, part2, hyp2, hyp3, hyp4, hyp5, given_fact, hyp6, sufficient12;
                (S x v ==> TC R x v) ==> RTC S x y [sufficient10] by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, hyp4, hyp5, given_fact, sufficient11;
              qed by MATCH_MP_TAC, sufficient10, fact;
              (R x u ==> (exists y'. S x y')) ==> RTC S x y [sufficient8] by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, hyp4, hyp5, sufficient9;
              (forall x y. R x y ==> (exists y'. S x y')) ==> RTC S x y [sufficient7] by DISCH_THEN ((o) MP_TAC (SPECL [`x:A`; `u:A`])), part, part2, part3, hyp2, hyp3, hyp4, hyp5, sufficient8;
            qed by MATCH_MP_TAC, sufficient7, part4;
          end;
        qed by DISCH_THEN (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC), part, part2, part3, part4, hyp2, hyp3, sufficient6;
        x = y \/ (exists y'. R x y' /\ RTC R y' y) ==> RTC S x y [sufficient5] by DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC MP_TAC), part, part2, part3, part4, hyp2, hyp3, first, second;
      qed by GEN_REWRITE_TAC LAND_CONV [RTC_CASES_R], part, part2, part3, part4, hyp2, hyp3, sufficient5;
    qed by FIRST_ASSUM MATCH_MP_TAC, part, part2, part3, part4, hyp2, sufficient4;
  qed by REWRITE_TAC [NORMAL; NOT_EXISTS_THM], sufficient3;
  SN (TC R) /\
  CR (RTC R) /\
  (forall x y. S x y ==> TC R x y) /\
  (forall x y. R x y ==> (exists y'. S x y'))
  ==> (forall y. NORMAL R y ==> (forall x. RTC R x y ==> RTC S x y)) [sufficient] by REWRITE_TAC [SN_NOETHERIAN], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM SN_TC], sufficient;
|miz}));;

let CONVERGENT_MODIFY = Miz3_inline.prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x:A y. S x y ==> TC R x y) /\
         (!x:A y. R x y ==> ?y'. S x y')
         ==> SN(S) /\ CR(RTC S)`,
  ("@binding:Logic/trs.ml:41:4:CONVERGENT_MODIFY:0", {miz|!(R:A->A->bool) S. (SN R /\
CR (RTC R) /\
(forall x y. S x y ==> TC R x y) /\
(forall x y. R x y ==> (exists y'. S x y'))
==> SN S /\ CR (RTC S))
proof
  let R S be A->A->bool;
  assume SN R /\
  CR (RTC R) /\
  (forall x y. S x y ==> TC R x y) /\
  (forall x y. R x y ==> (exists y'. S x y')) [hyp];
  SN R [part] by MESON_TAC, hyp;
  CR (RTC R) [part2] by MESON_TAC, hyp;
  forall x y. S x y ==> TC R x y [part3] by MESON_TAC, hyp;
  forall x y. R x y ==> (exists y'. S x y') [part4] by MESON_TAC, hyp;
  SN S /\ (SN S ==> CR (RTC S)) [sufficient]
  proof
    thus SN S
    proof
      exists v. (forall x y. INV S x y ==> v x y) /\ WF v [sufficient13]
      proof
        take INV (TC R);
        WF (INV (TC R)) [sufficient14] by (REWRITE_TAC [GSYM TC_INV; WF_TC] THEN ASM_REWRITE_TAC [GSYM SN_WF]), part, part2, part3, part4;
      qed by ASM_REWRITE_TAC [INV], part, part2, part3, part4, sufficient14;
      WF (INV S) [sufficient12] by MATCH_MP_TAC WF_SUBSET, sufficient13;
    qed by ONCE_REWRITE_TAC [SN_WF], sufficient12;
    thus SN S ==> CR (RTC S)
    proof
      assume SN S [hyp2];
      forall x y1 y2.
          S x y1 /\ S x y2 ==> (exists z. RTC S y1 z /\ RTC S y2 z) [sufficient3]
      proof
        let x y1 y2 be A;
        assume S x y1 /\ S x y2 [hyp3];
        S x y1 [part5] by MESON_TAC, hyp3;
        S x y2 [part6] by MESON_TAC, hyp3;
        RTC R x y1 /\ RTC R x y2 [first] by ASM_MESON_TAC [RTC_INC_TC], part, part2, part3, part4, hyp2, part5, part6;
        (exists z. RTC R y1 z /\ RTC R y2 z)
        ==> (exists z. RTC S y1 z /\ RTC S y2 z) [second]
        proof
          now [sufficient6]
            let z0 be A;
            assume RTC R y1 z0 [hyp4];
            assume RTC R y2 z0 [hyp5];
            thus exists z. RTC S y1 z /\ RTC S y2 z
            proof
              now [sufficient10]
                let z be A;
                assume RTC R z0 z [hyp6];
                assume NORMAL R z [hyp7];
                thus exists z. RTC S y1 z /\ RTC S y2 z
                proof
                  (SN R /\
                   CR (RTC R) /\
                   (forall x y. S x y ==> TC R x y) /\
                   (forall x y. R x y ==> (exists y'. S x y'))
                   ==> (forall y. NORMAL R y ==> (forall x. RTC R x y ==> RTC S x y)))
                  ==> (exists z. RTC S y1 z /\ RTC S y2 z) [sufficient11] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [RTC_TRANS]), part, part2, part3, part4, hyp2, part5, part6, hyp4, hyp5, hyp6, hyp7;
                qed by MP_TAC
                  (SPECL [`R:A->A->bool`; `S:A->A->bool`]
                     (Miz3_import_facts.get
                        "@binding:Logic/trs.ml:16:4:CONVERGENT_MODIFY_LEMMA:0")), part, part2, part3, part4, hyp2, part5, part6, hyp4, hyp5, hyp6, hyp7, sufficient11;
              end;
              (exists y. RTC R z0 y /\ NORMAL R y)
              ==> (exists z. RTC S y1 z /\ RTC S y2 z) [sufficient9] by DISCH_THEN (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC), part, part2, part3, part4, hyp2, part5, part6, hyp4, hyp5, sufficient10;
              (forall x. exists y. RTC R x y /\ NORMAL R y)
              ==> (exists z. RTC S y1 z /\ RTC S y2 z) [sufficient8] by DISCH_THEN ((o) MP_TAC (SPEC `z0:A`)), part, part2, part3, part4, hyp2, part5, part6, hyp4, hyp5, sufficient9;
              WN R ==> (exists z. RTC S y1 z /\ RTC S y2 z) [sufficient7] by REWRITE_TAC [WN], sufficient8;
            qed by MP_TAC (MATCH_MP SN_WN (ASSUME `SN(R:A->A->bool)`)), part, part2, part3, part4, hyp2, part5, part6, hyp4, hyp5, sufficient7;
          end;
        qed by DISCH_THEN (X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC), part, part2, part3, part4, hyp2, part5, part6, sufficient6;
        (RTC R x y1 /\ RTC R x y2 ==> (exists z. RTC R y1 z /\ RTC R y2 z))
        ==> (exists z. RTC S y1 z /\ RTC S y2 z) [sufficient5] by ANTS_TAC, part, part2, part3, part4, hyp2, part5, part6, first, second;
        (forall x y1 y2.
             RTC R x y1 /\ RTC R x y2 ==> (exists z. RTC R y1 z /\ RTC R y2 z))
        ==> (exists z. RTC S y1 z /\ RTC S y2 z) [sufficient4] by DISCH_THEN
          ((o) MP_TAC
             (SPECL [`x:A`; `y1:A`; `y2:A`])), part, part2, part3, part4, hyp2, part5, part6, sufficient5;
      qed by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CR])), part, part2, part3, part4, hyp2, part5, part6, sufficient4;
      SN S /\ WCR S [sufficient2] by ASM_REWRITE_TAC [WCR], part, part2, part3, part4, hyp2, sufficient3;
    qed by MATCH_MP_TAC NEWMAN_LEMMA, sufficient2;
  end;
qed by MATCH_MP_TAC (TAUT `a /\ (a ==> b) ==> a /\ b`), sufficient;
|miz}));;

let EQUIVALENT_JOINABLE_MODIFY = Miz3_inline.prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x y. S x y ==> TC R x y) /\
         (!x y. R x y ==> ?y'. S x y')
         ==> (!x:A y. JOINABLE S x y = JOINABLE R x y)`,
  ("@binding:Logic/trs.ml:65:4:EQUIVALENT_JOINABLE_MODIFY:0", {miz|!(R:A->A->bool) S. (SN R /\
CR (RTC R) /\
(forall x y. S x y ==> TC R x y) /\
(forall x y. R x y ==> (exists y'. S x y'))
==> (forall x y. JOINABLE S x y <=> JOINABLE R x y))
proof
  let R S be A->A->bool;
  assume SN R /\
  CR (RTC R) /\
  (forall x y. S x y ==> TC R x y) /\
  (forall x y. R x y ==> (exists y'. S x y')) [hyp];
  SN R [part] by MESON_TAC, hyp;
  CR (RTC R) [part2] by MESON_TAC, hyp;
  forall x y. S x y ==> TC R x y [part3] by MESON_TAC, hyp;
  forall x y. R x y ==> (exists y'. S x y') [part4] by MESON_TAC, hyp;
  let x y be A;
  (exists u. RTC S x u /\ RTC S y u)
  ==> (exists u. RTC R x u /\ RTC R y u) [forward]
  proof
    now [sufficient2]
      let z be A;
      assume RTC S x z [hyp2];
      assume RTC S y z [hyp3];
      thus exists u. RTC R x u /\ RTC R y u
      proof
        forall x y. TC S x y ==> TC (TC R) x y [sufficient6] by MATCH_MP_TAC TC_MONO, part3;
        forall x y. TC S x y ==> TC R x y [sufficient5] by GEN_REWRITE_TAC ((o) ((o) (funpow 2 BINDER_CONV) RAND_CONV) ONCE_DEPTH_CONV)
          [GSYM TC_IDEMP], part, part2, part3, part4, hyp2, hyp3, sufficient6;
        forall x y. TC S x y \/ y = x ==> TC R x y \/ y = x [sufficient4] by SUBGOAL_THEN `!x:A y. TC S x y ==> TC R x y`
          (fun th -> ASM_MESON_TAC [th]), part, part2, part3, part4, hyp2, hyp3, sufficient5;
        forall x y. RTC S x y ==> RTC R x y [sufficient3] by REWRITE_TAC [RTC; RC_CASES], sufficient4;
      qed by SUBGOAL_THEN `!x:A y. RTC S x y ==> RTC R x y`
        (fun th -> ASM_MESON_TAC [th]), part, part2, part3, part4, hyp2, hyp3, sufficient3;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC), part, part2, part3, part4, sufficient2;
  (exists u. RTC R x u /\ RTC R y u)
  ==> (exists u. RTC S x u /\ RTC S y u) [backward]
  proof
    now [sufficient7]
      let z be A;
      assume RTC R x z [hyp4];
      assume RTC R y z [hyp5];
      thus exists u. RTC S x u /\ RTC S y u
      proof
        WN R [fact] by MATCH_MP SN_WN, part;
        now [sufficient11]
          let w be A;
          assume RTC R z w [hyp6];
          assume NORMAL R w [hyp7];
          thus exists u. RTC S x u /\ RTC S y u
          proof
            (NORMAL R w ==> (forall x. RTC R x w ==> RTC S x w))
            ==> (exists u. RTC S x u /\ RTC S y u) [sufficient14] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [RTC_TRANS]), part, part2, part3, part4, hyp4, hyp5, hyp6, hyp7;
            (forall y. NORMAL R y ==> (forall x. RTC R x y ==> RTC S x y))
            ==> (exists u. RTC S x u /\ RTC S y u) [sufficient13] by DISCH_THEN ((o) MP_TAC (SPEC `w:A`)), part, part2, part3, part4, hyp4, hyp5, hyp6, hyp7, sufficient14;
            (SN R /\
             CR (RTC R) /\
             (forall x y. S x y ==> TC R x y) /\
             (forall x y. R x y ==> (exists y'. S x y'))
             ==> (forall y. NORMAL R y ==> (forall x. RTC R x y ==> RTC S x y)))
            ==> (exists u. RTC S x u /\ RTC S y u) [sufficient12] by ASM_REWRITE_TAC [], part, part2, part3, part4, hyp4, hyp5, hyp6, hyp7, sufficient13;
          qed by MP_TAC
            (SPECL [`R:A->A->bool`; `S:A->A->bool`]
               (Miz3_import_facts.get
                  "@binding:Logic/trs.ml:16:4:CONVERGENT_MODIFY_LEMMA:0")), part, part2, part3, part4, hyp4, hyp5, hyp6, hyp7, sufficient12;
        end;
        (exists y. RTC R z y /\ NORMAL R y)
        ==> (exists u. RTC S x u /\ RTC S y u) [sufficient10] by DISCH_THEN (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC), part, part2, part3, part4, hyp4, hyp5, sufficient11;
        (forall x. exists y. RTC R x y /\ NORMAL R y)
        ==> (exists u. RTC S x u /\ RTC S y u) [sufficient9] by DISCH_THEN ((o) MP_TAC (SPEC `z:A`)), part, part2, part3, part4, hyp4, hyp5, sufficient10;
        WN R ==> (exists u. RTC S x u /\ RTC S y u) [sufficient8] by REWRITE_TAC [WN], sufficient9;
      qed by MATCH_MP_TAC, sufficient8, fact;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC), part, part2, part3, part4, sufficient7;
  (exists u. RTC S x u /\ RTC S y u) <=>
  (exists u. RTC R x u /\ RTC R y u) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [JOINABLE], sufficient;
|miz}));;

let EQUIVALENT_RSTC_MODIFY = Miz3_inline.prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x y. S x y ==> TC R x y) /\
         (!x y. R x y ==> ?y'. S x y')
         ==> (!x:A y. RSTC S x y = RSTC R x y)`,
  ("@binding:Logic/trs.ml:89:4:EQUIVALENT_RSTC_MODIFY:0", {miz|!(R:A->A->bool) S. (SN R /\
CR (RTC R) /\
(forall x y. S x y ==> TC R x y) /\
(forall x y. R x y ==> (exists y'. S x y'))
==> (forall x y. RSTC S x y <=> RSTC R x y))
proof
  let R S be A->A->bool;
  assume SN R /\
  CR (RTC R) /\
  (forall x y. S x y ==> TC R x y) /\
  (forall x y. R x y ==> (exists y'. S x y')) [hyp];
  let x y be A;
  ((forall x y. R x y ==> (exists y'. S x y'))
   ==> (forall x y. JOINABLE S x y <=> JOINABLE R x y))
  ==> SN S /\ CR (RTC S)
  ==> (JOINABLE S x y <=> JOINABLE R x y) [sufficient4] by (ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC []), hyp;
  (SN R /\
   CR (RTC R) /\
   (forall x y. S x y ==> TC R x y) /\
   (forall x y. R x y ==> (exists y'. S x y'))
   ==> (forall x y. JOINABLE S x y <=> JOINABLE R x y))
  ==> SN S /\ CR (RTC S)
  ==> (RSTC S x y <=> RSTC R x y) [sufficient3] by ASM_SIMP_TAC [CR_RSTC_JOINABLE], hyp, sufficient4;
  SN S /\ CR (RTC S) ==> (RSTC S x y <=> RSTC R x y) [sufficient2] by MP_TAC
    (SPECL [`R:A->A->bool`; `S:A->A->bool`]
       EQUIVALENT_JOINABLE_MODIFY), hyp, sufficient3;
  (SN R /\
   CR (RTC R) /\
   (forall x y. S x y ==> TC R x y) /\
   (forall x y. R x y ==> (exists y'. S x y'))
   ==> SN S /\ CR (RTC S))
  ==> (RSTC S x y <=> RSTC R x y) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (SPECL [`R:A->A->bool`; `S:A->A->bool`]
     CONVERGENT_MODIFY), hyp, sufficient;
|miz}));;

let EQUIVALENT_MODIFY = Miz3_inline.prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x y. S x y ==> TC R x y) /\
         (!x y. R x y ==> ?y'. S x y')
         ==> SN(S) /\ CR(RTC S) /\ (!x:A y. RSTC S x y = RSTC R x y)`,
  ("@binding:Logic/trs.ml:103:4:EQUIVALENT_MODIFY:0", {miz|!(R:A->A->bool) S. (SN R /\
CR (RTC R) /\
(forall x y. S x y ==> TC R x y) /\
(forall x y. R x y ==> (exists y'. S x y'))
==> SN S /\ CR (RTC S) /\ (forall x y. RSTC S x y <=> RSTC R x y))
proof
  let R S be A->A->bool;
  assume SN R /\
  CR (RTC R) /\
  (forall x y. S x y ==> TC R x y) /\
  (forall x y. R x y ==> (exists y'. S x y')) [hyp];
  (SN S /\ CR (RTC S)) /\ (forall x y. RSTC S x y <=> RSTC R x y) [sufficient]
  proof
    thus SN S /\ CR (RTC S)
    proof
      exists R.
          SN R /\
          CR (RTC R) /\
          (forall x y. S x y ==> TC R x y) /\
          (forall x y. R x y ==> (exists y'. S x y')) [sufficient2] by (EXISTS_TAC `R:A->A->bool` THEN ASM_REWRITE_TAC []), hyp;
    qed by MATCH_MP_TAC CONVERGENT_MODIFY, sufficient2;
    thus forall x y. RSTC S x y <=> RSTC R x y by MATCH_MP_TAC EQUIVALENT_RSTC_MODIFY, hyp;
  end;
qed by REWRITE_TAC [CONJ_ASSOC], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Special case of right simplification of rules.                            *)
(* ------------------------------------------------------------------------- *)

let EQUIVALENT_MODIFY_RIGHT = Miz3_inline.prove
 (`!R S S'.
        SN(\x y. R x y \/ S x y) /\
        CR(RTC(\x y. R x y \/ S x y)) /\
        (!s:A t. S s t ==> ?t'. S' s t') /\
        (!s t. S' s t ==> ?u. S s u /\ RTC (\x y. R x y \/ S x y) u t)
        ==> SN(\x y. R x y \/ S' x y) /\
            CR(RTC(\x y. R x y \/ S' x y)) /\
            (!x y. RSTC(\x y. R x y \/ S' x y) x y =
                   RSTC(\x y. R x y \/ S x y) x y)`,
  ("@binding:Logic/trs.ml:119:4:EQUIVALENT_MODIFY_RIGHT:0", {miz|!(R:A->A->bool) S S'. (SN (\x y. R x y \/ S x y) /\
CR (RTC (\x y. R x y \/ S x y)) /\
(forall s t. S s t ==> (exists t'. S' s t')) /\
(forall s t.
     S' s t ==> (exists u. S s u /\ RTC (\x y. R x y \/ S x y) u t))
==> SN (\x y. R x y \/ S' x y) /\
    CR (RTC (\x y. R x y \/ S' x y)) /\
    (forall x y.
         RSTC (\x y. R x y \/ S' x y) x y <=>
         RSTC (\x y. R x y \/ S x y) x y))
proof
  let R S S' be A->A->bool;
  assume SN (\x y. R x y \/ S x y) /\
  CR (RTC (\x y. R x y \/ S x y)) /\
  (forall s t. S s t ==> (exists t'. S' s t')) /\
  (forall s t.
       S' s t ==> (exists u. S s u /\ RTC (\x y. R x y \/ S x y) u t)) [hyp];
  SN (\x y. R x y \/ S x y) [part] by MESON_TAC, hyp;
  CR (RTC (\x y. R x y \/ S x y)) [part2] by MESON_TAC, hyp;
  forall s t. S s t ==> (exists t'. S' s t') [part3] by MESON_TAC, hyp;
  forall s t.
      S' s t ==> (exists u. S s u /\ RTC (\x y. R x y \/ S x y) u t) [part4] by MESON_TAC, hyp;
  (forall x y. R x y \/ S' x y ==> TC (\x y. R x y \/ S x y) x y) /\
  (forall x y. R x y \/ S x y ==> (exists y'. R x y' \/ S' x y')) [sufficient2]
  proof
    thus forall x y. R x y \/ S' x y ==> TC (\x y. R x y \/ S x y) x y
    proof
      let x y be A;
      now [first2]
        assume R x y [hyp4];
        thus TC (\x y. R x y \/ S x y) x y
        proof
          (\x y. R x y \/ S x y) x y [sufficient3] by ASM_REWRITE_TAC [], hyp4;
        qed by MATCH_MP_TAC TC_INC, sufficient3;
      end;
      now [second2]
        assume S' x y [hyp5];
        thus TC (\x y. R x y \/ S x y) x y
        proof
          now [sufficient5]
            let u be A;
            assume S x u [hyp6];
            assume RTC (\x y. R x y \/ S x y) u y [hyp7];
            thus TC (\x y. R x y \/ S x y) x y
            proof
              exists y'.
                  (\x y. R x y \/ S x y) x y' /\ RTC (\x y. R x y \/ S x y) y' y [sufficient6]
              proof
                take u;
              qed by ASM_REWRITE_TAC [], part, part2, part3, part4, hyp5, hyp6, hyp7;
            qed by GEN_REWRITE_TAC I [TC_RTC_CASES_R], part, part2, part3, part4, hyp5, hyp6, hyp7, sufficient6;
          end;
          (exists u. S x u /\ RTC (\x y. R x y \/ S x y) u y)
          ==> TC (\x y. R x y \/ S x y) x y [sufficient4] by DISCH_THEN (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC), part, part2, part3, part4, hyp5, sufficient5;
        qed by FIRST_ASSUM
          ((o) MP_TAC (C MATCH_MP (ASSUME `(S':A->A->bool) x y`))), part, part2, part3, part4, hyp5, sufficient4;
      end;
    qed by STRIP_TAC, part, part2, part3, part4, first2, second2;
    thus forall x y. R x y \/ S x y ==> (exists y'. R x y' \/ S' x y')
    proof
      let x y be A;
      now [first]
        assume R x y [hyp2];
        thus exists y'. R x y' \/ S' x y' by ASM_MESON_TAC [], part, part2, part3, part4, hyp2;
      end;
      now [second]
        assume S x y [hyp3];
        thus exists y'. R x y' \/ S' x y' by ASM_MESON_TAC [], part, part2, part3, part4, hyp3;
      end;
    qed by STRIP_TAC, part, part2, part3, part4, first, second;
  end;
  SN (\x y. R x y \/ S x y) /\
  CR (RTC (\x y. R x y \/ S x y)) /\
  (forall x y.
       (\x y. R x y \/ S' x y) x y ==> TC (\x y. R x y \/ S x y) x y) /\
  (forall x y.
       (\x y. R x y \/ S x y) x y
       ==> (exists y'. (\x y. R x y \/ S' x y) x y')) [sufficient] by ASM_REWRITE_TAC [], part, part2, part3, part4, sufficient2;
qed by MATCH_MP_TAC EQUIVALENT_MODIFY, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And of deletion of joinable ones.                                         *)
(* ------------------------------------------------------------------------- *)

let CONVERGENT_DELETE_LEFT = Miz3_inline.prove
 (`!R S. SN(\x y. R x y \/ S x y) /\
         CR(RTC(\x y. R x y \/ S x y)) /\
         (!x:A y. S x y ==> ?z. R x z)
         ==> SN(R) /\ CR(RTC R) /\
             (!x y. RSTC(R) x y = RSTC(\x y. R x y \/ S x y) x y)`,
  ("@binding:Logic/trs.ml:144:4:CONVERGENT_DELETE_LEFT:0", {miz|!(R:A->A->bool) S. (SN (\x y. R x y \/ S x y) /\
CR (RTC (\x y. R x y \/ S x y)) /\
(forall x y. S x y ==> (exists z. R x z))
==> SN R /\
    CR (RTC R) /\
    (forall x y. RSTC R x y <=> RSTC (\x y. R x y \/ S x y) x y))
proof
  let R S be A->A->bool;
  assume SN (\x y. R x y \/ S x y) /\
  CR (RTC (\x y. R x y \/ S x y)) /\
  (forall x y. S x y ==> (exists z. R x z)) [hyp];
  (forall x y. R x y ==> TC (\x y. R x y \/ S x y) x y) /\
  (forall x y. R x y \/ S x y ==> (exists y'. R x y')) [sufficient2]
  proof
    thus forall x y. R x y ==> TC (\x y. R x y \/ S x y) x y
    proof
      let x y be A;
      assume R x y [hyp3];
    qed by ASM_SIMP_TAC [TC_INC], hyp3;
    thus forall x y. R x y \/ S x y ==> (exists y'. R x y')
    proof
      let x y be A;
      assume R x y \/ S x y [hyp2];
    qed by ASM_MESON_TAC [], hyp, hyp2;
  end;
  SN (\x y. R x y \/ S x y) /\
  CR (RTC (\x y. R x y \/ S x y)) /\
  (forall x y. R x y ==> TC (\x y. R x y \/ S x y) x y) /\
  (forall x y. (\x y. R x y \/ S x y) x y ==> (exists y'. R x y')) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MATCH_MP_TAC EQUIVALENT_MODIFY, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The case of left-simplification is harder; this lemma isn't enough.       *)
(* But given the deletion result above, we don't need this anyway!           *)
(* ------------------------------------------------------------------------- *)

let CONVERGENT_MODIFY_LEMMA = Miz3_inline.prove
 (`!R S S' t.
        SN(\x y. R x y \/ S x y \/ S' x y) /\
        CR(RTC(\x y. R x y \/ S x y)) /\
        (!s t. S s t
               ==> ?s' t'. RTC R s s' /\ RTC R t t' /\
                           (S' s' t' \/ S' t' s')) /\
        NORMAL(\x y. R x y \/ S x y) t
        ==> !s:A. RTC (\x y. R x y \/ S x y) s t
                  ==> RTC (\x y. R x y \/ S' x y) s t`,
  ("@binding:Logic/trs.ml:160:4:CONVERGENT_MODIFY_LEMMA:0", {miz|(!(R :A->A->bool).
 !S S' t.
     SN (\x y. R x y \/ S x y \/ S' x y) /\
     CR (RTC (\x y. R x y \/ S x y)) /\
     (!s t.
          S s t
          ==> (?s' t'.
                   RTC R s s' /\ RTC R t t' /\ (S' s' t' \/ S' t' s'))) /\
     NORMAL (\x y. R x y \/ S x y) t
     ==> (!s.
              RTC (\x y. R x y \/ S x y) s t
              ==> RTC (\x y. R x y \/ S' x y) s t)) [1]
proof
  !S (R :A->A->bool) S' t.
      SN (\x y. (R :A->A->bool) x y \/ S x y \/ S' x y) /\
      CR (RTC (\x y. (R :A->A->bool) x y \/ S x y)) /\
      (!s t.
           S s t
           ==> (?s' t'.
                    RTC (R :A->A->bool) s s' /\
                    RTC (R :A->A->bool) t t' /\
                    (S' s' t' \/ S' t' s'))) /\
      NORMAL (\x y. (R :A->A->bool) x y \/ S x y) t
      ==> (!s.
               RTC (\x y. (R :A->A->bool) x y \/ S x y) s t
               ==> RTC (\x y. (R :A->A->bool) x y \/ S' x y) s t) [2]
  proof
    let S R S' be A->A->bool;
    let t be A;
    NORMAL (\x y. R x y \/ S x y) t
    ==> (!s t.
    S s t
    ==> (?s' t'. RTC R s s' /\ RTC R t t' /\ (S' s' t' \/ S' t' s')))
    ==> CR (RTC (\x y. R x y \/ S x y))
    ==> (!P.
    (!x. (!y. TC (\x y. R x y \/ S x y \/ S' x y) x y ==> P y) ==> P x)
    ==> (!x. P x))
    ==> (!s. RTC (\x y. R x y \/ S x y) s t ==> RTC (\x y. R x y \/ S' x y) s t) [3]
    proof
      assume NORMAL (\x y. R x y \/ S x y) t [4];
      assume !s t.
                 S s t
                 ==> (?s' t'.
                          RTC R s s' /\
                          RTC R t t' /\
                          (S' s' t' \/ S' t' s')) [5];
      assume CR (RTC (\x y. R x y \/ S x y)) [6];
      assume !P.
                 (!x.
                      (!y.
                           TC (\x y. R x y \/ S x y \/ S' x y) x y
                           ==> P y)
                      ==> P x)
                 ==> (!x. P x) [7];
      !s.
          (!y.
               TC (\x y. R x y \/ S x y \/ S' x y) s y
               ==> RTC (\x y. R x y \/ S x y) y t
               ==> RTC (\x y. R x y \/ S' x y) y t)
          ==> RTC (\x y. R x y \/ S x y) s t
          ==> RTC (\x y. R x y \/ S' x y) s t [8]
      proof
        let s be A;
        (!y.
             TC (\x y. R x y \/ S x y \/ S' x y) s y
             ==> RTC (\x y. R x y \/ S x y) y t
             ==> RTC (\x y. R x y \/ S' x y) y t)
        ==> RTC (\x y. R x y \/ S x y) s t
        ==> RTC (\x y. R x y \/ S' x y) s t [9]
        proof
          assume !y.
                     TC (\x y. R x y \/ S x y \/ S' x y) s y
                     ==> RTC (\x y. R x y \/ S x y) y t
                     ==> RTC (\x y. R x y \/ S' x y) y t [10];
          RTC (\x y. R x y \/ S' x y) t t [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [RTC_REFL]),7,6,5,4,10;
          !u.
              RTC (\x y. R x y \/ S x y) u t
              ==> R s u
              ==> RTC (\x y. R x y \/ S' x y) s t [12]
          proof
            let u be A;
            assume RTC (\x y. R x y \/ S x y) u t [13];
            assume R s u [14];
            (\x y. R x y \/ S x y \/ S' x y) s u \/
            (?y.
                 (\x y. R x y \/ S x y \/ S' x y) s y /\
                 TC (\x y. R x y \/ S x y \/ S' x y) y u) [15]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,5,4,10,14,13;
            TC (\x y. R x y \/ S x y \/ S' x y) s u [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TC_CASES_R]),7,6,5,4,10,14,13,15;
            RTC (\x y. R x y \/ S' x y) u t
            ==> RTC (\x y. R x y \/ S' x y) s t [17]
            proof
              assume RTC (\x y. R x y \/ S' x y) u t [18];
              (\x y. R x y \/ S' x y) s u /\
              RTC (\x y. R x y \/ S' x y) u t [19]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,5,4,10,14,13,18;
              ?y.
                  (\x y. R x y \/ S' x y) s y /\
                  RTC (\x y. R x y \/ S' x y) y t [20]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),7,6,5,4,10,14,13,18,19;
              s = t \/
              (?y.
                   (\x y. R x y \/ S' x y) s y /\
                   RTC (\x y. R x y \/ S' x y) y t) [21]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC)),7,6,5,4,10,14,13,18,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),7,6,5,4,10,14,13,18,21;
            (RTC (\x y. R x y \/ S x y) u t
             ==> RTC (\x y. R x y \/ S' x y) u t)
            ==> RTC (\x y. R x y \/ S' x y) s t [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,10,14,13,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (FIRST_ASSUM (fun th -> then_ (MP_TAC (SPEC (parse_term "u:A") th)) ANTS_TAC)),7,6,5,4,10,14,13,16,22;
          !u.
              RTC (\x y. R x y \/ S x y) u t
              ==> S s u
              ==> RTC (\x y. R x y \/ S' x y) s t [23]
          proof
            let u be A;
            assume RTC (\x y. R x y \/ S x y) u t [24];
            assume S s u [25];
            !u' s'.
                RTC R s s' /\ RTC R u u' /\ (S' s' u' \/ S' u' s')
                ==> RTC (\x y. R x y \/ S' x y) s t [26]
            proof
              let u' s' be A;
              S' s' u'
              ==> RTC R u u'
              ==> RTC R s s'
              ==> RTC (\x y. R x y \/ S' x y) s t [27]
              proof
                assume S' s' u' [28];
                assume RTC R u u' [29];
                assume RTC R s s' [30];
                !u u'. R u u' ==> (\x y. R x y \/ S x y \/ S' x y) u u' [31]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),7,6,4,10,25,24,30,28;
                !u u'.
                    RTC R u u'
                    ==> RTC (\x y. R x y \/ S x y \/ S' x y) u u' [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),7,6,4,10,25,24,30,28,31;
                RTC R u u'
                ==> RTC (\x y. R x y \/ S x y \/ S' x y) u u' [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "u':A"; parse_term "u:A"]),7,6,4,10,25,24,30,28,32;
                RTC (\x y. R x y \/ S x y \/ S' x y) u u' [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (u:A) u'")),7,6,4,10,25,24,30,29,28,33;
                (\x y. R x y \/ S x y \/ S' x y) s u /\
                RTC (\x y. R x y \/ S x y \/ S' x y) u u' [35]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,6,4,10,25,24,30,29,28,34;
                ?y.
                    (\x y. R x y \/ S x y \/ S' x y) s y /\
                    RTC (\x y. R x y \/ S x y \/ S' x y) y u' [36]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),7,6,4,10,25,24,30,29,28,35;
                TC (\x y. R x y \/ S x y \/ S' x y) s u' [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TC_RTC_CASES_R]),7,6,4,10,25,24,30,29,28,36;
                !u u'. R u u' ==> (\x y. R x y \/ S x y) u u' [38]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),7,6,4,10,25,24,30,28;
                !u u'. RTC R u u' ==> RTC (\x y. R x y \/ S x y) u u' [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),7,6,4,10,25,24,30,28,38;
                RTC R u u' ==> RTC (\x y. R x y \/ S x y) u u' [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "u':A"; parse_term "u:A"]),7,6,4,10,25,24,30,28,39;
                RTC (\x y. R x y \/ S x y) u u' [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (u:A) u'")),7,6,4,10,25,24,30,29,28,40;
                (\x y. R x y \/ S x y) s u /\
                RTC (\x y. R x y \/ S x y) u u' [42]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,6,4,10,25,24,30,29,28,41;
                ?y.
                    (\x y. R x y \/ S x y) s y /\
                    RTC (\x y. R x y \/ S x y) y u' [43]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),7,6,4,10,25,24,30,29,28,42;
                s = u' \/
                (?y.
                     (\x y. R x y \/ S x y) s y /\
                     RTC (\x y. R x y \/ S x y) y u') [44]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC)),7,6,4,10,25,24,30,29,28,43;
                RTC (\x y. R x y \/ S x y) s u' [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),7,6,4,10,25,24,30,29,28,44;
                (\x y. R x y \/ S x y) s u /\
                RTC (\x y. R x y \/ S x y) u t [46]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,4,10,25,24,30,29,28;
                ?y.
                    (\x y. R x y \/ S x y) s y /\
                    RTC (\x y. R x y \/ S x y) y t [47]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),7,6,4,10,25,24,30,29,28,46;
                s = t \/
                (?y.
                     (\x y. R x y \/ S x y) s y /\
                     RTC (\x y. R x y \/ S x y) y t) [48]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC)),7,6,4,10,25,24,30,29,28,47;
                RTC (\x y. R x y \/ S x y) s t [49]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),7,6,4,10,25,24,30,29,28,48;
                RTC (\x y. R x y \/ S x y) s u' /\
                RTC (\x y. R x y \/ S x y) s t [50]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,4,10,25,24,30,29,28,45,49;
                !z.
                    RTC (\x y. R x y \/ S x y) t z
                    ==> RTC (\x y. R x y \/ S x y) u' z
                    ==> (RTC (\x y. R x y \/ S x y) u' t
                         ==> RTC (\x y. R x y \/ S' x y) u' t)
                    ==> RTC (\x y. R x y \/ S' x y) s t [51]
                proof
                  let z be A;
                  assume RTC (\x y. R x y \/ S x y) t z [52];
                  assume RTC (\x y. R x y \/ S x y) u' z [53];
                  z = t
                  ==> t = z \/
                      (?y.
                           (\x y. R x y \/ S x y) t y /\
                           RTC (\x y. R x y \/ S x y) y z)
                  ==> z = t [54]
                  proof
                    assume z = t [55];
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,4,10,25,24,30,29,28,53,55;
                  ~(z = t)
                  ==> t = z \/
                      (?y.
                           (\x y. R x y \/ S x y) t y /\
                           RTC (\x y. R x y \/ S x y) y z)
                  ==> z = t [56]
                  proof
                    assume ~(z = t) [57];
                    ~(?y. R t y \/ S t y)
                    ==> ~(?y.
                              (R t y \/ S t y) /\
                              RTC (\x y. R x y \/ S x y) y z) [58]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),7,6,4,10,25,24,30,29,28,53,57;
                    ~(?y. (\x y. R x y \/ S x y) t y)
                    ==> ~(?y.
                              (R t y \/ S t y) /\
                              RTC (\x y. R x y \/ S x y) y z) [59]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),7,6,4,10,25,24,30,29,28,53,57,58;
                    ~(?y.
                          (R t y \/ S t y) /\
                          RTC (\x y. R x y \/ S x y) y z) [60]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NORMAL]))),7,6,4,10,25,24,30,29,28,53,57,59;
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,6,4,10,25,24,30,29,28,53,57,60;
                  t = z \/
                  (?y.
                       (\x y. R x y \/ S x y) t y /\
                       RTC (\x y. R x y \/ S x y) y z)
                  ==> z = t [61]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z:A = t"))),7,6,4,10,25,24,30,29,28,53,54,56;
                  RTC (\x y. R x y \/ S x y) t z ==> z = t [62]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),7,6,4,10,25,24,30,29,28,53,61;
                  z = t [63]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC (\\x y. R x y \\/ S x y) t (z:A)")),7,6,4,10,25,24,30,29,28,53,52,62;
                  RTC (\x y. R x y \/ S x y) t t
                  ==> RTC (\x y. R x y \/ S x y) u' t
                  ==> (RTC (\x y. R x y \/ S x y) u' t
                       ==> RTC (\x y. R x y \/ S' x y) u' t)
                  ==> RTC (\x y. R x y \/ S' x y) s t [64]
                  proof
                    assume RTC (\x y. R x y \/ S x y) t t [65];
                    assume RTC (\x y. R x y \/ S x y) u' t [66];
                    RTC (\x y. R x y \/ S' x y) u' t
                    ==> RTC (\x y. R x y \/ S' x y) s t [67]
                    proof
                      assume RTC (\x y. R x y \/ S' x y) u' t [68];
                      !s s'. R s s' ==> (\x y. R x y \/ S' x y) s s' [69]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),7,6,4,10,25,24,29,28,66,65,68;
                      !s s'.
                          RTC R s s'
                          ==> RTC (\x y. R x y \/ S' x y) s s' [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),7,6,4,10,25,24,29,28,66,65,68,69;
                      RTC R s s' ==> RTC (\x y. R x y \/ S' x y) s s' [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "s':A"; parse_term "s:A"]),7,6,4,10,25,24,29,28,66,65,68,70;
                      RTC (\x y. R x y \/ S' x y) s s' [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (s:A) s'")),7,6,4,10,25,24,30,29,28,66,65,68,71;
                      RTC (\x y. R x y \/ S' x y) s s' /\
                      (\x y. R x y \/ S' x y) s' u' [73]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,6,4,10,25,24,30,29,28,66,65,68,72;
                      ?y.
                          RTC (\x y. R x y \/ S' x y) s y /\
                          (\x y. R x y \/ S' x y) y u' [74]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s':A"))),7,6,4,10,25,24,30,29,28,66,65,68,73;
                      s = u' \/
                      (?y.
                           RTC (\x y. R x y \/ S' x y) s y /\
                           (\x y. R x y \/ S' x y) y u') [75]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC)),7,6,4,10,25,24,30,29,28,66,65,68,74;
                      RTC (\x y. R x y \/ S' x y) s u' [76]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_L]),7,6,4,10,25,24,30,29,28,66,65,68,75;
                      RTC (\x y. R x y \/ S' x y) s u' /\
                      RTC (\x y. R x y \/ S' x y) u' t [77]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,10,25,24,30,29,28,66,65,68,76;
                      ?y.
                          RTC (\x y. R x y \/ S' x y) s y /\
                          RTC (\x y. R x y \/ S' x y) y t [78]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u':A")),7,6,4,10,25,24,30,29,28,66,65,68,77;
                      s = t \/
                      (?y.
                           RTC (\x y. R x y \/ S' x y) s y /\
                           RTC (\x y. R x y \/ S' x y) y t) [79]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),7,6,4,10,25,24,30,29,28,66,65,68,78;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES]),7,6,4,10,25,24,30,29,28,66,65,68,79;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,10,25,24,30,29,28,66,65,67;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "z:A = t") SUBST_ALL_TAC),7,6,4,10,25,24,30,29,28,53,52,63,64;
                (?z.
                     RTC (\x y. R x y \/ S x y) u' z /\
                     RTC (\x y. R x y \/ S x y) t z)
                ==> (RTC (\x y. R x y \/ S x y) u' t
                     ==> RTC (\x y. R x y \/ S' x y) u' t)
                ==> RTC (\x y. R x y \/ S' x y) s t [80]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:A") STRIP_ASSUME_TAC)),7,6,4,10,25,24,30,29,28,51;
                (RTC (\x y. R x y \/ S x y) s u' /\
                 RTC (\x y. R x y \/ S x y) s t
                 ==> (?z.
                          RTC (\x y. R x y \/ S x y) u' z /\
                          RTC (\x y. R x y \/ S x y) t z))
                ==> (RTC (\x y. R x y \/ S x y) u' t
                     ==> RTC (\x y. R x y \/ S' x y) u' t)
                ==> RTC (\x y. R x y \/ S' x y) s t [81]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,4,10,25,24,30,29,28,50,80;
                (!x y1 y2.
                     RTC (\x y. R x y \/ S x y) x y1 /\
                     RTC (\x y. R x y \/ S x y) x y2
                     ==> (?z.
                              RTC (\x y. R x y \/ S x y) y1 z /\
                              RTC (\x y. R x y \/ S x y) y2 z))
                ==> (RTC (\x y. R x y \/ S x y) u' t
                     ==> RTC (\x y. R x y \/ S' x y) u' t)
                ==> RTC (\x y. R x y \/ S' x y) s t [82]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "s:A"; parse_term "u':A"; parse_term "t:A"]))),7,6,4,10,25,24,30,29,28,81;
                (RTC (\x y. R x y \/ S x y) u' t
                 ==> RTC (\x y. R x y \/ S' x y) u' t)
                ==> RTC (\x y. R x y \/ S' x y) s t [83]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CR]))),7,6,4,10,25,24,30,29,28,82;
                (TC (\x y. R x y \/ S x y \/ S' x y) s u'
                 ==> RTC (\x y. R x y \/ S x y) u' t
                 ==> RTC (\x y. R x y \/ S' x y) u' t)
                ==> RTC (\x y. R x y \/ S' x y) s t [84]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,4,10,25,24,30,29,28,37,83;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "u':A")))),7,6,4,10,25,24,30,29,28,84;
              S' u' s'
              ==> RTC R u u'
              ==> RTC R s s'
              ==> RTC (\x y. R x y \/ S' x y) s t [85]
              proof
                assume S' u' s' [86];
                assume RTC R u u' [87];
                assume RTC R s s' [88];
                s' = s ==> RTC (\x y. R x y \/ S' x y) s t [89]
                proof
                  assume s' = s [90];
                  s' = s
                  ==> S' u' s'
                  ==> RTC R u u'
                  ==> RTC R s s'
                  ==> RTC (\x y. R x y \/ S x y) u t
                  ==> S s u
                  ==> (!y.
                           TC (\x y. R x y \/ S x y \/ S' x y) s y
                           ==> RTC (\x y. R x y \/ S x y) y t
                           ==> RTC (\x y. R x y \/ S' x y) y t)
                  ==> NORMAL (\x y. R x y \/ S x y) t
                  ==> CR (RTC (\x y. R x y \/ S x y))
                  ==> WF
                      (INV
                      (\x y. TC (\x y. R x y \/ S x y \/ S' x y) x y))
                  ==> RTC (\x y. R x y \/ S' x y) s t [91]
                  proof
                    assume s' = s [92];
                    assume S' u' s' [93];
                    assume RTC R u u' [94];
                    assume RTC R s s' [95];
                    assume RTC (\x y. R x y \/ S x y) u t [96];
                    assume S s u [97];
                    assume !y.
                               TC (\x y. R x y \/ S x y \/ S' x y) s y
                               ==> RTC (\x y. R x y \/ S x y) y t
                               ==> RTC (\x y. R x y \/ S' x y) y t [98];
                    assume NORMAL (\x y. R x y \/ S x y) t [99];
                    assume CR (RTC (\x y. R x y \/ S x y)) [100];
                    assume WF
                           (INV
                           (\x y.
                                TC (\x y. R x y \/ S x y \/ S' x y) x y)) [101];
                    S' u' s
                    ==> RTC R u u'
                    ==> RTC R s s
                    ==> RTC (\x y. R x y \/ S x y \/ S' x y) u u' /\
                        (\x y. R x y \/ S x y \/ S' x y) u' s [102]
                    proof
                      assume S' u' s [103];
                      assume RTC R u u' [104];
                      assume RTC R s s [105];
                      !u u'.
                          R u u'
                          ==> (\x y. R x y \/ S x y \/ S' x y) u u' [106]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),101,100,99,98,97,96,105,103;
                      !u u'.
                          RTC R u u'
                          ==> RTC (\x y. R x y \/ S x y \/ S' x y) u u' [107]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),101,100,99,98,97,96,105,103,106;
                      RTC R u u'
                      ==> RTC (\x y. R x y \/ S x y \/ S' x y) u u' [108]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "u':A"; parse_term "u:A"]),101,100,99,98,97,96,105,103,107;
                      RTC (\x y. R x y \/ S x y \/ S' x y) u u' [109]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (u:A) u'")),101,100,99,98,97,96,105,104,103,108;
                    qed
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),101,100,99,98,97,96,105,104,103,109;
                    RTC (\x y. R x y \/ S x y \/ S' x y) u u' /\
                    (\x y. R x y \/ S x y \/ S' x y) u' s [110]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "s':A = s") SUBST_ALL_TAC)),101,100,99,98,97,96,95,94,93,92,102;
                    ?y.
                        RTC (\x y. R x y \/ S x y \/ S' x y) u y /\
                        (\x y. R x y \/ S x y \/ S' x y) y s [111]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u':A"))),101,100,99,98,97,96,95,94,93,92,110;
                    u = s \/
                    (?y.
                         RTC (\x y. R x y \/ S x y \/ S' x y) u y /\
                         (\x y. R x y \/ S x y \/ S' x y) y s) [112]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC)),101,100,99,98,97,96,95,94,93,92,111;
                    RTC (\x y. R x y \/ S x y \/ S' x y) u s [113]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_L]),101,100,99,98,97,96,95,94,93,92,112;
                    (\x y. R x y \/ S x y \/ S' x y) s u /\
                    RTC (\x y. R x y \/ S x y \/ S' x y) u s [114]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),101,100,99,98,97,96,95,94,93,92,113;
                    ?y.
                        (\x y. R x y \/ S x y \/ S' x y) s y /\
                        RTC (\x y. R x y \/ S x y \/ S' x y) y s [115]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),101,100,99,98,97,96,95,94,93,92,114;
                    TC (\x y. R x y \/ S x y \/ S' x y) s s [116]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TC_RTC_CASES_R]),101,100,99,98,97,96,95,94,93,92,115;
                    ~TC (\x y. R x y \/ S x y \/ S' x y) s s
                    ==> RTC (\x y. R x y \/ S' x y) s t [117]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a ==> ~a ==> b"))),101,100,99,98,97,96,95,94,93,92,116;
                    ~INV
                     (\x y. TC (\x y. R x y \/ S x y \/ S' x y) x y)
                     s
                     s
                    ==> RTC (\x y. R x y \/ S' x y) s t [118]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INV]),101,100,99,98,97,96,95,94,93,92,117;
                    (!x.
                         ~INV
                          (\x y.
                               TC (\x y. R x y \/ S x y \/ S' x y) x y)
                          x
                          x)
                    ==> RTC (\x y. R x y \/ S' x y) s t [119]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "s:A")))),101,100,99,98,97,96,95,94,93,92,118;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP WF_REFL))),101,100,99,98,97,96,95,94,93,92,119;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM SN_NOETHERIAN; SN_WF])),7,6,4,10,25,24,88,87,86,90,91;
                ~(s' = s) ==> RTC (\x y. R x y \/ S' x y) s t [120]
                proof
                  assume ~(s' = s) [121];
                  !s s'.
                      R s s' ==> (\x y. R x y \/ S x y \/ S' x y) s s' [122]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),7,6,4,10,25,24,87,86,121;
                  !s s'.
                      RTC R s s'
                      ==> RTC (\x y. R x y \/ S x y \/ S' x y) s s' [123]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),7,6,4,10,25,24,87,86,121,122;
                  RTC R s s'
                  ==> RTC (\x y. R x y \/ S x y \/ S' x y) s s' [124]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "s':A"; parse_term "s:A"]),7,6,4,10,25,24,87,86,121,123;
                  RTC (\x y. R x y \/ S x y \/ S' x y) s s' [125]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (s:A) s'")),7,6,4,10,25,24,88,87,86,121,124;
                  RTC (\x y. R x y \/ S x y \/ S' x y) s s' /\
                  ~(s = s') [126]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,10,25,24,88,87,86,121,125;
                  TC (\x y. R x y \/ S x y \/ S' x y) s s' [127]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_NE_IMP_TC),7,6,4,10,25,24,88,87,86,121,126;
                  !s s'. R s s' ==> (\x y. R x y \/ S x y) s s' [128]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),7,6,4,10,25,24,87,86,121;
                  !s s'. RTC R s s' ==> RTC (\x y. R x y \/ S x y) s s' [129]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),7,6,4,10,25,24,87,86,121,128;
                  RTC R s s' ==> RTC (\x y. R x y \/ S x y) s s' [130]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "s':A"; parse_term "s:A"]),7,6,4,10,25,24,87,86,121,129;
                  RTC (\x y. R x y \/ S x y) s s' [131]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (s:A) s'")),7,6,4,10,25,24,88,87,86,121,130;
                  (\x y. R x y \/ S x y) s u /\
                  RTC (\x y. R x y \/ S x y) u t [132]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,4,10,25,24,88,87,86,121;
                  ?y.
                      (\x y. R x y \/ S x y) s y /\
                      RTC (\x y. R x y \/ S x y) y t [133]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),7,6,4,10,25,24,88,87,86,121,132;
                  s = t \/
                  (?y.
                       (\x y. R x y \/ S x y) s y /\
                       RTC (\x y. R x y \/ S x y) y t) [134]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC)),7,6,4,10,25,24,88,87,86,121,133;
                  RTC (\x y. R x y \/ S x y) s t [135]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),7,6,4,10,25,24,88,87,86,121,134;
                  RTC (\x y. R x y \/ S x y) s s' /\
                  RTC (\x y. R x y \/ S x y) s t [136]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,4,10,25,24,88,87,86,121,131,135;
                  !z.
                      RTC (\x y. R x y \/ S x y) t z
                      ==> RTC (\x y. R x y \/ S x y) s' z
                      ==> (RTC (\x y. R x y \/ S x y) s' t
                           ==> RTC (\x y. R x y \/ S' x y) s' t)
                      ==> RTC (\x y. R x y \/ S' x y) s t [137]
                  proof
                    let z be A;
                    assume RTC (\x y. R x y \/ S x y) t z [138];
                    assume RTC (\x y. R x y \/ S x y) s' z [139];
                    z = t
                    ==> t = z \/
                        (?y.
                             (\x y. R x y \/ S x y) t y /\
                             RTC (\x y. R x y \/ S x y) y z)
                    ==> z = t [140]
                    proof
                      assume z = t [141];
                    qed
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,4,10,25,24,88,87,86,121,139,141;
                    ~(z = t)
                    ==> t = z \/
                        (?y.
                             (\x y. R x y \/ S x y) t y /\
                             RTC (\x y. R x y \/ S x y) y z)
                    ==> z = t [142]
                    proof
                      assume ~(z = t) [143];
                      ~(?y. R t y \/ S t y)
                      ==> ~(?y.
                                (R t y \/ S t y) /\
                                RTC (\x y. R x y \/ S x y) y z) [144]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),7,6,4,10,25,24,88,87,86,121,139,143;
                      ~(?y. (\x y. R x y \/ S x y) t y)
                      ==> ~(?y.
                                (R t y \/ S t y) /\
                                RTC (\x y. R x y \/ S x y) y z) [145]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),7,6,4,10,25,24,88,87,86,121,139,143,144;
                      ~(?y.
                            (R t y \/ S t y) /\
                            RTC (\x y. R x y \/ S x y) y z) [146]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NORMAL]))),7,6,4,10,25,24,88,87,86,121,139,143,145;
                    qed
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,6,4,10,25,24,88,87,86,121,139,143,146;
                    t = z \/
                    (?y.
                         (\x y. R x y \/ S x y) t y /\
                         RTC (\x y. R x y \/ S x y) y z)
                    ==> z = t [147]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z:A = t"))),7,6,4,10,25,24,88,87,86,121,139,140,142;
                    RTC (\x y. R x y \/ S x y) t z ==> z = t [148]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),7,6,4,10,25,24,88,87,86,121,139,147;
                    z = t [149]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC (\\x y. R x y \\/ S x y) t (z:A)")),7,6,4,10,25,24,88,87,86,121,139,138,148;
                    RTC (\x y. R x y \/ S x y) t t
                    ==> RTC (\x y. R x y \/ S x y) s' t
                    ==> (RTC (\x y. R x y \/ S x y) s' t
                         ==> RTC (\x y. R x y \/ S' x y) s' t)
                    ==> RTC (\x y. R x y \/ S' x y) s t [150]
                    proof
                      assume RTC (\x y. R x y \/ S x y) t t [151];
                      assume RTC (\x y. R x y \/ S x y) s' t [152];
                      RTC (\x y. R x y \/ S' x y) s' t
                      ==> RTC (\x y. R x y \/ S' x y) s t [153]
                      proof
                        assume RTC (\x y. R x y \/ S' x y) s' t [154];
                        !s s'. R s s' ==> (\x y. R x y \/ S' x y) s s' [155]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),7,6,4,10,25,24,87,86,121,152,151,154;
                        !s s'.
                            RTC R s s'
                            ==> RTC (\x y. R x y \/ S' x y) s s' [156]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),7,6,4,10,25,24,87,86,121,152,151,154,155;
                        RTC R s s' ==> RTC (\x y. R x y \/ S' x y) s s' [157]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "s':A"; parse_term "s:A"]),7,6,4,10,25,24,87,86,121,152,151,154,156;
                        RTC (\x y. R x y \/ S' x y) s s' [158]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (s:A) s'")),7,6,4,10,25,24,88,87,86,121,152,151,154,157;
                        RTC (\x y. R x y \/ S' x y) s s' /\
                        RTC (\x y. R x y \/ S' x y) s' t [159]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,10,25,24,88,87,86,121,152,151,154,158;
                        ?y.
                            RTC (\x y. R x y \/ S' x y) s y /\
                            RTC (\x y. R x y \/ S' x y) y t [160]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s':A")),7,6,4,10,25,24,88,87,86,121,152,151,154,159;
                        s = t \/
                        (?y.
                             RTC (\x y. R x y \/ S' x y) s y /\
                             RTC (\x y. R x y \/ S' x y) y t) [161]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),7,6,4,10,25,24,88,87,86,121,152,151,154,160;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES]),7,6,4,10,25,24,88,87,86,121,152,151,154,161;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,10,25,24,88,87,86,121,152,151,153;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "z:A = t") SUBST_ALL_TAC),7,6,4,10,25,24,88,87,86,121,139,138,149,150;
                  (?z.
                       RTC (\x y. R x y \/ S x y) s' z /\
                       RTC (\x y. R x y \/ S x y) t z)
                  ==> (RTC (\x y. R x y \/ S x y) s' t
                       ==> RTC (\x y. R x y \/ S' x y) s' t)
                  ==> RTC (\x y. R x y \/ S' x y) s t [162]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:A") STRIP_ASSUME_TAC)),7,6,4,10,25,24,88,87,86,121,137;
                  (RTC (\x y. R x y \/ S x y) s s' /\
                   RTC (\x y. R x y \/ S x y) s t
                   ==> (?z.
                            RTC (\x y. R x y \/ S x y) s' z /\
                            RTC (\x y. R x y \/ S x y) t z))
                  ==> (RTC (\x y. R x y \/ S x y) s' t
                       ==> RTC (\x y. R x y \/ S' x y) s' t)
                  ==> RTC (\x y. R x y \/ S' x y) s t [163]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,4,10,25,24,88,87,86,121,136,162;
                  (!x y1 y2.
                       RTC (\x y. R x y \/ S x y) x y1 /\
                       RTC (\x y. R x y \/ S x y) x y2
                       ==> (?z.
                                RTC (\x y. R x y \/ S x y) y1 z /\
                                RTC (\x y. R x y \/ S x y) y2 z))
                  ==> (RTC (\x y. R x y \/ S x y) s' t
                       ==> RTC (\x y. R x y \/ S' x y) s' t)
                  ==> RTC (\x y. R x y \/ S' x y) s t [164]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "s:A"; parse_term "s':A"; parse_term "t:A"]))),7,6,4,10,25,24,88,87,86,121,163;
                  (RTC (\x y. R x y \/ S x y) s' t
                   ==> RTC (\x y. R x y \/ S' x y) s' t)
                  ==> RTC (\x y. R x y \/ S' x y) s t [165]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CR]))),7,6,4,10,25,24,88,87,86,121,164;
                  (TC (\x y. R x y \/ S x y \/ S' x y) s s'
                   ==> RTC (\x y. R x y \/ S x y) s' t
                   ==> RTC (\x y. R x y \/ S' x y) s' t)
                  ==> RTC (\x y. R x y \/ S' x y) s t [166]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,4,10,25,24,88,87,86,121,127,165;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "s':A")))),7,6,4,10,25,24,88,87,86,121,166;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s':A = s")),7,6,4,10,25,24,88,87,86,89,120;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),7,6,4,10,25,24,27,85;
            !s' t'.
                RTC R s s' /\ RTC R u t' /\ (S' s' t' \/ S' t' s')
                ==> RTC (\x y. R x y \/ S' x y) s t [167]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "s':A"; parse_term "u':A"]),7,6,4,10,25,24,26;
            (?s' t'.
                 RTC R s s' /\ RTC R u t' /\ (S' s' t' \/ S' t' s'))
            ==> RTC (\x y. R x y \/ S' x y) s t [168]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),7,6,4,10,25,24,167;
            (S s u
             ==> (?s' t'.
                      RTC R s s' /\
                      RTC R u t' /\
                      (S' s' t' \/ S' t' s')))
            ==> RTC (\x y. R x y \/ S' x y) s t [169]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,10,25,24,168;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "s:A"; parse_term "u:A"]))),7,6,5,4,10,25,24,169;
          (?y. (R s y \/ S s y) /\ RTC (\x y. R x y \/ S x y) y t)
          ==> RTC (\x y. R x y \/ S' x y) s t [170]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:A") STRIP_ASSUME_TAC)),7,6,5,4,10,12,23;
          (?y.
               (\x y. R x y \/ S x y) s y /\
               RTC (\x y. R x y \/ S x y) y t)
          ==> RTC (\x y. R x y \/ S' x y) s t [171]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RTC_REFL])),7,6,5,4,10,170;
          s = t \/
          (?y.
               (\x y. R x y \/ S x y) s y /\
               RTC (\x y. R x y \/ S x y) y t)
          ==> RTC (\x y. R x y \/ S' x y) s t [172]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC MP_TAC))),7,6,5,4,10,11,171;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [RTC_CASES_R]),7,6,5,4,10,172;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),7,6,5,4,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,6,5,4,8;
    (!P.
    (!x. (!y. TC (\x y. R x y \/ S x y \/ S' x y) x y ==> P y) ==> P x)
    ==> (!x. P x)) /\
    CR (RTC (\x y. R x y \/ S x y)) /\
    (!s t.
    S s t ==> (?s' t'. RTC R s s' /\ RTC R t t' /\ (S' s' t' \/ S' t' s'))) /\
    NORMAL (\x y. R x y \/ S x y) t
    ==> (!s. RTC (\x y. R x y \/ S x y) s t ==> RTC (\x y. R x y \/ S' x y) s t) [173]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
    SN (TC (\x y. R x y \/ S x y \/ S' x y)) /\
    CR (RTC (\x y. R x y \/ S x y)) /\
    (!s t.
    S s t ==> (?s' t'. RTC R s s' /\ RTC R t t' /\ (S' s' t' \/ S' t' s'))) /\
    NORMAL (\x y. R x y \/ S x y) t
    ==> (!s. RTC (\x y. R x y \/ S x y) s t ==> RTC (\x y. R x y \/ S' x y) s t) [174]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SN_NOETHERIAN]),173;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM SN_TC]),174;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

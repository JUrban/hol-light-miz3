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
  ("@binding:Logic/trs.ml:16:4:CONVERGENT_MODIFY_LEMMA:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (SN:(A->A->bool)->bool) (R:A->A->bool) /\
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
    (!(x:A) (y:A).
         (S:A->A->bool) (x:A) (y:A)
         ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
    ==> (!(y:A).
             (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)
             ==> (!(x:A).
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (x:A)
                      (y:A)
                      ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                          (x:A)
                          (y:A))) [1]
proof
  let R S be A->A->bool;
  (!(x:A) (y:A).
       (R:A->A->bool) (x:A) (y:A)
       ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
  ==> (!(x:A) (y:A).
           (S:A->A->bool) (x:A) (y:A)
           ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A))
  ==> (CR:(A->A->bool)->bool)
      ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool))
  ==> (!(P:A->bool).
           (!(x:A).
                (!(y:A).
                     (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                     (y:A)
                     ==> (P:A->bool) (y:A))
                ==> (P:A->bool) (x:A))
           ==> (!(x:A). (P:A->bool) (x:A)))
  ==> (!(y:A).
           (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)
           ==> (!(x:A).
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                    (y:A)
                    ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                        (x:A)
                        (y:A))) [2]
  proof
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)) [3];
    assume !(x:A) (y:A).
               (S:A->A->bool) (x:A) (y:A)
               ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A) [4];
    assume (CR:(A->A->bool)->bool)
           ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [5];
    assume !(P:A->bool).
               (!(x:A).
                    (!(y:A).
                         (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                         (x:A)
                         (y:A)
                         ==> (P:A->bool) (y:A))
                    ==> (P:A->bool) (x:A))
               ==> (!(x:A). (P:A->bool) (x:A)) [6];
    !(y:A).
        (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)
        ==> (!(x:A).
                 (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (y:A)
                 ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                     (x:A)
                     (y:A)) [7]
    proof
      let y be A;
      (!(y':A). ~(R:A->A->bool) (y:A) (y':A))
      ==> (!(x:A).
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y:A)
               ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                   (y:A)) [8]
      proof
        assume !(y':A). ~(R:A->A->bool) (y:A) (y':A) [9];
        !(x:A).
            (!(y':A).
                 (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (y':A)
                 ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                     (y':A)
                     (y:A)
                 ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                     (y':A)
                     (y:A))
            ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                (y:A)
            ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                (y:A) [10]
        proof
          let x be A;
          (!(y':A).
               (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y':A)
               ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y':A)
                   (y:A)
               ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y':A)
                   (y:A))
          ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)
          ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) [11]
          proof
            assume !(y':A).
                       (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (x:A)
                       (y':A)
                       ==> (RTC:(A->A->bool)->A->A->bool)
                           (R:A->A->bool)
                           (y':A)
                           (y:A)
                       ==> (RTC:(A->A->bool)->A->A->bool)
                           (S:A->A->bool)
                           (y':A)
                           (y:A) [12];
            (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A) (y:A) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [RTC_REFL]),6,5,4,3,9,12;
            !(u:A).
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (u:A)
                (y:A)
                ==> (R:A->A->bool) (x:A) (u:A)
                ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                    (y:A) [14]
            proof
              let u be A;
              assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                     (u:A)
                     (y:A) [15];
              assume (R:A->A->bool) (x:A) (u:A) [16];
              !(v:A).
                  (S:A->A->bool) (x:A) (v:A)
                  ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                      (x:A)
                      (y:A) [17]
              proof
                let v be A;
                assume (S:A->A->bool) (x:A) (v:A) [18];
                (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                (v:A)
                ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                    (y:A) [19]
                proof
                  assume (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                         (x:A)
                         (v:A) [20];
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                  (y:A) /\
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                  (v:A) [21]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RTC_CASES_R; TC_RTC_CASES_R]),6,5,9,12,16,15,18,20;
                  !(z:A).
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (v:A)
                      (z:A)
                      ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                          (y:A)
                          (z:A)
                      ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                          (x:A)
                          (y:A) [22]
                  proof
                    let z be A;
                    assume (RTC:(A->A->bool)->A->A->bool)
                           (R:A->A->bool)
                           (v:A)
                           (z:A) [23];
                    assume (RTC:(A->A->bool)->A->A->bool)
                           (R:A->A->bool)
                           (y:A)
                           (z:A) [24];
                    (z:A) = (y:A) [25]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RTC_CASES_R]),6,5,9,12,16,15,18,20,24,23;
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (v:A)
                    (y:A)
                    ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (y:A)
                        (y:A)
                    ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                        (x:A)
                        (y:A) [26]
                    proof
                      assume (RTC:(A->A->bool)->A->A->bool)
                             (R:A->A->bool)
                             (v:A)
                             (y:A) [27];
                      assume (RTC:(A->A->bool)->A->A->bool)
                             (R:A->A->bool)
                             (y:A)
                             (y:A) [28];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RTC_CASES_R]),6,5,9,12,16,15,18,20,28,27;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "z:A = y") SUBST_ALL_TAC),6,5,9,12,16,15,18,20,24,23,25,26;
                  (?(z:A).
                       (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (y:A)
                       (z:A) /\
                       (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (v:A)
                       (z:A))
                  ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                      (x:A)
                      (y:A) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:A") STRIP_ASSUME_TAC)),6,5,9,12,16,15,18,20,22;
                  ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A) /\
                   (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (v:A)
                   ==> (?(z:A).
                            (RTC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            (y:A)
                            (z:A) /\
                            (RTC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            (v:A)
                            (z:A)))
                  ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                      (x:A)
                      (y:A) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,9,12,16,15,18,20,21,29;
                  (!(x:A) (y1:A) (y2:A).
                       (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (x:A)
                       (y1:A) /\
                       (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (x:A)
                       (y2:A)
                       ==> (?(z:A).
                                (RTC:(A->A->bool)->A->A->bool)
                                (R:A->A->bool)
                                (y1:A)
                                (z:A) /\
                                (RTC:(A->A->bool)->A->A->bool)
                                (R:A->A->bool)
                                (y2:A)
                                (z:A)))
                  ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                      (x:A)
                      (y:A) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "x:A"; parse_term "y:A"; parse_term "v:A"]))),6,5,9,12,16,15,18,20,30;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CR]))),6,5,9,12,16,15,18,20,31;
                ((S:A->A->bool) (x:A) (v:A)
                 ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                     (v:A))
                ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                    (y:A) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,9,12,16,15,18,19;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "x:A"; parse_term "v:A"]))),6,5,4,9,12,16,15,18,32;
              (?(y':A). (S:A->A->bool) (x:A) (y':A))
              ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                  (y:A) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "v:A"))),6,5,4,9,12,16,15,17;
              ((R:A->A->bool) (x:A) (u:A)
               ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
              ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                  (y:A) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,9,12,16,15,33;
              (!(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A)
                   ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
              ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                  (y:A) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "x:A"; parse_term "u:A"]))),6,5,4,9,12,16,15,34;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!x:A y:A. R x y ==> (?y':A. S x y')")),6,5,4,3,9,12,16,15,35;
            (?(y':A).
                 (R:A->A->bool) (x:A) (y':A) /\
                 (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y':A)
                 (y:A))
            ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                (y:A) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:A") STRIP_ASSUME_TAC)),6,5,4,3,9,12,14;
            (x:A) = (y:A) \/
            (?(y':A).
                 (R:A->A->bool) (x:A) (y':A) /\
                 (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y':A)
                 (y:A))
            ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                (y:A) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC MP_TAC)),6,5,4,3,9,12,13,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [RTC_CASES_R]),6,5,4,3,9,12,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,9,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),6,5,4,3,9,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NORMAL; NOT_EXISTS_THM]),6,5,4,3,8;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_TAC),6,5,4,3,7;
  (!(P:A->bool).
       (!(x:A).
            (!(y:A).
                 (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (y:A)
                 ==> (P:A->bool) (y:A))
            ==> (P:A->bool) (x:A))
       ==> (!(x:A). (P:A->bool) (x:A))) /\
  (CR:(A->A->bool)->bool)
  ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
  (!(x:A) (y:A).
       (S:A->A->bool) (x:A) (y:A)
       ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
  (!(x:A) (y:A).
       (R:A->A->bool) (x:A) (y:A)
       ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
  ==> (!(y:A).
           (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)
           ==> (!(x:A).
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                    (y:A)
                    ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                        (x:A)
                        (y:A))) [38]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (SN:(A->A->bool)->bool)
  ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
  (CR:(A->A->bool)->bool)
  ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
  (!(x:A) (y:A).
       (S:A->A->bool) (x:A) (y:A)
       ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
  (!(x:A) (y:A).
       (R:A->A->bool) (x:A) (y:A)
       ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
  ==> (!(y:A).
           (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)
           ==> (!(x:A).
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                    (y:A)
                    ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                        (x:A)
                        (y:A))) [39]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SN_NOETHERIAN]),38;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM SN_TC]),39;
|miz}));;

let CONVERGENT_MODIFY = prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x:A y. S x y ==> TC R x y) /\
         (!x:A y. R x y ==> ?y'. S x y')
         ==> SN(S) /\ CR(RTC S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SN_WF] THEN MATCH_MP_TAC WF_SUBSET THEN
    EXISTS_TAC `INV(TC(R:A->A->bool))` THEN ASM_REWRITE_TAC[INV] THEN
    REWRITE_TAC[GSYM TC_INV; WF_TC] THEN ASM_REWRITE_TAC[GSYM SN_WF];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC NEWMAN_LEMMA THEN ASM_REWRITE_TAC[WCR] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y1:A`; `y2:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CR]) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `y1:A`; `y2:A`]) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[RTC_INC_TC]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(MATCH_MP SN_WN (ASSUME `SN(R:A->A->bool)`)) THEN
  REWRITE_TAC[WN] THEN DISCH_THEN(MP_TAC o SPEC `z0:A`) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`R:A->A->bool`; `S:A->A->bool`] CONVERGENT_MODIFY_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[RTC_TRANS]);;

let EQUIVALENT_JOINABLE_MODIFY = prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x y. S x y ==> TC R x y) /\
         (!x y. R x y ==> ?y'. S x y')
         ==> (!x:A y. JOINABLE S x y = JOINABLE R x y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[JOINABLE] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `!x:A y. RTC S x y ==> RTC R x y`
     (fun th -> ASM_MESON_TAC[th]) THEN
    REWRITE_TAC[RTC; RC_CASES] THEN
    SUBGOAL_THEN `!x:A y. TC S x y ==> TC R x y`
     (fun th -> ASM_MESON_TAC[th]) THEN
    GEN_REWRITE_TAC (funpow 2 BINDER_CONV o RAND_CONV o ONCE_DEPTH_CONV)
     [GSYM TC_IDEMP] THEN
    MATCH_MP_TAC TC_MONO THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP SN_WN) THEN REWRITE_TAC[WN] THEN
    DISCH_THEN(MP_TAC o SPEC `z:A`) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`R:A->A->bool`; `S:A->A->bool`] CONVERGENT_MODIFY_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `w:A`) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RTC_TRANS]]);;

let EQUIVALENT_RSTC_MODIFY = prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x y. S x y ==> TC R x y) /\
         (!x y. R x y ==> ?y'. S x y')
         ==> (!x:A y. RSTC S x y = RSTC R x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`R:A->A->bool`; `S:A->A->bool`] CONVERGENT_MODIFY) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`R:A->A->bool`; `S:A->A->bool`]
               EQUIVALENT_JOINABLE_MODIFY) THEN
  ASM_SIMP_TAC[CR_RSTC_JOINABLE] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

let EQUIVALENT_MODIFY = prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x y. S x y ==> TC R x y) /\
         (!x y. R x y ==> ?y'. S x y')
         ==> SN(S) /\ CR(RTC S) /\ (!x:A y. RSTC S x y = RSTC R x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONVERGENT_MODIFY THEN EXISTS_TAC `R:A->A->bool`;
    MATCH_MP_TAC EQUIVALENT_RSTC_MODIFY] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Special case of right simplification of rules.                            *)
(* ------------------------------------------------------------------------- *)

let EQUIVALENT_MODIFY_RIGHT = prove
 (`!R S S'.
        SN(\x y. R x y \/ S x y) /\
        CR(RTC(\x y. R x y \/ S x y)) /\
        (!s:A t. S s t ==> ?t'. S' s t') /\
        (!s t. S' s t ==> ?u. S s u /\ RTC (\x y. R x y \/ S x y) u t)
        ==> SN(\x y. R x y \/ S' x y) /\
            CR(RTC(\x y. R x y \/ S' x y)) /\
            (!x y. RSTC(\x y. R x y \/ S' x y) x y =
                   RSTC(\x y. R x y \/ S x y) x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC EQUIVALENT_MODIFY THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THENL
   [MATCH_MP_TAC TC_INC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(S':A->A->bool) x y`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    GEN_REWRITE_TAC I [TC_RTC_CASES_R] THEN
    EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* And of deletion of joinable ones.                                         *)
(* ------------------------------------------------------------------------- *)

let CONVERGENT_DELETE_LEFT = prove
 (`!R S. SN(\x y. R x y \/ S x y) /\
         CR(RTC(\x y. R x y \/ S x y)) /\
         (!x:A y. S x y ==> ?z. R x z)
         ==> SN(R) /\ CR(RTC R) /\
             (!x y. RSTC(R) x y = RSTC(\x y. R x y \/ S x y) x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC EQUIVALENT_MODIFY THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TC_INC] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The case of left-simplification is harder; this lemma isn't enough.       *)
(* But given the deletion result above, we don't need this anyway!           *)
(* ------------------------------------------------------------------------- *)

let CONVERGENT_MODIFY_LEMMA = prove
 (`!R S S' t.
        SN(\x y. R x y \/ S x y \/ S' x y) /\
        CR(RTC(\x y. R x y \/ S x y)) /\
        (!s t. S s t
               ==> ?s' t'. RTC R s s' /\ RTC R t t' /\
                           (S' s' t' \/ S' t' s')) /\
        NORMAL(\x y. R x y \/ S x y) t
        ==> !s:A. RTC (\x y. R x y \/ S x y) s t
                  ==> RTC (\x y. R x y \/ S' x y) s t`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM SN_TC] THEN
  REWRITE_TAC[SN_NOETHERIAN] THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [RTC_CASES_R] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC MP_TAC) THEN
  REWRITE_TAC[RTC_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THENL
   [FIRST_ASSUM(fun th -> MP_TAC(SPEC `u:A` th) THEN ANTS_TAC) THENL
     [ONCE_REWRITE_TAC[TC_CASES_R] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ONCE_REWRITE_TAC[RTC_CASES_R] THEN
    DISJ2_TAC THEN EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:A`; `u:A`]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s':A`; `u':A`] THEN STRIP_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `u':A`) THEN ANTS_TAC THENL
     [ONCE_REWRITE_TAC[TC_RTC_CASES_R] THEN EXISTS_TAC `u:A` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `RTC R (u:A) u'` THEN
      MAP_EVERY (fun s -> SPEC_TAC(s,s)) [`u':A`; `u:A`] THEN
      MATCH_MP_TAC RTC_MONO THEN SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CR]) THEN
    DISCH_THEN(MP_TAC o SPECL [`s:A`; `u':A`; `t:A`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ONCE_REWRITE_TAC[RTC_CASES_R] THEN DISJ2_TAC THEN EXISTS_TAC `u:A` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `RTC R (u:A) u'` THEN
        MAP_EVERY (fun s -> SPEC_TAC(s,s)) [`u':A`; `u:A`] THEN
        MATCH_MP_TAC RTC_MONO THEN SIMP_TAC[];
        ALL_TAC] THEN
      ONCE_REWRITE_TAC[RTC_CASES_R] THEN DISJ2_TAC THEN EXISTS_TAC `u:A` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `z:A = t` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `RTC (\x y. R x y \/ S x y) t (z:A)` THEN
      ONCE_REWRITE_TAC[RTC_CASES_R] THEN
      ASM_CASES_TAC `z:A = t` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NORMAL]) THEN
      REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[RTC_CASES] THEN DISJ2_TAC THEN
    EXISTS_TAC `u':A` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[RTC_CASES_L] THEN DISJ2_TAC THEN
    EXISTS_TAC `s':A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `RTC R (s:A) s'` THEN
    MAP_EVERY (fun s -> SPEC_TAC(s,s)) [`s':A`; `s:A`] THEN
    MATCH_MP_TAC RTC_MONO THEN SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `s':A = s` THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GSYM SN_NOETHERIAN; SN_WF]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP WF_REFL) THEN
    DISCH_THEN(MP_TAC o SPEC `s:A`) THEN REWRITE_TAC[INV] THEN
    MATCH_MP_TAC(TAUT `a ==> ~a ==> b`) THEN
    ONCE_REWRITE_TAC[TC_RTC_CASES_R] THEN EXISTS_TAC `u:A` THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[RTC_CASES_L] THEN DISJ2_TAC THEN EXISTS_TAC `u':A` THEN
    UNDISCH_THEN `s':A = s` SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `RTC R (u:A) u'` THEN
    MAP_EVERY (fun s -> SPEC_TAC(s,s)) [`u':A`; `u:A`] THEN
    MATCH_MP_TAC RTC_MONO THEN SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `s':A`) THEN ANTS_TAC THENL
   [MATCH_MP_TAC RTC_NE_IMP_TC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `RTC R (s:A) s'` THEN
    MAP_EVERY (fun s -> SPEC_TAC(s,s)) [`s':A`; `s:A`] THEN
    MATCH_MP_TAC RTC_MONO THEN SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CR]) THEN
  DISCH_THEN(MP_TAC o SPECL [`s:A`; `s':A`; `t:A`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `RTC R (s:A) s'` THEN
      MAP_EVERY (fun s -> SPEC_TAC(s,s)) [`s':A`; `s:A`] THEN
      MATCH_MP_TAC RTC_MONO THEN SIMP_TAC[];
      ONCE_REWRITE_TAC[RTC_CASES_R] THEN DISJ2_TAC THEN EXISTS_TAC `u:A` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `z:A = t` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `RTC (\x y. R x y \/ S x y) t (z:A)` THEN
    ONCE_REWRITE_TAC[RTC_CASES_R] THEN
    ASM_CASES_TAC `z:A = t` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NORMAL]) THEN
    REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[RTC_CASES] THEN DISJ2_TAC THEN
  EXISTS_TAC `s':A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `RTC R (s:A) s'` THEN
  MAP_EVERY (fun s -> SPEC_TAC(s,s)) [`s':A`; `s:A`] THEN
  MATCH_MP_TAC RTC_MONO THEN SIMP_TAC[]);;

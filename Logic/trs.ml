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

let CONVERGENT_MODIFY = Miz3_inline.prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x:A y. S x y ==> TC R x y) /\
         (!x:A y. R x y ==> ?y'. S x y')
         ==> SN(S) /\ CR(RTC S)`,
  ("@binding:Logic/trs.ml:41:4:CONVERGENT_MODIFY:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (SN:(A->A->bool)->bool) (R:A->A->bool) /\
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
    (!(x:A) (y:A).
         (S:A->A->bool) (x:A) (y:A)
         ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
    ==> (SN:(A->A->bool)->bool) (S:A->A->bool) /\
        (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)) [1]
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
  ==> (SN:(A->A->bool)->bool) (R:A->A->bool)
  ==> (SN:(A->A->bool)->bool) (S:A->A->bool) /\
      (CR:(A->A->bool)->bool)
      ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)) [2]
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
    assume (SN:(A->A->bool)->bool) (R:A->A->bool) [6];
    (WF:(A->A->bool)->bool)
    ((INV:(A->A->bool)->A->A->bool) (R:A->A->bool)) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM SN_WF]),6,5,4,3;
    (WF:(A->A->bool)->bool)
    ((INV:(A->A->bool)->A->A->bool)
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM TC_INV; WF_TC]),6,5,4,3,7;
    (!(x:A) (y:A).
         (INV:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A)
         ==> (INV:(A->A->bool)->A->A->bool)
             ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
             (x:A)
             (y:A)) /\
    (WF:(A->A->bool)->bool)
    ((INV:(A->A->bool)->A->A->bool)
    ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INV]),6,5,4,3,8;
    ?(v:A->A->bool).
        (!(x:A) (y:A).
             (INV:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A)
             ==> (v:A->A->bool) (x:A) (y:A)) /\
        (WF:(A->A->bool)->bool) (v:A->A->bool) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "INV(TC(R:A->A->bool))")),6,5,4,3,9;
    (WF:(A->A->bool)->bool)
    ((INV:(A->A->bool)->A->A->bool) (S:A->A->bool)) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC WF_SUBSET),6,5,4,3,10;
    (SN:(A->A->bool)->bool) (S:A->A->bool) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SN_WF]),6,5,4,3,11;
    (SN:(A->A->bool)->bool) (S:A->A->bool)
    ==> (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)) [13]
    proof
      assume (SN:(A->A->bool)->bool) (S:A->A->bool) [14];
      !(x:A) (y1:A) (y2:A).
          (S:A->A->bool) (x:A) (y1:A) /\ (S:A->A->bool) (x:A) (y2:A)
          ==> (?(z:A).
                   (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y1:A)
                   (z:A) /\
                   (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y2:A)
                   (z:A)) [15]
      proof
        let x y1 y2 be A;
        (S:A->A->bool) (x:A) (y2:A)
        ==> (S:A->A->bool) (x:A) (y1:A)
        ==> (?(z:A).
                 (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y1:A)
                 (z:A) /\
                 (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y2:A)
                 (z:A)) [16]
        proof
          assume (S:A->A->bool) (x:A) (y2:A) [17];
          assume (S:A->A->bool) (x:A) (y1:A) [18];
          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RTC_INC_TC]),6,5,4,3,14,18,17;
          !(z0:A).
              (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y2:A)
              (z0:A)
              ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y1:A)
                  (z0:A)
              ==> (?(z:A).
                       (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                       (y1:A)
                       (z:A) /\
                       (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                       (y2:A)
                       (z:A)) [20]
          proof
            let z0 be A;
            assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y2:A)
                   (z0:A) [21];
            assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y1:A)
                   (z0:A) [22];
            !(z:A).
                (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (z:A)
                ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                    (z0:A)
                    (z:A)
                ==> (?(z:A).
                         (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                         (y1:A)
                         (z:A) /\
                         (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                         (y2:A)
                         (z:A)) [23]
            proof
              let z be A;
              assume (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool)
                     (z:A) [24];
              assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z0:A)
                     (z:A) [25];
              (!(y:A).
                   (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)
                   ==> (!(x:A).
                            (RTC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            (x:A)
                            (y:A)
                            ==> (RTC:(A->A->bool)->A->A->bool)
                                (S:A->A->bool)
                                (x:A)
                                (y:A)))
              ==> (?(z:A).
                       (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                       (y1:A)
                       (z:A) /\
                       (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                       (y2:A)
                       (z:A)) [26]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RTC_TRANS]),6,5,4,3,14,18,17,22,21,25,24;
              ((SN:(A->A->bool)->bool) (R:A->A->bool) /\
               (CR:(A->A->bool)->bool)
               ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
               (!(x:A) (y:A).
                    (S:A->A->bool) (x:A) (y:A)
                    ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (x:A)
                        (y:A)) /\
               (!(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A)
                    ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
               ==> (!(y:A).
                        (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool)
                        (y:A)
                        ==> (!(x:A).
                                 (RTC:(A->A->bool)->A->A->bool)
                                 (R:A->A->bool)
                                 (x:A)
                                 (y:A)
                                 ==> (RTC:(A->A->bool)->A->A->bool)
                                     (S:A->A->bool)
                                     (x:A)
                                     (y:A))))
              ==> (?(z:A).
                       (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                       (y1:A)
                       (z:A) /\
                       (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                       (y2:A)
                       (z:A)) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,14,18,17,22,21,25,24,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "R:A->A->bool"; parse_term "S:A->A->bool"]
     (Miz3_import_facts.get
        "@binding:Logic/trs.ml:16:4:CONVERGENT_MODIFY_LEMMA:0"))),6,5,4,3,14,18,17,22,21,25,24,27;
            (?(y:A).
                 (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z0:A)
                 (y:A) /\
                 (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A))
            ==> (?(z:A).
                     (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                     (y1:A)
                     (z:A) /\
                     (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                     (y2:A)
                     (z:A)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:A") STRIP_ASSUME_TAC)),6,5,4,3,14,18,17,22,21,23;
            (!(x:A).
                 ?(y:A).
                     (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                     (x:A)
                     (y:A) /\
                     (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool)
                     (y:A))
            ==> (?(z:A).
                     (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                     (y1:A)
                     (z:A) /\
                     (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                     (y2:A)
                     (z:A)) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z0:A")))),6,5,4,3,14,18,17,22,21,28;
            (WN:(A->A->bool)->bool) (R:A->A->bool)
            ==> (?(z:A).
                     (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                     (y1:A)
                     (z:A) /\
                     (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                     (y2:A)
                     (z:A)) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [WN]),6,5,4,3,14,18,17,22,21,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (MATCH_MP SN_WN (ASSUME (parse_term "SN(R:A->A->bool)")))),6,5,4,3,14,18,17,22,21,30;
          (?(z:A).
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y1:A)
               (z:A) /\
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y2:A)
               (z:A))
          ==> (?(z:A).
                   (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y1:A)
                   (z:A) /\
                   (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y2:A)
                   (z:A)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z0:A") STRIP_ASSUME_TAC)),6,5,4,3,14,18,17,20;
          ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y1:A) /\
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y2:A)
           ==> (?(z:A).
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                    (y1:A)
                    (z:A) /\
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                    (y2:A)
                    (z:A)))
          ==> (?(z:A).
                   (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y1:A)
                   (z:A) /\
                   (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y2:A)
                   (z:A)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,14,18,17,19,31;
          (!(x:A) (y1:A) (y2:A).
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y1:A) /\
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y2:A)
               ==> (?(z:A).
                        (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (y1:A)
                        (z:A) /\
                        (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (y2:A)
                        (z:A)))
          ==> (?(z:A).
                   (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y1:A)
                   (z:A) /\
                   (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y2:A)
                   (z:A)) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL [parse_term "x:A"; parse_term "y1:A"; parse_term "y2:A"]))),6,5,4,3,14,18,17,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CR]))),6,5,4,3,14,18,17,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,14,16;
      (SN:(A->A->bool)->bool) (S:A->A->bool) /\
      (WCR:(A->A->bool)->bool) (S:A->A->bool) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [WCR]),6,5,4,3,14,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NEWMAN_LEMMA),6,5,4,3,14,34;
    (SN:(A->A->bool)->bool) (S:A->A->bool) /\
    ((SN:(A->A->bool)->bool) (S:A->A->bool)
     ==> (CR:(A->A->bool)->bool)
         ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool))) [35]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,12,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),6,5,4,3,35;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let EQUIVALENT_JOINABLE_MODIFY = Miz3_inline.prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x y. S x y ==> TC R x y) /\
         (!x y. R x y ==> ?y'. S x y')
         ==> (!x:A y. JOINABLE S x y = JOINABLE R x y)`,
  ("@binding:Logic/trs.ml:65:4:EQUIVALENT_JOINABLE_MODIFY:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (SN:(A->A->bool)->bool) (R:A->A->bool) /\
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
    (!(x:A) (y:A).
         (S:A->A->bool) (x:A) (y:A)
         ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
    ==> (!(x:A) (y:A).
             (JOINABLE:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
             (y:A) =
             (JOINABLE:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
             (y:A)) [1]
proof
  !(S:A->A->bool) (R:A->A->bool) (x:A) (y:A).
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A)
           ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
      ==> (!(x:A) (y:A).
               (S:A->A->bool) (x:A) (y:A)
               ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A))
      ==> (CR:(A->A->bool)->bool)
          ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      ==> (SN:(A->A->bool)->bool) (R:A->A->bool)
      ==> (JOINABLE:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
          (y:A) =
          (JOINABLE:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
          (y:A) [2]
  proof
    let S R be A->A->bool;
    let x y be A;
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)) [3];
    assume !(x:A) (y:A).
               (S:A->A->bool) (x:A) (y:A)
               ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A) [4];
    assume (CR:(A->A->bool)->bool)
           ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [5];
    assume (SN:(A->A->bool)->bool) (R:A->A->bool) [6];
    !(z:A).
        (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A) (z:A)
        ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (z:A)
        ==> (?(u:A).
                 (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (u:A) /\
                 (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A)
                 (u:A)) [7]
    proof
      let z be A;
      assume (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A) (z:A) [8];
      assume (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (z:A) [9];
      !(x:A) (y:A).
          (TC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A)
          ==> (TC:(A->A->bool)->A->A->bool)
              ((TC:(A->A->bool)->A->A->bool) (R:A->A->bool))
              (x:A)
              (y:A) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TC_MONO),6,5,4,3,9,8,4;
      !(x:A) (y:A).
          (TC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A)
          ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [11] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) (funpow 2 BINDER_CONV) RAND_CONV) ONCE_DEPTH_CONV)
  [GSYM TC_IDEMP]),6,5,4,3,9,8,10;
      !(x:A) (y:A).
          (TC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) \/
          (y:A) = (x:A)
          ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) \/
              (y:A) = (x:A) [12] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!x:A y. TC S x y ==> TC R x y")
  (fun th -> ASM_MESON_TAC [th])),6,5,4,3,9,8,11;
      !(x:A) (y:A).
          (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A)
          ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RTC; RC_CASES]),6,5,4,3,9,8,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!x:A y. RTC S x y ==> RTC R x y")
  (fun th -> ASM_MESON_TAC [th])),6,5,4,3,9,8,13;
    (?(u:A).
         (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (u:A) /\
         (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A) (u:A))
    ==> (?(u:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (u:A) /\
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (u:A)) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:A") STRIP_ASSUME_TAC)),6,5,4,3,7;
    !(z:A).
        (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A)
        ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A)
        ==> (?(u:A).
                 (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (u:A) /\
                 (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A)
                 (u:A)) [15]
    proof
      let z be A;
      assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (z:A) [16];
      assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (z:A) [17];
      !(w:A).
          (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (w:A)
          ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (w:A)
          ==> (?(u:A).
                   (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                   (u:A) /\
                   (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A)
                   (u:A)) [18]
      proof
        let w be A;
        assume (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (w:A) [19];
        assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A)
               (w:A) [20];
        (!(x:A).
             (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (w:A)
             ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (w:A))
        ==> (?(u:A).
                 (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (u:A) /\
                 (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A)
                 (u:A)) [21]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RTC_TRANS]),6,5,4,3,17,16,20,19;
        ((NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (w:A)
         ==> (!(x:A).
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                  (w:A)
                  ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                      (x:A)
                      (w:A)))
        ==> (?(u:A).
                 (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (u:A) /\
                 (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A)
                 (u:A)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,17,16,20,19,21;
        (!(y:A).
             (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)
             ==> (!(x:A).
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (x:A)
                      (y:A)
                      ==> (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)
                          (x:A)
                          (y:A)))
        ==> (?(u:A).
                 (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (u:A) /\
                 (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A)
                 (u:A)) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "w:A")))),6,5,4,3,17,16,20,19,22;
        ((SN:(A->A->bool)->bool) (R:A->A->bool) /\
         (CR:(A->A->bool)->bool)
         ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
         (!(x:A) (y:A).
              (S:A->A->bool) (x:A) (y:A)
              ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                  (y:A)) /\
         (!(x:A) (y:A).
              (R:A->A->bool) (x:A) (y:A)
              ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
         ==> (!(y:A).
                  (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)
                  ==> (!(x:A).
                           (RTC:(A->A->bool)->A->A->bool)
                           (R:A->A->bool)
                           (x:A)
                           (y:A)
                           ==> (RTC:(A->A->bool)->A->A->bool)
                               (S:A->A->bool)
                               (x:A)
                               (y:A))))
        ==> (?(u:A).
                 (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
                 (u:A) /\
                 (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A)
                 (u:A)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,17,16,20,19,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "R:A->A->bool"; parse_term "S:A->A->bool"]
     (Miz3_import_facts.get
        "@binding:Logic/trs.ml:16:4:CONVERGENT_MODIFY_LEMMA:0"))),6,5,4,3,17,16,20,19,24;
      (?(y:A).
           (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (z:A) (y:A) /\
           (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A))
      ==> (?(u:A).
               (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
               (u:A) /\
               (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A)
               (u:A)) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "w:A") STRIP_ASSUME_TAC)),6,5,4,3,17,16,18;
      (!(x:A).
           ?(y:A).
               (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y:A) /\
               (NORMAL:(A->A->bool)->A->bool) (R:A->A->bool) (y:A))
      ==> (?(u:A).
               (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
               (u:A) /\
               (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A)
               (u:A)) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z:A")))),6,5,4,3,17,16,25;
      (WN:(A->A->bool)->bool) (R:A->A->bool)
      ==> (?(u:A).
               (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
               (u:A) /\
               (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A)
               (u:A)) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [WN]),6,5,4,3,17,16,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP SN_WN))),6,5,4,3,17,16,27;
    (?(u:A).
         (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (u:A) /\
         (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (u:A))
    ==> (?(u:A).
             (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (u:A) /\
             (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A) (u:A)) [28]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:A") STRIP_ASSUME_TAC)),6,5,4,3,15;
    (?(u:A).
         (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (u:A) /\
         (RTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (y:A) (u:A)) =
    (?(u:A).
         (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (u:A) /\
         (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (y:A) (u:A)) [29]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (EQ_TAC),6,5,4,3,14,28;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [JOINABLE]),6,5,4,3,29;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let EQUIVALENT_RSTC_MODIFY = Miz3_inline.prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x y. S x y ==> TC R x y) /\
         (!x y. R x y ==> ?y'. S x y')
         ==> (!x:A y. RSTC S x y = RSTC R x y)`,
  ("@binding:Logic/trs.ml:89:4:EQUIVALENT_RSTC_MODIFY:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (SN:(A->A->bool)->bool) (R:A->A->bool) /\
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
    (!(x:A) (y:A).
         (S:A->A->bool) (x:A) (y:A)
         ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
    ==> (!(x:A) (y:A).
             (RSTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) =
             (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) [1]
proof
  !(S:A->A->bool) (R:A->A->bool) (x:A) (y:A).
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A)
           ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
      ==> (!(x:A) (y:A).
               (S:A->A->bool) (x:A) (y:A)
               ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A))
      ==> (CR:(A->A->bool)->bool)
          ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool))
      ==> (SN:(A->A->bool)->bool) (R:A->A->bool)
      ==> (RSTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) =
          (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [2]
  proof
    let S R be A->A->bool;
    let x y be A;
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)) [3];
    assume !(x:A) (y:A).
               (S:A->A->bool) (x:A) (y:A)
               ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A) [4];
    assume (CR:(A->A->bool)->bool)
           ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [5];
    assume (SN:(A->A->bool)->bool) (R:A->A->bool) [6];
    (!(x:A) (y:A).
         (JOINABLE:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) =
         (JOINABLE:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A))
    ==> (SN:(A->A->bool)->bool) (S:A->A->bool) /\
        (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool))
    ==> (JOINABLE:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) =
        (JOINABLE:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),6,5,4,3;
    ((!(x:A) (y:A).
          (R:A->A->bool) (x:A) (y:A)
          ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
     ==> (!(x:A) (y:A).
              (JOINABLE:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
              (y:A) =
              (JOINABLE:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
              (y:A)))
    ==> (SN:(A->A->bool)->bool) (S:A->A->bool) /\
        (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool))
    ==> (JOINABLE:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) =
        (JOINABLE:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,7;
    ((SN:(A->A->bool)->bool) (R:A->A->bool) /\
     (CR:(A->A->bool)->bool)
     ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
     (!(x:A) (y:A).
          (S:A->A->bool) (x:A) (y:A)
          ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
     (!(x:A) (y:A).
          (R:A->A->bool) (x:A) (y:A)
          ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
     ==> (!(x:A) (y:A).
              (JOINABLE:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
              (y:A) =
              (JOINABLE:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
              (y:A)))
    ==> (SN:(A->A->bool)->bool) (S:A->A->bool) /\
        (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool))
    ==> (RSTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) =
        (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [CR_RSTC_JOINABLE]),6,5,4,3,8;
    (SN:(A->A->bool)->bool) (S:A->A->bool) /\
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool))
    ==> (RSTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) =
        (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [10] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "R:A->A->bool"; parse_term "S:A->A->bool"]
     EQUIVALENT_JOINABLE_MODIFY)),6,5,4,3,9;
    ((SN:(A->A->bool)->bool) (R:A->A->bool) /\
     (CR:(A->A->bool)->bool)
     ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
     (!(x:A) (y:A).
          (S:A->A->bool) (x:A) (y:A)
          ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
     (!(x:A) (y:A).
          (R:A->A->bool) (x:A) (y:A)
          ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
     ==> (SN:(A->A->bool)->bool) (S:A->A->bool) /\
         (CR:(A->A->bool)->bool)
         ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)))
    ==> (RSTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) =
        (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,10;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "R:A->A->bool"; parse_term "S:A->A->bool"]
     CONVERGENT_MODIFY)),6,5,4,3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let EQUIVALENT_MODIFY = Miz3_inline.prove
 (`!R S. SN R /\
         CR(RTC R) /\
         (!x y. S x y ==> TC R x y) /\
         (!x y. R x y ==> ?y'. S x y')
         ==> SN(S) /\ CR(RTC S) /\ (!x:A y. RSTC S x y = RSTC R x y)`,
  ("@binding:Logic/trs.ml:103:4:EQUIVALENT_MODIFY:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (SN:(A->A->bool)->bool) (R:A->A->bool) /\
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
    (!(x:A) (y:A).
         (S:A->A->bool) (x:A) (y:A)
         ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
    ==> (SN:(A->A->bool)->bool) (S:A->A->bool) /\
        (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)) /\
        (!(x:A) (y:A).
             (RSTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) =
             (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) [1]
proof
  !(S:A->A->bool) (R:A->A->bool).
      (SN:(A->A->bool)->bool) (R:A->A->bool) /\
      (CR:(A->A->bool)->bool)
      ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
      (!(x:A) (y:A).
           (S:A->A->bool) (x:A) (y:A)
           ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A)
           ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
      ==> (SN:(A->A->bool)->bool) (S:A->A->bool) /\
          (CR:(A->A->bool)->bool)
          ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)) /\
          (!(x:A) (y:A).
               (RSTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A)
               (y:A) =
               (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
               (y:A)) [2]
  proof
    let S R be A->A->bool;
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)))
    ==> (!(x:A) (y:A).
             (S:A->A->bool) (x:A) (y:A)
             ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                 (y:A))
    ==> (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool))
    ==> (SN:(A->A->bool)->bool) (R:A->A->bool)
    ==> (SN:(A->A->bool)->bool) (S:A->A->bool) /\
        (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)) /\
        (!(x:A) (y:A).
             (RSTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) =
             (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) [3]
    proof
      assume !(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A)
                 ==> (?(y':A). (S:A->A->bool) (x:A) (y':A)) [4];
      assume !(x:A) (y:A).
                 (S:A->A->bool) (x:A) (y:A)
                 ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                     (y:A) [5];
      assume (CR:(A->A->bool)->bool)
             ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) [6];
      assume (SN:(A->A->bool)->bool) (R:A->A->bool) [7];
      (SN:(A->A->bool)->bool) (R:A->A->bool) /\
      (CR:(A->A->bool)->bool)
      ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
      (!(x:A) (y:A).
           (S:A->A->bool) (x:A) (y:A)
           ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) /\
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A)
           ==> (?(y':A). (S:A->A->bool) (x:A) (y':A))) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4;
      ?(R:A->A->bool).
          (SN:(A->A->bool)->bool) (R:A->A->bool) /\
          (CR:(A->A->bool)->bool)
          ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
          (!(x:A) (y:A).
               (S:A->A->bool) (x:A) (y:A)
               ==> (TC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A)
                   (y:A)) /\
          (!(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (?(y':A). (S:A->A->bool) (x:A) (y':A))) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "R:A->A->bool")),7,6,5,4,8;
      (SN:(A->A->bool)->bool) (S:A->A->bool) /\
      (CR:(A->A->bool)->bool)
      ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CONVERGENT_MODIFY),7,6,5,4,9;
      !(x:A) (y:A).
          (RSTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) =
          (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQUIVALENT_RSTC_MODIFY),7,6,5,4,8;
      ((SN:(A->A->bool)->bool) (S:A->A->bool) /\
       (CR:(A->A->bool)->bool)
       ((RTC:(A->A->bool)->A->A->bool) (S:A->A->bool))) /\
      (!(x:A) (y:A).
           (RSTC:(A->A->bool)->A->A->bool) (S:A->A->bool) (x:A) (y:A) =
           (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [CONJ_ASSOC]),7,6,5,4,12;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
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
  ("@binding:Logic/trs.ml:119:4:EQUIVALENT_MODIFY_RIGHT:0", {miz|!(R:A->A->bool) (S:A->A->bool) (S':A->A->bool).
    (SN:(A->A->bool)->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)) /\
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))) /\
    (!(s:A) (t:A).
         (S:A->A->bool) (s:A) (t:A)
         ==> (?(t':A). (S':A->A->bool) (s:A) (t':A))) /\
    (!(s:A) (t:A).
         (S':A->A->bool) (s:A) (t:A)
         ==> (?(u:A).
                  (S:A->A->bool) (s:A) (u:A) /\
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A))
                  (u:A)
                  (t:A)))
    ==> (SN:(A->A->bool)->bool)
        (\(x:A) (y:A).
             (R:A->A->bool) (x:A) (y:A) \/ (S':A->A->bool) (x:A) (y:A)) /\
        (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool)
        (\(x:A) (y:A).
             (R:A->A->bool) (x:A) (y:A) \/ (S':A->A->bool) (x:A) (y:A))) /\
        (!(x:A) (y:A).
             (RSTC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S':A->A->bool) (x:A) (y:A))
             (x:A)
             (y:A) =
             (RSTC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))
             (x:A)
             (y:A)) [1]
proof
  !(S':A->A->bool) (R:A->A->bool) (S:A->A->bool).
      (SN:(A->A->bool)->bool)
      (\(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)) /\
      (CR:(A->A->bool)->bool)
      ((RTC:(A->A->bool)->A->A->bool)
      (\(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))) /\
      (!(s:A) (t:A).
           (S:A->A->bool) (s:A) (t:A)
           ==> (?(t':A). (S':A->A->bool) (s:A) (t':A))) /\
      (!(s:A) (t:A).
           (S':A->A->bool) (s:A) (t:A)
           ==> (?(u:A).
                    (S:A->A->bool) (s:A) (u:A) /\
                    (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A))
                    (u:A)
                    (t:A)))
      ==> (SN:(A->A->bool)->bool)
          (\(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A) \/
               (S':A->A->bool) (x:A) (y:A)) /\
          (CR:(A->A->bool)->bool)
          ((RTC:(A->A->bool)->A->A->bool)
          (\(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A) \/
               (S':A->A->bool) (x:A) (y:A))) /\
          (!(x:A) (y:A).
               (RSTC:(A->A->bool)->A->A->bool)
               (\(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A) \/
                    (S':A->A->bool) (x:A) (y:A))
               (x:A)
               (y:A) =
               (RSTC:(A->A->bool)->A->A->bool)
               (\(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A) \/
                    (S:A->A->bool) (x:A) (y:A))
               (x:A)
               (y:A)) [2]
  proof
    let S' R S be A->A->bool;
    (!(s:A) (t:A).
         (S':A->A->bool) (s:A) (t:A)
         ==> (?(u:A).
                  (S:A->A->bool) (s:A) (u:A) /\
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A))
                  (u:A)
                  (t:A)))
    ==> (!(s:A) (t:A).
             (S:A->A->bool) (s:A) (t:A)
             ==> (?(t':A). (S':A->A->bool) (s:A) (t':A)))
    ==> (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool)
        (\(x:A) (y:A).
             (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)))
    ==> (SN:(A->A->bool)->bool)
        (\(x:A) (y:A).
             (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))
    ==> (SN:(A->A->bool)->bool)
        (\(x:A) (y:A).
             (R:A->A->bool) (x:A) (y:A) \/ (S':A->A->bool) (x:A) (y:A)) /\
        (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool)
        (\(x:A) (y:A).
             (R:A->A->bool) (x:A) (y:A) \/ (S':A->A->bool) (x:A) (y:A))) /\
        (!(x:A) (y:A).
             (RSTC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S':A->A->bool) (x:A) (y:A))
             (x:A)
             (y:A) =
             (RSTC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))
             (x:A)
             (y:A)) [3]
    proof
      assume !(s:A) (t:A).
                 (S':A->A->bool) (s:A) (t:A)
                 ==> (?(u:A).
                          (S:A->A->bool) (s:A) (u:A) /\
                          (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S:A->A->bool) (x:A) (y:A))
                          (u:A)
                          (t:A)) [4];
      assume !(s:A) (t:A).
                 (S:A->A->bool) (s:A) (t:A)
                 ==> (?(t':A). (S':A->A->bool) (s:A) (t':A)) [5];
      assume (CR:(A->A->bool)->bool)
             ((RTC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))) [6];
      assume (SN:(A->A->bool)->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A)) [7];
      !(x:A) (y:A).
          (R:A->A->bool) (x:A) (y:A) \/ (S':A->A->bool) (x:A) (y:A)
          ==> (TC:(A->A->bool)->A->A->bool)
              (\(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A) \/
                   (S:A->A->bool) (x:A) (y:A))
              (x:A)
              (y:A) [8]
      proof
        let x y be A;
        (R:A->A->bool) (x:A) (y:A)
        ==> (TC:(A->A->bool)->A->A->bool)
            (\(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A) \/
                 (S:A->A->bool) (x:A) (y:A))
            (x:A)
            (y:A) [9]
        proof
          assume (R:A->A->bool) (x:A) (y:A) [10];
          (\(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))
          (x:A)
          (y:A) [11]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,5,4,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TC_INC),7,6,5,4,10,11;
        (S':A->A->bool) (x:A) (y:A)
        ==> (TC:(A->A->bool)->A->A->bool)
            (\(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A) \/
                 (S:A->A->bool) (x:A) (y:A))
            (x:A)
            (y:A) [12]
        proof
          assume (S':A->A->bool) (x:A) (y:A) [13];
          !(u:A).
              (RTC:(A->A->bool)->A->A->bool)
              (\(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A) \/
                   (S:A->A->bool) (x:A) (y:A))
              (u:A)
              (y:A)
              ==> (S:A->A->bool) (x:A) (u:A)
              ==> (TC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A))
                  (x:A)
                  (y:A) [14]
          proof
            let u be A;
            assume (RTC:(A->A->bool)->A->A->bool)
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S:A->A->bool) (x:A) (y:A))
                   (u:A)
                   (y:A) [15];
            assume (S:A->A->bool) (x:A) (u:A) [16];
            (\(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A) \/
                 (S:A->A->bool) (x:A) (y:A))
            (x:A)
            (u:A) /\
            (RTC:(A->A->bool)->A->A->bool)
            (\(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A) \/
                 (S:A->A->bool) (x:A) (y:A))
            (u:A)
            (y:A) [17]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,5,4,13,16,15;
            ?(y':A).
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A))
                (x:A)
                (y':A) /\
                (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A))
                (y':A)
                (y:A) [18]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),7,6,5,4,13,16,15,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [TC_RTC_CASES_R]),7,6,5,4,13,16,15,18;
          (?(u:A).
               (S:A->A->bool) (x:A) (u:A) /\
               (RTC:(A->A->bool)->A->A->bool)
               (\(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A) \/
                    (S:A->A->bool) (x:A) (y:A))
               (u:A)
               (y:A))
          ==> (TC:(A->A->bool)->A->A->bool)
              (\(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A) \/
                   (S:A->A->bool) (x:A) (y:A))
              (x:A)
              (y:A) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:A") STRIP_ASSUME_TAC)),7,6,5,4,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (C MATCH_MP (ASSUME (parse_term "(S':A->A->bool) x y"))))),7,6,5,4,13,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (STRIP_TAC),7,6,5,4,9,12;
      !(y:A) (x:A).
          (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)
          ==> (?(y':A).
                   (R:A->A->bool) (x:A) (y':A) \/
                   (S':A->A->bool) (x:A) (y':A)) [20]
      proof
        let y x be A;
        (R:A->A->bool) (x:A) (y:A)
        ==> (?(y':A).
                 (R:A->A->bool) (x:A) (y':A) \/
                 (S':A->A->bool) (x:A) (y':A)) [21]
        proof
          assume (R:A->A->bool) (x:A) (y:A) [22];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,22;
        (S:A->A->bool) (x:A) (y:A)
        ==> (?(y':A).
                 (R:A->A->bool) (x:A) (y':A) \/
                 (S':A->A->bool) (x:A) (y':A)) [23]
        proof
          assume (S:A->A->bool) (x:A) (y:A) [24];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (STRIP_TAC),7,6,5,4,21,23;
      !(x:A) (y:A).
          (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)
          ==> (?(y':A).
                   (R:A->A->bool) (x:A) (y':A) \/
                   (S':A->A->bool) (x:A) (y':A)) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:A"; parse_term "y:A"]),7,6,5,4,20;
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) \/ (S':A->A->bool) (x:A) (y:A)
           ==> (TC:(A->A->bool)->A->A->bool)
               (\(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A) \/
                    (S:A->A->bool) (x:A) (y:A))
               (x:A)
               (y:A)) /\
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)
           ==> (?(y':A).
                    (R:A->A->bool) (x:A) (y':A) \/
                    (S':A->A->bool) (x:A) (y':A))) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,8,25;
      (SN:(A->A->bool)->bool)
      (\(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)) /\
      (CR:(A->A->bool)->bool)
      ((RTC:(A->A->bool)->A->A->bool)
      (\(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))) /\
      (!(x:A) (y:A).
           (\(x:A) (y:A).
                (R:A->A->bool) (x:A) (y:A) \/
                (S':A->A->bool) (x:A) (y:A))
           (x:A)
           (y:A)
           ==> (TC:(A->A->bool)->A->A->bool)
               (\(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A) \/
                    (S:A->A->bool) (x:A) (y:A))
               (x:A)
               (y:A)) /\
      (!(x:A) (y:A).
           (\(x:A) (y:A).
                (R:A->A->bool) (x:A) (y:A) \/
                (S:A->A->bool) (x:A) (y:A))
           (x:A)
           (y:A)
           ==> (?(y':A).
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (x:A)
                    (y':A))) [27]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,6,5,4,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQUIVALENT_MODIFY),7,6,5,4,27;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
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
  ("@binding:Logic/trs.ml:144:4:CONVERGENT_DELETE_LEFT:0", {miz|!(R:A->A->bool) (S:A->A->bool).
    (SN:(A->A->bool)->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)) /\
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))) /\
    (!(x:A) (y:A).
         (S:A->A->bool) (x:A) (y:A)
         ==> (?(z:A). (R:A->A->bool) (x:A) (z:A)))
    ==> (SN:(A->A->bool)->bool) (R:A->A->bool) /\
        (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
        (!(x:A) (y:A).
             (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
             (RSTC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))
             (x:A)
             (y:A)) [1]
proof
  let R S be A->A->bool;
  (!(x:A) (y:A).
       (S:A->A->bool) (x:A) (y:A)
       ==> (?(z:A). (R:A->A->bool) (x:A) (z:A)))
  ==> (CR:(A->A->bool)->bool)
      ((RTC:(A->A->bool)->A->A->bool)
      (\(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)))
  ==> (SN:(A->A->bool)->bool)
      (\(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))
  ==> (SN:(A->A->bool)->bool) (R:A->A->bool) /\
      (CR:(A->A->bool)->bool)
      ((RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)) /\
      (!(x:A) (y:A).
           (RSTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (x:A) (y:A) =
           (RSTC:(A->A->bool)->A->A->bool)
           (\(x:A) (y:A).
                (R:A->A->bool) (x:A) (y:A) \/
                (S:A->A->bool) (x:A) (y:A))
           (x:A)
           (y:A)) [2]
  proof
    assume !(x:A) (y:A).
               (S:A->A->bool) (x:A) (y:A)
               ==> (?(z:A). (R:A->A->bool) (x:A) (z:A)) [3];
    assume (CR:(A->A->bool)->bool)
           ((RTC:(A->A->bool)->A->A->bool)
           (\(x:A) (y:A).
                (R:A->A->bool) (x:A) (y:A) \/
                (S:A->A->bool) (x:A) (y:A))) [4];
    assume (SN:(A->A->bool)->bool)
           (\(x:A) (y:A).
                (R:A->A->bool) (x:A) (y:A) \/
                (S:A->A->bool) (x:A) (y:A)) [5];
    !(x:A) (y:A).
        (R:A->A->bool) (x:A) (y:A)
        ==> (TC:(A->A->bool)->A->A->bool)
            (\(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A) \/
                 (S:A->A->bool) (x:A) (y:A))
            (x:A)
            (y:A) [6]
    proof
      let x y be A;
      (R:A->A->bool) (x:A) (y:A)
      ==> (TC:(A->A->bool)->A->A->bool)
          (\(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))
          (x:A)
          (y:A) [7]
      proof
        assume (R:A->A->bool) (x:A) (y:A) [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [TC_INC]),5,4,3,8;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,3,7;
    !(y:A) (x:A).
        (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)
        ==> (?(y':A). (R:A->A->bool) (x:A) (y':A)) [9]
    proof
      let y x be A;
      (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)
      ==> (?(y':A). (R:A->A->bool) (x:A) (y':A)) [10]
      proof
        assume (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A) [11];
        ?(y':A). (R:A->A->bool) (x:A) (y':A) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [TC_INC]),5,4,3,11,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,3,10;
    !(x:A) (y:A).
        (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)
        ==> (?(y':A). (R:A->A->bool) (x:A) (y':A)) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:A"; parse_term "y:A"]),5,4,3,9;
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (TC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))
             (x:A)
             (y:A)) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)
         ==> (?(y':A). (R:A->A->bool) (x:A) (y':A))) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,6,13;
    (SN:(A->A->bool)->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)) /\
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (TC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))
             (x:A)
             (y:A)) /\
    (!(x:A) (y:A).
         (\(x:A) (y:A).
              (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))
         (x:A)
         (y:A)
         ==> (?(y':A). (R:A->A->bool) (x:A) (y':A))) [15]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [])),5,4,3,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQUIVALENT_MODIFY),5,4,3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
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
  ("@binding:Logic/trs.ml:160:4:CONVERGENT_MODIFY_LEMMA:0", {miz|!(R:A->A->bool) (S:A->A->bool) (S':A->A->bool) 
    (t:A).
    (SN:(A->A->bool)->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/
         (S:A->A->bool) (x:A) (y:A) \/
         (S':A->A->bool) (x:A) (y:A)) /\
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))) /\
    (!(s:A) (t:A).
         (S:A->A->bool) (s:A) (t:A)
         ==> (?(s':A) (t':A).
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (s:A)
                  (s':A) /\
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (t:A)
                  (t':A) /\
                  ((S':A->A->bool) (s':A) (t':A) \/
                   (S':A->A->bool) (t':A) (s':A)))) /\
    (NORMAL:(A->A->bool)->A->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))
    (t:A)
    ==> (!(s:A).
             (RTC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))
             (s:A)
             (t:A)
             ==> (RTC:(A->A->bool)->A->A->bool)
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S':A->A->bool) (x:A) (y:A))
                 (s:A)
                 (t:A)) [1]
proof
  !(S:A->A->bool) (R:A->A->bool) (S':A->A->bool) 
      (t:A).
      (SN:(A->A->bool)->bool)
      (\(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) \/
           (S:A->A->bool) (x:A) (y:A) \/
           (S':A->A->bool) (x:A) (y:A)) /\
      (CR:(A->A->bool)->bool)
      ((RTC:(A->A->bool)->A->A->bool)
      (\(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))) /\
      (!(s:A) (t:A).
           (S:A->A->bool) (s:A) (t:A)
           ==> (?(s':A) (t':A).
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (s:A)
                    (s':A) /\
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (t:A)
                    (t':A) /\
                    ((S':A->A->bool) (s':A) (t':A) \/
                     (S':A->A->bool) (t':A) (s':A)))) /\
      (NORMAL:(A->A->bool)->A->bool)
      (\(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))
      (t:A)
      ==> (!(s:A).
               (RTC:(A->A->bool)->A->A->bool)
               (\(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A) \/
                    (S:A->A->bool) (x:A) (y:A))
               (s:A)
               (t:A)
               ==> (RTC:(A->A->bool)->A->A->bool)
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S':A->A->bool) (x:A) (y:A))
                   (s:A)
                   (t:A)) [2]
  proof
    let S R S' be A->A->bool;
    let t be A;
    (NORMAL:(A->A->bool)->A->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))
    (t:A)
    ==> (!(s:A) (t:A).
             (S:A->A->bool) (s:A) (t:A)
             ==> (?(s':A) (t':A).
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (s:A)
                      (s':A) /\
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (t:A)
                      (t':A) /\
                      ((S':A->A->bool) (s':A) (t':A) \/
                       (S':A->A->bool) (t':A) (s':A))))
    ==> (CR:(A->A->bool)->bool)
        ((RTC:(A->A->bool)->A->A->bool)
        (\(x:A) (y:A).
             (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A)))
    ==> (!(P:A->bool).
             (!(x:A).
                  (!(y:A).
                       (TC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A) \/
                            (S':A->A->bool) (x:A) (y:A))
                       (x:A)
                       (y:A)
                       ==> (P:A->bool) (y:A))
                  ==> (P:A->bool) (x:A))
             ==> (!(x:A). (P:A->bool) (x:A)))
    ==> (!(s:A).
             (RTC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))
             (s:A)
             (t:A)
             ==> (RTC:(A->A->bool)->A->A->bool)
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S':A->A->bool) (x:A) (y:A))
                 (s:A)
                 (t:A)) [3]
    proof
      assume (NORMAL:(A->A->bool)->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))
             (t:A) [4];
      assume !(s:A) (t:A).
                 (S:A->A->bool) (s:A) (t:A)
                 ==> (?(s':A) (t':A).
                          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                          (s:A)
                          (s':A) /\
                          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                          (t:A)
                          (t':A) /\
                          ((S':A->A->bool) (s':A) (t':A) \/
                           (S':A->A->bool) (t':A) (s':A))) [5];
      assume (CR:(A->A->bool)->bool)
             ((RTC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))) [6];
      assume !(P:A->bool).
                 (!(x:A).
                      (!(y:A).
                           (TC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A) \/
                                (S':A->A->bool) (x:A) (y:A))
                           (x:A)
                           (y:A)
                           ==> (P:A->bool) (y:A))
                      ==> (P:A->bool) (x:A))
                 ==> (!(x:A). (P:A->bool) (x:A)) [7];
      !(s:A).
          (!(y:A).
               (TC:(A->A->bool)->A->A->bool)
               (\(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A) \/
                    (S:A->A->bool) (x:A) (y:A) \/
                    (S':A->A->bool) (x:A) (y:A))
               (s:A)
               (y:A)
               ==> (RTC:(A->A->bool)->A->A->bool)
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S:A->A->bool) (x:A) (y:A))
                   (y:A)
                   (t:A)
               ==> (RTC:(A->A->bool)->A->A->bool)
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S':A->A->bool) (x:A) (y:A))
                   (y:A)
                   (t:A))
          ==> (RTC:(A->A->bool)->A->A->bool)
              (\(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A) \/
                   (S:A->A->bool) (x:A) (y:A))
              (s:A)
              (t:A)
          ==> (RTC:(A->A->bool)->A->A->bool)
              (\(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A) \/
                   (S':A->A->bool) (x:A) (y:A))
              (s:A)
              (t:A) [8]
      proof
        let s be A;
        (!(y:A).
             (TC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A) \/
                  (S':A->A->bool) (x:A) (y:A))
             (s:A)
             (y:A)
             ==> (RTC:(A->A->bool)->A->A->bool)
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S:A->A->bool) (x:A) (y:A))
                 (y:A)
                 (t:A)
             ==> (RTC:(A->A->bool)->A->A->bool)
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S':A->A->bool) (x:A) (y:A))
                 (y:A)
                 (t:A))
        ==> (RTC:(A->A->bool)->A->A->bool)
            (\(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A) \/
                 (S:A->A->bool) (x:A) (y:A))
            (s:A)
            (t:A)
        ==> (RTC:(A->A->bool)->A->A->bool)
            (\(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A) \/
                 (S':A->A->bool) (x:A) (y:A))
            (s:A)
            (t:A) [9]
        proof
          assume !(y:A).
                     (TC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A) \/
                          (S':A->A->bool) (x:A) (y:A))
                     (s:A)
                     (y:A)
                     ==> (RTC:(A->A->bool)->A->A->bool)
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S:A->A->bool) (x:A) (y:A))
                         (y:A)
                         (t:A)
                     ==> (RTC:(A->A->bool)->A->A->bool)
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S':A->A->bool) (x:A) (y:A))
                         (y:A)
                         (t:A) [10];
          (RTC:(A->A->bool)->A->A->bool)
          (\(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A) \/
               (S':A->A->bool) (x:A) (y:A))
          (t:A)
          (t:A) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [RTC_REFL]),7,6,5,4,10;
          !(u:A).
              (RTC:(A->A->bool)->A->A->bool)
              (\(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A) \/
                   (S:A->A->bool) (x:A) (y:A))
              (u:A)
              (t:A)
              ==> (R:A->A->bool) (s:A) (u:A)
              ==> (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S':A->A->bool) (x:A) (y:A))
                  (s:A)
                  (t:A) [12]
          proof
            let u be A;
            assume (RTC:(A->A->bool)->A->A->bool)
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S:A->A->bool) (x:A) (y:A))
                   (u:A)
                   (t:A) [13];
            assume (R:A->A->bool) (s:A) (u:A) [14];
            (\(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A) \/
                 (S:A->A->bool) (x:A) (y:A) \/
                 (S':A->A->bool) (x:A) (y:A))
            (s:A)
            (u:A) \/
            (?(y:A).
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S:A->A->bool) (x:A) (y:A) \/
                      (S':A->A->bool) (x:A) (y:A))
                 (s:A)
                 (y:A) /\
                 (TC:(A->A->bool)->A->A->bool)
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S:A->A->bool) (x:A) (y:A) \/
                      (S':A->A->bool) (x:A) (y:A))
                 (y:A)
                 (u:A)) [15]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,5,4,10,14,13;
            (TC:(A->A->bool)->A->A->bool)
            (\(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A) \/
                 (S:A->A->bool) (x:A) (y:A) \/
                 (S':A->A->bool) (x:A) (y:A))
            (s:A)
            (u:A) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TC_CASES_R]),7,6,5,4,10,14,13,15;
            (RTC:(A->A->bool)->A->A->bool)
            (\(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A) \/
                 (S':A->A->bool) (x:A) (y:A))
            (u:A)
            (t:A)
            ==> (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S':A->A->bool) (x:A) (y:A))
                (s:A)
                (t:A) [17]
            proof
              assume (RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S':A->A->bool) (x:A) (y:A))
                     (u:A)
                     (t:A) [18];
              (\(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A) \/
                   (S':A->A->bool) (x:A) (y:A))
              (s:A)
              (u:A) /\
              (RTC:(A->A->bool)->A->A->bool)
              (\(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A) \/
                   (S':A->A->bool) (x:A) (y:A))
              (u:A)
              (t:A) [19]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,5,4,10,14,13,18;
              ?(y:A).
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S':A->A->bool) (x:A) (y:A))
                  (s:A)
                  (y:A) /\
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S':A->A->bool) (x:A) (y:A))
                  (y:A)
                  (t:A) [20]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),7,6,5,4,10,14,13,18,19;
              (s:A) = (t:A) \/
              (?(y:A).
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S':A->A->bool) (x:A) (y:A))
                   (s:A)
                   (y:A) /\
                   (RTC:(A->A->bool)->A->A->bool)
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S':A->A->bool) (x:A) (y:A))
                   (y:A)
                   (t:A)) [21]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC)),7,6,5,4,10,14,13,18,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),7,6,5,4,10,14,13,18,21;
            ((RTC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))
             (u:A)
             (t:A)
             ==> (RTC:(A->A->bool)->A->A->bool)
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S':A->A->bool) (x:A) (y:A))
                 (u:A)
                 (t:A))
            ==> (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S':A->A->bool) (x:A) (y:A))
                (s:A)
                (t:A) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,10,14,13,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (FIRST_ASSUM (fun th -> then_ (MP_TAC (SPEC (parse_term "u:A") th)) ANTS_TAC)),7,6,5,4,10,14,13,16,22;
          !(u:A).
              (RTC:(A->A->bool)->A->A->bool)
              (\(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A) \/
                   (S:A->A->bool) (x:A) (y:A))
              (u:A)
              (t:A)
              ==> (S:A->A->bool) (s:A) (u:A)
              ==> (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S':A->A->bool) (x:A) (y:A))
                  (s:A)
                  (t:A) [23]
          proof
            let u be A;
            assume (RTC:(A->A->bool)->A->A->bool)
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S:A->A->bool) (x:A) (y:A))
                   (u:A)
                   (t:A) [24];
            assume (S:A->A->bool) (s:A) (u:A) [25];
            !(u':A) (s':A).
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (s:A)
                (s':A) /\
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (u:A)
                (u':A) /\
                ((S':A->A->bool) (s':A) (u':A) \/
                 (S':A->A->bool) (u':A) (s':A))
                ==> (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (s:A)
                    (t:A) [26]
            proof
              let u' s' be A;
              (S':A->A->bool) (s':A) (u':A)
              ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (u:A)
                  (u':A)
              ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (s:A)
                  (s':A)
              ==> (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S':A->A->bool) (x:A) (y:A))
                  (s:A)
                  (t:A) [27]
              proof
                assume (S':A->A->bool) (s':A) (u':A) [28];
                assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (u:A)
                       (u':A) [29];
                assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (s:A)
                       (s':A) [30];
                !(u:A) (u':A).
                    (R:A->A->bool) (u:A) (u':A)
                    ==> (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (u:A)
                        (u':A) [31]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),7,6,4,10,25,24,30,28;
                !(u:A) (u':A).
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (u:A)
                    (u':A)
                    ==> (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (u:A)
                        (u':A) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),7,6,4,10,25,24,30,28,31;
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (u:A)
                (u':A)
                ==> (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (u:A)
                    (u':A) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "u':A"; parse_term "u:A"]),7,6,4,10,25,24,30,28,32;
                (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A) \/
                     (S':A->A->bool) (x:A) (y:A))
                (u:A)
                (u':A) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (u:A) u'")),7,6,4,10,25,24,30,29,28,33;
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A) \/
                     (S':A->A->bool) (x:A) (y:A))
                (s:A)
                (u:A) /\
                (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A) \/
                     (S':A->A->bool) (x:A) (y:A))
                (u:A)
                (u':A) [35]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,6,4,10,25,24,30,29,28,34;
                ?(y:A).
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (s:A)
                    (y:A) /\
                    (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (y:A)
                    (u':A) [36]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),7,6,4,10,25,24,30,29,28,35;
                (TC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A) \/
                     (S':A->A->bool) (x:A) (y:A))
                (s:A)
                (u':A) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TC_RTC_CASES_R]),7,6,4,10,25,24,30,29,28,36;
                !(u:A) (u':A).
                    (R:A->A->bool) (u:A) (u':A)
                    ==> (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S:A->A->bool) (x:A) (y:A))
                        (u:A)
                        (u':A) [38]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),7,6,4,10,25,24,30,28;
                !(u:A) (u':A).
                    (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (u:A)
                    (u':A)
                    ==> (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S:A->A->bool) (x:A) (y:A))
                        (u:A)
                        (u':A) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),7,6,4,10,25,24,30,28,38;
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (u:A)
                (u':A)
                ==> (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A))
                    (u:A)
                    (u':A) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "u':A"; parse_term "u:A"]),7,6,4,10,25,24,30,28,39;
                (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A))
                (u:A)
                (u':A) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (u:A) u'")),7,6,4,10,25,24,30,29,28,40;
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A))
                (s:A)
                (u:A) /\
                (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A))
                (u:A)
                (u':A) [42]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,6,4,10,25,24,30,29,28,41;
                ?(y:A).
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A))
                    (s:A)
                    (y:A) /\
                    (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A))
                    (y:A)
                    (u':A) [43]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),7,6,4,10,25,24,30,29,28,42;
                (s:A) = (u':A) \/
                (?(y:A).
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (s:A)
                     (y:A) /\
                     (RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (y:A)
                     (u':A)) [44]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC)),7,6,4,10,25,24,30,29,28,43;
                (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A))
                (s:A)
                (u':A) [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),7,6,4,10,25,24,30,29,28,44;
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A))
                (s:A)
                (u:A) /\
                (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A))
                (u:A)
                (t:A) [46]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,4,10,25,24,30,29,28;
                ?(y:A).
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A))
                    (s:A)
                    (y:A) /\
                    (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A))
                    (y:A)
                    (t:A) [47]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),7,6,4,10,25,24,30,29,28,46;
                (s:A) = (t:A) \/
                (?(y:A).
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (s:A)
                     (y:A) /\
                     (RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (y:A)
                     (t:A)) [48]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC)),7,6,4,10,25,24,30,29,28,47;
                (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A))
                (s:A)
                (t:A) [49]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),7,6,4,10,25,24,30,29,28,48;
                (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A))
                (s:A)
                (u':A) /\
                (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S:A->A->bool) (x:A) (y:A))
                (s:A)
                (t:A) [50]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,4,10,25,24,30,29,28,45,49;
                !(z:A).
                    (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A))
                    (t:A)
                    (z:A)
                    ==> (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S:A->A->bool) (x:A) (y:A))
                        (u':A)
                        (z:A)
                    ==> ((RTC:(A->A->bool)->A->A->bool)
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S:A->A->bool) (x:A) (y:A))
                         (u':A)
                         (t:A)
                         ==> (RTC:(A->A->bool)->A->A->bool)
                             (\(x:A) (y:A).
                                  (R:A->A->bool) (x:A) (y:A) \/
                                  (S':A->A->bool) (x:A) (y:A))
                             (u':A)
                             (t:A))
                    ==> (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (s:A)
                        (t:A) [51]
                proof
                  let z be A;
                  assume (RTC:(A->A->bool)->A->A->bool)
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S:A->A->bool) (x:A) (y:A))
                         (t:A)
                         (z:A) [52];
                  assume (RTC:(A->A->bool)->A->A->bool)
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S:A->A->bool) (x:A) (y:A))
                         (u':A)
                         (z:A) [53];
                  (z:A) = (t:A)
                  ==> (t:A) = (z:A) \/
                      (?(y:A).
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A))
                           (t:A)
                           (y:A) /\
                           (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A))
                           (y:A)
                           (z:A))
                  ==> (z:A) = (t:A) [54]
                  proof
                    assume (z:A) = (t:A) [55];
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,4,10,25,24,30,29,28,53,55;
                  ~((z:A) = (t:A))
                  ==> (t:A) = (z:A) \/
                      (?(y:A).
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A))
                           (t:A)
                           (y:A) /\
                           (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A))
                           (y:A)
                           (z:A))
                  ==> (z:A) = (t:A) [56]
                  proof
                    assume ~((z:A) = (t:A)) [57];
                    ~(?(y:A).
                          (R:A->A->bool) (t:A) (y:A) \/
                          (S:A->A->bool) (t:A) (y:A))
                    ==> ~(?(y:A).
                              ((R:A->A->bool) (t:A) (y:A) \/
                               (S:A->A->bool) (t:A) (y:A)) /\
                              (RTC:(A->A->bool)->A->A->bool)
                              (\(x:A) (y:A).
                                   (R:A->A->bool) (x:A) (y:A) \/
                                   (S:A->A->bool) (x:A) (y:A))
                              (y:A)
                              (z:A)) [58]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),7,6,4,10,25,24,30,29,28,53,57;
                    ~(?(y:A).
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S:A->A->bool) (x:A) (y:A))
                          (t:A)
                          (y:A))
                    ==> ~(?(y:A).
                              ((R:A->A->bool) (t:A) (y:A) \/
                               (S:A->A->bool) (t:A) (y:A)) /\
                              (RTC:(A->A->bool)->A->A->bool)
                              (\(x:A) (y:A).
                                   (R:A->A->bool) (x:A) (y:A) \/
                                   (S:A->A->bool) (x:A) (y:A))
                              (y:A)
                              (z:A)) [59]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),7,6,4,10,25,24,30,29,28,53,57,58;
                    ~(?(y:A).
                          ((R:A->A->bool) (t:A) (y:A) \/
                           (S:A->A->bool) (t:A) (y:A)) /\
                          (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S:A->A->bool) (x:A) (y:A))
                          (y:A)
                          (z:A)) [60]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NORMAL]))),7,6,4,10,25,24,30,29,28,53,57,59;
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,6,4,10,25,24,30,29,28,53,57,60;
                  (t:A) = (z:A) \/
                  (?(y:A).
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (t:A)
                       (y:A) /\
                       (RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (y:A)
                       (z:A))
                  ==> (z:A) = (t:A) [61]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z:A = t"))),7,6,4,10,25,24,30,29,28,53,54,56;
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A))
                  (t:A)
                  (z:A)
                  ==> (z:A) = (t:A) [62]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),7,6,4,10,25,24,30,29,28,53,61;
                  (z:A) = (t:A) [63]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC (\\x y. R x y \\/ S x y) t (z:A)")),7,6,4,10,25,24,30,29,28,53,52,62;
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A))
                  (t:A)
                  (t:A)
                  ==> (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S:A->A->bool) (x:A) (y:A))
                      (u':A)
                      (t:A)
                  ==> ((RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (u':A)
                       (t:A)
                       ==> (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S':A->A->bool) (x:A) (y:A))
                           (u':A)
                           (t:A))
                  ==> (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s:A)
                      (t:A) [64]
                  proof
                    assume (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A))
                           (t:A)
                           (t:A) [65];
                    assume (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A))
                           (u':A)
                           (t:A) [66];
                    (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (u':A)
                    (t:A)
                    ==> (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (s:A)
                        (t:A) [67]
                    proof
                      assume (RTC:(A->A->bool)->A->A->bool)
                             (\(x:A) (y:A).
                                  (R:A->A->bool) (x:A) (y:A) \/
                                  (S':A->A->bool) (x:A) (y:A))
                             (u':A)
                             (t:A) [68];
                      !(s:A) (s':A).
                          (R:A->A->bool) (s:A) (s':A)
                          ==> (\(x:A) (y:A).
                                   (R:A->A->bool) (x:A) (y:A) \/
                                   (S':A->A->bool) (x:A) (y:A))
                              (s:A)
                              (s':A) [69]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),7,6,4,10,25,24,29,28,66,65,68;
                      !(s:A) (s':A).
                          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                          (s:A)
                          (s':A)
                          ==> (RTC:(A->A->bool)->A->A->bool)
                              (\(x:A) (y:A).
                                   (R:A->A->bool) (x:A) (y:A) \/
                                   (S':A->A->bool) (x:A) (y:A))
                              (s:A)
                              (s':A) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),7,6,4,10,25,24,29,28,66,65,68,69;
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (s:A)
                      (s':A)
                      ==> (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S':A->A->bool) (x:A) (y:A))
                          (s:A)
                          (s':A) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "s':A"; parse_term "s:A"]),7,6,4,10,25,24,29,28,66,65,68,70;
                      (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s:A)
                      (s':A) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (s:A) s'")),7,6,4,10,25,24,30,29,28,66,65,68,71;
                      (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s:A)
                      (s':A) /\
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s':A)
                      (u':A) [73]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,6,4,10,25,24,30,29,28,66,65,68,72;
                      ?(y:A).
                          (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S':A->A->bool) (x:A) (y:A))
                          (s:A)
                          (y:A) /\
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S':A->A->bool) (x:A) (y:A))
                          (y:A)
                          (u':A) [74]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s':A"))),7,6,4,10,25,24,30,29,28,66,65,68,73;
                      (s:A) = (u':A) \/
                      (?(y:A).
                           (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S':A->A->bool) (x:A) (y:A))
                           (s:A)
                           (y:A) /\
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S':A->A->bool) (x:A) (y:A))
                           (y:A)
                           (u':A)) [75]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC)),7,6,4,10,25,24,30,29,28,66,65,68,74;
                      (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s:A)
                      (u':A) [76]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_L]),7,6,4,10,25,24,30,29,28,66,65,68,75;
                      (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s:A)
                      (u':A) /\
                      (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (u':A)
                      (t:A) [77]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,10,25,24,30,29,28,66,65,68,76;
                      ?(y:A).
                          (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S':A->A->bool) (x:A) (y:A))
                          (s:A)
                          (y:A) /\
                          (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S':A->A->bool) (x:A) (y:A))
                          (y:A)
                          (t:A) [78]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u':A")),7,6,4,10,25,24,30,29,28,66,65,68,77;
                      (s:A) = (t:A) \/
                      (?(y:A).
                           (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S':A->A->bool) (x:A) (y:A))
                           (s:A)
                           (y:A) /\
                           (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S':A->A->bool) (x:A) (y:A))
                           (y:A)
                           (t:A)) [79]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),7,6,4,10,25,24,30,29,28,66,65,68,78;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES]),7,6,4,10,25,24,30,29,28,66,65,68,79;
                    ((RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (u':A)
                     (t:A)
                     ==> (RTC:(A->A->bool)->A->A->bool)
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S':A->A->bool) (x:A) (y:A))
                         (u':A)
                         (t:A))
                    ==> (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (s:A)
                        (t:A) [80]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,10,25,24,30,29,28,66,65,67;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,4,10,25,24,30,29,28,66,65,80;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "z:A = t") SUBST_ALL_TAC),7,6,4,10,25,24,30,29,28,53,52,63,64;
                (?(z:A).
                     (RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (u':A)
                     (z:A) /\
                     (RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (t:A)
                     (z:A))
                ==> ((RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (u':A)
                     (t:A)
                     ==> (RTC:(A->A->bool)->A->A->bool)
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S':A->A->bool) (x:A) (y:A))
                         (u':A)
                         (t:A))
                ==> (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (s:A)
                    (t:A) [81]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:A") STRIP_ASSUME_TAC)),7,6,4,10,25,24,30,29,28,51;
                ((RTC:(A->A->bool)->A->A->bool)
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S:A->A->bool) (x:A) (y:A))
                 (s:A)
                 (u':A) /\
                 (RTC:(A->A->bool)->A->A->bool)
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S:A->A->bool) (x:A) (y:A))
                 (s:A)
                 (t:A)
                 ==> (?(z:A).
                          (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S:A->A->bool) (x:A) (y:A))
                          (u':A)
                          (z:A) /\
                          (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S:A->A->bool) (x:A) (y:A))
                          (t:A)
                          (z:A)))
                ==> ((RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (u':A)
                     (t:A)
                     ==> (RTC:(A->A->bool)->A->A->bool)
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S':A->A->bool) (x:A) (y:A))
                         (u':A)
                         (t:A))
                ==> (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (s:A)
                    (t:A) [82]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,4,10,25,24,30,29,28,50,81;
                (!(x:A) (y1:A) (y2:A).
                     (RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (x:A)
                     (y1:A) /\
                     (RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (x:A)
                     (y2:A)
                     ==> (?(z:A).
                              (RTC:(A->A->bool)->A->A->bool)
                              (\(x:A) (y:A).
                                   (R:A->A->bool) (x:A) (y:A) \/
                                   (S:A->A->bool) (x:A) (y:A))
                              (y1:A)
                              (z:A) /\
                              (RTC:(A->A->bool)->A->A->bool)
                              (\(x:A) (y:A).
                                   (R:A->A->bool) (x:A) (y:A) \/
                                   (S:A->A->bool) (x:A) (y:A))
                              (y2:A)
                              (z:A)))
                ==> ((RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (u':A)
                     (t:A)
                     ==> (RTC:(A->A->bool)->A->A->bool)
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S':A->A->bool) (x:A) (y:A))
                         (u':A)
                         (t:A))
                ==> (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (s:A)
                    (t:A) [83]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "s:A"; parse_term "u':A"; parse_term "t:A"]))),7,6,4,10,25,24,30,29,28,82;
                ((RTC:(A->A->bool)->A->A->bool)
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S:A->A->bool) (x:A) (y:A))
                 (u':A)
                 (t:A)
                 ==> (RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S':A->A->bool) (x:A) (y:A))
                     (u':A)
                     (t:A))
                ==> (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (s:A)
                    (t:A) [84]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CR]))),7,6,4,10,25,24,30,29,28,83;
                ((TC:(A->A->bool)->A->A->bool)
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S:A->A->bool) (x:A) (y:A) \/
                      (S':A->A->bool) (x:A) (y:A))
                 (s:A)
                 (u':A)
                 ==> (RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A))
                     (u':A)
                     (t:A)
                 ==> (RTC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S':A->A->bool) (x:A) (y:A))
                     (u':A)
                     (t:A))
                ==> (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (s:A)
                    (t:A) [85]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,4,10,25,24,30,29,28,37,84;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "u':A")))),7,6,4,10,25,24,30,29,28,85;
              (S':A->A->bool) (u':A) (s':A)
              ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (u:A)
                  (u':A)
              ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (s:A)
                  (s':A)
              ==> (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S':A->A->bool) (x:A) (y:A))
                  (s:A)
                  (t:A) [86]
              proof
                assume (S':A->A->bool) (u':A) (s':A) [87];
                assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (u:A)
                       (u':A) [88];
                assume (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                       (s:A)
                       (s':A) [89];
                (s':A) = (s:A)
                ==> (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (s:A)
                    (t:A) [90]
                proof
                  assume (s':A) = (s:A) [91];
                  (s':A) = (s:A)
                  ==> (S':A->A->bool) (u':A) (s':A)
                  ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (u:A)
                      (u':A)
                  ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (s:A)
                      (s':A)
                  ==> (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S:A->A->bool) (x:A) (y:A))
                      (u:A)
                      (t:A)
                  ==> (S:A->A->bool) (s:A) (u:A)
                  ==> (!(y:A).
                           (TC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A) \/
                                (S':A->A->bool) (x:A) (y:A))
                           (s:A)
                           (y:A)
                           ==> (RTC:(A->A->bool)->A->A->bool)
                               (\(x:A) (y:A).
                                    (R:A->A->bool) (x:A) (y:A) \/
                                    (S:A->A->bool) (x:A) (y:A))
                               (y:A)
                               (t:A)
                           ==> (RTC:(A->A->bool)->A->A->bool)
                               (\(x:A) (y:A).
                                    (R:A->A->bool) (x:A) (y:A) \/
                                    (S':A->A->bool) (x:A) (y:A))
                               (y:A)
                               (t:A))
                  ==> (NORMAL:(A->A->bool)->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S:A->A->bool) (x:A) (y:A))
                      (t:A)
                  ==> (CR:(A->A->bool)->bool)
                      ((RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S:A->A->bool) (x:A) (y:A)))
                  ==> (WF:(A->A->bool)->bool)
                      ((INV:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (TC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A) \/
                                (S':A->A->bool) (x:A) (y:A))
                           (x:A)
                           (y:A)))
                  ==> (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s:A)
                      (t:A) [92]
                  proof
                    assume (s':A) = (s:A) [93];
                    assume (S':A->A->bool) (u':A) (s':A) [94];
                    assume (RTC:(A->A->bool)->A->A->bool)
                           (R:A->A->bool)
                           (u:A)
                           (u':A) [95];
                    assume (RTC:(A->A->bool)->A->A->bool)
                           (R:A->A->bool)
                           (s:A)
                           (s':A) [96];
                    assume (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A))
                           (u:A)
                           (t:A) [97];
                    assume (S:A->A->bool) (s:A) (u:A) [98];
                    assume !(y:A).
                               (TC:(A->A->bool)->A->A->bool)
                               (\(x:A) (y:A).
                                    (R:A->A->bool) (x:A) (y:A) \/
                                    (S:A->A->bool) (x:A) (y:A) \/
                                    (S':A->A->bool) (x:A) (y:A))
                               (s:A)
                               (y:A)
                               ==> (RTC:(A->A->bool)->A->A->bool)
                                   (\(x:A) (y:A).
                                        (R:A->A->bool) (x:A) (y:A) \/
                                        (S:A->A->bool) (x:A) (y:A))
                                   (y:A)
                                   (t:A)
                               ==> (RTC:(A->A->bool)->A->A->bool)
                                   (\(x:A) (y:A).
                                        (R:A->A->bool) (x:A) (y:A) \/
                                        (S':A->A->bool) (x:A) (y:A))
                                   (y:A)
                                   (t:A) [99];
                    assume (NORMAL:(A->A->bool)->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A))
                           (t:A) [100];
                    assume (CR:(A->A->bool)->bool)
                           ((RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A))) [101];
                    assume (WF:(A->A->bool)->bool)
                           ((INV:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (TC:(A->A->bool)->A->A->bool)
                                (\(x:A) (y:A).
                                     (R:A->A->bool) (x:A) (y:A) \/
                                     (S:A->A->bool) (x:A) (y:A) \/
                                     (S':A->A->bool) (x:A) (y:A))
                                (x:A)
                                (y:A))) [102];
                    (S':A->A->bool) (u':A) (s:A)
                    ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (u:A)
                        (u':A)
                    ==> (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (s:A)
                        (s:A)
                    ==> (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (u:A)
                        (u':A) /\
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (u':A)
                        (s:A) [103]
                    proof
                      assume (S':A->A->bool) (u':A) (s:A) [104];
                      assume (RTC:(A->A->bool)->A->A->bool)
                             (R:A->A->bool)
                             (u:A)
                             (u':A) [105];
                      assume (RTC:(A->A->bool)->A->A->bool)
                             (R:A->A->bool)
                             (s:A)
                             (s:A) [106];
                      !(u:A) (u':A).
                          (R:A->A->bool) (u:A) (u':A)
                          ==> (\(x:A) (y:A).
                                   (R:A->A->bool) (x:A) (y:A) \/
                                   (S:A->A->bool) (x:A) (y:A) \/
                                   (S':A->A->bool) (x:A) (y:A))
                              (u:A)
                              (u':A) [107]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),102,101,100,99,98,97,106,104;
                      !(u:A) (u':A).
                          (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                          (u:A)
                          (u':A)
                          ==> (RTC:(A->A->bool)->A->A->bool)
                              (\(x:A) (y:A).
                                   (R:A->A->bool) (x:A) (y:A) \/
                                   (S:A->A->bool) (x:A) (y:A) \/
                                   (S':A->A->bool) (x:A) (y:A))
                              (u:A)
                              (u':A) [108]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),102,101,100,99,98,97,106,104,107;
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (u:A)
                      (u':A)
                      ==> (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S:A->A->bool) (x:A) (y:A) \/
                               (S':A->A->bool) (x:A) (y:A))
                          (u:A)
                          (u':A) [109]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "u':A"; parse_term "u:A"]),102,101,100,99,98,97,106,104,108;
                      (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (u:A)
                      (u':A) [110]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (u:A) u'")),102,101,100,99,98,97,106,105,104,109;
                    qed
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),102,101,100,99,98,97,106,105,104,110;
                    (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (u:A)
                    (u':A) /\
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (u':A)
                    (s:A) [111]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "s':A = s") SUBST_ALL_TAC)),102,101,100,99,98,97,96,95,94,93,103;
                    ?(y:A).
                        (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (u:A)
                        (y:A) /\
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (y:A)
                        (s:A) [112]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u':A"))),102,101,100,99,98,97,96,95,94,93,111;
                    (u:A) = (s:A) \/
                    (?(y:A).
                         (RTC:(A->A->bool)->A->A->bool)
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S:A->A->bool) (x:A) (y:A) \/
                              (S':A->A->bool) (x:A) (y:A))
                         (u:A)
                         (y:A) /\
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S:A->A->bool) (x:A) (y:A) \/
                              (S':A->A->bool) (x:A) (y:A))
                         (y:A)
                         (s:A)) [113]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC)),102,101,100,99,98,97,96,95,94,93,112;
                    (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (u:A)
                    (s:A) [114]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_L]),102,101,100,99,98,97,96,95,94,93,113;
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (s:A)
                    (u:A) /\
                    (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (u:A)
                    (s:A) [115]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),102,101,100,99,98,97,96,95,94,93,114;
                    ?(y:A).
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (s:A)
                        (y:A) /\
                        (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (y:A)
                        (s:A) [116]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),102,101,100,99,98,97,96,95,94,93,115;
                    (TC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (s:A)
                    (s:A) [117]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TC_RTC_CASES_R]),102,101,100,99,98,97,96,95,94,93,116;
                    ~(TC:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (R:A->A->bool) (x:A) (y:A) \/
                          (S:A->A->bool) (x:A) (y:A) \/
                          (S':A->A->bool) (x:A) (y:A))
                     (s:A)
                     (s:A)
                    ==> (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (s:A)
                        (t:A) [118]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a ==> ~a ==> b"))),102,101,100,99,98,97,96,95,94,93,117;
                    ~(INV:(A->A->bool)->A->A->bool)
                     (\(x:A) (y:A).
                          (TC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S:A->A->bool) (x:A) (y:A) \/
                               (S':A->A->bool) (x:A) (y:A))
                          (x:A)
                          (y:A))
                     (s:A)
                     (s:A)
                    ==> (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (s:A)
                        (t:A) [119]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INV]),102,101,100,99,98,97,96,95,94,93,118;
                    (!(x:A).
                         ~(INV:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (TC:(A->A->bool)->A->A->bool)
                               (\(x:A) (y:A).
                                    (R:A->A->bool) (x:A) (y:A) \/
                                    (S:A->A->bool) (x:A) (y:A) \/
                                    (S':A->A->bool) (x:A) (y:A))
                               (x:A)
                               (y:A))
                          (x:A)
                          (x:A))
                    ==> (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (s:A)
                        (t:A) [120]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "s:A")))),102,101,100,99,98,97,96,95,94,93,119;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP WF_REFL))),102,101,100,99,98,97,96,95,94,93,120;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM SN_NOETHERIAN; SN_WF])),7,6,4,10,25,24,89,88,87,91,92;
                ~((s':A) = (s:A))
                ==> (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (s:A)
                    (t:A) [121]
                proof
                  assume ~((s':A) = (s:A)) [122];
                  !(s:A) (s':A).
                      (R:A->A->bool) (s:A) (s':A)
                      ==> (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S:A->A->bool) (x:A) (y:A) \/
                               (S':A->A->bool) (x:A) (y:A))
                          (s:A)
                          (s':A) [123]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),7,6,4,10,25,24,88,87,122;
                  !(s:A) (s':A).
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (s:A)
                      (s':A)
                      ==> (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S:A->A->bool) (x:A) (y:A) \/
                               (S':A->A->bool) (x:A) (y:A))
                          (s:A)
                          (s':A) [124]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),7,6,4,10,25,24,88,87,122,123;
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (s:A)
                  (s':A)
                  ==> (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s:A)
                      (s':A) [125]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "s':A"; parse_term "s:A"]),7,6,4,10,25,24,88,87,122,124;
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A) \/
                       (S':A->A->bool) (x:A) (y:A))
                  (s:A)
                  (s':A) [126]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (s:A) s'")),7,6,4,10,25,24,89,88,87,122,125;
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A) \/
                       (S':A->A->bool) (x:A) (y:A))
                  (s:A)
                  (s':A) /\
                  ~((s:A) = (s':A)) [127]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,10,25,24,89,88,87,122,126;
                  (TC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A) \/
                       (S':A->A->bool) (x:A) (y:A))
                  (s:A)
                  (s':A) [128]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_NE_IMP_TC),7,6,4,10,25,24,89,88,87,122,127;
                  !(s:A) (s':A).
                      (R:A->A->bool) (s:A) (s':A)
                      ==> (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S:A->A->bool) (x:A) (y:A))
                          (s:A)
                          (s':A) [129]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),7,6,4,10,25,24,88,87,122;
                  !(s:A) (s':A).
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (s:A)
                      (s':A)
                      ==> (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S:A->A->bool) (x:A) (y:A))
                          (s:A)
                          (s':A) [130]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),7,6,4,10,25,24,88,87,122,129;
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (s:A)
                  (s':A)
                  ==> (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S:A->A->bool) (x:A) (y:A))
                      (s:A)
                      (s':A) [131]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "s':A"; parse_term "s:A"]),7,6,4,10,25,24,88,87,122,130;
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A))
                  (s:A)
                  (s':A) [132]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (s:A) s'")),7,6,4,10,25,24,89,88,87,122,131;
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A))
                  (s:A)
                  (u:A) /\
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A))
                  (u:A)
                  (t:A) [133]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,4,10,25,24,89,88,87,122;
                  ?(y:A).
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S:A->A->bool) (x:A) (y:A))
                      (s:A)
                      (y:A) /\
                      (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S:A->A->bool) (x:A) (y:A))
                      (y:A)
                      (t:A) [134]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "u:A"))),7,6,4,10,25,24,89,88,87,122,133;
                  (s:A) = (t:A) \/
                  (?(y:A).
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (s:A)
                       (y:A) /\
                       (RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (y:A)
                       (t:A)) [135]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC)),7,6,4,10,25,24,89,88,87,122,134;
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A))
                  (s:A)
                  (t:A) [136]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),7,6,4,10,25,24,89,88,87,122,135;
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A))
                  (s:A)
                  (s':A) /\
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S:A->A->bool) (x:A) (y:A))
                  (s:A)
                  (t:A) [137]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,4,10,25,24,89,88,87,122,132,136;
                  !(z:A).
                      (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S:A->A->bool) (x:A) (y:A))
                      (t:A)
                      (z:A)
                      ==> (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S:A->A->bool) (x:A) (y:A))
                          (s':A)
                          (z:A)
                      ==> ((RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A))
                           (s':A)
                           (t:A)
                           ==> (RTC:(A->A->bool)->A->A->bool)
                               (\(x:A) (y:A).
                                    (R:A->A->bool) (x:A) (y:A) \/
                                    (S':A->A->bool) (x:A) (y:A))
                               (s':A)
                               (t:A))
                      ==> (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S':A->A->bool) (x:A) (y:A))
                          (s:A)
                          (t:A) [138]
                  proof
                    let z be A;
                    assume (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A))
                           (t:A)
                           (z:A) [139];
                    assume (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S:A->A->bool) (x:A) (y:A))
                           (s':A)
                           (z:A) [140];
                    (z:A) = (t:A)
                    ==> (t:A) = (z:A) \/
                        (?(y:A).
                             (\(x:A) (y:A).
                                  (R:A->A->bool) (x:A) (y:A) \/
                                  (S:A->A->bool) (x:A) (y:A))
                             (t:A)
                             (y:A) /\
                             (RTC:(A->A->bool)->A->A->bool)
                             (\(x:A) (y:A).
                                  (R:A->A->bool) (x:A) (y:A) \/
                                  (S:A->A->bool) (x:A) (y:A))
                             (y:A)
                             (z:A))
                    ==> (z:A) = (t:A) [141]
                    proof
                      assume (z:A) = (t:A) [142];
                    qed
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),7,6,4,10,25,24,89,88,87,122,140,142;
                    ~((z:A) = (t:A))
                    ==> (t:A) = (z:A) \/
                        (?(y:A).
                             (\(x:A) (y:A).
                                  (R:A->A->bool) (x:A) (y:A) \/
                                  (S:A->A->bool) (x:A) (y:A))
                             (t:A)
                             (y:A) /\
                             (RTC:(A->A->bool)->A->A->bool)
                             (\(x:A) (y:A).
                                  (R:A->A->bool) (x:A) (y:A) \/
                                  (S:A->A->bool) (x:A) (y:A))
                             (y:A)
                             (z:A))
                    ==> (z:A) = (t:A) [143]
                    proof
                      assume ~((z:A) = (t:A)) [144];
                      ~(?(y:A).
                            (R:A->A->bool) (t:A) (y:A) \/
                            (S:A->A->bool) (t:A) (y:A))
                      ==> ~(?(y:A).
                                ((R:A->A->bool) (t:A) (y:A) \/
                                 (S:A->A->bool) (t:A) (y:A)) /\
                                (RTC:(A->A->bool)->A->A->bool)
                                (\(x:A) (y:A).
                                     (R:A->A->bool) (x:A) (y:A) \/
                                     (S:A->A->bool) (x:A) (y:A))
                                (y:A)
                                (z:A)) [145]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),7,6,4,10,25,24,89,88,87,122,140,144;
                      ~(?(y:A).
                            (\(x:A) (y:A).
                                 (R:A->A->bool) (x:A) (y:A) \/
                                 (S:A->A->bool) (x:A) (y:A))
                            (t:A)
                            (y:A))
                      ==> ~(?(y:A).
                                ((R:A->A->bool) (t:A) (y:A) \/
                                 (S:A->A->bool) (t:A) (y:A)) /\
                                (RTC:(A->A->bool)->A->A->bool)
                                (\(x:A) (y:A).
                                     (R:A->A->bool) (x:A) (y:A) \/
                                     (S:A->A->bool) (x:A) (y:A))
                                (y:A)
                                (z:A)) [146]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),7,6,4,10,25,24,89,88,87,122,140,144,145;
                      ~(?(y:A).
                            ((R:A->A->bool) (t:A) (y:A) \/
                             (S:A->A->bool) (t:A) (y:A)) /\
                            (RTC:(A->A->bool)->A->A->bool)
                            (\(x:A) (y:A).
                                 (R:A->A->bool) (x:A) (y:A) \/
                                 (S:A->A->bool) (x:A) (y:A))
                            (y:A)
                            (z:A)) [147]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NORMAL]))),7,6,4,10,25,24,89,88,87,122,140,144,146;
                    qed
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),7,6,4,10,25,24,89,88,87,122,140,144,147;
                    (t:A) = (z:A) \/
                    (?(y:A).
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S:A->A->bool) (x:A) (y:A))
                         (t:A)
                         (y:A) /\
                         (RTC:(A->A->bool)->A->A->bool)
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S:A->A->bool) (x:A) (y:A))
                         (y:A)
                         (z:A))
                    ==> (z:A) = (t:A) [148]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z:A = t"))),7,6,4,10,25,24,89,88,87,122,140,141,143;
                    (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A))
                    (t:A)
                    (z:A)
                    ==> (z:A) = (t:A) [149]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),7,6,4,10,25,24,89,88,87,122,140,148;
                    (z:A) = (t:A) [150]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC (\\x y. R x y \\/ S x y) t (z:A)")),7,6,4,10,25,24,89,88,87,122,140,139,149;
                    (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S:A->A->bool) (x:A) (y:A))
                    (t:A)
                    (t:A)
                    ==> (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S:A->A->bool) (x:A) (y:A))
                        (s':A)
                        (t:A)
                    ==> ((RTC:(A->A->bool)->A->A->bool)
                         (\(x:A) (y:A).
                              (R:A->A->bool) (x:A) (y:A) \/
                              (S:A->A->bool) (x:A) (y:A))
                         (s':A)
                         (t:A)
                         ==> (RTC:(A->A->bool)->A->A->bool)
                             (\(x:A) (y:A).
                                  (R:A->A->bool) (x:A) (y:A) \/
                                  (S':A->A->bool) (x:A) (y:A))
                             (s':A)
                             (t:A))
                    ==> (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (s:A)
                        (t:A) [151]
                    proof
                      assume (RTC:(A->A->bool)->A->A->bool)
                             (\(x:A) (y:A).
                                  (R:A->A->bool) (x:A) (y:A) \/
                                  (S:A->A->bool) (x:A) (y:A))
                             (t:A)
                             (t:A) [152];
                      assume (RTC:(A->A->bool)->A->A->bool)
                             (\(x:A) (y:A).
                                  (R:A->A->bool) (x:A) (y:A) \/
                                  (S:A->A->bool) (x:A) (y:A))
                             (s':A)
                             (t:A) [153];
                      (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s':A)
                      (t:A)
                      ==> (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S':A->A->bool) (x:A) (y:A))
                          (s:A)
                          (t:A) [154]
                      proof
                        assume (RTC:(A->A->bool)->A->A->bool)
                               (\(x:A) (y:A).
                                    (R:A->A->bool) (x:A) (y:A) \/
                                    (S':A->A->bool) (x:A) (y:A))
                               (s':A)
                               (t:A) [155];
                        !(s:A) (s':A).
                            (R:A->A->bool) (s:A) (s':A)
                            ==> (\(x:A) (y:A).
                                     (R:A->A->bool) (x:A) (y:A) \/
                                     (S':A->A->bool) (x:A) (y:A))
                                (s:A)
                                (s':A) [156]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [])),7,6,4,10,25,24,88,87,122,153,152,155;
                        !(s:A) (s':A).
                            (RTC:(A->A->bool)->A->A->bool)
                            (R:A->A->bool)
                            (s:A)
                            (s':A)
                            ==> (RTC:(A->A->bool)->A->A->bool)
                                (\(x:A) (y:A).
                                     (R:A->A->bool) (x:A) (y:A) \/
                                     (S':A->A->bool) (x:A) (y:A))
                                (s:A)
                                (s':A) [157]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_MONO),7,6,4,10,25,24,88,87,122,153,152,155,156;
                        (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                        (s:A)
                        (s':A)
                        ==> (RTC:(A->A->bool)->A->A->bool)
                            (\(x:A) (y:A).
                                 (R:A->A->bool) (x:A) (y:A) \/
                                 (S':A->A->bool) (x:A) (y:A))
                            (s:A)
                            (s':A) [158]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s)) [parse_term "s':A"; parse_term "s:A"]),7,6,4,10,25,24,88,87,122,153,152,155,157;
                        (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (s:A)
                        (s':A) [159]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "RTC R (s:A) s'")),7,6,4,10,25,24,89,88,87,122,153,152,155,158;
                        (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (s:A)
                        (s':A) /\
                        (RTC:(A->A->bool)->A->A->bool)
                        (\(x:A) (y:A).
                             (R:A->A->bool) (x:A) (y:A) \/
                             (S':A->A->bool) (x:A) (y:A))
                        (s':A)
                        (t:A) [160]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,10,25,24,89,88,87,122,153,152,155,159;
                        ?(y:A).
                            (RTC:(A->A->bool)->A->A->bool)
                            (\(x:A) (y:A).
                                 (R:A->A->bool) (x:A) (y:A) \/
                                 (S':A->A->bool) (x:A) (y:A))
                            (s:A)
                            (y:A) /\
                            (RTC:(A->A->bool)->A->A->bool)
                            (\(x:A) (y:A).
                                 (R:A->A->bool) (x:A) (y:A) \/
                                 (S':A->A->bool) (x:A) (y:A))
                            (y:A)
                            (t:A) [161]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s':A")),7,6,4,10,25,24,89,88,87,122,153,152,155,160;
                        (s:A) = (t:A) \/
                        (?(y:A).
                             (RTC:(A->A->bool)->A->A->bool)
                             (\(x:A) (y:A).
                                  (R:A->A->bool) (x:A) (y:A) \/
                                  (S':A->A->bool) (x:A) (y:A))
                             (s:A)
                             (y:A) /\
                             (RTC:(A->A->bool)->A->A->bool)
                             (\(x:A) (y:A).
                                  (R:A->A->bool) (x:A) (y:A) \/
                                  (S':A->A->bool) (x:A) (y:A))
                             (y:A)
                             (t:A)) [162]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),7,6,4,10,25,24,89,88,87,122,153,152,155,161;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES]),7,6,4,10,25,24,89,88,87,122,153,152,155,162;
                      ((RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (s':A)
                       (t:A)
                       ==> (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S':A->A->bool) (x:A) (y:A))
                           (s':A)
                           (t:A))
                      ==> (RTC:(A->A->bool)->A->A->bool)
                          (\(x:A) (y:A).
                               (R:A->A->bool) (x:A) (y:A) \/
                               (S':A->A->bool) (x:A) (y:A))
                          (s:A)
                          (t:A) [163]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,10,25,24,89,88,87,122,153,152,154;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,4,10,25,24,89,88,87,122,153,152,163;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "z:A = t") SUBST_ALL_TAC),7,6,4,10,25,24,89,88,87,122,140,139,150,151;
                  (?(z:A).
                       (RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (s':A)
                       (z:A) /\
                       (RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (t:A)
                       (z:A))
                  ==> ((RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (s':A)
                       (t:A)
                       ==> (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S':A->A->bool) (x:A) (y:A))
                           (s':A)
                           (t:A))
                  ==> (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s:A)
                      (t:A) [164]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:A") STRIP_ASSUME_TAC)),7,6,4,10,25,24,89,88,87,122,138;
                  ((RTC:(A->A->bool)->A->A->bool)
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S:A->A->bool) (x:A) (y:A))
                   (s:A)
                   (s':A) /\
                   (RTC:(A->A->bool)->A->A->bool)
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S:A->A->bool) (x:A) (y:A))
                   (s:A)
                   (t:A)
                   ==> (?(z:A).
                            (RTC:(A->A->bool)->A->A->bool)
                            (\(x:A) (y:A).
                                 (R:A->A->bool) (x:A) (y:A) \/
                                 (S:A->A->bool) (x:A) (y:A))
                            (s':A)
                            (z:A) /\
                            (RTC:(A->A->bool)->A->A->bool)
                            (\(x:A) (y:A).
                                 (R:A->A->bool) (x:A) (y:A) \/
                                 (S:A->A->bool) (x:A) (y:A))
                            (t:A)
                            (z:A)))
                  ==> ((RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (s':A)
                       (t:A)
                       ==> (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S':A->A->bool) (x:A) (y:A))
                           (s':A)
                           (t:A))
                  ==> (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s:A)
                      (t:A) [165]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,4,10,25,24,89,88,87,122,137,164;
                  (!(x:A) (y1:A) (y2:A).
                       (RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (x:A)
                       (y1:A) /\
                       (RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (x:A)
                       (y2:A)
                       ==> (?(z:A).
                                (RTC:(A->A->bool)->A->A->bool)
                                (\(x:A) (y:A).
                                     (R:A->A->bool) (x:A) (y:A) \/
                                     (S:A->A->bool) (x:A) (y:A))
                                (y1:A)
                                (z:A) /\
                                (RTC:(A->A->bool)->A->A->bool)
                                (\(x:A) (y:A).
                                     (R:A->A->bool) (x:A) (y:A) \/
                                     (S:A->A->bool) (x:A) (y:A))
                                (y2:A)
                                (z:A)))
                  ==> ((RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (s':A)
                       (t:A)
                       ==> (RTC:(A->A->bool)->A->A->bool)
                           (\(x:A) (y:A).
                                (R:A->A->bool) (x:A) (y:A) \/
                                (S':A->A->bool) (x:A) (y:A))
                           (s':A)
                           (t:A))
                  ==> (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s:A)
                      (t:A) [166]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "s:A"; parse_term "s':A"; parse_term "t:A"]))),7,6,4,10,25,24,89,88,87,122,165;
                  ((RTC:(A->A->bool)->A->A->bool)
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S:A->A->bool) (x:A) (y:A))
                   (s':A)
                   (t:A)
                   ==> (RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S':A->A->bool) (x:A) (y:A))
                       (s':A)
                       (t:A))
                  ==> (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s:A)
                      (t:A) [167]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CR]))),7,6,4,10,25,24,89,88,87,122,166;
                  ((TC:(A->A->bool)->A->A->bool)
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S:A->A->bool) (x:A) (y:A) \/
                        (S':A->A->bool) (x:A) (y:A))
                   (s:A)
                   (s':A)
                   ==> (RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S:A->A->bool) (x:A) (y:A))
                       (s':A)
                       (t:A)
                   ==> (RTC:(A->A->bool)->A->A->bool)
                       (\(x:A) (y:A).
                            (R:A->A->bool) (x:A) (y:A) \/
                            (S':A->A->bool) (x:A) (y:A))
                       (s':A)
                       (t:A))
                  ==> (RTC:(A->A->bool)->A->A->bool)
                      (\(x:A) (y:A).
                           (R:A->A->bool) (x:A) (y:A) \/
                           (S':A->A->bool) (x:A) (y:A))
                      (s:A)
                      (t:A) [168]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),7,6,4,10,25,24,89,88,87,122,128,167;
                  (RTC:(A->A->bool)->A->A->bool)
                  (\(x:A) (y:A).
                       (R:A->A->bool) (x:A) (y:A) \/
                       (S':A->A->bool) (x:A) (y:A))
                  (s:A)
                  (t:A) [169]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "s':A")))),7,6,4,10,25,24,89,88,87,122,168;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,4,10,25,24,89,88,87,122,169;
                (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S':A->A->bool) (x:A) (y:A))
                (s:A)
                (t:A) [170]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s':A = s")),7,6,4,10,25,24,89,88,87,90,121;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,4,10,25,24,89,88,87,170;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),7,6,4,10,25,24,27,86;
            !(s':A) (t':A).
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (s:A)
                (s':A) /\
                (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (u:A)
                (t':A) /\
                ((S':A->A->bool) (s':A) (t':A) \/
                 (S':A->A->bool) (t':A) (s':A))
                ==> (RTC:(A->A->bool)->A->A->bool)
                    (\(x:A) (y:A).
                         (R:A->A->bool) (x:A) (y:A) \/
                         (S':A->A->bool) (x:A) (y:A))
                    (s:A)
                    (t:A) [171]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "s':A"; parse_term "u':A"]),7,6,4,10,25,24,26;
            (?(s':A) (t':A).
                 (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (s:A)
                 (s':A) /\
                 (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (u:A)
                 (t':A) /\
                 ((S':A->A->bool) (s':A) (t':A) \/
                  (S':A->A->bool) (t':A) (s':A)))
            ==> (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S':A->A->bool) (x:A) (y:A))
                (s:A)
                (t:A) [172]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),7,6,4,10,25,24,171;
            ((S:A->A->bool) (s:A) (u:A)
             ==> (?(s':A) (t':A).
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (s:A)
                      (s':A) /\
                      (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool)
                      (u:A)
                      (t':A) /\
                      ((S':A->A->bool) (s':A) (t':A) \/
                       (S':A->A->bool) (t':A) (s':A))))
            ==> (RTC:(A->A->bool)->A->A->bool)
                (\(x:A) (y:A).
                     (R:A->A->bool) (x:A) (y:A) \/
                     (S':A->A->bool) (x:A) (y:A))
                (s:A)
                (t:A) [173]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,10,25,24,172;
            (RTC:(A->A->bool)->A->A->bool)
            (\(x:A) (y:A).
                 (R:A->A->bool) (x:A) (y:A) \/
                 (S':A->A->bool) (x:A) (y:A))
            (s:A)
            (t:A) [174]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "s:A"; parse_term "u:A"]))),7,6,5,4,10,25,24,173;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),7,6,5,4,10,25,24,174;
          (?(y:A).
               ((R:A->A->bool) (s:A) (y:A) \/
                (S:A->A->bool) (s:A) (y:A)) /\
               (RTC:(A->A->bool)->A->A->bool)
               (\(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A) \/
                    (S:A->A->bool) (x:A) (y:A))
               (y:A)
               (t:A))
          ==> (RTC:(A->A->bool)->A->A->bool)
              (\(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A) \/
                   (S':A->A->bool) (x:A) (y:A))
              (s:A)
              (t:A) [175]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:A") STRIP_ASSUME_TAC)),7,6,5,4,10,12,23;
          (?(y:A).
               (\(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A) \/
                    (S:A->A->bool) (x:A) (y:A))
               (s:A)
               (y:A) /\
               (RTC:(A->A->bool)->A->A->bool)
               (\(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A) \/
                    (S:A->A->bool) (x:A) (y:A))
               (y:A)
               (t:A))
          ==> (RTC:(A->A->bool)->A->A->bool)
              (\(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A) \/
                   (S':A->A->bool) (x:A) (y:A))
              (s:A)
              (t:A) [176]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RTC_REFL])),7,6,5,4,10,175;
          (s:A) = (t:A) \/
          (?(y:A).
               (\(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A) \/
                    (S:A->A->bool) (x:A) (y:A))
               (s:A)
               (y:A) /\
               (RTC:(A->A->bool)->A->A->bool)
               (\(x:A) (y:A).
                    (R:A->A->bool) (x:A) (y:A) \/
                    (S:A->A->bool) (x:A) (y:A))
               (y:A)
               (t:A))
          ==> (RTC:(A->A->bool)->A->A->bool)
              (\(x:A) (y:A).
                   (R:A->A->bool) (x:A) (y:A) \/
                   (S':A->A->bool) (x:A) (y:A))
              (s:A)
              (t:A) [177]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC MP_TAC))),7,6,5,4,10,11,176;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [RTC_CASES_R]),7,6,5,4,10,177;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),7,6,5,4,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,6,5,4,8;
    (!(P:A->bool).
         (!(x:A).
              (!(y:A).
                   (TC:(A->A->bool)->A->A->bool)
                   (\(x:A) (y:A).
                        (R:A->A->bool) (x:A) (y:A) \/
                        (S:A->A->bool) (x:A) (y:A) \/
                        (S':A->A->bool) (x:A) (y:A))
                   (x:A)
                   (y:A)
                   ==> (P:A->bool) (y:A))
              ==> (P:A->bool) (x:A))
         ==> (!(x:A). (P:A->bool) (x:A))) /\
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))) /\
    (!(s:A) (t:A).
         (S:A->A->bool) (s:A) (t:A)
         ==> (?(s':A) (t':A).
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (s:A)
                  (s':A) /\
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (t:A)
                  (t':A) /\
                  ((S':A->A->bool) (s':A) (t':A) \/
                   (S':A->A->bool) (t':A) (s':A)))) /\
    (NORMAL:(A->A->bool)->A->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))
    (t:A)
    ==> (!(s:A).
             (RTC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))
             (s:A)
             (t:A)
             ==> (RTC:(A->A->bool)->A->A->bool)
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S':A->A->bool) (x:A) (y:A))
                 (s:A)
                 (t:A)) [178] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
    (SN:(A->A->bool)->bool)
    ((TC:(A->A->bool)->A->A->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/
         (S:A->A->bool) (x:A) (y:A) \/
         (S':A->A->bool) (x:A) (y:A))) /\
    (CR:(A->A->bool)->bool)
    ((RTC:(A->A->bool)->A->A->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))) /\
    (!(s:A) (t:A).
         (S:A->A->bool) (s:A) (t:A)
         ==> (?(s':A) (t':A).
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (s:A)
                  (s':A) /\
                  (RTC:(A->A->bool)->A->A->bool) (R:A->A->bool) (t:A)
                  (t':A) /\
                  ((S':A->A->bool) (s':A) (t':A) \/
                   (S':A->A->bool) (t':A) (s':A)))) /\
    (NORMAL:(A->A->bool)->A->bool)
    (\(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (S:A->A->bool) (x:A) (y:A))
    (t:A)
    ==> (!(s:A).
             (RTC:(A->A->bool)->A->A->bool)
             (\(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A) \/
                  (S:A->A->bool) (x:A) (y:A))
             (s:A)
             (t:A)
             ==> (RTC:(A->A->bool)->A->A->bool)
                 (\(x:A) (y:A).
                      (R:A->A->bool) (x:A) (y:A) \/
                      (S':A->A->bool) (x:A) (y:A))
                 (s:A)
                 (t:A)) [179]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SN_NOETHERIAN]),178;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM SN_TC]),179;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

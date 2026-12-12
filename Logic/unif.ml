(* ========================================================================= *)
(* Yet another formalized unification algorithm.                             *)
(* ========================================================================= *)

let LEFT_AND_EX_THM = Miz3_inline.prove
  (`!P Q l. EX P l /\ Q <=> EX (\x. P x /\ Q) l`,
   ("@binding:Logic/unif.ml:5:4:LEFT_AND_EX_THM:0", {miz|!(P:?206013->bool) Q l. (EX P l /\ Q <=> EX (\x. P x /\ Q) l)
proof
  let P be ?206013->bool;
  let Q be bool;
  EX (\x. P x /\ Q) [] <=> EX P [] /\ Q [base] by ASM_REWRITE_TAC [EX];
  now [step]
    let h be ?206013;
    let t be (?206013)list;
    assume EX (\x. P x /\ Q) t <=> EX P t /\ Q [hyp];
    thus EX (\x. P x /\ Q) (CONS h t) <=> EX P (CONS h t) /\ Q by (ASM_REWRITE_TAC [EX] THEN CONV_TAC TAUT), hyp;
  end;
  forall l. EX (\x. P x /\ Q) l <=> EX P l /\ Q [sufficient] by LIST_INDUCT_TAC, base, step;
qed by CONV_TAC (ONCE_DEPTH_CONV SYM_CONV), sufficient;
|miz}));;

let EX_ADHOC = Miz3_inline.prove
 (`!l. (!x. ~(P x) ==> (Q x <=> R x)) ==> (~EX P l ==> (EX Q l <=> EX R l))`,
  ("@binding:Logic/unif.ml:10:4:EX_ADHOC:0", {miz|parameter P Q R be ?206032->bool;
!l. ((forall x. ~P x ==> (Q x <=> R x)) ==> ~EX P l ==> (EX Q l <=> EX R l))
proof
  (forall x. ~P x ==> (Q x <=> R x))
  ==> (forall l. ~EX P l ==> (EX Q l <=> EX R l)) [sufficient]
  proof
    assume forall x. ~P x ==> (Q x <=> R x) [hyp];
    ~EX P [] ==> (EX Q [] <=> EX R []) [base] by REWRITE_TAC [EX];
    now [step]
      let h be ?206032;
      let t be (?206032)list;
      assume ~EX P t ==> (EX Q t <=> EX R t) [hyp2];
      thus ~EX P (CONS h t) ==> (EX Q (CONS h t) <=> EX R (CONS h t)) by (REWRITE_TAC [EX] THEN ASM_MESON_TAC []), hyp, hyp2;
    end;
  qed by LIST_INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let ALL_ADHOC = Miz3_inline.prove
 (`!l. ALL (\x. f x = g x) l ==> (EX f l <=> EX g l)`,
  ("@binding:Logic/unif.ml:15:4:ALL_ADHOC:0", {miz|parameter f g be ?206063->bool;
forall l. ALL (\x. f x <=> g x) l ==> (EX f l <=> EX g l)
proof
  ALL (\x. f x <=> g x) [] ==> (EX f [] <=> EX g []) [base] by REWRITE_TAC [ALL; EX];
  now [step]
    let h be ?206063;
    let t be (?206063)list;
    assume ALL (\x. f x <=> g x) t ==> (EX f t <=> EX g t) [hyp];
    thus ALL (\x. f x <=> g x) (CONS h t)
    ==> (EX f (CONS h t) <=> EX g (CONS h t)) by (REWRITE_TAC [ALL; EX] THEN ASM_MESON_TAC []), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Yet more wellfoundedness lemmas.                                          *)
(* ------------------------------------------------------------------------- *)

let WF_FINITE_LEMMA = Miz3_inline.prove
 (`!(<<) s. FINITE s /\
            (!x:A. ~(TC(<<) x x)) /\ (!x y. x << y ==> y IN s)
            ==> WF(<<)`,
  ("@binding:Logic/unif.ml:23:4:WF_FINITE_LEMMA:0", {miz|!(v:A->A->bool) s. (FINITE s /\ (forall x. ~TC v x x) /\ (forall x y. v x y ==> y IN s)
==> WF v)
proof
  let << be A->A->bool;
  let s be A->bool;
  assume FINITE s /\ (forall x. ~TC (<<) x x) /\ (forall x y. x << y ==> y IN s) [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  forall x. ~TC (<<) x x [part2] by MESON_TAC, hyp;
  forall x y. x << y ==> y IN s [part3] by MESON_TAC, hyp;
  now [sufficient2]
    let u be num->A;
    assume forall n. u (SUC n) << u n [hyp2];
    thus false
    proof
      forall n. u n IN s [fact] by ASM_MESON_TAC [], part, part2, part3, hyp2;
      {n | u n IN s} = (:num) [first] by ASM_REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_UNIV], fact;
      (forall x y. u x = u y ==> x = y) /\ ~FINITE (:num) [second]
      proof
        now [sufficient8]
          let n be num;
          thus forall n' d. n' = n + SUC d ==> TC (<<) (u (n + SUC d)) (u n)
          proof
            let n' be num;
            let d be num;
            forall d. RTC (<<) (u (n + d)) (u n) [first2]
            proof
              RTC (<<) (u (n + 0)) (u n) [base] by REWRITE_TAC [ADD_CLAUSES; RTC_REFL];
              now [step]
                let d be num;
                assume RTC (<<) (u (n + d)) (u n) [hyp3];
                thus RTC (<<) (u (n + SUC d)) (u n) by (REWRITE_TAC [ADD_CLAUSES; RTC_REFL] THEN ASM_MESON_TAC [RTC_TRANS; RTC_INC]), part, part2, part3, hyp2, fact, hyp3;
              end;
            qed by INDUCT_TAC, base, step;
            (forall d. RTC (<<) (u (n + d)) (u n))
            ==> TC (<<) (u (SUC (n + d))) (u n) [second2] by (REWRITE_TAC [RTC; RC_CASES] THEN ASM_MESON_TAC [TC_INC; TC_CASES_R]), part, part2, part3, hyp2, fact;
            TC (<<) (u (SUC (n + d))) (u n) [sufficient10] by SUBGOAL_THEN `!d. RTC(<<) ((u:num->A)(n + d))(u n) ` MP_TAC, part, part2, part3, hyp2, fact, first2, second2;
            TC (<<) (u (n + SUC d)) (u n) [sufficient9] by REWRITE_TAC [ADD_CLAUSES], sufficient10;
          qed by DISCH_THEN (K ALL_TAC), part, part2, part3, hyp2, fact, sufficient9;
        end;
        forall m n d. n = m + SUC d ==> TC (<<) (u (m + SUC d)) (u m) [sufficient7] by X_GEN_TAC `n:num`, part, part2, part3, hyp2, fact, sufficient8;
        forall m n. m < n ==> TC (<<) (u n) (u m) [sufficient6] by SIMP_TAC [LT_EXISTS; LEFT_IMP_EXISTS_THM], part, part2, part3, hyp2, fact, sufficient7;
        forall x y. u x = u y ==> x = y [sufficient5] by SUBGOAL_THEN `!m n. m < n ==> TC(<<) ((u:num->A) n) (u m)`
          (fun th -> ASM_MESON_TAC [th; LT_CASES]), part, part2, part3, hyp2, fact, sufficient6;
      qed by REWRITE_TAC [num_INFINITE; GSYM INFINITE], sufficient5;
      (forall x y. u x = u y ==> x = y) /\ ~FINITE {x | u x IN s} [sufficient4] by SUBGOAL_THEN `{n | (u:num->A)(n) IN s} = UNIV:num->bool`
        SUBST1_TAC, part, part2, part3, hyp2, fact, first, second;
      ((forall x y. u x = u y ==> x = y) /\ FINITE s
       ==> FINITE {x | u x IN s})
      ==> false [sufficient3] by REWRITE_TAC [ASSUME `FINITE(s:A->bool)`; NOT_IMP], sufficient4;
    qed by MP_TAC
      (ISPECL [`u:num->A`; `s:A->bool`] FINITE_IMAGE_INJ), part, part2, part3, hyp2, fact, sufficient3;
  end;
  ~(exists s. forall n. s (SUC n) << s n) [sufficient] by DISCH_THEN (X_CHOOSE_TAC `u:num->A`), part, part2, part3, sufficient2;
qed by REWRITE_TAC [WF_DCHAIN], sufficient;
|miz}));;

let TC_REV = Miz3_inline.prove
 (`!x:A y. TC (\u v. R v u) x y <=> TC R y x`,
  ("@binding:Logic/unif.ml:46:4:TC_REV:0", {miz|parameter R be A->A->bool;
forall x y. TC (\u v. R v u) x y <=> TC R y x
proof
  (forall x y. TC (\u v. R v u) x y ==> TC R y x) /\
  (forall x y. TC R y x ==> TC (\u v. R v u) x y) [sufficient]
  proof
    thus forall x y. TC (\u v. R v u) x y ==> TC R y x
    proof
      (forall x y. (\u v. R v u) x y ==> TC R y x) /\
      (forall x y z. TC R y x /\ TC R z y ==> TC R z x) [sufficient4] by (SIMP_TAC [TC_INC] THEN MESON_TAC [TC_TRANS]);
    qed by MATCH_MP_TAC TC_INDUCT, sufficient4;
    thus forall x y. TC R y x ==> TC (\u v. R v u) x y
    proof
      (forall x y. R x y ==> TC (\u v. R v u) y x) /\
      (forall x y z.
           TC (\u v. R v u) y x /\ TC (\u v. R v u) z y
           ==> TC (\u v. R v u) z x) [sufficient3] by (SIMP_TAC [TC_INC] THEN MESON_TAC [TC_TRANS]);
      forall y x. TC R y x ==> TC (\u v. R v u) x y [sufficient2] by MATCH_MP_TAC TC_INDUCT, sufficient3;
    qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
  end;
qed by REWRITE_TAC
  [TAUT `(a <=> b) <=> (a ==> b) /\ (b ==> a)`; FORALL_AND_THM], sufficient;
|miz}));;

let WF_DISJ = Miz3_inline.prove
 (`WF(R) /\ WF(\x y. ?z. S x z /\ RTC(R) z y) ==> WF(\x:A y. R x y \/ S x y)`,
  ("@binding:Logic/unif.ml:52:4:WF_DISJ:0", {miz|parameter R S be A->A->bool;
WF R /\ WF (\x y. exists z. S x z /\ RTC R z y)
==> WF (\x y. R x y \/ S x y)
proof
  now [sufficient]
    assume WF R [hyp];
    thus WF (\x y. exists z. S x z /\ RTC R z y) ==> WF (\x y. R x y \/ S x y)
    proof
      forall P.
          ((exists x. P x)
           ==> (exists x.
                    P x /\
                    (forall y. (exists z. S y z /\ RTC R z x) ==> ~P y)))
          ==> (exists x. P x)
          ==> (exists x. P x /\ (forall y. R y x \/ S y x ==> ~P y)) [sufficient3]
      proof
        let P be A->bool;
        now [sufficient5]
          let a be A;
          assume P a [hyp2];
          assume forall y. (exists z. S y z /\ RTC R z a) ==> ~P y [hyp3];
          thus exists x. P x /\ (forall y. R y x \/ S y x ==> ~P y)
          proof
            WF (TC R) [fact] by MATCH_MP (snd (EQ_IMP_RULE (SPEC_ALL WF_TC))), hyp;
            now [sufficient10]
              assume forall y. (exists z. S y z /\ (TC R z a \/ a = z)) ==> ~P y [hyp4];
              thus ((exists x. P x /\ TC R x a)
               ==> (exists x.
                        (P x /\ TC R x a) /\
                        (forall y. TC R y x ==> ~(P y /\ TC R y a))))
              ==> (exists x. P x /\ (forall y. R y x \/ S y x ==> ~P y)) by ASM_MESON_TAC [TC_INC; TC_TRANS], hyp, hyp2, hyp4;
            end;
            ((exists x. P x /\ TC R x a)
             ==> (exists x.
                      (P x /\ TC R x a) /\
                      (forall y. TC R y x ==> ~(P y /\ TC R y a))))
            ==> (exists x. P x /\ (forall y. R y x \/ S y x ==> ~P y)) [sufficient9] by RULE_ASSUM_TAC (REWRITE_RULE [RTC; RC_CASES]), hyp, hyp2, hyp3, sufficient10;
            ((exists x. (\y. P y /\ TC R y a) x)
             ==> (exists x.
                      (\y. P y /\ TC R y a) x /\
                      (forall y. TC R y x ==> ~(\y. P y /\ TC R y a) y)))
            ==> (exists x. P x /\ (forall y. R y x \/ S y x ==> ~P y)) [sufficient8] by REWRITE_TAC [], sufficient9;
            (forall P.
                 (exists x. P x)
                 ==> (exists x. P x /\ (forall y. TC R y x ==> ~P y)))
            ==> (exists x. P x /\ (forall y. R y x \/ S y x ==> ~P y)) [sufficient7] by DISCH_THEN ((o) MP_TAC (SPEC `\y:A. P(y) /\ TC R y a`)), hyp, hyp2, hyp3, sufficient8;
            WF (TC R) ==> (exists x. P x /\ (forall y. R y x \/ S y x ==> ~P y)) [sufficient6] by REWRITE_TAC [WF], sufficient7;
          qed by MATCH_MP_TAC, sufficient6, fact;
        end;
        (exists x. P x /\ (forall y. (exists z. S y z /\ RTC R z x) ==> ~P y))
        ==> (exists x. P x /\ (forall y. R y x \/ S y x ==> ~P y)) [sufficient4] by DISCH_THEN (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC), hyp, sufficient5;
      qed by MATCH_MP_TAC (TAUT `(b ==> c) ==> (a ==> b) ==> (a ==> c)`), sufficient4;
      (forall P.
           (exists x. P x)
           ==> (exists x.
                    P x /\
                    (forall y. (exists z. S y z /\ RTC R z x) ==> ~P y)))
      ==> (forall P.
               (exists x. P x)
               ==> (exists x. P x /\ (forall y. R y x \/ S y x ==> ~P y))) [sufficient2] by MATCH_MP_TAC MONO_FORALL, sufficient3;
    qed by REWRITE_TAC [WF], sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

let WF_ALTERNATION = Miz3_inline.prove
 (`WF(\x y. R x y \/ S x y) /\ (!x y z. ~(P x y /\ P y z))
   ==> WF(\(x1:A,y1) (x2,y2). S x1 x2 /\ S y1 y2 \/
                              R x1 x2 /\ (y1 = y2) \/
                              P x2 y2 /\ (x1 = y2) /\ (x2 = y1))`,
  ("@binding:Logic/unif.ml:64:4:WF_ALTERNATION:0", {miz|parameter S R P be A->A->bool;
WF (\x y. R x y \/ S x y) /\ (!x y z. ~(P x y /\ P y z))
==> WF
    (\(x1,y1) (x2,y2).
         S x1 x2 /\ S y1 y2 \/
         R x1 x2 /\ y1 = y2 \/
         P x2 y2 /\ x1 = y2 /\ x2 = y1) [1]
proof
  (!x y z. ~(P x y /\ P y z))
  ==> WF (\x y. R x y \/ S x y)
  ==> WF
      (\(x1,y1) (x2,y2).
           S x1 x2 /\ S y1 y2 \/
           R x1 x2 /\ y1 = y2 \/
           P x2 y2 /\ x1 = y2 /\ x2 = y1) [2]
  proof
    assume !x y z. ~(P x y /\ P y z) [3];
    assume WF (\x y. R x y \/ S x y) [4];
    !s.
    (?x. s x)
    ==> (?x.
       s x /\
       (!y.
            (\(x1,y1) (x2,y2).
                 S x1 x2 /\ S y1 y2 \/
                 R x1 x2 /\ y1 = y2 \/
                 P x2 y2 /\ x1 = y2 /\ x2 = y1)
            y
            x
            ==> ~s y)) [5]
    proof
      let s be A#A->bool;
      (?p1 p2. s (p1,p2))
      ==> (?p1 p2.
               s (p1,p2) /\
               (!y.
                    (\(x1,y1) (x2,y2).
                         S x1 x2 /\ S y1 y2 \/
                         R x1 x2 /\ y1 = y2 \/
                         P x2 y2 /\ x1 = y2 /\ x2 = y1)
                    y
                    (p1,p2)
                    ==> ~s y)) [6]
      proof
        assume ?p1 p2. s (p1,p2) [7];
        ?x y. s (x,y) \/ s (y,x) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,3,7;
        !a.
            (!y. R y a \/ S y a ==> ~(?y'. s (y,y') \/ s (y',y)))
            ==> (?y. s (a,y) \/ s (y,a))
            ==> (?p1 p2.
                     s (p1,p2) /\
                     (!y.
                          (\(x1,y1) (x2,y2).
                               S x1 x2 /\ S y1 y2 \/
                               R x1 x2 /\ y1 = y2 \/
                               P x2 y2 /\ x1 = y2 /\ x2 = y1)
                          y
                          (p1,p2)
                          ==> ~s y)) [9]
        proof
          let a be A;
          assume !y. R y a \/ S y a ==> ~(?y'. s (y,y') \/ s (y',y)) [10];
          !b0.
              s (a,b0) \/ s (b0,a)
              ==> (?p1 p2.
                       s (p1,p2) /\
                       (!y.
                            (\(x1,y1) (x2,y2).
                                 S x1 x2 /\ S y1 y2 \/
                                 R x1 x2 /\ y1 = y2 \/
                                 P x2 y2 /\ x1 = y2 /\ x2 = y1)
                            y
                            (p1,p2)
                            ==> ~s y)) [11]
          proof
            let b0 be A;
            assume s (a,b0) \/ s (b0,a) [12];
            s (a,b0)
            ==> (?p1 p2.
                     s (p1,p2) /\
                     (!p1' p2'.
                          S p1' p1 /\ S p2' p2 \/
                          R p1' p1 /\ p2' = p2 \/
                          P p1 p2 /\ p1' = p2 /\ p1 = p2'
                          ==> ~s (p1',p2'))) [13]
            proof
              assume s (a,b0) [14];
              P a b0
              ==> (?p1 p2.
                       s (p1,p2) /\
                       (!p1' p2'.
                            S p1' p1 /\ S p2' p2 \/
                            R p1' p1 /\ p2' = p2 \/
                            P p1 p2 /\ p1' = p2 /\ p1 = p2'
                            ==> ~s (p1',p2'))) [15]
              proof
                assume P a b0 [16];
                s (b0,a)
                ==> (?p1 p2.
                         s (p1,p2) /\
                         (!p1' p2'.
                              S p1' p1 /\ S p2' p2 \/
                              R p1' p1 /\ p2' = p2 \/
                              P p1 p2 /\ p1' = p2 /\ p1 = p2'
                              ==> ~s (p1',p2'))) [17]
                proof
                  assume s (b0,a) [18];
                  (?y. R y b0 /\ s (y,a))
                  ==> (?p1 p2.
                           s (p1,p2) /\
                           (!p1' p2'.
                                S p1' p1 /\ S p2' p2 \/
                                R p1' p1 /\ p2' = p2 \/
                                P p1 p2 /\ p1' = p2 /\ p1 = p2'
                                ==> ~s (p1',p2'))) [19]
                  proof
                    assume ?y. R y b0 /\ s (y,a) [20];
                    ?x. s (x,a) [21]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,10,14,16,18,20;
                    !b.
                        (!y. R y b \/ S y b ==> ~s (y,a))
                        ==> s (b,a)
                        ==> (?p1 p2.
                                 s (p1,p2) /\
                                 (!p1' p2'.
                                      S p1' p1 /\ S p2' p2 \/
                                      R p1' p1 /\ p2' = p2 \/
                                      P p1 p2 /\ p1' = p2 /\ p1 = p2'
                                      ==> ~s (p1',p2'))) [22]
                    proof
                      let b be A;
                      assume !y. R y b \/ S y b ==> ~s (y,a) [23];
                      assume s (b,a) [24];
                      s (b,a) /\
                      (!p1' p2'.
                           S p1' b /\ S p2' a \/
                           R p1' b /\ p2' = a \/
                           P b a /\ p1' = a /\ b = p2'
                           ==> ~s (p1',p2')) [25]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,10,14,16,18,20,24,23;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "b:A"; parse_term "a:A"]),4,3,7,10,14,16,18,20,24,23,25;
                    (?x. s (x,a) /\ (!y. R y x \/ S y x ==> ~s (y,a)))
                    ==> (?p1 p2.
                             s (p1,p2) /\
                             (!p1' p2'.
                                  S p1' p1 /\ S p2' p2 \/
                                  R p1' p1 /\ p2' = p2 \/
                                  P p1 p2 /\ p1' = p2 /\ p1 = p2'
                                  ==> ~s (p1',p2'))) [26]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:A") STRIP_ASSUME_TAC)),4,3,7,10,14,16,18,20,22;
                    ((?x. s (x,a))
                     ==> (?x.
                              s (x,a) /\
                              (!y. R y x \/ S y x ==> ~s (y,a))))
                    ==> (?p1 p2.
                             s (p1,p2) /\
                             (!p1' p2'.
                                  S p1' p1 /\ S p2' p2 \/
                                  R p1' p1 /\ p2' = p2 \/
                                  P p1 p2 /\ p1' = p2 /\ p1 = p2'
                                  ==> ~s (p1',p2'))) [27]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,7,10,14,16,18,20,21,26;
                    ((?x. (\y. s (y,a)) x)
                     ==> (?x.
                              (\y. s (y,a)) x /\
                              (!y.
                                   (\x y. R x y \/ S x y) y x
                                   ==> ~(\y. s (y,a)) y)))
                    ==> (?p1 p2.
                             s (p1,p2) /\
                             (!p1' p2'.
                                  S p1' p1 /\ S p2' p2 \/
                                  R p1' p1 /\ p2' = p2 \/
                                  P p1 p2 /\ p1' = p2 /\ p1 = p2'
                                  ==> ~s (p1',p2'))) [28]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),4,3,7,10,14,16,18,20,27;
                    (!P.
                         (?x. P x)
                         ==> (?x.
                                  P x /\
                                  (!y.
                                       (\x y. R x y \/ S x y) y x
                                       ==> ~P y)))
                    ==> (?p1 p2.
                             s (p1,p2) /\
                             (!p1' p2'.
                                  S p1' p1 /\ S p2' p2 \/
                                  R p1' p1 /\ p2' = p2 \/
                                  P p1 p2 /\ p1' = p2 /\ p1 = p2'
                                  ==> ~s (p1',p2'))) [29]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\y:A. s(y,a:A):bool"))))),4,3,7,10,14,16,18,20,28;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [WF]))),4,3,7,10,14,16,18,20,29;
                  ~(?y. R y b0 /\ s (y,a))
                  ==> (?p1 p2.
                           s (p1,p2) /\
                           (!p1' p2'.
                                S p1' p1 /\ S p2' p2 \/
                                R p1' p1 /\ p2' = p2 \/
                                P p1 p2 /\ p1' = p2 /\ p1 = p2'
                                ==> ~s (p1',p2'))) [30]
                  proof
                    assume ~(?y. R y b0 /\ s (y,a)) [31];
                    !p1' p2'.
                        S p1' b0 /\ S p2' a \/
                        R p1' b0 /\ p2' = a \/
                        P b0 a /\ p1' = a /\ b0 = p2'
                        ==> ~s (p1',p2') [32]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,10,14,16,18,31;
                    s (b0,a) /\
                    (!p1' p2'.
                         S p1' b0 /\ S p2' a \/
                         R p1' b0 /\ p2' = a \/
                         P b0 a /\ p1' = a /\ b0 = p2'
                         ==> ~s (p1',p2')) [33]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,10,14,16,18,31,32;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "b0:A"; parse_term "a:A"]),4,3,7,10,14,16,18,31,33;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?y:A. R y (b0:A) /\\ s(y,a:A)")),4,3,7,10,14,16,18,19,30;
                ~s (b0,a)
                ==> (?p1 p2.
                         s (p1,p2) /\
                         (!p1' p2'.
                              S p1' p1 /\ S p2' p2 \/
                              R p1' p1 /\ p2' = p2 \/
                              P p1 p2 /\ p1' = p2 /\ p1 = p2'
                              ==> ~s (p1',p2'))) [34]
                proof
                  assume ~s (b0,a) [35];
                  !p1' p2'.
                      S p1' a /\ S p2' b0 \/
                      R p1' a /\ p2' = b0 \/
                      p1' = b0 /\ a = p2'
                      ==> ~s (p1',p2') [36]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,10,14,16,35;
                  s (a,b0) /\
                  (!p1' p2'.
                       S p1' a /\ S p2' b0 \/
                       R p1' a /\ p2' = b0 \/
                       P a b0 /\ p1' = b0 /\ a = p2'
                       ==> ~s (p1',p2')) [37]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,10,14,16,35,36;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "a:A"; parse_term "b0:A"]),4,3,7,10,14,16,35,37;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(s:A#A->bool)(b0,a)")),4,3,7,10,14,16,17,34;
              ~P a b0
              ==> (?p1 p2.
                       s (p1,p2) /\
                       (!p1' p2'.
                            S p1' p1 /\ S p2' p2 \/
                            R p1' p1 /\ p2' = p2 \/
                            P p1 p2 /\ p1' = p2 /\ p1 = p2'
                            ==> ~s (p1',p2'))) [38]
              proof
                assume ~P a b0 [39];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,10,14,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(P:A->A->bool) a b0")),4,3,7,10,14,15,38;
            s (b0,a)
            ==> (?p1 p2.
                     s (p1,p2) /\
                     (!p1' p2'.
                          S p1' p1 /\ S p2' p2 \/
                          R p1' p1 /\ p2' = p2 \/
                          P p1 p2 /\ p1' = p2 /\ p1 = p2'
                          ==> ~s (p1',p2'))) [40]
            proof
              assume s (b0,a) [41];
              ?x. s (x,a) [42]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,10,41;
              !b.
                  (!y. R y b \/ S y b ==> ~s (y,a))
                  ==> s (b,a)
                  ==> (?p1 p2.
                           s (p1,p2) /\
                           (!p1' p2'.
                                S p1' p1 /\ S p2' p2 \/
                                R p1' p1 /\ p2' = p2 \/
                                P p1 p2 /\ p1' = p2 /\ p1 = p2'
                                ==> ~s (p1',p2'))) [43]
              proof
                let b be A;
                assume !y. R y b \/ S y b ==> ~s (y,a) [44];
                assume s (b,a) [45];
                P b a /\ s (a,b)
                ==> (?p1 p2.
                         s (p1,p2) /\
                         (!p1' p2'.
                              S p1' p1 /\ S p2' p2 \/
                              R p1' p1 /\ p2' = p2 \/
                              P p1 p2 /\ p1' = p2 /\ p1 = p2'
                              ==> ~s (p1',p2'))) [46]
                proof
                  assume P b a /\ s (a,b) [47];
                  !p1' p2'.
                      S p1' a /\ S p2' b \/
                      R p1' a /\ p2' = b \/
                      P a b /\ p1' = b /\ a = p2'
                      ==> ~s (p1',p2') [48]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,10,41,45,44,47;
                  s (a,b) /\
                  (!p1' p2'.
                       S p1' a /\ S p2' b \/
                       R p1' a /\ p2' = b \/
                       P a b /\ p1' = b /\ a = p2'
                       ==> ~s (p1',p2')) [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,10,41,45,44,47,48;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "a:A"; parse_term "b:A"]),4,3,7,10,41,45,44,47,49;
                ~(P b a /\ s (a,b))
                ==> (?p1 p2.
                         s (p1,p2) /\
                         (!p1' p2'.
                              S p1' p1 /\ S p2' p2 \/
                              R p1' p1 /\ p2' = p2 \/
                              P p1 p2 /\ p1' = p2 /\ p1 = p2'
                              ==> ~s (p1',p2'))) [50]
                proof
                  assume ~(P b a /\ s (a,b)) [51];
                  !p1' p2'.
                      S p1' b /\ S p2' a \/
                      R p1' b /\ p2' = a \/
                      P b a /\ p1' = a /\ b = p2'
                      ==> ~s (p1',p2') [52]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,10,41,45,44,51;
                  s (b,a) /\
                  (!p1' p2'.
                       S p1' b /\ S p2' a \/
                       R p1' b /\ p2' = a \/
                       P b a /\ p1' = a /\ b = p2'
                       ==> ~s (p1',p2')) [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,10,41,45,44,51,52;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "b:A"; parse_term "a:A"]),4,3,7,10,41,45,44,51,53;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(P:A->A->bool) b a /\\ s(a,b)")),4,3,7,10,41,45,44,46,50;
              (?x. s (x,a) /\ (!y. R y x \/ S y x ==> ~s (y,a)))
              ==> (?p1 p2.
                       s (p1,p2) /\
                       (!p1' p2'.
                            S p1' p1 /\ S p2' p2 \/
                            R p1' p1 /\ p2' = p2 \/
                            P p1 p2 /\ p1' = p2 /\ p1 = p2'
                            ==> ~s (p1',p2'))) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:A") STRIP_ASSUME_TAC)),4,3,7,10,41,43;
              ((?x. s (x,a))
               ==> (?x. s (x,a) /\ (!y. R y x \/ S y x ==> ~s (y,a))))
              ==> (?p1 p2.
                       s (p1,p2) /\
                       (!p1' p2'.
                            S p1' p1 /\ S p2' p2 \/
                            R p1' p1 /\ p2' = p2 \/
                            P p1 p2 /\ p1' = p2 /\ p1 = p2'
                            ==> ~s (p1',p2'))) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,7,10,41,42,54;
              ((?x. (\y. s (y,a)) x)
               ==> (?x.
                        (\y. s (y,a)) x /\
                        (!y.
                             (\x y. R x y \/ S x y) y x
                             ==> ~(\y. s (y,a)) y)))
              ==> (?p1 p2.
                       s (p1,p2) /\
                       (!p1' p2'.
                            S p1' p1 /\ S p2' p2 \/
                            R p1' p1 /\ p2' = p2 \/
                            P p1 p2 /\ p1' = p2 /\ p1 = p2'
                            ==> ~s (p1',p2'))) [56]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),4,3,7,10,41,55;
              (!P.
                   (?x. P x)
                   ==> (?x.
                            P x /\
                            (!y. (\x y. R x y \/ S x y) y x ==> ~P y)))
              ==> (?p1 p2.
                       s (p1,p2) /\
                       (!p1' p2'.
                            S p1' p1 /\ S p2' p2 \/
                            R p1' p1 /\ p2' = p2 \/
                            P p1 p2 /\ p1' = p2 /\ p1 = p2'
                            ==> ~s (p1',p2'))) [57]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\y:A. s(y,a:A):bool"))))),4,3,7,10,41,56;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [WF]))),4,3,7,10,41,57;
            ?p1 p2.
                s (p1,p2) /\
                (!p1' p2'.
                     S p1' p1 /\ S p2' p2 \/
                     R p1' p1 /\ p2' = p2 \/
                     P p1 p2 /\ p1' = p2 /\ p1 = p2'
                     ==> ~s (p1',p2')) [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),4,3,7,10,12,13,40;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM]),4,3,7,10,12,58;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b0:A") ASSUME_TAC)),4,3,7,10,11;
        (?x.
             (?y. s (x,y) \/ s (y,x)) /\
             (!y. R y x \/ S y x ==> ~(?y'. s (y,y') \/ s (y',y))))
        ==> (?p1 p2.
                 s (p1,p2) /\
                 (!y.
                      (\(x1,y1) (x2,y2).
                           S x1 x2 /\ S y1 y2 \/
                           R x1 x2 /\ y1 = y2 \/
                           P x2 y2 /\ x1 = y2 /\ x2 = y1)
                      y
                      (p1,p2)
                      ==> ~s y)) [59]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "a:A") (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))),4,3,7,9;
        ((?x y. s (x,y) \/ s (y,x))
         ==> (?x.
                  (?y. s (x,y) \/ s (y,x)) /\
                  (!y. R y x \/ S y x ==> ~(?y'. s (y,y') \/ s (y',y)))))
        ==> (?p1 p2.
                 s (p1,p2) /\
                 (!y.
                      (\(x1,y1) (x2,y2).
                           S x1 x2 /\ S y1 y2 \/
                           R x1 x2 /\ y1 = y2 \/
                           P x2 y2 /\ x1 = y2 /\ x2 = y1)
                      y
                      (p1,p2)
                      ==> ~s y)) [60]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),4,3,7,8,59;
        ((?x. (\x. ?y. s (x,y) \/ s (y,x)) x)
         ==> (?x.
                  (\x. ?y. s (x,y) \/ s (y,x)) x /\
                  (!y.
                       (\x y. R x y \/ S x y) y x
                       ==> ~(\x. ?y. s (x,y) \/ s (y,x)) y)))
        ==> (?p1 p2.
                 s (p1,p2) /\
                 (!y.
                      (\(x1,y1) (x2,y2).
                           S x1 x2 /\ S y1 y2 \/
                           R x1 x2 /\ y1 = y2 \/
                           P x2 y2 /\ x1 = y2 /\ x2 = y1)
                      y
                      (p1,p2)
                      ==> ~s y)) [61]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [])),4,3,7,60;
        (!P.
             (?x. P x)
             ==> (?x. P x /\ (!y. (\x y. R x y \/ S x y) y x ==> ~P y)))
        ==> (?p1 p2.
                 s (p1,p2) /\
                 (!y.
                      (\(x1,y1) (x2,y2).
                           S x1 x2 /\ S y1 y2 \/
                           R x1 x2 /\ y1 = y2 \/
                           P x2 y2 /\ x1 = y2 /\ x2 = y1)
                      y
                      (p1,p2)
                      ==> ~s y)) [62]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\x:A. ?y:A. s(x,y) \\/ s(y,x)"))))),4,3,7,61;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [WF]))),4,3,7,62;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXISTS_PAIR_THM]),4,3,6;
    !P'.
    (?x. P' x)
    ==> (?x.
       P' x /\
       (!y.
            (\(x1,y1) (x2,y2).
                 S x1 x2 /\ S y1 y2 \/
                 R x1 x2 /\ y1 = y2 \/
                 P x2 y2 /\ x1 = y2 /\ x2 = y1)
            y
            x
            ==> ~P' y)) [63]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "s:A#A->bool")),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [WF]),4,3,63;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MULTISET_FILTEREQ = Miz3_inline.prove
 (`multiplicity (multiset (\x:A. LENGTH (FILTER ((=) x) l))) a =
        LENGTH (FILTER ((=) a) l)`,
  ("@binding:Logic/unif.ml:103:4:MULTISET_FILTEREQ:0", {miz|parameter a be A;
parameter l be (A)list;
multiplicity (multiset (\x. LENGTH (FILTER ((=) x) l))) a =
LENGTH (FILTER ((=) a) l) [1]
proof
  {(a :A) | MEM (a :A) []} = {} [2]
    by REWRITE_TAC [EXTENSION; IN_ELIM_THM; MEM; NOT_IN_EMPTY];
  FINITE {(a :A) | MEM (a :A) []} [3] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "{a:A | MEM a []} = EMPTY")
  (fun th -> REWRITE_TAC [th; FINITE_RULES])),2;
  !h t.
      FINITE {(a :A) | MEM (a :A) t}
      ==> FINITE {(a :A) | MEM (a :A) (CONS h t)} [4]
  proof
    let h be A;
    let t be (A)list;
    assume FINITE {a | MEM a t} [5];
    {a | MEM a (CONS h t)} = h INSERT {a | MEM a t} [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; MEM]),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN (parse_term "{a:A | MEM a (CONS h t)} = h INSERT {a | MEM a t}")
  (fun th -> ASM_SIMP_TAC [th; FINITE_RULES])),5,6;
  !l. FINITE {(a :A) | MEM (a :A) l} [7]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
  FINITE {a | MEM a l} [8]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "l:(A)list"), (parse_term "l:(A)list"))),7;
  (!(x :A). ~(LENGTH (FILTER ((=) x) []) = 0) ==> MEM x []) [9]
    from REWRITE_TAC [FILTER; LENGTH; MEM];
  !h t.
      (!(x :A). ~(LENGTH (FILTER ((=) x) t) = 0) ==> MEM x t)
      ==> (!(x :A).
           ~(LENGTH (FILTER ((=) x) (CONS h t)) = 0)
           ==> MEM x (CONS h t)) [10]
  proof
    let h be A;
    let t be (A)list;
    assume !x. ~(LENGTH (FILTER ((=) x) t) = 0) ==> MEM x t [11];
    !x.
    ~(LENGTH (if x = h then CONS h (FILTER ((=) x) t) else FILTER ((=) x) t) =
    0)
    ==> x = h \/ MEM x t [12]
    proof
      let x be A;
      x = h
      ==> ~(LENGTH (CONS h (FILTER ((=) x) t)) = 0)
      ==> T \/ MEM x t [13]
      proof
        assume x = h [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LENGTH; MEM]),11,14;
      ~(x = h) ==> ~(LENGTH (FILTER ((=) x) t) = 0) ==> F \/ MEM x t [15]
      proof
        assume ~(x = h) [16];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LENGTH; MEM]),11,16;
    qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),11,13,15;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FILTER; LENGTH; MEM]),11,12;
  !l (x :A). ~(LENGTH (FILTER ((=) (x :A)) l) = 0) ==> MEM (x :A) l [17]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),9,10;
  !x. ~(LENGTH (FILTER ((=) x) l) = 0) ==> MEM x l [18]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "l:(A)list"), (parse_term "l:(A)list"))),17;
  {a | ~(LENGTH (FILTER ((=) a) l) = 0)} SUBSET {a | MEM a l} [19]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),18;
  FINITE {a | MEM a l} /\
  {a | ~(LENGTH (FILTER ((=) a) l) = 0)} SUBSET {a | MEM a l} [20]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,19;
  ?t. FINITE t /\ {a | ~(LENGTH (FILTER ((=) a) l) = 0)} SUBSET t [21]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "{a:A | MEM a l}")),20;
  FINITE {a | ~(LENGTH (FILTER ((=) a) l) = 0)} [22]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_SUBSET),21;
  (multiplicity (multiset (\x. LENGTH (FILTER ((=) x) l))) =
   (\x. LENGTH (FILTER ((=) x) l))
   ==> multiplicity (multiset (\x. LENGTH (FILTER ((=) x) l))) a =
       LENGTH (FILTER ((=) a) l)) /\
  FINITE {a | ~((\x. LENGTH (FILTER ((=) x) l)) a = 0)} [23]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [])),22;
  FINITE {a | ~((\x. LENGTH (FILTER ((=) x) l)) a = 0)} =
  multiplicity (multiset (\x. LENGTH (FILTER ((=) x) l))) =
  (\x. LENGTH (FILTER ((=) x) l))
  ==> multiplicity (multiset (\x. LENGTH (FILTER ((=) x) l))) a =
      LENGTH (FILTER ((=) a) l) [24]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> c) /\\ a ==> ((a <=> b) ==> c)")))),23;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPEC (parse_term "\\x:A. LENGTH (FILTER ((=) x) l)")
     (CONJUNCT2 multiset_tybij))),24;
|miz}));;

let WF_MULTIZIP = Miz3_inline.prove
 (`WF(R)
   ==> WF(\l1 l2. ?h:A t l0.
             (l2 = CONS h t) /\ (l1 = APPEND l0 t) /\
             (!k. MEM k l0 ==> R k h))`,
  ("@binding:Logic/unif.ml:125:4:WF_MULTIZIP:0", {miz|parameter R be A->A->bool;
WF R
==> WF
    (\l1 l2.
         ?h t l0.
             l2 = CONS h t /\
             l1 = APPEND l0 t /\
             (!k. MEM k l0 ==> R k h)) [1]
proof
  assume WF R [2];
  !x y.
      (\l1 l2.
           ?h t l0.
               l2 = CONS h t /\
               l1 = APPEND l0 t /\
               (!k. MEM k l0 ==> R k h))
      x
      y
      ==> (\x x'.
               morder R (multiset (\x'. LENGTH (FILTER ((=) x') x)))
               (multiset (\x. LENGTH (FILTER ((=) x) x'))))
          x
          y [3]
  proof
    let x y be (A)list;
    !l m a.
    y = CONS a l /\ x = APPEND m l /\ (!k. MEM k m ==> R k a)
    ==> (?M0 a K.
       multiset (\x. LENGTH (FILTER ((=) x) y)) = M0 munion msing a /\
       multiset (\x'. LENGTH (FILTER ((=) x') x)) = M0 munion K /\
       (!b. b mmember K ==> R b a)) [4]
    proof
      let l m be (A)list;
      let a be A;
      (!k. MEM k m ==> R k a)
      ==> (?M0 a' K.
               multiset (\x. LENGTH (FILTER ((=) x) (CONS a l))) =
               M0 munion msing a' /\
               multiset (\x. LENGTH (FILTER ((=) x) (APPEND m l))) =
               M0 munion K /\
               (!b. b mmember K ==> R b a')) [5]
      proof
        assume !k. MEM k m ==> R k a [6];
        !a'.
            LENGTH
            (if a' = a
             then CONS a (FILTER ((=) a') l)
             else FILTER ((=) a') l) =
            (if a' = a then 1 else 0) + LENGTH (FILTER ((=) a') l) [7]
        proof
          let a' be A;
          a' = a
          ==> LENGTH (CONS a (FILTER ((=) a') l)) =
              (if T then 1 else 0) + LENGTH (FILTER ((=) a') l) [8]
          proof
            assume a' = a [9];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LENGTH; ADD1; ADD_AC; ADD_CLAUSES]),2,6,9;
          ~(a' = a)
          ==> LENGTH (FILTER ((=) a') l) =
              (if F then 1 else 0) + LENGTH (FILTER ((=) a') l) [10]
          proof
            assume ~(a' = a) [11];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LENGTH; ADD1; ADD_AC; ADD_CLAUSES]),2,6,11;
        qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),2,6,8,10;
        (!(a' :A). !l. ~(LENGTH (FILTER ((=) a') l) = 0) ==> MEM a' l) [12]
        proof
          let a' be A;
          (~(LENGTH (FILTER ((=) a') []) = 0) ==> MEM a' []) [13]
            by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [FILTER; LENGTH; MEM]),2,6;
          !h t.
              (~(LENGTH (FILTER ((=) a') t) = 0) ==> MEM a' t)
              ==> ~(LENGTH (FILTER ((=) a') (CONS h t)) = 0)
              ==> MEM a' (CONS h t) [14]
          proof
            let h be A;
            let t be (A)list;
            assume ~(LENGTH (FILTER ((=) a') t) = 0) ==> MEM a' t [15];
            a' = h
            ==> ~(LENGTH (CONS h (FILTER ((=) a') t)) = 0)
            ==> T \/ MEM a' t [16]
            proof
              assume a' = h [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LENGTH; MEM]),2,6,15,17;
            ~(a' = h)
            ==> ~(LENGTH (FILTER ((=) a') t) = 0)
            ==> F \/ MEM a' t [18]
            proof
              assume ~(a' = h) [19];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LENGTH; MEM]),2,6,15,19;
            ~(LENGTH
              (if a' = h
               then CONS h (FILTER ((=) a') t)
               else FILTER ((=) a') t) =
              0)
            ==> a' = h \/ MEM a' t [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),2,6,15,16,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FILTER; LENGTH; MEM]),2,6,15,20;
        qed by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),2,6,13,14;
        (!(a :A). !l. ~(LENGTH (FILTER ((=) a) l) = 0) ==> MEM a l) [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),2,6,12;
        !b. ~(LENGTH (FILTER ((=) b) m) = 0) ==> R b a [22] by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN
  (parse_term "!a:A l. ~(LENGTH (FILTER ((=) a) l) = 0) ==> MEM a l")
  (fun th -> ASM_MESON_TAC [th])),2,6,21;
        (!a'.
             LENGTH
             (if a' = a
              then CONS a (FILTER ((=) a') l)
              else FILTER ((=) a') l) =
             (if a' = a then 1 else 0) + LENGTH (FILTER ((=) a') l)) /\
        (!b. ~(LENGTH (FILTER ((=) b) m) = 0) ==> R b a) [23]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,6,7,22;
        (!a'.
             LENGTH (FILTER ((=) a') (CONS a l)) =
             LENGTH (FILTER ((=) a') l) + (if a' = a then 1 else 0)) /\
        (!a.
             LENGTH (FILTER ((=) a) (APPEND m l)) =
             LENGTH (FILTER ((=) a) l) + LENGTH (FILTER ((=) a) m)) /\
        (!b. ~(LENGTH (FILTER ((=) b) m) = 0) ==> R b a) [24]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FILTER_APPEND; LENGTH_APPEND; LENGTH; FILTER; ADD_AC]),2,6,23;
        multiset (\x. LENGTH (FILTER ((=) x) (CONS a l))) =
        multiset (\x. LENGTH (FILTER ((=) x) l)) munion msing a /\
        multiset (\x. LENGTH (FILTER ((=) x) (APPEND m l))) =
        multiset (\x. LENGTH (FILTER ((=) x) l)) munion
        multiset (\x. LENGTH (FILTER ((=) x) m)) /\
        (!b.
             b mmember multiset (\x. LENGTH (FILTER ((=) x) m))
             ==> R b a) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [mmember; MEXTENSION; MULTISET_FILTEREQ; MUNION; MSING]),2,6,24;
        ?K.
            multiset (\x. LENGTH (FILTER ((=) x) (CONS a l))) =
            multiset (\x. LENGTH (FILTER ((=) x) l)) munion msing a /\
            multiset (\x. LENGTH (FILTER ((=) x) (APPEND m l))) =
            multiset (\x. LENGTH (FILTER ((=) x) l)) munion K /\
            (!b. b mmember K ==> R b a) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "multiset(\\x:A. LENGTH (FILTER ((=) x) m))")),2,6,25;
        ?a' K.
            multiset (\x. LENGTH (FILTER ((=) x) (CONS a l))) =
            multiset (\x. LENGTH (FILTER ((=) x) l)) munion msing a' /\
            multiset (\x. LENGTH (FILTER ((=) x) (APPEND m l))) =
            multiset (\x. LENGTH (FILTER ((=) x) l)) munion K /\
            (!b. b mmember K ==> R b a') [27]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "a:A")),2,6,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "multiset(\\x:A. LENGTH (FILTER ((=) x) l))")),2,6,27;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))),2,5;
    !h t l0.
    y = CONS h t /\ x = APPEND l0 t /\ (!k. MEM k l0 ==> R k h)
    ==> (?M0 a K.
       multiset (\x. LENGTH (FILTER ((=) x) y)) = M0 munion msing a /\
       multiset (\x'. LENGTH (FILTER ((=) x') x)) = M0 munion K /\
       (!b. b mmember K ==> R b a)) [28]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a:A"; parse_term "l:(A)list"; parse_term "m:(A)list"]),2,4;
  qed
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [morder; LEFT_IMP_EXISTS_THM])),2,28;
  WF
  (\x x'.
       morder R (multiset (\x'. LENGTH (FILTER ((=) x') x)))
       (multiset (\x. LENGTH (FILTER ((=) x) x'))))
  ==> WF
      (\l1 l2.
           ?h t l0.
               l2 = CONS h t /\
               l1 = APPEND l0 t /\
               (!k. MEM k l0 ==> R k h)) [29]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ] WF_SUBSET)),2,3;
  WF
  (\x x'.
       morder R ((\l. multiset (\x. LENGTH (FILTER ((=) x) l))) x)
       ((\l. multiset (\x. LENGTH (FILTER ((=) x) l))) x'))
  ==> WF
      (\l1 l2.
           ?h t l0.
               l2 = CONS h t /\
               l1 = APPEND l0 t /\
               (!k. MEM k l0 ==> R k h)) [30]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),2,29;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma =\n  INST_TYPE [((parse_type \"(A)list\"), (parse_type \"A\"))] WF_MEASURE_GEN in\nFIRST_ASSUM\n  ((o)\n     ((o)\n        ((o) MP_TAC\n           (SPEC\n              (parse_term \"\\\\l. multiset(\\\\x:A. LENGTH (FILTER ((=) x) l))\")))\n        (MATCH_MP lemma)) (MATCH_MP MORDER_WF))"),2,30;
|miz}));;

let WF_MEASURE_OR_NONINC = Miz3_inline.prove
 (`!R (m:A->num).
        WF(R) /\ (!x y. R x y ==> m x <= m y)
        ==> WF(\x y. MEASURE m x y \/ R x y)`,
  ("@binding:Logic/unif.ml:154:4:WF_MEASURE_OR_NONINC:0", {miz|(!(R :A->A->bool).
 !m.
     WF R /\ (!x y. R x y ==> m x <= m y)
     ==> WF (\x y. MEASURE m x y \/ R x y)) [1]
proof
  !m (R :A->A->bool).
      (!x y. (R :A->A->bool) x y ==> m x <= m y)
      ==> WF (R :A->A->bool)
      ==> WF (\x y. MEASURE m x y \/ (R :A->A->bool) x y) [2]
  proof
    let m be A->num;
    let R be A->A->bool;
    assume !x y. R x y ==> m x <= m y [3];
    assume WF R [4];
    !P. (?x. P x) ==> (?x. P x /\ (!y. MEASURE m y x \/ R y x ==> ~P y)) [5]
    proof
      let P be A->bool;
      (?x. P x) ==> (?x. P x /\ (!y. MEASURE m y x \/ R y x ==> ~P y)) [6]
      proof
        assume ?x. P x [7];
        !a.
            (!y. m y < m a ==> ~P y)
            ==> P a
            ==> (?x. P x /\ (!y. m y < m x \/ R y x ==> ~P y)) [8]
        proof
          let a be A;
          assume !y. m y < m a ==> ~P y [9];
          assume P a [10];
          (?y. R y a /\ P y)
          ==> (?x. P x /\ (!y. m y < m x \/ R y x ==> ~P y)) [11]
          proof
            assume ?y. R y a /\ P y [12];
            ?x. TC R x a /\ P x [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [TC_INC]),4,3,7,10,9,12;
            !b.
                (TC R b a /\ P b) /\ (!y. R y b ==> ~(TC R y a /\ P y))
                ==> P b /\ (!y. m y < m b \/ R y b ==> ~P y) [14]
            proof
              let b be A;
              (!y. R y b ==> ~(TC R y a /\ P y))
              ==> P b
              ==> TC R b a
              ==> P b /\ (!y. m y < m b \/ R y b ==> ~P y) [15]
              proof
                assume !y. R y b ==> ~(TC R y a /\ P y) [16];
                assume P b [17];
                assume TC R b a [18];
                (!x y. R x y ==> m x <= m y) /\
                (!x y z. m x <= m y /\ m y <= m z ==> m x <= m z) [19]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_TRANS]),4,3,7,10,9,12,17,16;
                !b a. TC R b a ==> m b <= m a [20]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TC_INDUCT),4,3,7,10,9,12,17,16,19;
                TC R b a ==> m b <= m a [21] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY SPEC_TAC
  [((parse_term "a:A"), (parse_term "a:A"));
  ((parse_term "b:A"), (parse_term "b:A"))]),4,3,7,10,9,12,17,16,20;
                m b <= m a [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "TC R b (a:A)")),4,3,7,10,9,12,18,17,16,21;
                !y. m y < m b \/ R y b ==> ~P y [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "(m:A->num)(b) <= m(a)")
  (fun th -> ASM_MESON_TAC [th; TC_INC; TC_TRANS; LTE_TRANS])),4,3,7,10,9,12,18,17,16,22;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,10,9,12,18,17,16,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,7,10,9,12,15;
            !x.
                (TC R x a /\ P x) /\ (!y. R y x ==> ~(TC R y a /\ P y))
                ==> P x /\ (!y. m y < m x \/ R y x ==> ~P y) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "b:A")),4,3,7,10,9,12,14;
            (?x.
                 (TC R x a /\ P x) /\
                 (!y. R y x ==> ~(TC R y a /\ P y)))
            ==> (?x. P x /\ (!y. m y < m x \/ R y x ==> ~P y)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,7,10,9,12,24;
            ((?x. TC R x a /\ P x)
             ==> (?x.
                      (TC R x a /\ P x) /\
                      (!y. R y x ==> ~(TC R y a /\ P y))))
            ==> (?x. P x /\ (!y. m y < m x \/ R y x ==> ~P y)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,7,10,9,12,13,25;
            ((?x. (\y. TC R y a /\ P y) x)
             ==> (?x.
                      (\y. TC R y a /\ P y) x /\
                      (!y. R y x ==> ~(\y. TC R y a /\ P y) y)))
            ==> (?x. P x /\ (!y. m y < m x \/ R y x ==> ~P y)) [27]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),4,3,7,10,9,12,26;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "\\y. TC (R:A->A->bool) y a /\\ P y")))
     (GEN_REWRITE_RULE I [WF]))),4,3,7,10,9,12,27;
          ~(?y. R y a /\ P y)
          ==> (?x. P x /\ (!y. m y < m x \/ R y x ==> ~P y)) [28]
          proof
            assume ~(?y. R y a /\ P y) [29];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,10,9,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?y. (R:A->A->bool) y a /\\ P y")),4,3,7,10,9,11,28;
        (?x. P x /\ (!y. m y < m x ==> ~P y))
        ==> (?x. P x /\ (!y. m y < m x \/ R y x ==> ~P y)) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "a:A") STRIP_ASSUME_TAC)),4,3,7,8;
        ((?x. P x) ==> (?x. P x /\ (!y. m y < m x ==> ~P y)))
        ==> (?x. P x /\ (!y. m y < m x \/ R y x ==> ~P y)) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,30;
        (!P. (?x. P x) ==> (?x. P x /\ (!y. m y < m x ==> ~P y)))
        ==> (?x. P x /\ (!y. m y < m x \/ R y x ==> ~P y)) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "P:A->bool")))),4,3,7,31;
        WF (MEASURE m)
        ==> (?x. P x /\ (!y. MEASURE m y x \/ R y x ==> ~P y)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [WF; MEASURE]),4,3,7,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "m:A->num") WF_MEASURE)),4,3,7,33;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [WF]),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let WF_PROJ_EQ = Miz3_inline.prove
 (`(!x. P x ==> WF(R x))
   ==> WF(\(x',y') (x:A,y:B). P(x) /\ (x' = x) /\ R x y' y)`,
  ("@binding:Logic/unif.ml:177:4:WF_PROJ_EQ:0", {miz|parameter P be A->bool;
parameter R be A->B->B->bool;
(!x. P x ==> WF (R x))
==> WF (\(x',y') (x,y). P x /\ x' = x /\ R x y' y) [1]
proof
  assume !x. P x ==> WF (R x) [2];
  !s.
      (!n.
           (\(x',y') (x,y). P x /\ x' = x /\ R x y' y) (s (SUC n))
           (s n))
      ==> F [3]
  proof
    let s be num->A#B;
    assume !n.
               (\(x',y') (x,y). P x /\ x' = x /\ R x y' y) (s (SUC n))
               (s n) [4];
    !n. R (FST (s 0)) ((SND o s) (SUC n)) ((SND o s) n) [5]
    proof
      let n be num;
      FST (s 0) = FST (s 0) [6]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),4;
      !n. FST (s 0) = FST (s n) ==> FST (s 0) = FST (s (SUC n)) [7]
      proof
        let n be num;
        assume FST (s 0) = FST (s n) [8];
        P (FST (s n)) /\
        FST (s (SUC n)) = FST (s n) /\
        R (FST (s n)) (SND (s (SUC n))) (SND (s n))
        ==> FST (FST (s n),SND (s n)) =
            FST (FST (s (SUC n)),SND (s (SUC n))) [9]
          by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [FST; SND]),8;
        (\(x',y') (x,y). P x /\ x' = x /\ R x y' y)
        (FST (s (SUC n)),SND (s (SUC n)))
        (FST (s n),SND (s n))
        ==> FST (FST (s n),SND (s n)) =
            FST (FST (s (SUC n)),SND (s (SUC n))) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV)),8,9;
        (\(x',y') (x,y). P x /\ x' = x /\ R x y' y) (s (SUC n))
        (FST (s n),SND (s n))
        ==> FST (FST (s n),SND (s n)) = FST (s (SUC n)) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (SUBST1_TAC (SYM (ISPEC (parse_term "(s:num->A#B) (SUC n)") PAIR))),8,10;
        (\(x',y') (x,y). P x /\ x' = x /\ R x y' y) (s (SUC n)) (s n)
        ==> FST (s n) = FST (s (SUC n)) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (SUBST1_TAC (SYM (ISPEC (parse_term "(s:num->A#B) n") PAIR))),8,11;
        FST (s n) = FST (s (SUC n)) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n:num")))),4,8,12;
        FST (s 0) = FST (s n) /\ FST (s n) = FST (s (SUC n)) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,8,13;
        ?y. FST (s 0) = y /\ y = FST (s (SUC n)) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "FST((s:num->A#B) n)")),4,8,14;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),4,8,15;
      !n. FST (s 0) = FST (s n) [16]
        by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,6,7;
      FST (s 0) = FST (s n) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),4,16;
      P (FST (s n)) /\
      FST (s (SUC n)) = FST (s n) /\
      R (FST (s n)) (SND (s (SUC n))) (SND (s n))
      ==> R (FST (FST (s n),SND (s n)))
          (SND (FST (s (SUC n)),SND (s (SUC n))))
          (SND (FST (s n),SND (s n))) [18] from SIMP_TAC [FST; SND];
      (\(x',y') (x,y). P x /\ x' = x /\ R x y' y)
      (FST (s (SUC n)),SND (s (SUC n)))
      (FST (s n),SND (s n))
      ==> R (FST (FST (s n),SND (s n)))
          (SND (FST (s (SUC n)),SND (s (SUC n))))
          (SND (FST (s n),SND (s n))) [19]
        by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV)),18;
      (\(x',y') (x,y). P x /\ x' = x /\ R x y' y) (s (SUC n))
      (FST (s n),SND (s n))
      ==> R (FST (FST (s n),SND (s n))) (SND (s (SUC n)))
          (SND (FST (s n),SND (s n))) [20]
        by MIZ3_HOL_BRANCHES [] 1 (SUBST1_TAC (SYM (ISPEC (parse_term "(s:num->A#B) (SUC n)") PAIR))),19;
      (\(x',y') (x,y). P x /\ x' = x /\ R x y' y) (s (SUC n)) (s n)
      ==> R (FST (s n)) (SND (s (SUC n))) (SND (s n)) [21]
        by MIZ3_HOL_BRANCHES [] 1 (SUBST1_TAC (SYM (ISPEC (parse_term "(s:num->A#B) n") PAIR))),20;
      R (FST (s n)) (SND (s (SUC n))) (SND (s n)) [22]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n:num")))),4,21;
      R (FST (s 0)) (SND (s (SUC n))) (SND (s n)) [23]
        by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "FST((s:num->A#B) 0) = FST(s n)") SUBST1_TAC),4,17,22;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [o_THM]),4,23;
    ?s'. !n. R (FST (s 0)) (s' (SUC n)) (s' n) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "SND o (s:num->A#B)")),4,5;
    ~WF (R (FST (s 0))) [25]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [WF_DCHAIN]),4,24;
    P (FST (s 0)) /\
    FST (s (SUC 0)) = FST (s 0) /\
    R (FST (s 0)) (SND (s (SUC 0))) (SND (s 0))
    ==> (P (FST (FST (s 0),SND (s 0))) ==> WF (R (FST (FST (s 0),SND (s 0)))))
    ==> F [26]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [CONJUNCT1 th])),4,25;
    (\(x',y') (x,y). P x /\ x' = x /\ R x y' y) (FST (s (SUC 0)),SND (s (SUC 0)))
    (FST (s 0),SND (s 0))
    ==> (P (FST (FST (s 0),SND (s 0))) ==> WF (R (FST (FST (s 0),SND (s 0)))))
    ==> F [27]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV)),4,26;
    (\(x',y') (x,y). P x /\ x' = x /\ R x y' y) (s (SUC 0)) (FST (s 0),SND (s 0))
    ==> (P (FST (FST (s 0),SND (s 0))) ==> WF (R (FST (FST (s 0),SND (s 0)))))
    ==> F [28]
      by MIZ3_HOL_BRANCHES [""] 1 (SUBST1_TAC (SYM (ISPEC (parse_term "(s:num->A#B) (SUC 0)") PAIR))),4,27;
    (\(x',y') (x,y). P x /\ x' = x /\ R x y' y) (s (SUC 0)) (s 0)
    ==> (P (FST (s 0)) ==> WF (R (FST (s 0))))
    ==> F [29]
      by MIZ3_HOL_BRANCHES [""] 1 (SUBST1_TAC (SYM (ISPEC (parse_term "(s:num->A#B) 0") PAIR))),4,28;
    (P (FST (s 0)) ==> WF (R (FST (s 0)))) ==> F [30]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "0")))),4,29;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "FST((s:num->A#B) 0)")))),2,4,30;
  ~(?s.
        !n.
            (\(x',y') (x,y). P x /\ x' = x /\ R x y' y) (s (SUC n))
            (s n)) [31]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "s:num->A#B"))),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [WF_DCHAIN]),2,31;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of loop-freeness.                                              *)
(* ------------------------------------------------------------------------- *)

let OCC = new_definition
  `OCC env (x:num) y <=> ?t. MEM (x,t) env /\ y IN FVT(t)`;;

let LOOPFREE = new_definition
  `LOOPFREE env <=> !z. ~(TC (OCC env) z z)`;;

(* ------------------------------------------------------------------------- *)
(* Main preservation theorem.                                                *)
(* ------------------------------------------------------------------------- *)

let LOOP_BREAK = Miz3_inline.prove
 (`!env x t u v.
        TC(OCC (CONS (x,t) env)) u v /\ ~(TC(OCC env) u v)
        ==> ?y. RTC(OCC env) u x /\ y IN FVT(t) /\ RTC(OCC env) y v`,
  ("@binding:Logic/unif.ml:215:4:LOOP_BREAK:0", {miz|!env x t u v.
    TC (OCC (CONS (x,t) env)) u v /\ ~TC (OCC env) u v
    ==> (?y. RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y v) [1]
proof
  let env be (num#term)list;
  !x t u v.
      TC (OCC (CONS (x,t) env)) u v /\ ~TC (OCC env) u v
      ==> (?y. RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y v) [2]
  proof
    let x be num;
    !t u v.
    TC (OCC (CONS (x,t) env)) u v /\ ~TC (OCC env) u v
    ==> (?y. RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y v) [3]
    proof
      let t be term;
      !u v.
          ~TC (OCC env) u v
          ==> OCC (CONS (x,t) env) u v
          ==> (?y.
                   RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y v) [4]
      proof
        let u v be num;
        assume ~TC (OCC env) u v [5];
        assume OCC (CONS (x,t) env) u v [6];
        !s.
            v IN FVT s
            ==> s = t
            ==> u = x
            ==> (?y.
                     RTC (OCC env) u x /\
                     y IN FVT t /\
                     RTC (OCC env) y v) [7]
        proof
          let s be term;
          assume v IN FVT s [8];
          assume s = t [9];
          assume u = x [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [RTC_CASES]),5,10,9,8;
        !s.
            v IN FVT s
            ==> MEM (u,s) env
            ==> (?y.
                     RTC (OCC env) u x /\
                     y IN FVT t /\
                     RTC (OCC env) y v) [11]
        proof
          let s be term;
          assume v IN FVT s [12];
          assume MEM (u,s) env [13];
          ~((?t. MEM (u,t) env /\ v IN FVT t) \/
            (?y. TC (OCC env) u y /\ (?t. MEM (y,t) env /\ v IN FVT t)))
          ==> (?y.
                   RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y v) [14]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),13,12;
          ~(OCC env u v \/ (?y. TC (OCC env) u y /\ OCC env y v))
          ==> (?y.
                   RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y v) [15]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [OCC]),13,12,14;
          ~TC (OCC env) u v
          ==> (?y.
                   RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y v) [16]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [TC_CASES_L]),13,12,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~TC (OCC env) u v")),5,13,12,16;
        (?t'. (u = x /\ t' = t \/ MEM (u,t') env) /\ v IN FVT t')
        ==> (?y. RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y v) [17]
          by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:term") STRIP_ASSUME_TAC)),5,7,11;
        OCC (CONS (x,t) env) u v
        ==> (?y. RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y v) [18]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [OCC; MEM; PAIR_EQ]),5,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "OCC (CONS (x,t) env) u v")),6,5,18;
      !v u z.
          ~TC (OCC env) u z
          ==> OCC (CONS (x,t) env) v z
          ==> (~TC (OCC env) u v
               ==> (?y.
                        RTC (OCC env) u x /\
                        y IN FVT t /\
                        RTC (OCC env) y v))
          ==> (?y.
                   RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y z) [19]
      proof
        let v u z be num;
        assume ~TC (OCC env) u z [20];
        assume OCC (CONS (x,t) env) v z [21];
        assume ~TC (OCC env) u v
               ==> (?y.
                        RTC (OCC env) u x /\
                        y IN FVT t /\
                        RTC (OCC env) y v) [22];
        TC (OCC env) u v
        ==> (?y. RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y z) [23]
        proof
          assume TC (OCC env) u v [24];
          !s.
              z IN FVT s
              ==> s = t
              ==> v = x
              ==> (?y.
                       RTC (OCC env) u x /\
                       y IN FVT t /\
                       RTC (OCC env) y z) [25]
          proof
            let s be term;
            assume z IN FVT s [26];
            assume s = t [27];
            assume v = x [28];
            ?y.
                (TC (OCC env) u x \/ x = u) /\
                y IN FVT t /\
                (TC (OCC env) y z \/ z = y) [29]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),22,20,24,28,27,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RTC; RC_CASES]),22,20,24,28,27,26,29;
          !s.
              z IN FVT s
              ==> MEM (v,s) env
              ==> (?y.
                       RTC (OCC env) u x /\
                       y IN FVT t /\
                       RTC (OCC env) y z) [30]
          proof
            let s be term;
            assume z IN FVT s [31];
            assume MEM (v,s) env [32];
            ?y. TC (OCC env) u y /\ (?t. MEM (y,t) env /\ z IN FVT t) [33]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),22,24,32,31;
            ?y. TC (OCC env) u y /\ OCC env y z [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [OCC]),22,24,32,31,33;
            OCC env u z \/ (?y. TC (OCC env) u y /\ OCC env y z) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),22,24,32,31,34;
            TC (OCC env) u z [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TC_CASES_L]),22,24,32,31,35;
            ~TC (OCC env) u z
            ==> (?y.
                     RTC (OCC env) u x /\
                     y IN FVT t /\
                     RTC (OCC env) y z) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a ==> ~a ==> b"))),22,24,32,31,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~TC (OCC env) u z")),22,20,24,32,31,37;
          (?t'. (v = x /\ t' = t \/ MEM (v,t') env) /\ z IN FVT t')
          ==> (?y.
                   RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y z) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:term") STRIP_ASSUME_TAC)),22,20,24,25,30;
          OCC (CONS (x,t) env) v z
          ==> (?y.
                   RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y z) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [OCC; MEM; PAIR_EQ]),22,20,24,38;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "OCC (CONS (x,t) env) v z")),22,21,20,24,39;
        ~TC (OCC env) u v
        ==> (?y. RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y z) [40]
        proof
          assume ~TC (OCC env) u v [41];
          !y.
              RTC (OCC env) y v
              ==> y IN FVT t
              ==> RTC (OCC env) u x
              ==> (?y.
                       RTC (OCC env) u x /\
                       y IN FVT t /\
                       RTC (OCC env) y z) [42]
          proof
            let y be num;
            assume RTC (OCC env) y v [43];
            assume y IN FVT t [44];
            assume RTC (OCC env) u x [45];
            !s.
                z IN FVT s
                ==> s = t
                ==> v = x
                ==> (?y. y IN FVT t /\ RTC (OCC env) y z) [46]
            proof
              let s be term;
              assume z IN FVT s [47];
              assume s = t [48];
              assume v = x [49];
              ?y. y IN FVT t /\ (TC (OCC env) y z \/ z = y) [50]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),20,41,45,44,43,49,48,47;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RTC; RC_CASES]),20,41,45,44,43,49,48,47,50;
            !s.
                z IN FVT s
                ==> MEM (v,s) env
                ==> (?y. y IN FVT t /\ RTC (OCC env) y z) [51]
            proof
              let s be term;
              assume z IN FVT s [52];
              assume MEM (v,s) env [53];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RTC_CASES_L; OCC]),20,41,45,44,43,53,52;
            (?t'. (v = x /\ t' = t \/ MEM (v,t') env) /\ z IN FVT t')
            ==> (?y. y IN FVT t /\ RTC (OCC env) y z) [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:term") STRIP_ASSUME_TAC)),20,41,45,44,43,46,51;
            OCC (CONS (x,t) env) v z
            ==> (?y. y IN FVT t /\ RTC (OCC env) y z) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [OCC; MEM; PAIR_EQ]),20,41,45,44,43,54;
            ?y. y IN FVT t /\ RTC (OCC env) y z [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "OCC (CONS (x,t) env) v z")),21,20,41,45,44,43,55;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),21,20,41,45,44,43,56;
          (?y. RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y v)
          ==> (?y.
                   RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y z) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "y:num") STRIP_ASSUME_TAC)),21,20,41,42;
          (~TC (OCC env) u v
           ==> (?y.
                    RTC (OCC env) u x /\
                    y IN FVT t /\
                    RTC (OCC env) y v))
          ==> (?y.
                   RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y z) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),21,20,41,57;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_imp)) concl)),22,21,20,41,58;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "TC (OCC env) u v")),22,21,20,23,40;
      (!u v.
           OCC (CONS (x,t) env) u v
           ==> ~TC (OCC env) u v
           ==> (?y.
                    RTC (OCC env) u x /\
                    y IN FVT t /\
                    RTC (OCC env) y v)) /\
      (!u v z.
           (~TC (OCC env) u v
            ==> (?y.
                     RTC (OCC env) u x /\
                     y IN FVT t /\
                     RTC (OCC env) y v)) /\
           OCC (CONS (x,t) env) v z
           ==> ~TC (OCC env) u z
           ==> (?y.
                    RTC (OCC env) u x /\
                    y IN FVT t /\
                    RTC (OCC env) y z)) [59]
        by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),4,19;
      !u v.
          TC (OCC (CONS (x,t) env)) u v
          ==> ~TC (OCC env) u v
          ==> (?y.
                   RTC (OCC env) u x /\ y IN FVT t /\ RTC (OCC env) y v) [60]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC TC_INDUCT_L),59;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "a /\\ ~b ==> c <=> a ==> ~b ==> c")]),60;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let LOOPFREE_PRESERVE = Miz3_inline.prove
 (`LOOPFREE env /\ ~(?y. y IN FVT(t) /\ RTC (OCC env) y x)
   ==> LOOPFREE (CONS (x,t) env)`,
  ("@binding:Logic/unif.ml:247:4:LOOPFREE_PRESERVE:0", {miz|parameter x be num;
parameter t be term;
parameter env be (num#term)list;
LOOPFREE env /\ ~(exists y. y IN FVT t /\ RTC (OCC env) y x)
==> LOOPFREE (CONS (x,t) env) by MESON_TAC [LOOPFREE; RTC_CASES; LOOP_BREAK];
|miz}));;

let LOOPFREE_PRESERVE_EQ = Miz3_inline.prove
 (`LOOPFREE env
   ==> (LOOPFREE (CONS (x,t) env) = ~(?y. y IN FVT(t) /\ RTC (OCC env) y x))`,
  ("@binding:Logic/unif.ml:252:4:LOOPFREE_PRESERVE_EQ:0", {miz|parameter t be term;
parameter env be (num#term)list;
parameter x be num;
LOOPFREE env
==> (LOOPFREE (CONS (x,t) env) <=>
     ~(exists y. y IN FVT t /\ RTC (OCC env) y x))
proof
  now [sufficient3]
    let y be num;
    assume y IN FVT t [hyp];
    assume RTC (OCC env) y x [hyp2];
    thus ~LOOPFREE (CONS (x,t) env)
    proof
      (exists t'. (t' = t \/ MEM (x,t') env) /\ y IN FVT t') /\
      RTC (OCC (CONS (x,t) env)) y x [sufficient9]
      proof
        thus exists t'. (t' = t \/ MEM (x,t') env) /\ y IN FVT t'
        proof
          take t;
        qed by ASM_REWRITE_TAC [], hyp;
        thus RTC (OCC (CONS (x,t) env)) y x
        proof
          forall x' y. OCC env x' y ==> OCC (CONS (x,t) env) x' y [sufficient11] by (SIMP_TAC [OCC; MEM; PAIR_EQ] THEN MESON_TAC []), hyp;
          RTC (OCC env) y x ==> RTC (OCC (CONS (x,t) env)) y x [sufficient10] by MATCH_MP_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM] RTC_MONO), sufficient11;
        qed by MATCH_MP_TAC, sufficient10, hyp2;
      end;
      OCC (CONS (x,t) env) x y /\ RTC (OCC (CONS (x,t) env)) y x [sufficient8] by REWRITE_TAC [OCC; MEM; PAIR_EQ], sufficient9;
      exists y. OCC (CONS (x,t) env) x y /\ RTC (OCC (CONS (x,t) env)) y x [sufficient7] by EXISTS_TAC `y:num`, hyp, hyp2, sufficient8;
      TC (OCC (CONS (x,t) env)) x x [sufficient6] by ONCE_REWRITE_TAC [TC_RTC_CASES_R], sufficient7;
      ~TC (OCC (CONS (x,t) env)) x x ==> false [sufficient5] by REWRITE_TAC [], sufficient6;
      ~(forall z. ~TC (OCC (CONS (x,t) env)) z z) [sufficient4] by DISCH_THEN ((o) MP_TAC (SPEC `x:num`)), hyp, hyp2, sufficient5;
    qed by REWRITE_TAC [LOOPFREE], sufficient4;
  end;
  (exists y. y IN FVT t /\ RTC (OCC env) y x)
  ==> ~LOOPFREE (CONS (x,t) env) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `y:num` STRIP_ASSUME_TAC), sufficient3;
  (LOOPFREE env /\ ~(exists y. y IN FVT t /\ RTC (OCC env) y x)
   ==> LOOPFREE (CONS (x,t) env)) /\
  ((exists y. y IN FVT t /\ RTC (OCC env) y x)
   ==> ~LOOPFREE (CONS (x,t) env)) [sufficient] by REWRITE_TAC [LOOPFREE_PRESERVE], sufficient2;
qed by MATCH_MP_TAC
  (TAUT `(a /\ ~c ==> b) /\ (c ==> ~b) ==> (a ==> (b <=> ~c))`), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* If existing env is loopfree, a naive algorithm works.                     *)
(* ------------------------------------------------------------------------- *)

let LOOPFREE_WF = Miz3_inline.prove
 (`!env. LOOPFREE env ==> WF(\x y. OCC env y x)`,
  ("@binding:Logic/unif.ml:270:4:LOOPFREE_WF:0", {miz|forall env. LOOPFREE env ==> WF (\x y. OCC env y x)
proof
  forall env. (forall z. ~TC (OCC env) z z) ==> WF (\x y. OCC env y x) [sufficient]
  proof
    let env be (num#term)list;
    assume forall z. ~TC (OCC env) z z [hyp];
    exists s.
        FINITE s /\
        (forall x. ~TC (\x y. OCC env y x) x x) /\
        (forall x y. (\x y. OCC env y x) x y ==> y IN s) [sufficient2]
    proof
      take set_of_list (MAP FST env);
      forall x y.
          (exists t. MEM (y,t) ([] :(num#term)list) /\ x IN FVT t)
          ==> y IN set_of_list (MAP FST ([] :(num#term)list)) [base] by REWRITE_TAC [MAP; set_of_list; MEM; IN_INSERT];
      now [step]
        let h be num#term;
        let t be (num#term)list;
        assume forall x y.
            (exists t'. MEM (y,t') t /\ x IN FVT t')
            ==> y IN set_of_list (MAP FST t) [hyp2];
        thus forall x y.
            (exists t'. MEM (y,t') (CONS h t) /\ x IN FVT t')
            ==> y IN set_of_list (MAP FST (CONS h t)) by (REWRITE_TAC [MAP; set_of_list; MEM; IN_INSERT] THEN ASM_MESON_TAC [FST]), hyp, hyp2;
      end;
      forall env x y.
          (exists t.
               (MEM :num#term->(num#term)list->bool) (y,t) env /\ x IN FVT t)
          ==> y IN set_of_list (MAP FST env) [sufficient7] by LIST_INDUCT_TAC, base, step;
      forall x y.
          (exists t. MEM (y,t) env /\ x IN FVT t)
          ==> y IN set_of_list (MAP FST env) [sufficient6] by SPEC_TAC
        (`env:(num#term)list`, `env:(num#term)list`), hyp, sufficient7;
      (forall x. ~TC (OCC env) x x) /\
      (forall x y. OCC env y x ==> y IN set_of_list (MAP FST env)) [sufficient5] by ASM_REWRITE_TAC [OCC], hyp, sufficient6;
      (forall x. ~TC (\y x. OCC env y x) x x) /\
      (forall x y. OCC env y x ==> y IN set_of_list (MAP FST env)) [sufficient4] by CONV_TAC (DEPTH_CONV ETA_CONV), hyp, sufficient5;
      (forall x. ~TC (\x y. OCC env y x) x x) /\
      (forall x y. OCC env y x ==> y IN set_of_list (MAP FST env)) [sufficient3] by ONCE_REWRITE_TAC [TC_REV], sufficient4;
    qed by ASM_REWRITE_TAC [FINITE_SET_OF_LIST], hyp, sufficient3;
  qed by MATCH_MP_TAC WF_FINITE_LEMMA, sufficient2;
qed by REWRITE_TAC [LOOPFREE], sufficient;
|miz}));;

let LOOPFREE_WF_TERM = Miz3_inline.prove
 (`!env. LOOPFREE(env) ==> WF(\s t. ?y. y IN FVT(t) /\ MEM (y,s) env)`,
  ("@binding:Logic/unif.ml:282:4:LOOPFREE_WF_TERM:0", {miz|forall env.
    LOOPFREE env ==> WF (\s t. exists y. y IN FVT t /\ MEM (y,s) env)
proof
  let env be (num#term)list;
  assume LOOPFREE env [hyp];
  WF (\x y. OCC env y x) [fact] by MATCH_MP LOOPFREE_WF, hyp;
  (exists s y. forall n. y n IN FVT (s n) /\ MEM (y n,s (SUC n)) env)
  ==> (exists s t. forall n. MEM (s n,t n) env /\ s (SUC n) IN FVT (t n)) [sufficient2]
  proof
    assume exists s y. forall n. y n IN FVT (s n) /\ MEM (y n,s (SUC n)) env [given];
    consider s x such that forall n. x n IN FVT (s n) /\ MEM (x n,s (SUC n)) env [given_fact] by MESON_TAC, given;
  qed by (MAP_EVERY EXISTS_TAC
    [`x:num->num`; `\n. s(SUC n):term`] THEN ASM_REWRITE_TAC []), hyp, given_fact;
  WF (\x y. OCC env y x)
  ==> WF (\s t. exists y. y IN FVT t /\ MEM (y,s) env) [sufficient] by REWRITE_TAC
    [WF_DCHAIN; OCC; TAUT `~a ==> ~b <=> b ==> a`; SKOLEM_THM], sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* This would be so much nicer with TFL...                                   *)
(* ------------------------------------------------------------------------- *)

let LOOPCHECK_EXISTS = Miz3_inline.prove
 (`!env x.
     LOOPFREE(env)
     ==> ?loopcheck. !t.
               loopcheck t <=>
                  ?y. y IN FVT(t) /\
                            ((y = x) \/ ?s. MEM (y,s) env /\ loopcheck s)`,
  ("@binding:Logic/unif.ml:296:4:LOOPCHECK_EXISTS:0", {miz|!env x. (LOOPFREE env
==> (exists loopcheck.
         forall t.
             loopcheck t <=>
             (exists y.
                  y IN FVT t /\
                  (y = x \/ (exists s. MEM (y,s) env /\ loopcheck s)))))
proof
  let env be (num#term)list;
  let x be num;
  assume LOOPFREE env [hyp];
  forall loopcheck g t.
      (forall z.
           (\s t. exists y. y IN FVT t /\ MEM (y,s) env) z t
           ==> (loopcheck z <=> g z))
      ==> ((exists y.
                y IN FVT t /\
                (y = x \/ (exists s. MEM (y,s) env /\ loopcheck s))) <=>
           (exists y.
                y IN FVT t /\ (y = x \/ (exists s. MEM (y,s) env /\ g s)))) [sufficient] by (REWRITE_TAC [] THEN MESON_TAC []), hyp;
qed by FIRST_ASSUM
  ((o) ((o) MATCH_MP_TAC (MATCH_MP WF_REC)) (MATCH_MP LOOPFREE_WF_TERM)), hyp, sufficient;
|miz}));;

let loopcheck_raw =
  new_specification ["loopcheck"]
   (REWRITE_RULE[SKOLEM_THM; RIGHT_IMP_EXISTS_THM] LOOPCHECK_EXISTS);;

let loopcheck = Miz3_inline.prove
 (`!env x.
        LOOPFREE(env)
        ==> (!x y. loopcheck env x (V y) <=>
                   (y = x) \/ ?s. MEM (y,s) env /\ loopcheck env x s) /\
            (!f args. loopcheck env x (Fn f args) <=>
                   EX (loopcheck env x) args)`,
  ("@binding:Logic/unif.ml:311:4:loopcheck:0", {miz|!env x. (LOOPFREE env
==> (forall x y.
         loopcheck env x (V y) <=>
         y = x \/ (exists s. MEM (y,s) env /\ loopcheck env x s)) /\
    (forall f args.
         loopcheck env x (Fn f args) <=> EX (loopcheck env x) args))
proof
  now [first]
    let y x be num;
    let env be (num#term)list;
    assume LOOPFREE env [hyp];
    thus loopcheck env x (V y) <=>
    y = x \/ (exists s. MEM (y,s) env /\ loopcheck env x s)
    proof
      (exists y'.
           y' IN FVT (V y) /\
           (y' = x \/ (exists s. MEM (y',s) env /\ loopcheck env x s))) <=>
      y = x \/ (exists s. MEM (y,s) env /\ loopcheck env x s) [sufficient] by REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; UNWIND_THM2; IN_LIST_UNION];
    qed by FIRST_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [MATCH_MP loopcheck_raw th]), hyp, sufficient;
  end;
  now [second]
    let f x be num;
    let env be (num#term)list;
    let args be (term)list;
    assume LOOPFREE env [hyp2];
    thus loopcheck env x (Fn f args) <=> EX (loopcheck env x) args
    proof
      EX (\s. loopcheck env x s) args <=> EX (loopcheck env x) args [sufficient5] by (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV) THEN REFL_TAC), hyp2;
      EX
      (\s.
           exists y.
               y IN FVT s /\
               (y = x \/ (exists s. MEM (y,s) env /\ loopcheck env x s)))
      args <=>
      EX (loopcheck env x) args [sufficient4] by FIRST_ASSUM (fun th -> REWRITE_TAC [GSYM (MATCH_MP loopcheck_raw th)]), hyp2, sufficient5;
      (exists y.
           EX (\s. y IN s) (MAP FVT args) /\
           (y = x \/ (exists s. MEM (y,s) env /\ loopcheck env x s))) <=>
      EX (loopcheck env x) args [sufficient3] by REWRITE_TAC [LEFT_AND_EX_THM; EXISTS_EX; EX_MAP; o_THM], sufficient4;
      (exists y.
           y IN FVT (Fn f args) /\
           (y = x \/ (exists s. MEM (y,s) env /\ loopcheck env x s))) <=>
      EX (loopcheck env x) args [sufficient2] by REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; UNWIND_THM2; IN_LIST_UNION], sufficient3;
    qed by FIRST_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [MATCH_MP loopcheck_raw th]), hyp2, sufficient2;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Prove that it does indeed work.                                           *)
(* ------------------------------------------------------------------------- *)

let LOOPCHECK = Miz3_inline.prove
 (`!env x t. LOOPFREE(env)
             ==> (loopcheck env x t <=> ~LOOPFREE (CONS (x,t) env))`,
  ("@binding:Logic/unif.ml:329:4:LOOPCHECK:0", {miz|!env x t.
    LOOPFREE env ==> loopcheck env x t = ~LOOPFREE (CONS (x,t) env) [1]
proof
  !x t env.
      LOOPFREE env ==> loopcheck env x t = ~LOOPFREE (CONS (x,t) env) [2]
  proof
    let x be num;
    let t be term;
    let env be (num#term)list;
    assume LOOPFREE env [3];
    !t.
    (!y.
    (?y'. y' IN FVT t /\ MEM (y',y) env)
    ==> loopcheck env x y = (?y'. y' IN FVT y /\ RTC (OCC env) y' x))
    ==> loopcheck env x t = (?y. y IN FVT t /\ RTC (OCC env) y x) [4]
    proof
      let t be term;
      (!y.
           (?y'. y' IN FVT t /\ MEM (y',y) env)
           ==> loopcheck env x y =
               (?y'. y' IN FVT y /\ RTC (OCC env) y' x))
      ==> loopcheck env x t = (?y. y IN FVT t /\ RTC (OCC env) y x) [5]
      proof
        assume !y.
                   (?y'. y' IN FVT t /\ MEM (y',y) env)
                   ==> loopcheck env x y =
                       (?y'. y' IN FVT y /\ RTC (OCC env) y' x) [6];
        !y.
            (y IN FVT t /\
             (y = x \/ (?s. MEM (y,s) env /\ loopcheck env x s))) =
            (y IN FVT t /\ RTC (OCC env) y x) [7]
        proof
          let y be num;
          y IN FVT t
          ==> (y = x \/ (?s. MEM (y,s) env /\ loopcheck env x s)) =
              RTC (OCC env) y x [8]
          proof
            assume y IN FVT t [9];
            x = y
            ==> (y = x \/ (?s. MEM (y,s) env /\ loopcheck env x s)) =
                (y = x \/ (?y'. OCC env y y' /\ RTC (OCC env) y' x)) [10]
            proof
              assume x = y [11];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,9,11;
            ~(x = y)
            ==> (y = x \/ (?s. MEM (y,s) env /\ loopcheck env x s)) =
                (y = x \/ (?y'. OCC env y y' /\ RTC (OCC env) y' x)) [12]
            proof
              assume ~(x = y) [13];
              !s.
                  (MEM (y,s) env /\ loopcheck env x s) =
                  (?y'.
                       (MEM (y,s) env /\ y' IN FVT s) /\
                       RTC (OCC env) y' x) [14]
              proof
                let s be term;
                MEM (y,s) env
                ==> loopcheck env x s =
                    (?y'. y' IN FVT s /\ RTC (OCC env) y' x) [15]
                proof
                  assume MEM (y,s) env [16];
                  y IN FVT t /\ MEM (y,s) env [17]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,9,13,16;
                  ?y'. y' IN FVT t /\ MEM (y',s) env [18]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:num")),3,6,9,13,16,17;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,6,9,13,16,18;
                (MEM (y,s) env /\ loopcheck env x s) =
                (MEM (y,s) env /\
                 (?y'. y' IN FVT s /\ RTC (OCC env) y' x)) [19]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> (a /\\ b <=> a /\\ c)"))),3,6,9,13,15;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM]),3,6,9,13,19;
              (\s. MEM (y,s) env /\ loopcheck env x s) =
              (\t.
                   ?y'.
                       (MEM (y,t) env /\ y' IN FVT t) /\
                       RTC (OCC env) y' x) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABS_TAC),3,6,9,13,14;
              (?s. MEM (y,s) env /\ loopcheck env x s) =
              (?t y'.
                   (MEM (y,t) env /\ y' IN FVT t) /\ RTC (OCC env) y' x) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),3,6,9,13,20;
              (?s. MEM (y,s) env /\ loopcheck env x s) =
              (?y' t.
                   (MEM (y,t) env /\ y' IN FVT t) /\ RTC (OCC env) y' x) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),3,6,9,13,21;
              (?s. MEM (y,s) env /\ loopcheck env x s) =
              (?y'. OCC env y y' /\ RTC (OCC env) y' x) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [OCC; LEFT_AND_EXISTS_THM]),3,6,9,13,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,9,13,23;
            (y = x \/ (?s. MEM (y,s) env /\ loopcheck env x s)) =
            (y = x \/ (?y'. OCC env y y' /\ RTC (OCC env) y' x)) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:num = y")),3,6,9,10,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),3,6,9,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> (a /\\ b <=> a /\\ c)"))),3,6,8;
        (\y.
             y IN FVT t /\
             (y = x \/ (?s. MEM (y,s) env /\ loopcheck env x s))) =
        (\y. y IN FVT t /\ RTC (OCC env) y x) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ABS_TAC),3,6,7;
        (?y.
             y IN FVT t /\
             (y = x \/ (?s. MEM (y,s) env /\ loopcheck env x s))) =
        (?y. y IN FVT t /\ RTC (OCC env) y x) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),3,6,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM (fun th -> ONCE_REWRITE_TAC [MATCH_MP loopcheck_raw th])),3,6,26;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),3,5;
    (!P.
    (!x. (!y. (?y'. y' IN FVT x /\ MEM (y',y) env) ==> P y) ==> P x)
    ==> (!x. P x))
    ==> (!t. loopcheck env x t = (?y. y IN FVT t /\ RTC (OCC env) y x)) [27]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN MATCH_MP_TAC),3,4;
    WF (\s t. ?y. y IN FVT t /\ MEM (y,s) env)
    ==> (!t. loopcheck env x t = (?y. y IN FVT t /\ RTC (OCC env) y x)) [28]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [WF_IND]),3,27;
    !t. loopcheck env x t = (?y. y IN FVT t /\ RTC (OCC env) y x) [29]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP LOOPFREE_WF_TERM))),3,28;
    loopcheck env x t = (?y. y IN FVT t /\ RTC (OCC env) y x) [30]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "t:term"), (parse_term "t:term"))),3,29;
    loopcheck env x t = (?y. y IN FVT t /\ RTC (OCC env) y x) /\
    (?y. y IN FVT t /\ RTC (OCC env) y x) = ~LOOPFREE (CONS (x,t) env) [31]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [LOOPFREE_PRESERVE_EQ]),3,30;
    ?y. loopcheck env x t = y /\ y = ~LOOPFREE (CONS (x,t) env) [32]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "?y. y IN FVT t /\\ RTC (OCC env) y x")),3,31;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_TRANS),3,32;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Final transformation to solved form. More non-TFL hell.                   *)
(* ------------------------------------------------------------------------- *)

let rightsubst = new_definition
  `rightsubst (x,t) (y:num,s) =
     y,termsubst (\z. if z = x then t else V(z)) s`;;

let SOLVE_EXISTS = Miz3_inline.prove
 (`?SOLVE. !pr. SOLVE pr =
                  if SND pr = [] then FST pr
                  else SOLVE (CONS (HD(SND pr))
                                   (MAP (rightsubst (HD(SND pr))) (FST pr)),
                              MAP (rightsubst (HD(SND pr))) (TL(SND pr)))`,
  ("@binding:Logic/unif.ml:359:4:SOLVE_EXISTS:0", {miz|?SOLVE.
    !pr.
        SOLVE pr =
        (if SND pr = []
         then FST pr
         else SOLVE
              (CONS (HD (SND pr))
               (MAP (rightsubst (HD (SND pr))) (FST pr)),
               MAP (rightsubst (HD (SND pr))) (TL (SND pr)))) [1]
proof
  ?SOLVE.
      !pr.
          SOLVE pr =
          (if ~(SND pr = [])
           then SOLVE
                (CONS (HD (SND pr))
                 (MAP (rightsubst (HD (SND pr))) (FST pr)),
                 MAP (rightsubst (HD (SND pr))) (TL (SND pr)))
           else FST pr) [2] by REWRITE_TAC [WF_REC_TAIL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(if b then x else y) = (if ~b then y else x)\"),\n      (then_ (BOOL_CASES_TAC (parse_term \"b:bool\")) (REWRITE_TAC []))) in\nONCE_REWRITE_TAC [lemma]"),2;
|miz}));;

let SOLVEC_RAW = new_specification ["SOLVEC"] SOLVE_EXISTS;;

let SOLVE = new_definition
  `SOLVE sol uns = SOLVEC (sol,uns)`;;

let SOLVE = Miz3_inline.prove
 (`(!sol. SOLVE sol [] = sol) /\
   (!sol p oth. SOLVE sol (CONS p oth) =
                SOLVE (CONS p (MAP (rightsubst p) sol))
                      (MAP (rightsubst p) oth))`,
  ("@binding:Logic/unif.ml:375:4:SOLVE:0", {miz|(forall sol. SOLVE sol [] = sol) /\
(forall sol p oth.
     SOLVE sol (CONS p oth) =
     SOLVE (CONS p (MAP (rightsubst p) sol)) (MAP (rightsubst p) oth))
proof
  now [first]
    let sol be (num#term)list;
    thus SOLVEC (sol,[]) = sol by (GEN_REWRITE_TAC LAND_CONV [SOLVEC_RAW] THEN REWRITE_TAC [NOT_CONS_NIL; HD; TL]);
  end;
  now [second]
    let sol oth be (num#term)list;
    let p be num#term;
    thus SOLVEC (sol,CONS p oth) =
    SOLVEC (CONS p (MAP (rightsubst p) sol),MAP (rightsubst p) oth) by (GEN_REWRITE_TAC LAND_CONV [SOLVEC_RAW] THEN REWRITE_TAC [NOT_CONS_NIL; HD; TL]);
  end;
  (forall sol. SOLVEC (sol,[]) = sol) /\
  (forall sol p oth.
       SOLVEC (sol,CONS p oth) =
       SOLVEC (CONS p (MAP (rightsubst p) sol),MAP (rightsubst p) oth)) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [Miz3_import_facts.definition "SOLVE"], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Fact that the list gives no conflicting definitions.                      *)
(* ------------------------------------------------------------------------- *)

let CONFLICTFREE = new_definition
  `CONFLICTFREE l <=> !x. LENGTH (FILTER (\(y:num,s:term). y = x) l) <= 1`;;

(* ------------------------------------------------------------------------- *)
(* Solve step preserves loop-freeness.                                       *)
(* ------------------------------------------------------------------------- *)

let SOLVE_PRESERVES_LOOPFREE_LEMMA = Miz3_inline.prove
 (`!p oth x y.
        TC(OCC (MAP (rightsubst p) oth)) x y ==> TC(OCC (CONS p oth)) x y`,
  ("@binding:Logic/unif.ml:395:4:SOLVE_PRESERVES_LOOPFREE_LEMMA:0", {miz|!p oth x y.
    TC (OCC (MAP (rightsubst p) oth)) x y ==> TC (OCC (CONS p oth)) x y [1]
proof
  !x t oth x' y.
      TC (OCC (MAP (rightsubst (x,t)) oth)) x' y
      ==> TC (OCC (CONS (x,t) oth)) x' y [2]
  proof
    let x be num;
    let t be term;
    let oth be (num#term)list;
    !u v. OCC (MAP (rightsubst (x,t)) oth) u v ==> TC (OCC (CONS (x,t) oth)) u v [3]
    proof
      let u v be num;
      !y s p.
          (MEM (y,s) oth /\
           u = y /\
           p = termsubst (\z. if z = x then t else V z) s) /\
          v IN FVT p
          ==> TC (OCC (CONS (x,t) oth)) u v [4]
      proof
        let y be num;
        let s p be term;
        v IN FVT p
        ==> p = termsubst (\z. if z = x then t else V z) s
        ==> u = y
        ==> MEM (y,s) oth
        ==> TC (OCC (CONS (x,t) oth)) u v [5]
        proof
          assume v IN FVT p [6];
          assume p = termsubst (\z. if z = x then t else V z) s [7];
          assume u = y [8];
          assume MEM (y,s) oth [9];
          !z.
              z IN FVT s /\ v IN FVT (if z = x then t else V z)
              ==> TC (OCC (CONS (x,t) oth)) y v [10]
          proof
            let z be num;
            z = x
            ==> z IN FVT s /\ v IN FVT t
            ==> TC (OCC (CONS (x,t) oth)) y v [11]
            proof
              assume z = x [12];
              v IN FVT t
              ==> x IN FVT s
              ==> TC (OCC (CONS (x,t) oth)) y v [13]
              proof
                assume v IN FVT t [14];
                assume x IN FVT s [15];
                ?t'. MEM (y,t') (CONS (x,t) oth) /\ x IN FVT t' [16]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM]),9,8,7,12,15,14;
                OCC (CONS (x,t) oth) y x [17]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [OCC]),9,8,7,12,15,14,16;
                TC (OCC (CONS (x,t) oth)) y x [18]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TC_INC),9,8,7,12,15,14,17;
                ?t'. MEM (x,t') (CONS (x,t) oth) /\ v IN FVT t' [19]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM]),9,8,7,12,15,14;
                OCC (CONS (x,t) oth) x v [20]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [OCC]),9,8,7,12,15,14,19;
                TC (OCC (CONS (x,t) oth)) x v [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TC_INC),9,8,7,12,15,14,20;
                TC (OCC (CONS (x,t) oth)) y x /\
                TC (OCC (CONS (x,t) oth)) x v [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,12,15,14,18,21;
                ?y'.
                    TC (OCC (CONS (x,t) oth)) y y' /\
                    TC (OCC (CONS (x,t) oth)) y' v [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:num")),9,8,7,12,15,14,22;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TC_TRANS),9,8,7,12,15,14,23;
              x IN FVT s /\ v IN FVT t
              ==> TC (OCC (CONS (x,t) oth)) y v [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),9,8,7,12,13;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]),9,8,7,12,24;
            ~(z = x)
            ==> z IN FVT s /\ v IN FVT (V z)
            ==> TC (OCC (CONS (x,t) oth)) y v [25]
            proof
              assume ~(z = x) [26];
              z IN FVT s ==> TC (OCC (CONS (x,t) oth)) y z [27]
              proof
                assume z IN FVT s [28];
                ?t'. MEM (y,t') (CONS (x,t) oth) /\ z IN FVT t' [29]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM]),9,8,7,26,28;
                OCC (CONS (x,t) oth) y z [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [OCC]),9,8,7,26,28,29;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TC_INC),9,8,7,26,28,30;
              z IN FVT s /\ v = z ==> TC (OCC (CONS (x,t) oth)) y v [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)),9,8,7,26,27;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]),9,8,7,26,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),9,8,7,11,25;
          (?y. y IN FVT s /\ v IN FVT (if y = x then t else V y))
          ==> TC (OCC (CONS (x,t) oth)) y v [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:num") MP_TAC)),9,8,7,10;
          v IN
          {x' | ?y. y IN FVT s /\ x' IN FVT (if y = x then t else V y)}
          ==> TC (OCC (CONS (x,t) oth)) y v [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),9,8,7,32;
          v IN FVT p ==> TC (OCC (CONS (x,t) oth)) u v [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [TERMSUBST_FVT]),9,8,7,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "v IN FVT p")),9,8,7,6,34;
      qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
      !t' p1 p2.
          (MEM (p1,p2) oth /\
           u = p1 /\
           t' = termsubst (\z. if z = x then t else V z) p2) /\
          v IN FVT t'
          ==> TC (OCC (CONS (x,t) oth)) u v [35] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "p:term"; parse_term "y:num"; parse_term "s:term"]),4;
      (?t'.
           (?p1 p2.
                MEM (p1,p2) oth /\
                u = p1 /\
                t' = termsubst (\z. if z = x then t else V z) p2) /\
           v IN FVT t')
      ==> TC (OCC (CONS (x,t) oth)) u v [36]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM; LEFT_AND_EXISTS_THM]),35;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OCC; MEM_MAP; EXISTS_PAIR_THM; rightsubst; PAIR_EQ]),36;
    !x' y.
    OCC (MAP (rightsubst (x,t)) oth) x' y ==> TC (OCC (CONS (x,t) oth)) x' y [37]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "u:num"; parse_term "v:num"]),3;
    !x' y.
    TC (OCC (MAP (rightsubst (x,t)) oth)) x' y
    ==> TC (TC (OCC (CONS (x,t) oth))) x' y [38]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC TC_MONO),37;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC
  ((o) ((o) (funpow 2 BINDER_CONV) RAND_CONV) (funpow 2 RATOR_CONV))
  [GSYM TC_IDEMP]),38;
  !p1 p2 oth x y.
      TC (OCC (MAP (rightsubst (p1,p2)) oth)) x y
      ==> TC (OCC (CONS (p1,p2) oth)) x y [39]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:num"; parse_term "t:term"; parse_term "oth:(num#term)list"]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [FORALL_PAIR_THM]),39;
|miz}));;

let SOLVE_PRESERVES_LOOPFREE = Miz3_inline.prove
 (`!p oth. LOOPFREE(CONS p oth) ==> LOOPFREE(MAP (rightsubst p) oth)`,
  ("@binding:Logic/unif.ml:413:4:SOLVE_PRESERVES_LOOPFREE:0", {miz|!(p:num#term) (oth:(num#term)list).
    (LOOPFREE:(num#term)list->bool)
    ((CONS:num#term->(num#term)list->(num#term)list) (p:num#term)
    (oth:(num#term)list))
    ==> (LOOPFREE:(num#term)list->bool)
        ((MAP:(num#term->num#term)->(num#term)list->(num#term)list)
         ((rightsubst:num#term->num#term->num#term) (p:num#term))
        (oth:(num#term)list)) [1]
proof
  !(p:num#term) (oth:(num#term)list).
      (!(z:num).
           ~(TC:(num->num->bool)->num->num->bool)
            ((OCC:(num#term)list->num->num->bool)
            ((CONS:num#term->(num#term)list->(num#term)list)
             (p:num#term)
            (oth:(num#term)list)))
            (z:num)
            (z:num))
      ==> (!(z:num).
               ~(TC:(num->num->bool)->num->num->bool)
                ((OCC:(num#term)list->num->num->bool)
                ((MAP:(num#term->num#term)->(num#term)list->(num#term)list)
                 ((rightsubst:num#term->num#term->num#term)
                 (p:num#term))
                (oth:(num#term)list)))
                (z:num)
                (z:num)) [2]
    by MESON_TAC [SOLVE_PRESERVES_LOOPFREE_LEMMA];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LOOPFREE]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* ...and the absence of conflicts.                                          *)
(* ------------------------------------------------------------------------- *)

let SOLVE_PRESERVES_CONFLICTFREE_LEMMA = Miz3_inline.prove
 (`!p x. (\(y,s). y = x) o rightsubst p = (\(y,s). y = x)`,
  ("@binding:Logic/unif.ml:421:4:SOLVE_PRESERVES_CONFLICTFREE_LEMMA:0", {miz|forall p x. (\(y,s). y = x) o rightsubst p = (\(y,s). y = x) by REWRITE_TAC [FUN_EQ_THM; o_THM; FORALL_PAIR_THM; rightsubst];
|miz}));;

let SOLVE_PRESERVES_CONFLICTFREE = Miz3_inline.prove
 (`CONFLICTFREE(APPEND sol (CONS p oth))
   ==> CONFLICTFREE(APPEND (CONS p (MAP (rightsubst p) sol))
                           (MAP (rightsubst p) oth))`,
  ("@binding:Logic/unif.ml:426:4:SOLVE_PRESERVES_CONFLICTFREE:0", {miz|parameter sol oth be (num#term)list;
parameter p be num#term;
CONFLICTFREE (APPEND sol (CONS p oth))
==> CONFLICTFREE
    (APPEND (CONS p (MAP (rightsubst p) sol)) (MAP (rightsubst p) oth)) [1]
proof
  !x.
      LENGTH (FILTER (\(y,s). y = x) sol) +
      LENGTH
      (if (\(y,s). y = x) p
       then CONS p (FILTER (\(y,s). y = x) oth)
       else FILTER (\(y,s). y = x) oth) <=
      1
      ==> LENGTH
          (if (\(y,s). y = x) p
           then CONS p
                (MAP (rightsubst p)
                (FILTER ((\(y,s). y = x) o rightsubst p) sol))
           else MAP (rightsubst p)
                (FILTER ((\(y,s). y = x) o rightsubst p) sol)) +
          LENGTH (FILTER ((\(y,s). y = x) o rightsubst p) oth) <=
          1 [2]
  proof
    let x be num;
    (\(y,s). y = x) p
    ==> LENGTH (FILTER (\(y,s). y = x) sol) +
    LENGTH (CONS p (FILTER (\(y,s). y = x) oth)) <=
    1
    ==> LENGTH
    (if T
     then CONS p
    (MAP (rightsubst p) (FILTER ((\(y,s). y = x) o rightsubst p) sol))
     else MAP (rightsubst p) (FILTER ((\(y,s). y = x) o rightsubst p) sol)) +
    LENGTH (FILTER ((\(y,s). y = x) o rightsubst p) oth) <=
    1 [3]
    proof
      assume (\(y,s). y = x) p [4];
      LENGTH (FILTER (\(y,s). y = x) sol) +
      SUC (LENGTH (FILTER (\(y,s). y = x) oth)) <=
      1
      ==> SUC (LENGTH (FILTER (\(y,s). y = x) sol)) +
          LENGTH (FILTER (\(y,s). y = x) oth) <=
          1 [5] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),4;
      LENGTH (FILTER (\(y,s). y = x) sol) +
      SUC (LENGTH (FILTER (\(y,s). y = x) oth)) <=
      1
      ==> SUC (LENGTH (FILTER ((\(y,s). y = x) o rightsubst p) sol)) +
          LENGTH (FILTER ((\(y,s). y = x) o rightsubst p) oth) <=
          1 [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SOLVE_PRESERVES_CONFLICTFREE_LEMMA]),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LENGTH; LENGTH_MAP]),4,6;
    ~(\(y,s). y = x) p
    ==> LENGTH (FILTER (\(y,s). y = x) sol) + LENGTH (FILTER (\(y,s). y = x) oth) <=
    1
    ==> LENGTH
    (if F
     then CONS p
    (MAP (rightsubst p) (FILTER ((\(y,s). y = x) o rightsubst p) sol))
     else MAP (rightsubst p) (FILTER ((\(y,s). y = x) o rightsubst p) sol)) +
    LENGTH (FILTER ((\(y,s). y = x) o rightsubst p) oth) <=
    1 [7]
    proof
      assume ~(\(y,s). y = x) p [8];
      LENGTH (FILTER (\(y,s). y = x) sol) +
      LENGTH (FILTER (\(y,s). y = x) oth) <=
      1
      ==> LENGTH (FILTER ((\(y,s). y = x) o rightsubst p) sol) +
          LENGTH (FILTER ((\(y,s). y = x) o rightsubst p) oth) <=
          1 [9]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [SOLVE_PRESERVES_CONFLICTFREE_LEMMA]),8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LENGTH; LENGTH_MAP]),8,9;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,7;
  (!x.
       LENGTH (FILTER (\(y,s). y = x) sol) +
       LENGTH
       (if (\(y,s). y = x) p
        then CONS p (FILTER (\(y,s). y = x) oth)
        else FILTER (\(y,s). y = x) oth) <=
       1)
  ==> (!x.
           LENGTH
           (if (\(y,s). y = x) p
            then CONS p
                 (MAP (rightsubst p)
                 (FILTER ((\(y,s). y = x) o rightsubst p) sol))
            else MAP (rightsubst p)
                 (FILTER ((\(y,s). y = x) o rightsubst p) sol)) +
           LENGTH (FILTER ((\(y,s). y = x) o rightsubst p) oth) <=
           1) [10]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_FORALL),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [CONFLICTFREE;
  FILTER_APPEND;
  FILTER;
  LENGTH_APPEND;
  FILTER_MAP;
  LENGTH_MAP]),10;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* ...and preserves the invariant of removing free variables.                *)
(* ------------------------------------------------------------------------- *)

let SOLVE_PRESERVES_DEFREE = Miz3_inline.prove
 (`LOOPFREE(CONS p oth) /\
   (!x y s t. MEM (x,t) sol /\ MEM (y,s) (APPEND sol (CONS p oth))
              ==> ~(x IN FVT(s)))
   ==> (!x y s t. MEM (x,t) (CONS p (MAP (rightsubst p) sol)) /\
                  MEM (y,s) (APPEND (CONS p (MAP (rightsubst p) sol))
                                    (MAP (rightsubst p) oth))
                  ==> ~(x IN FVT(s)))`,
  ("@binding:Logic/unif.ml:440:4:SOLVE_PRESERVES_DEFREE:0", {miz|parameter sol oth be (num#term)list;
parameter p be num#term;
LOOPFREE (CONS p oth) /\
(!x y s t.
     MEM (x,t) sol /\ MEM (y,s) (APPEND sol (CONS p oth))
     ==> ~(x IN FVT s))
==> (!x y s t.
         MEM (x,t) (CONS p (MAP (rightsubst p) sol)) /\
         MEM (y,s)
         (APPEND (CONS p (MAP (rightsubst p) sol))
         (MAP (rightsubst p) oth))
         ==> ~(x IN FVT s)) [1]
proof
  !x.
      (?t. MEM (x,t) (CONS p (MAP (rightsubst p) sol))) =
      (?t. MEM (x,t) (CONS p sol)) [2]
  proof
    let x be num;
    (?t p1 p2.
    MEM (p1,p2) sol /\
    x = p1 /\
    t = termsubst (\z. if z = FST p then SND p else V z) p2) =
    (?t. MEM (x,t) sol) [3] by MESON_TAC [];
    (?t p1 p2. MEM (p1,p2) sol /\ x,t = rightsubst (FST p,SND p) (p1,p2)) =
    (?t. MEM (x,t) sol) [4]
      by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [rightsubst; PAIR_EQ]),3;
    (?t p1 p2. MEM (p1,p2) sol /\ x,t = rightsubst p (p1,p2)) =
    (?t. MEM (x,t) sol) [5]
      by MIZ3_HOL_BRANCHES [] 1 (SUBST1_TAC (SYM (ISPEC (parse_term "p:num#term") PAIR))),4;
    (?t. MEM (x,t) (MAP (rightsubst p) sol)) = (?t. MEM (x,t) sol) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM_MAP; EXISTS_PAIR_THM]),5;
    ((?t. x,t = p) \/ (?t. MEM (x,t) (MAP (rightsubst p) sol))) =
    ((?t. x,t = p) \/ (?t. MEM (x,t) sol)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM; EXISTS_OR_THM]),7;
  (!x y s t.
       MEM (x,t) sol /\ MEM (y,s) (APPEND sol (CONS p oth))
       ==> ~(x IN FVT s))
  ==> LOOPFREE (CONS p oth)
  ==> (!x y s t.
           MEM (x,t) (CONS p sol) /\
           MEM (y,s)
           (APPEND (CONS p (MAP (rightsubst p) sol))
           (MAP (rightsubst p) oth))
           ==> ~(x IN FVT s)) [8]
  proof
    assume !x y s t.
               MEM (x,t) sol /\ MEM (y,s) (APPEND sol (CONS p oth))
               ==> ~(x IN FVT s) [9];
    assume LOOPFREE (CONS p oth) [10];
    !t s y x.
    MEM (x,t) (CONS p sol) /\
    MEM (y,s)
    (APPEND (CONS p (MAP (rightsubst p) sol)) (MAP (rightsubst p) oth))
    ==> ~(x IN FVT s) [11]
    proof
      let t s be term;
      let y x be num;
      MEM (y,s)
      (APPEND (CONS p (MAP (rightsubst p) sol))
      (MAP (rightsubst p) oth))
      ==> x,t = p \/ MEM (x,t) sol
      ==> ~(x IN FVT s) [12]
      proof
        assume MEM (y,s)
               (APPEND (CONS p (MAP (rightsubst p) sol))
               (MAP (rightsubst p) oth)) [13];
        MEM (y,s)
        (APPEND (CONS (x,t) (MAP (rightsubst (x,t)) sol))
        (MAP (rightsubst (x,t)) oth))
        ==> (!x' y s t'.
                 MEM (x',t') sol /\
                 MEM (y,s) (APPEND sol (CONS (x,t) oth))
                 ==> ~(x' IN FVT s))
        ==> LOOPFREE (CONS (x,t) oth)
        ==> ~(x IN FVT s) [14]
        proof
          assume MEM (y,s)
                 (APPEND (CONS (x,t) (MAP (rightsubst (x,t)) sol))
                 (MAP (rightsubst (x,t)) oth)) [15];
          assume !x' y s t'.
                     MEM (x',t') sol /\
                     MEM (y,s) (APPEND sol (CONS (x,t) oth))
                     ==> ~(x' IN FVT s) [16];
          assume LOOPFREE (CONS (x,t) oth) [17];
          x IN FVT t ==> TC (OCC (CONS (x,t) oth)) x x [18]
          proof
            assume x IN FVT t [19];
            MEM (x,t) (CONS (x,t) oth) /\ x IN FVT t [20]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MEM]),16,19;
            ?t'. MEM (x,t') (CONS (x,t) oth) /\ x IN FVT t' [21]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "t:term")),16,19,20;
            OCC (CONS (x,t) oth) x x [22]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [OCC]),16,19,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC TC_INC),16,19,22;
          ~TC (OCC (CONS (x,t) oth)) x x ==> ~(x IN FVT t) [23]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "~a ==> ~b <=> b ==> a")]),16,18;
          (!z. ~TC (OCC (CONS (x,t) oth)) z z) ==> ~(x IN FVT t) [24]
            by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x:num")))),16,23;
          LOOPFREE (CONS (x,t) oth) ==> ~(x IN FVT t) [25]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LOOPFREE]),16,24;
          ~(x IN FVT t) [26]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "LOOPFREE (CONS (x,t) oth)")),17,16,25;
          !p1 p2.
              MEM (p1,p2) (APPEND sol oth) /\
              y = p1 /\
              s = termsubst (\z. if z = x then t else V z) p2
              ==> ~(x IN
                    {x' | ?y.
                              y IN FVT p2 /\
                              x' IN FVT (if y = x then t else V y)}) [27]
          proof
            let p1 be num;
            let p2 be term;
            s = termsubst (\z. if z = x then t else V z) p2
            ==> y = p1
            ==> MEM (p1,p2) (APPEND sol oth)
            ==> ~(x IN
                  {x' | ?y.
                            y IN FVT p2 /\
                            x' IN FVT (if y = x then t else V y)}) [28]
            proof
              assume s = termsubst (\z. if z = x then t else V z) p2 [29];
              assume y = p1 [30];
              assume MEM (p1,p2) (APPEND sol oth) [31];
              !z. x IN FVT (if z = x then t else V z) ==> F [32]
              proof
                let z be num;
                z = x ==> x IN FVT t ==> F [33]
                proof
                  assume z = x [34];
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]),17,16,31,30,29,34,26;
                ~(z = x) ==> x IN FVT (V z) ==> F [35]
                proof
                  assume ~(z = x) [36];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]),17,16,31,30,29,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),17,16,31,30,29,33,35;
              ~(?y. y IN FVT p2 /\ x IN FVT (if y = x then t else V y)) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:num") ((o) MP_TAC CONJUNCT2))),17,16,31,30,29,32;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),17,16,31,30,29,37;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),17,16,28;
          !p1 p2.
              MEM (p1,p2) (APPEND sol oth) /\
              y,s = rightsubst (x,t) (p1,p2)
              ==> ~(x IN FVT s) [38]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [PAIR_EQ; rightsubst; TERMSUBST_FVT]),17,16,27;
          (?x'. MEM x' (APPEND sol oth) /\ y,s = rightsubst (x,t) x')
          ==> ~(x IN FVT s) [39]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM]),17,16,38;
          y = x /\ s = t \/
          (?x'. MEM x' (APPEND sol oth) /\ y,s = rightsubst (x,t) x')
          ==> ~(x IN FVT s) [40]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 (CONJUNCTS_THEN SUBST1_TAC) MP_TAC)),17,16,26,39;
          MEM (y,s)
          (CONS (x,t) (MAP (rightsubst (x,t)) (APPEND sol oth)))
          ==> ~(x IN FVT s) [41]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MEM; MEM_MAP; PAIR_EQ]),17,16,40;
          MEM (y,s)
          (APPEND (CONS (x,t) (MAP (rightsubst (x,t)) sol))
          (MAP (rightsubst (x,t)) oth))
          ==> ~(x IN FVT s) [42]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [APPEND; GSYM MAP_APPEND]),17,16,41;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "MEM (y,s)\n       (APPEND (CONS (x,t) (MAP (rightsubst (x,t)) sol))\n       (MAP (rightsubst (x,t)) oth))")),17,16,15,42;
        MEM (x,t) sol ==> ~(x IN FVT s) [43]
        proof
          assume MEM (x,t) sol [44];
          MEM (x,t) sol
          ==> (!x y' s' t.
                   MEM (x,t) sol /\
                   MEM (y',s') (APPEND sol (CONS (y,s) oth))
                   ==> ~(x IN FVT s'))
          ==> LOOPFREE (CONS (y,s) oth)
          ==> ~(x IN FVT s) [45]
          proof
            assume MEM (x,t) sol [46];
            assume !x y' s' t.
                       MEM (x,t) sol /\
                       MEM (y',s') (APPEND sol (CONS (y,s) oth))
                       ==> ~(x IN FVT s') [47];
            assume LOOPFREE (CONS (y,s) oth) [48];
            ?y' t.
                MEM (x,t) sol /\
                (MEM (y',s) sol \/ y',s = y,s \/ MEM (y',s) oth) [49]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),48,47,46;
            ?y' t.
                MEM (x,t) sol /\
                MEM (y',s) (APPEND sol (CONS (y,s) oth)) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MEM; APPEND; MEM_APPEND]),48,47,46,49;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),48,47,46,50;
          MEM (x,t) sol
          ==> (!x y s t.
                   MEM (x,t) sol /\
                   MEM (y,s) (APPEND sol (CONS (FST p,SND p) oth))
                   ==> ~(x IN FVT s))
          ==> LOOPFREE (CONS (FST p,SND p) oth)
          ==> (!p1 p2.
                   MEM (p1,p2) (APPEND sol oth) /\
                   y,s = rightsubst (FST p,SND p) (p1,p2)
                   ==> ~(x IN FVT s)) [51]
          proof
            assume MEM (x,t) sol [52];
            assume !x y s t.
                       MEM (x,t) sol /\
                       MEM (y,s) (APPEND sol (CONS (FST p,SND p) oth))
                       ==> ~(x IN FVT s) [53];
            assume LOOPFREE (CONS (FST p,SND p) oth) [54];
            !p1 p2.
                MEM (p1,p2) (APPEND sol oth) /\
                y = p1 /\
                s = termsubst (\z. if z = FST p then SND p else V z) p2
                ==> ~(x IN FVT s) [55]
            proof
              let p1 be num;
              !u.
                  MEM (p1,u) (APPEND sol oth) /\
                  y = p1 /\
                  s =
                  termsubst (\z. if z = FST p then SND p else V z) u
                  ==> ~(x IN FVT s) [56]
              proof
                let u be term;
                !z r.
                    SND p = r
                    ==> FST p = z
                    ==> MEM (x,t) sol
                    ==> (!x y s t.
                             MEM (x,t) sol /\
                             MEM (y,s) (APPEND sol (CONS (z,r) oth))
                             ==> ~(x IN FVT s))
                    ==> LOOPFREE (CONS (z,r) oth)
                    ==> MEM (p1,u) (APPEND sol oth) /\
                        y = p1 /\
                        s =
                        termsubst (\z'. if z' = z then r else V z') u
                    ==> ~(x IN FVT s) [57]
                proof
                  let z be num;
                  let r be term;
                  assume SND p = r [58];
                  assume FST p = z [59];
                  assume MEM (x,t) sol [60];
                  assume !x y s t.
                             MEM (x,t) sol /\
                             MEM (y,s) (APPEND sol (CONS (z,r) oth))
                             ==> ~(x IN FVT s) [61];
                  assume LOOPFREE (CONS (z,r) oth) [62];
                  MEM (p1,u) (APPEND sol oth)
                  ==> y = p1 /\
                      s = termsubst (\z'. if z' = z then r else V z') u
                  ==> ~(x IN FVT s) [63]
                  proof
                    assume MEM (p1,u) (APPEND sol oth) [64];
                    MEM (y,u) (APPEND sol oth)
                    ==> ~(x IN
                          FVT
                          (termsubst (\z'. if z' = z then r else V z')
                          u)) [65]
                    proof
                      assume MEM (y,u) (APPEND sol oth) [66];
                      !w.
                          w IN FVT u /\
                          x IN FVT (if w = z then r else V w)
                          ==> F [67]
                      proof
                        let w be num;
                        w = z ==> w IN FVT u /\ x IN FVT r ==> F [68]
                        proof
                          assume w = z [69];
                          ~(z IN FVT u /\ x IN FVT r) [70]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM_APPEND; MEM]),62,61,60,59,58,66,69;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]),62,61,60,59,58,66,69,70;
                        ~(w = z) ==> w IN FVT u /\ x IN FVT (V w) ==> F [71]
                        proof
                          assume ~(w = z) [72];
                          ~(x = z) ==> x IN FVT u ==> F [73]
                          proof
                            assume ~(x = z) [74];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM_APPEND; MEM]),62,61,60,59,58,66,74;
                          ~(w IN FVT u /\ x = w) [75]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ((o) SUBST_ALL_TAC SYM))),62,61,60,59,58,66,72,73;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]),62,61,60,59,58,66,72,75;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),62,61,60,59,58,66,68,71;
                      ~(?y.
                            y IN FVT u /\
                            x IN FVT (if y = z then r else V y)) [76]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "w:num") MP_TAC)),62,61,60,59,58,66,67;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_FVT; IN_ELIM_THM]),62,61,60,59,58,66,76;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) SUBST_ALL_TAC SYM) SUBST1_TAC)),62,61,60,59,58,64,65;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),62,61,60,59,58,63;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY ABBREV_TAC
  [parse_term "z = FST(p:num#term)"; parse_term "r = SND(p:num#term)"]),54,53,52,57;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "u:term")),54,53,52,56;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [rightsubst; PAIR_EQ]),54,53,52,55;
          !p1 p2.
              MEM (p1,p2) (APPEND sol oth) /\
              y,s = rightsubst p (p1,p2)
              ==> ~(x IN FVT s) [77]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST_ALL_TAC (SYM (ISPEC (parse_term "p:num#term") PAIR))),10,9,44,51;
          MEM (y,s)
          (APPEND (MAP (rightsubst p) sol) (MAP (rightsubst p) oth))
          ==> ~(x IN FVT s) [78]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM MAP_APPEND; MEM_MAP; LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM]),10,9,44,77;
          y,s = p \/
          MEM (y,s)
          (APPEND (MAP (rightsubst p) sol) (MAP (rightsubst p) oth))
          ==> ~(x IN FVT s) [79]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ((o) SUBST_ALL_TAC SYM) MP_TAC)),10,9,44,45,78;
          MEM (y,s)
          (APPEND (CONS p (MAP (rightsubst p) sol))
          (MAP (rightsubst p) oth))
          ==> ~(x IN FVT s) [80]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [APPEND; MEM]),10,9,44,79;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "MEM (y,s)\n        (APPEND (CONS p (MAP (rightsubst p) sol))\n                (MAP (rightsubst p) oth))")),10,9,13,44,80;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ((o) SUBST_ALL_TAC SYM) ASSUME_TAC)),10,9,13,14,43;
      (x,t = p \/ MEM (x,t) sol) /\
      MEM (y,s)
      (APPEND (CONS p (MAP (rightsubst p) sol))
      (MAP (rightsubst p) oth))
      ==> ~(x IN FVT s) [81]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),10,9,12;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MEM]),10,9,81;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT GEN_TAC),10,9,11;
  LOOPFREE (CONS p oth) /\
  (!x y s t.
       MEM (x,t) sol /\ MEM (y,s) (APPEND sol (CONS p oth))
       ==> ~(x IN FVT s))
  ==> (!x y s t.
           MEM (x,t) (CONS p sol) /\
           MEM (y,s)
           (APPEND (CONS p (MAP (rightsubst p) sol))
           (MAP (rightsubst p) oth))
           ==> ~(x IN FVT s)) [82]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),8;
  LOOPFREE (CONS p oth) /\
  (!x y s.
       (?t. MEM (x,t) sol) /\ MEM (y,s) (APPEND sol (CONS p oth))
       ==> ~(x IN FVT s))
  ==> (!x y s.
           (?t. MEM (x,t) (CONS p sol)) /\
           MEM (y,s)
           (APPEND (CONS p (MAP (rightsubst p) sol))
           (MAP (rightsubst p) oth))
           ==> ~(x IN FVT s)) [83]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),82;
  LOOPFREE (CONS p oth) /\
  (!x y s.
       (?t. MEM (x,t) sol) /\ MEM (y,s) (APPEND sol (CONS p oth))
       ==> ~(x IN FVT s))
  ==> (!x y s.
           (?t. MEM (x,t) (CONS p (MAP (rightsubst p) sol))) /\
           MEM (y,s)
           (APPEND (CONS p (MAP (rightsubst p) sol))
           (MAP (rightsubst p) oth))
           ==> ~(x IN FVT s)) [84] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!x. (?t. MEM (x,t) (CONS p (MAP (rightsubst p) sol))) <=>\n                    (?t. MEM (x,t) (CONS p sol))")
  (fun th -> REWRITE_TAC [th])),2,83;
  LOOPFREE (CONS p oth) /\
  (!x y s.
       (?t. MEM (x,t) sol /\ MEM (y,s) (APPEND sol (CONS p oth)))
       ==> ~(x IN FVT s))
  ==> (!x y s.
           (?t.
                MEM (x,t) (CONS p (MAP (rightsubst p) sol)) /\
                MEM (y,s)
                (APPEND (CONS p (MAP (rightsubst p) sol))
                (MAP (rightsubst p) oth)))
           ==> ~(x IN FVT s)) [85]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM LEFT_AND_EXISTS_THM]),84;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM LEFT_IMP_EXISTS_THM]),85;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* ...and maintains exactly the same set of unifiers.                        *)
(* ------------------------------------------------------------------------- *)

let SOLVE_PRESERVES_UNIFIERS = Miz3_inline.prove
 (`(!x t. MEM (x,t) (APPEND sol (CONS p oth))
          ==> (i(x) = termsubst i t)) <=>
   (!x t. MEM (x,t) (APPEND (CONS p (MAP (rightsubst p) sol))
                            (MAP (rightsubst p) oth))
          ==> (i(x) = termsubst i t))`,
  ("@binding:Logic/unif.ml:506:4:SOLVE_PRESERVES_UNIFIERS:0", {miz|parameter sol oth be (num#term)list;
parameter p be num#term;
parameter i be num->term;
(!x t. MEM (x,t) (APPEND sol (CONS p oth)) ==> i x = termsubst i t) =
(!x t.
     MEM (x,t)
     (APPEND (CONS p (MAP (rightsubst p) sol))
     (MAP (rightsubst p) oth))
     ==> i x = termsubst i t) [1]
proof
  !l.
      (!x t. x,t = p \/ MEM (x,t) l ==> i x = termsubst i t) =
      (!x t.
           x,t = p \/ MEM (x,t) (MAP (rightsubst p) l)
           ==> i x = termsubst i t) [2]
  proof
    let l be (num#term)list;
    !y s.
    (!x t. x,t = y,s ==> i x = termsubst i t)
    ==> (!x t. MEM (x,t) l ==> i x = termsubst i t) =
    (!x t. MEM (x,t) (MAP (rightsubst (y,s)) l) ==> i x = termsubst i t) [3]
    proof
      let y be num;
      let s be term;
      i y = termsubst i s
      ==> (!x t. MEM (x,t) l ==> i x = termsubst i t) =
          (!x t.
               MEM (x,t) (MAP (rightsubst (y,s)) l)
               ==> i x = termsubst i t) [4]
      proof
        assume i y = termsubst i s [5];
        !x. termsubst i (if x = y then s else V x) = i x [6]
        proof
          let x be num;
          x = y ==> termsubst i s = i x [7]
          proof
            assume x = y [8];
          qed
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [termsubst]),5,8;
          ~(x = y) ==> termsubst i (V x) = i x [9]
          proof
            assume ~(x = y) [10];
          qed
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [termsubst]),5,10;
        qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,7,9;
        (\x. termsubst i (if x = y then s else V x)) = i [11]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM]),5,6;
        (!x t. MEM (x,t) l ==> i x = termsubst i t) =
        (!x p2.
             MEM (x,p2) l
             ==> i x =
                 termsubst (\x. termsubst i (if x = y then s else V x))
                 p2) [12] by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN (parse_term "(\\x. termsubst i (if x = y then s else V x)) = i")
  (fun th -> REWRITE_TAC [th])),5,11;
        (!x t. MEM (x,t) l ==> i x = termsubst i t) =
        (!x p2.
             MEM (x,p2) l
             ==> i x =
                 termsubst i
                 (termsubst (\z. if z = y then s else V z) p2)) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TERMSUBST_TERMSUBST; o_DEF]),5,12;
        (!x t. MEM (x,t) l ==> i x = termsubst i t) =
        (!x t p1 p2.
             MEM (p1,p2) l /\ x,t = rightsubst (y,s) (p1,p2)
             ==> i x = termsubst i t) [14]
          by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(!x t y s. P y s /\\\\ (x = y) /\\\\ (t = f s) ==> Q x t) <=>\\n     (!x t s. P x s ==> Q x (f s))\"),\n      (MESON_TAC [])) in\nREWRITE_TAC [rightsubst; PAIR_EQ; lemma]"),5,13;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [MEM_MAP; LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM]),5,14;
      ((?x t. x = y /\ t = s) ==> i y = termsubst i s)
      ==> (!x t. MEM (x,t) l ==> i x = termsubst i t) =
          (!x t.
               MEM (x,t) (MAP (rightsubst (y,s)) l)
               ==> i x = termsubst i t) [15]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM; EXISTS_REFL]),4;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [PAIR_EQ; GSYM LEFT_IMP_EXISTS_THM]),15;
    !p1 p2.
    (!x t. x,t = p1,p2 ==> i x = termsubst i t)
    ==> (!x t. MEM (x,t) l ==> i x = termsubst i t) =
    (!x t.
       MEM (x,t) (MAP (rightsubst (p1,p2)) l) ==> i x = termsubst i t) [16]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:num"; parse_term "s:term"]),3;
    !p.
    (!x t. x,t = p ==> i x = termsubst i t)
    ==> (!x t. MEM (x,t) l ==> i x = termsubst i t) =
    (!x t. MEM (x,t) (MAP (rightsubst p) l) ==> i x = termsubst i t) [17]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM]),16;
    (!x t. x,t = p ==> i x = termsubst i t)
    ==> (!x t. MEM (x,t) l ==> i x = termsubst i t) =
    (!x t. MEM (x,t) (MAP (rightsubst p) l) ==> i x = termsubst i t) [18]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p:num#term"), (parse_term "p:num#term"))),17;
    ((!x t. x,t = p ==> i x = termsubst i t) /\
    (!x t. MEM (x,t) l ==> i x = termsubst i t)) =
    ((!x t. x,t = p ==> i x = termsubst i t) /\
    (!x t. MEM (x,t) (MAP (rightsubst p) l) ==> i x = termsubst i t)) [19] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> (a /\\ b <=> a /\\ c)"))),18;
    (!x t.
    (x,t = p ==> i x = termsubst i t) /\
    (MEM (x,t) l ==> i x = termsubst i t)) =
    (!x t.
    (x,t = p ==> i x = termsubst i t) /\
    (MEM (x,t) (MAP (rightsubst p) l) ==> i x = termsubst i t)) [20]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_AND_THM]),19;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),20;
  (!x t. x,t = p \/ MEM (x,t) (APPEND sol oth) ==> i x = termsubst i t) =
  (!x t.
       x,t = p \/ MEM (x,t) (MAP (rightsubst p) (APPEND sol oth))
       ==> i x = termsubst i t) [21] by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC
  ((parse_term "APPEND sol (oth:(num#term)list)"),
    (parse_term "l:(num#term)list"))),2;
  (!x t.
       x,t = p \/ MEM (x,t) sol \/ MEM (x,t) oth
       ==> i x = termsubst i t) =
  (!x t.
       (x,t = p \/ MEM (x,t) (MAP (rightsubst p) sol)) \/
       MEM (x,t) (MAP (rightsubst p) oth)
       ==> i x = termsubst i t) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM DISJ_ASSOC; GSYM MEM_APPEND; GSYM MAP_APPEND]),21;
  (!x t.
       MEM (x,t) sol \/ x,t = p \/ MEM (x,t) oth
       ==> i x = termsubst i t) =
  (!x t.
       (x,t = p \/ MEM (x,t) (MAP (rightsubst p) sol)) \/
       MEM (x,t) (MAP (rightsubst p) oth)
       ==> i x = termsubst i t) [23] by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
  [TAUT (parse_term "a \\/ b \\/ c <=> b \\/ a \\/ c")]),22;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM_APPEND; MEM]),23;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence it works.                                                           *)
(* ------------------------------------------------------------------------- *)

let SOLVE_WORKS_GENERAL = Miz3_inline.prove
 (`!n env sol. (LENGTH env = n) /\
               LOOPFREE(env) /\
               CONFLICTFREE(APPEND sol env) /\
               (!x y s t. MEM (x,t) sol /\ MEM (y,s) (APPEND sol env)
                          ==> ~(x IN FVT(s)))
               ==> CONFLICTFREE(SOLVE sol env) /\
                   (!i. (!x t. MEM (x,t) (APPEND sol env)
                               ==> (i x = termsubst i t)) <=>
                        (!x t. MEM (x,t) (SOLVE sol env)
                               ==> (i x = termsubst i t))) /\
                   !x y s t. MEM (x,t) (SOLVE sol env) /\
                             MEM (y,s) (SOLVE sol env)
                             ==> ~(x IN FVT(s))`,
  ("@binding:Logic/unif.ml:540:4:SOLVE_WORKS_GENERAL:0", {miz|!n env sol. (LENGTH env = n /\
LOOPFREE env /\
CONFLICTFREE (APPEND sol env) /\
(forall x y s t.
     MEM (x,t) sol /\ MEM (y,s) (APPEND sol env) ==> ~(x IN FVT s))
==> CONFLICTFREE (SOLVE sol env) /\
    (forall i.
         (forall x t.
              MEM (x,t) (APPEND sol env) ==> i x = termsubst i t) <=>
         (forall x t.
              MEM (x,t) (SOLVE sol env) ==> i x = termsubst i t)) /\
    (forall x y s t.
         MEM (x,t) (SOLVE sol env) /\ MEM (y,s) (SOLVE sol env)
         ==> ~(x IN FVT s)))
proof
  forall env sol.
      LENGTH env = 0 /\
      LOOPFREE env /\
      CONFLICTFREE (APPEND sol env) /\
      (forall x y s t.
           MEM (x,t) sol /\ MEM (y,s) (APPEND sol env) ==> ~(x IN FVT s))
      ==> CONFLICTFREE (SOLVE sol env) /\
          (forall i.
               (forall x t.
                    MEM (x,t) (APPEND sol env) ==> i x = termsubst i t) <=>
               (forall x t.
                    MEM (x,t) (SOLVE sol env) ==> i x = termsubst i t)) /\
          (forall x y s t.
               MEM (x,t) (SOLVE sol env) /\ MEM (y,s) (SOLVE sol env)
               ==> ~(x IN FVT s)) [base]
  proof
    forall sol.
        LENGTH ([] :(num#term)list) = 0 /\
        LOOPFREE ([] :(num#term)list) /\
        CONFLICTFREE (APPEND sol ([] :(num#term)list)) /\
        (forall x y s t.
             MEM (x,t) sol /\ MEM (y,s) (APPEND sol ([] :(num#term)list))
             ==> ~(x IN FVT s))
        ==> CONFLICTFREE (SOLVE sol ([] :(num#term)list)) /\
            (forall i.
                 (forall x t.
                      MEM (x,t) (APPEND sol ([] :(num#term)list))
                      ==> i x = termsubst i t) <=>
                 (forall x t.
                      MEM (x,t) (SOLVE sol ([] :(num#term)list))
                      ==> i x = termsubst i t)) /\
            (forall x y s t.
                 MEM (x,t) (SOLVE sol ([] :(num#term)list)) /\
                 MEM (y,s) (SOLVE sol ([] :(num#term)list))
                 ==> ~(x IN FVT s)) [base2]
    proof
      forall sol.
          LOOPFREE [] /\
          CONFLICTFREE (APPEND sol []) /\
          (forall x y s t.
               MEM (x,t) sol /\ MEM (y,s) (APPEND sol []) ==> ~(x IN FVT s))
          ==> CONFLICTFREE (SOLVE sol []) /\
              (forall i.
                   (forall x t.
                        MEM (x,t) (APPEND sol []) ==> i x = termsubst i t) <=>
                   (forall x t.
                        MEM (x,t) (SOLVE sol []) ==> i x = termsubst i t)) /\
              (forall x y s t.
                   MEM (x,t) (SOLVE sol []) /\ MEM (y,s) (SOLVE sol [])
                   ==> ~(x IN FVT s)) [sufficient] by (SIMP_TAC [SOLVE; APPEND_NIL] THEN MESON_TAC []);
    qed by REWRITE_TAC [LENGTH; NOT_SUC], sufficient;
    now [step]
      let h be num#term;
      let t be (num#term)list;
      thus forall sol.
          LENGTH (CONS h t) = 0 /\
          LOOPFREE (CONS h t) /\
          CONFLICTFREE (APPEND sol (CONS h t)) /\
          (forall x y s t'.
               MEM (x,t') sol /\ MEM (y,s) (APPEND sol (CONS h t))
               ==> ~(x IN FVT s))
          ==> CONFLICTFREE (SOLVE sol (CONS h t)) /\
              (forall i.
                   (forall x t'.
                        MEM (x,t') (APPEND sol (CONS h t))
                        ==> i x = termsubst i t') <=>
                   (forall x t'.
                        MEM (x,t') (SOLVE sol (CONS h t))
                        ==> i x = termsubst i t')) /\
              (forall x y s t'.
                   MEM (x,t') (SOLVE sol (CONS h t)) /\
                   MEM (y,s) (SOLVE sol (CONS h t))
                   ==> ~(x IN FVT s)) by REWRITE_TAC [LENGTH; NOT_SUC];
    end;
  qed by LIST_INDUCT_TAC, base2, step;
  now [step2]
    let n be num;
    assume forall env sol.
        LENGTH env = n /\
        LOOPFREE env /\
        CONFLICTFREE (APPEND sol env) /\
        (forall x y s t.
             MEM (x,t) sol /\ MEM (y,s) (APPEND sol env) ==> ~(x IN FVT s))
        ==> CONFLICTFREE (SOLVE sol env) /\
            (forall i.
                 (forall x t.
                      MEM (x,t) (APPEND sol env) ==> i x = termsubst i t) <=>
                 (forall x t.
                      MEM (x,t) (SOLVE sol env) ==> i x = termsubst i t)) /\
            (forall x y s t.
                 MEM (x,t) (SOLVE sol env) /\ MEM (y,s) (SOLVE sol env)
                 ==> ~(x IN FVT s)) [hyp2];
    thus forall env sol.
        LENGTH env = SUC n /\
        LOOPFREE env /\
        CONFLICTFREE (APPEND sol env) /\
        (forall x y s t.
             MEM (x,t) sol /\ MEM (y,s) (APPEND sol env) ==> ~(x IN FVT s))
        ==> CONFLICTFREE (SOLVE sol env) /\
            (forall i.
                 (forall x t.
                      MEM (x,t) (APPEND sol env) ==> i x = termsubst i t) <=>
                 (forall x t.
                      MEM (x,t) (SOLVE sol env) ==> i x = termsubst i t)) /\
            (forall x y s t.
                 MEM (x,t) (SOLVE sol env) /\ MEM (y,s) (SOLVE sol env)
                 ==> ~(x IN FVT s))
    proof
      forall sol.
          LENGTH ([] :(num#term)list) = SUC n /\
          LOOPFREE ([] :(num#term)list) /\
          CONFLICTFREE (APPEND sol ([] :(num#term)list)) /\
          (forall x y s t.
               MEM (x,t) sol /\ MEM (y,s) (APPEND sol ([] :(num#term)list))
               ==> ~(x IN FVT s))
          ==> CONFLICTFREE (SOLVE sol ([] :(num#term)list)) /\
              (forall i.
                   (forall x t.
                        MEM (x,t) (APPEND sol ([] :(num#term)list))
                        ==> i x = termsubst i t) <=>
                   (forall x t.
                        MEM (x,t) (SOLVE sol ([] :(num#term)list))
                        ==> i x = termsubst i t)) /\
              (forall x y s t.
                   MEM (x,t) (SOLVE sol ([] :(num#term)list)) /\
                   MEM (y,s) (SOLVE sol ([] :(num#term)list))
                   ==> ~(x IN FVT s)) [base3] by REWRITE_TAC [LENGTH; NOT_SUC];
      now [step3]
        let h be num#term;
        let t be (num#term)list;
        assume forall sol.
            LENGTH t = SUC n /\
            LOOPFREE t /\
            CONFLICTFREE (APPEND sol t) /\
            (forall x y s t'.
                 MEM (x,t') sol /\ MEM (y,s) (APPEND sol t) ==> ~(x IN FVT s))
            ==> CONFLICTFREE (SOLVE sol t) /\
                (forall i.
                     (forall x t'.
                          MEM (x,t') (APPEND sol t) ==> i x = termsubst i t') <=>
                     (forall x t'.
                          MEM (x,t') (SOLVE sol t) ==> i x = termsubst i t')) /\
                (forall x y s t'.
                     MEM (x,t') (SOLVE sol t) /\ MEM (y,s) (SOLVE sol t)
                     ==> ~(x IN FVT s)) [hyp3];
        thus forall sol.
            LENGTH (CONS h t) = SUC n /\
            LOOPFREE (CONS h t) /\
            CONFLICTFREE (APPEND sol (CONS h t)) /\
            (forall x y s t'.
                 MEM (x,t') sol /\ MEM (y,s) (APPEND sol (CONS h t))
                 ==> ~(x IN FVT s))
            ==> CONFLICTFREE (SOLVE sol (CONS h t)) /\
                (forall i.
                     (forall x t'.
                          MEM (x,t') (APPEND sol (CONS h t))
                          ==> i x = termsubst i t') <=>
                     (forall x t'.
                          MEM (x,t') (SOLVE sol (CONS h t))
                          ==> i x = termsubst i t')) /\
                (forall x y s t'.
                     MEM (x,t') (SOLVE sol (CONS h t)) /\
                     MEM (y,s) (SOLVE sol (CONS h t))
                     ==> ~(x IN FVT s))
        proof
          forall sol.
              LENGTH t = n /\
              LOOPFREE (CONS h t) /\
              CONFLICTFREE (APPEND sol (CONS h t)) /\
              (forall x y s t'.
                   MEM (x,t') sol /\ MEM (y,s) (APPEND sol (CONS h t))
                   ==> ~(x IN FVT s))
              ==> CONFLICTFREE
                  (SOLVE (CONS h (MAP (rightsubst h) sol))
                  (MAP (rightsubst h) t)) /\
                  (forall i.
                       (forall x t'.
                            MEM (x,t') (APPEND sol (CONS h t))
                            ==> i x = termsubst i t') <=>
                       (forall x t'.
                            MEM (x,t')
                            (SOLVE (CONS h (MAP (rightsubst h) sol))
                            (MAP (rightsubst h) t))
                            ==> i x = termsubst i t')) /\
                  (forall x y s t'.
                       MEM (x,t')
                       (SOLVE (CONS h (MAP (rightsubst h) sol))
                       (MAP (rightsubst h) t)) /\
                       MEM (y,s)
                       (SOLVE (CONS h (MAP (rightsubst h) sol))
                       (MAP (rightsubst h) t))
                       ==> ~(x IN FVT s)) [sufficient3]
          proof
            let sol be (num#term)list;
            LENGTH t = n /\
            LOOPFREE (CONS h t) /\
            CONFLICTFREE (APPEND sol (CONS h t)) /\
            (forall x y s t'.
                 MEM (x,t') sol /\ MEM (y,s) (APPEND sol (CONS h t))
                 ==> ~(x IN FVT s))
            ==> CONFLICTFREE
                (SOLVE (CONS h (MAP (rightsubst h) sol)) (MAP (rightsubst h) t)) /\
                (forall i.
                     (forall x t'.
                          MEM (x,t')
                          (APPEND (CONS h (MAP (rightsubst h) sol))
                          (MAP (rightsubst h) t))
                          ==> i x = termsubst i t') <=>
                     (forall x t'.
                          MEM (x,t')
                          (SOLVE (CONS h (MAP (rightsubst h) sol))
                          (MAP (rightsubst h) t))
                          ==> i x = termsubst i t')) /\
                (forall x y s t'.
                     MEM (x,t')
                     (SOLVE (CONS h (MAP (rightsubst h) sol))
                     (MAP (rightsubst h) t)) /\
                     MEM (y,s)
                     (SOLVE (CONS h (MAP (rightsubst h) sol))
                     (MAP (rightsubst h) t))
                     ==> ~(x IN FVT s)) [sufficient5]
            proof
              assume LENGTH t = n /\
              LOOPFREE (CONS h t) /\
              CONFLICTFREE (APPEND sol (CONS h t)) /\
              (forall x y s t'.
                   MEM (x,t') sol /\ MEM (y,s) (APPEND sol (CONS h t))
                   ==> ~(x IN FVT s)) [hyp4];
              LOOPFREE (CONS h t) /\
              (forall x y s t'.
                   MEM (x,t') sol /\ MEM (y,s) (APPEND sol (CONS h t))
                   ==> ~(x IN FVT s)) [sufficient8] by ASM_REWRITE_TAC [], hyp4;
              forall x y s t'.
                  MEM (x,t') (CONS h (MAP (rightsubst h) sol)) /\
                  MEM (y,s)
                  (APPEND (CONS h (MAP (rightsubst h) sol)) (MAP (rightsubst h) t))
                  ==> ~(x IN FVT s) [sufficient7] by MATCH_MP_TAC SOLVE_PRESERVES_DEFREE, sufficient8;
              LENGTH (MAP (rightsubst h) t) = n /\
              LOOPFREE (MAP (rightsubst h) t) /\
              CONFLICTFREE
              (APPEND (CONS h (MAP (rightsubst h) sol)) (MAP (rightsubst h) t)) /\
              (forall x y s t'.
                   MEM (x,t') (CONS h (MAP (rightsubst h) sol)) /\
                   MEM (y,s)
                   (APPEND (CONS h (MAP (rightsubst h) sol)) (MAP (rightsubst h) t))
                   ==> ~(x IN FVT s)) [sufficient6] by ASM_SIMP_TAC
                [LENGTH_MAP; SOLVE_PRESERVES_LOOPFREE; SOLVE_PRESERVES_CONFLICTFREE], hyp4, sufficient7;
            qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp2, hyp4, sufficient6;
            LENGTH t = n /\
            LOOPFREE (CONS h t) /\
            CONFLICTFREE (APPEND sol (CONS h t)) /\
            (forall x y s t'.
                 MEM (x,t') sol /\ MEM (y,s) (APPEND sol (CONS h t))
                 ==> ~(x IN FVT s))
            ==> CONFLICTFREE
                (SOLVE (CONS h (MAP (rightsubst h) sol)) (MAP (rightsubst h) t)) /\
                (forall i.
                     (forall x t'.
                          MEM (x,t') (APPEND sol (CONS h t))
                          ==> i x = termsubst i t') <=>
                     (forall x t'.
                          MEM (x,t')
                          (SOLVE (CONS h (MAP (rightsubst h) sol))
                          (MAP (rightsubst h) t))
                          ==> i x = termsubst i t')) /\
                (forall x y s t'.
                     MEM (x,t')
                     (SOLVE (CONS h (MAP (rightsubst h) sol))
                     (MAP (rightsubst h) t)) /\
                     MEM (y,s)
                     (SOLVE (CONS h (MAP (rightsubst h) sol))
                     (MAP (rightsubst h) t))
                     ==> ~(x IN FVT s)) [sufficient4] by REWRITE_TAC [SOLVE_PRESERVES_UNIFIERS], sufficient5;
          qed by FIRST_X_ASSUM
            ((o) ((o) ((o) ((o) (K ALL_TAC) (check is_imp)) snd) dest_forall) concl), hyp2, hyp3, sufficient4;
          forall sol.
              SUC (LENGTH t) = SUC n /\
              LOOPFREE (CONS h t) /\
              CONFLICTFREE (APPEND sol (CONS h t)) /\
              (forall x y s t'.
                   MEM (x,t') sol /\ MEM (y,s) (APPEND sol (CONS h t))
                   ==> ~(x IN FVT s))
              ==> CONFLICTFREE (SOLVE sol (CONS h t)) /\
                  (forall i.
                       (forall x t'.
                            MEM (x,t') (APPEND sol (CONS h t))
                            ==> i x = termsubst i t') <=>
                       (forall x t'.
                            MEM (x,t') (SOLVE sol (CONS h t))
                            ==> i x = termsubst i t')) /\
                  (forall x y s t'.
                       MEM (x,t') (SOLVE sol (CONS h t)) /\
                       MEM (y,s) (SOLVE sol (CONS h t))
                       ==> ~(x IN FVT s)) [sufficient2] by REWRITE_TAC [SUC_INJ; SOLVE], sufficient3;
        qed by REWRITE_TAC [LENGTH; NOT_SUC], sufficient2;
      end;
    qed by LIST_INDUCT_TAC, base3, step3;
  end;
qed by INDUCT_TAC, base, step2;
|miz}));;

let SOLVE_WORKS = Miz3_inline.prove
 (`!env.
        LOOPFREE(env) /\ CONFLICTFREE(env)
        ==> CONFLICTFREE(SOLVE [] env) /\
            (!i. (!x t. MEM (x,t) env ==> (i x = termsubst i t)) <=>
                 (!x t. MEM (x,t) (SOLVE [] env) ==> (i x = termsubst i t))) /\
            !x y s t. MEM (x,t) (SOLVE [] env) /\ MEM (y,s) (SOLVE [] env)
                      ==> ~(x IN FVT s)`,
  ("@binding:Logic/unif.ml:564:4:SOLVE_WORKS:0", {miz|!env.
    LOOPFREE env /\ CONFLICTFREE env
    ==> CONFLICTFREE (SOLVE [] env) /\
        (!i.
             (!x t. MEM (x,t) env ==> i x = termsubst i t) =
             (!x t. MEM (x,t) (SOLVE [] env) ==> i x = termsubst i t)) /\
        (!x y s t.
             MEM (x,t) (SOLVE [] env) /\ MEM (y,s) (SOLVE [] env)
             ==> ~(x IN FVT s)) [1]
proof
  let env be (num#term)list;
  CONFLICTFREE env
  ==> LOOPFREE env
  ==> CONFLICTFREE (SOLVE [] env) /\
      (!i.
           (!x t. MEM (x,t) env ==> i x = termsubst i t) =
           (!x t. MEM (x,t) (SOLVE [] env) ==> i x = termsubst i t)) /\
      (!x y s t.
           MEM (x,t) (SOLVE [] env) /\ MEM (y,s) (SOLVE [] env)
           ==> ~(x IN FVT s)) [2]
  proof
    assume CONFLICTFREE env [3];
    assume LOOPFREE env [4];
    !x t. MEM (x,t) env = MEM (x,t) (APPEND [] env) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [APPEND]),4,3;
    ?n.
    LENGTH env = n /\
    LOOPFREE env /\
    CONFLICTFREE (APPEND ([] :(num#term)list) env) /\
    (!x y s t.
    MEM (x,t) ([] :(num#term)list) /\
    MEM (y,s) (APPEND ([] :(num#term)list) env)
    ==> ~(x IN FVT s)) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MEM; APPEND; GSYM EXISTS_REFL]),4,3;
    CONFLICTFREE (SOLVE [] env) /\
    (!i.
    (!x t. MEM (x,t) (APPEND [] env) ==> i x = termsubst i t) =
    (!x t. MEM (x,t) (SOLVE [] env) ==> i x = termsubst i t)) /\
    (!x y s t.
    MEM (x,t) (SOLVE [] env) /\ MEM (y,s) (SOLVE [] env) ==> ~(x IN FVT s)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SOLVE_WORKS_GENERAL),4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "!x:num t:term. MEM (x,t) env = MEM (x,t) (APPEND [] env)")
  (fun th -> REWRITE_TAC [th])),4,3,5,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The "actual code".                                                        *)
(* ------------------------------------------------------------------------- *)

let retval_INDUCT,retval_RECURSION = define_type
  "retval = TT | FF | Exception";;

let retval_DISTINCT = (Miz3_inline.theorem "@binding:Logic/unif.ml:585:4:retval_DISTINCT:0" {miz|~(TT = FF) /\ ~(TT = Exception) /\ ~(FF = Exception) [1] by ACCEPT_TAC (prove_constructors_distinct retval_RECURSION);
|miz});;

let ISTRIV_EXISTS = Miz3_inline.prove
 (`!env x. LOOPFREE(env) /\ CONFLICTFREE(env)
     ==> ?istriv. !t. istriv t =
     if t = V x then TT
     else if ?y. (t = V y) /\ MEM y (MAP FST env)
          then istriv (ASSOC (@y. (t = V y) /\ MEM y (MAP FST env)) env)
     else if x IN FVT(t) then Exception
     else if ?y s. y IN FVT(t) /\ MEM (y,s) env /\ ~(istriv s = FF)
          then Exception else FF`,
  ("@binding:Logic/unif.ml:587:4:ISTRIV_EXISTS:0", {miz|!env x.
    LOOPFREE env /\ CONFLICTFREE env
    ==> (?istriv.
             !t.
                 istriv t =
                 (if t = V x
                  then TT
                  else if ?y. t = V y /\ MEM y (MAP FST env)
                       then istriv
                            (ASSOC (@y. t = V y /\ MEM y (MAP FST env))
                            env)
                       else if x IN FVT t
                            then Exception
                            else if ?y s.
                                        y IN FVT t /\
                                        MEM (y,s) env /\
                                        ~(istriv s = FF)
                                 then Exception
                                 else FF)) [1]
proof
  !x env.
      (!x. LENGTH (FILTER (\(y,s). y = x) env) <= 1)
      ==> LOOPFREE env
      ==> (?istriv.
               !t.
                   istriv t =
                   (if t = V x
                    then TT
                    else if ?y. t = V y /\ MEM y (MAP FST env)
                         then istriv
                              (ASSOC
                               (@y. t = V y /\ MEM y (MAP FST env))
                              env)
                         else if x IN FVT t
                              then Exception
                              else if ?y s.
                                          y IN FVT t /\
                                          MEM (y,s) env /\
                                          ~(istriv s = FF)
                                   then Exception
                                   else FF)) [2]
  proof
    let x be num;
    let env be (num#term)list;
    assume !x. LENGTH (FILTER (\(y,s). y = x) env) <= 1 [3];
    assume LOOPFREE env [4];
    !istriv' g t.
    (!z. (?y. y IN FVT t /\ MEM (y,z) env) ==> istriv' z = g z)
    ==> (if t = V x
     then TT
     else if ?y. t = V y /\ MEM y (MAP FST env)
        then istriv' (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env)
        else if x IN FVT t
             then Exception
             else if ?y s.
                         y IN FVT t /\
                         MEM (y,s) env /\
                         ~(istriv' s = FF)
                  then Exception
                  else FF) =
    (if t = V x
     then TT
     else if ?y. t = V y /\ MEM y (MAP FST env)
        then g (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env)
        else if x IN FVT t
             then Exception
             else if ?y s. y IN FVT t /\ MEM (y,s) env /\ ~(g s = FF)
                  then Exception
                  else FF) [5]
    proof
      let istriv' g be term->retval;
      let t be term;
      assume !z. (?y. y IN FVT t /\ MEM (y,z) env) ==> istriv' z = g z [6];
      (?y. t = V y /\ MEM y (MAP FST env))
      ==> ~(t = V x)
      ==> istriv' (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env) =
          g (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env) [7]
      proof
        assume ?y. t = V y /\ MEM y (MAP FST env) [8];
        assume ~(t = V x) [9];
        !z.
            MEM z (MAP FST env)
            ==> t = V z
            ==> (?y.
                     y IN FVT t /\
                     MEM
                     (y,ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env)
                     env) [10]
        proof
          let z be num;
          assume MEM z (MAP FST env) [11];
          assume t = V z [12];
          !w. (\y. z = y /\ MEM y (MAP FST env)) w = w = z [13]
          proof
            let w be num;
            z = w /\ MEM w (MAP FST env) ==> w = z [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),4,3,6,9,12,11;
            w = z ==> z = w /\ MEM w (MAP FST env) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),4,3,6,9,12,11;
            (z = w /\ MEM w (MAP FST env)) = w = z [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (EQ_TAC),4,3,6,9,12,11,14,15;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),4,3,6,9,12,11,16;
          !y. (\y. z = y /\ MEM y (MAP FST env)) y = y = z [17]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num"))),4,3,6,9,12,11,13;
          (@y. z = y /\ MEM y (MAP FST env)) = z [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),4,3,6,9,12,11,17;
          LENGTH (FILTER (\(y,s). y = z) ([] :(num#term)list)) <= 1
          ==> MEM z (MAP FST ([] :(num#term)list))
          ==> MEM (z,ASSOC z ([] :(num#term)list)) ([] :(num#term)list) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [MAP; MEM; ASSOC; FILTER]),4,6,9,12;
          !h t'.
              (LENGTH (FILTER (\(y,(s :term)). y = z) t') <= 1
               ==> MEM z (MAP FST t')
               ==> MEM (z,ASSOC z t') t')
              ==> LENGTH (FILTER (\(y,(s :term)). y = z) (CONS h t')) <=
                  1
              ==> MEM z (MAP FST (CONS h t'))
              ==> MEM (z,ASSOC z (CONS h t')) (CONS h t') [20]
          proof
            let h be num#term;
            let t' be (num#term)list;
            assume LENGTH (FILTER (\(y,s). y = z) t') <= 1
                   ==> MEM z (MAP FST t')
                   ==> MEM (z,ASSOC z t') t' [21];
            !y s.
                LENGTH
                (if (\(y,s). y = z) (y,s)
                 then CONS (y,s) (FILTER (\(y,s). y = z) t')
                 else FILTER (\(y,s). y = z) t') <=
                1
                ==> z = FST (y,s) \/ MEM z (MAP FST t')
                ==> z,(if FST (y,s) = z then SND (y,s) else ASSOC z t') =
                    y,s \/
                    MEM
                    (z,
                     (if FST (y,s) = z then SND (y,s) else ASSOC z t'))
                    t' [22]
            proof
              let y be num;
              let s be term;
              y = z
              ==> LENGTH
                  (if y = z
                   then CONS (y,s) (FILTER (\(y,s). y = z) t')
                   else FILTER (\(y,s). y = z) t') <=
                  1
              ==> z = y \/ MEM z (MAP FST t')
              ==> z,(if y = z then s else ASSOC z t') = y,s \/
                  MEM (z,(if y = z then s else ASSOC z t')) t' [23]
              proof
                assume y = z [24];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,6,9,12,21,24;
              ~(y = z)
              ==> LENGTH
                  (if y = z
                   then CONS (y,s) (FILTER (\(y,s). y = z) t')
                   else FILTER (\(y,s). y = z) t') <=
                  1
              ==> z = y \/ MEM z (MAP FST t')
              ==> z,(if y = z then s else ASSOC z t') = y,s \/
                  MEM (z,(if y = z then s else ASSOC z t')) t' [25]
              proof
                assume ~(y = z) [26];
                LENGTH (FILTER (\(y,s). y = z) t') <= 1
                ==> MEM z (MAP FST t')
                ==> z,ASSOC z t' = y,s \/ MEM (z,ASSOC z t') t' [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,6,9,12,21,26;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,9,12,21,26,27;
              LENGTH
              (if y = z
               then CONS (y,s) (FILTER (\(y,s). y = z) t')
               else FILTER (\(y,s). y = z) t') <=
              1
              ==> z = y \/ MEM z (MAP FST t')
              ==> z,(if y = z then s else ASSOC z t') = y,s \/
                  MEM (z,(if y = z then s else ASSOC z t')) t' [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y:num = z")),4,6,9,12,21,23,25;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FST; SND]),4,6,9,12,21,28;
            !p1 p2.
                LENGTH
                (if (\(y,s). y = z) (p1,p2)
                 then CONS (p1,p2) (FILTER (\(y,s). y = z) t')
                 else FILTER (\(y,s). y = z) t') <=
                1
                ==> z = FST (p1,p2) \/ MEM z (MAP FST t')
                ==> z,
                    (if FST (p1,p2) = z
                     then SND (p1,p2)
                     else ASSOC z t') =
                    p1,p2 \/
                    MEM
                    (z,
                     (if FST (p1,p2) = z
                      then SND (p1,p2)
                      else ASSOC z t'))
                    t' [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:num"; parse_term "s:term"]),4,6,9,12,21,22;
            !h.
                LENGTH
                (if (\(y,s). y = z) h
                 then CONS h (FILTER (\(y,s). y = z) t')
                 else FILTER (\(y,s). y = z) t') <=
                1
                ==> z = FST h \/ MEM z (MAP FST t')
                ==> z,(if FST h = z then SND h else ASSOC z t') = h \/
                    MEM (z,(if FST h = z then SND h else ASSOC z t'))
                    t' [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [FORALL_PAIR_THM]),4,6,9,12,21,29;
            LENGTH
            (if (\(y,s). y = z) h
             then CONS h (FILTER (\(y,s). y = z) t')
             else FILTER (\(y,s). y = z) t') <=
            1
            ==> z = FST h \/ MEM z (MAP FST t')
            ==> z,(if FST h = z then SND h else ASSOC z t') = h \/
                MEM (z,(if FST h = z then SND h else ASSOC z t')) t' [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "h:num#term"), (parse_term "h:num#term"))),4,6,9,12,21,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MAP; MEM; ASSOC; FILTER]),4,6,9,12,21,31;
          !env.
              LENGTH (FILTER (\(y,(s :term)). y = z) env) <= 1
              ==> MEM z (MAP FST env)
              ==> MEM (z,ASSOC z env) env [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),4,6,9,12,19,20;
          LENGTH (FILTER (\(y,s). y = z) env) <= 1
          ==> MEM z (MAP FST env)
          ==> MEM (z,ASSOC z env) env [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "env:(num#term)list"), (parse_term "env:(num#term)list"))),4,6,9,12,32;
          (!x. LENGTH (FILTER (\(y,s). y = x) env) <= 1)
          ==> MEM z (MAP FST env)
          ==> MEM (z,ASSOC z env) env [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z:num")))),4,6,9,12,33;
          MEM z (MAP FST env) ==> MEM (z,ASSOC z env) env [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "!x. LENGTH (FILTER (\\(y:num,s:term). y = x) env) <= 1")),4,3,6,9,12,34;
          MEM (z,ASSOC z env) env [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "MEM z (MAP FST (env:(num#term)list))")),4,3,6,9,12,11,35;
          MEM (z,ASSOC (@y. z = y /\ MEM y (MAP FST env)) env) env [37] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(@y. (z = y) /\\ MEM y (MAP FST (env:(num#term)list))) = z")
  SUBST1_TAC),4,3,6,9,12,11,18,36;
          z IN FVT t /\
          MEM (z,ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env) env [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; term_INJ]),4,3,6,9,12,11,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z:num")),4,3,6,9,12,11,38;
        ?y.
            y IN FVT t /\
            MEM (y,ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env) env [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "z:num") STRIP_ASSUME_TAC)),4,3,6,9,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,6,9,8,39;
      ~(?y s. y IN FVT t /\ MEM (y,s) env /\ ~(g s = FF))
      ==> (?y s. y IN FVT t /\ MEM (y,s) env /\ ~(istriv' s = FF))
      ==> ~(x IN FVT t)
      ==> ~(?y. t = V y /\ MEM y (MAP FST env))
      ==> ~(t = V x)
      ==> Exception = FF [40]
      proof
        assume ~(?y s. y IN FVT t /\ MEM (y,s) env /\ ~(g s = FF)) [41];
        assume ?y s. y IN FVT t /\ MEM (y,s) env /\ ~(istriv' s = FF) [42];
        assume ~(x IN FVT t) [43];
        assume ~(?y. t = V y /\ MEM y (MAP FST env)) [44];
        assume ~(t = V x) [45];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 10 1) [])),4,3,6,45,44,43,42,41;
      (?y s. y IN FVT t /\ MEM (y,s) env /\ ~(g s = FF))
      ==> ~(?y s. y IN FVT t /\ MEM (y,s) env /\ ~(istriv' s = FF))
      ==> ~(x IN FVT t)
      ==> ~(?y. t = V y /\ MEM y (MAP FST env))
      ==> ~(t = V x)
      ==> FF = Exception [46]
      proof
        assume ?y s. y IN FVT t /\ MEM (y,s) env /\ ~(g s = FF) [47];
        assume ~(?y s.
                     y IN FVT t /\ MEM (y,s) env /\ ~(istriv' s = FF)) [48];
        assume ~(x IN FVT t) [49];
        assume ~(?y. t = V y /\ MEM y (MAP FST env)) [50];
        assume ~(t = V x) [51];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 10 1) [])),4,3,6,51,50,49,48,47;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),4,3,6,7,40,46;
    !istriv g t.
    (!z. (?y. y IN FVT t /\ MEM (y,z) env) ==> istriv z = g z)
    ==> (if t = V x
     then TT
     else if ?y. t = V y /\ MEM y (MAP FST env)
        then istriv (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env)
        else if x IN FVT t
             then Exception
             else if ?y s.
                         y IN FVT t /\
                         MEM (y,s) env /\
                         ~(istriv s = FF)
                  then Exception
                  else FF) =
    (if t = V x
     then TT
     else if ?y. t = V y /\ MEM y (MAP FST env)
        then g (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env)
        else if x IN FVT t
             then Exception
             else if ?y s. y IN FVT t /\ MEM (y,s) env /\ ~(g s = FF)
                  then Exception
                  else FF) [52]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,3,5;
    !istriv g t.
    (!z. (\s t. ?y. y IN FVT t /\ MEM (y,s) env) z t ==> istriv z = g z)
    ==> (if t = V x
     then TT
     else if ?y. t = V y /\ MEM y (MAP FST env)
        then istriv (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env)
        else if x IN FVT t
             then Exception
             else if ?y s.
                         y IN FVT t /\
                         MEM (y,s) env /\
                         ~(istriv s = FF)
                  then Exception
                  else FF) =
    (if t = V x
     then TT
     else if ?y. t = V y /\ MEM y (MAP FST env)
        then g (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env)
        else if x IN FVT t
             then Exception
             else if ?y s. y IN FVT t /\ MEM (y,s) env /\ ~(g s = FF)
                  then Exception
                  else FF) [53]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [])),4,3,52;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MATCH_MP_TAC (MATCH_MP WF_REC)) (MATCH_MP LOOPFREE_WF_TERM))),4,3,53;
  !env x.
      LOOPFREE env /\ (!x. LENGTH (FILTER (\(y,s). y = x) env) <= 1)
      ==> (?istriv.
               !t.
                   istriv t =
                   (if t = V x
                    then TT
                    else if ?y. t = V y /\ MEM y (MAP FST env)
                         then istriv
                              (ASSOC
                               (@y. t = V y /\ MEM y (MAP FST env))
                              env)
                         else if x IN FVT t
                              then Exception
                              else if ?y s.
                                          y IN FVT t /\
                                          MEM (y,s) env /\
                                          ~(istriv s = FF)
                                   then Exception
                                   else FF)) [54]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONFLICTFREE]),54;
|miz}));;

let istriv_raw =
  new_specification ["istriv"]
   (REWRITE_RULE[SKOLEM_THM; RIGHT_IMP_EXISTS_THM] ISTRIV_EXISTS);;

let istriv = Miz3_inline.prove
 (`!env x.
        LOOPFREE(env) /\ CONFLICTFREE(env)
        ==> (!x y. istriv env x (V y) =
                        if y = x then TT
                        else if MEM y (MAP FST env) then
                           istriv env x (ASSOC y env)
                        else FF) /\
            (!f args. istriv env x (Fn f args) =
                        if EX (\a. ~(istriv env x a = FF)) args
                        then Exception else FF)`,
  ("@binding:Logic/unif.ml:624:4:istriv:0", {miz|!env x.
    LOOPFREE env /\ CONFLICTFREE env
    ==> (!x y.
             istriv env x (V y) =
             (if y = x
              then TT
              else if MEM y (MAP FST env)
                   then istriv env x (ASSOC y env)
                   else FF)) /\
        (!f args.
             istriv env x (Fn f args) =
             (if EX (\a. ~(istriv env x a = FF)) args
              then Exception
              else FF)) [1]
proof
  let env be (num#term)list;
  let x be num;
  LOOPFREE env /\ CONFLICTFREE env
  ==> (!x y.
           istriv env x (V y) =
           (if y = x
            then TT
            else if MEM y (MAP FST env)
                 then istriv env x (ASSOC y env)
                 else FF)) /\
      (!f args.
           istriv env x (Fn f args) =
           (if EX (\a. ~(istriv env x a = FF)) args
            then Exception
            else FF)) [2]
  proof
    assume LOOPFREE env /\ CONFLICTFREE env [3];
    !y.
    istriv env x (V y) =
    (if y = x
     then TT
     else if MEM y (MAP FST env) then istriv env x (ASSOC y env) else FF) [4]
    proof
      let y be num;
      y = x
      ==> TT =
          (if T
           then TT
           else if MEM y (MAP FST env)
                then istriv env x (ASSOC y env)
                else FF) [5]
      proof
        assume y = x [6];
      qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC []),3,6;
      ~(y = x)
      ==> (if ?y'. y = y' /\ MEM y' (MAP FST env)
           then istriv env x
                (ASSOC (@y'. y = y' /\ MEM y' (MAP FST env)) env)
           else if x IN FVT (V y)
                then Exception
                else if ?y' s.
                            y' IN FVT (V y) /\
                            MEM (y',s) env /\
                            ~(istriv env x s = FF)
                     then Exception
                     else FF) =
          (if F
           then TT
           else if MEM y (MAP FST env)
                then istriv env x (ASSOC y env)
                else FF) [7]
      proof
        assume ~(y = x) [8];
        MEM y (MAP FST env)
        ==> istriv env x
            (ASSOC (@y'. y = y' /\ MEM y' (MAP FST env)) env) =
            (if T then istriv env x (ASSOC y env) else FF) [9]
        proof
          assume MEM y (MAP FST env) [10];
          !w. (\y'. y = y' /\ MEM y' (MAP FST env)) w = w = y [11]
          proof
            let w be num;
            y = w /\ MEM w (MAP FST env) ==> w = y [12]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),3,8,10;
            w = y ==> y = w /\ MEM w (MAP FST env) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),3,8,10;
            (y = w /\ MEM w (MAP FST env)) = w = y [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),3,8,10,12,13;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),3,8,10,14;
          !y'. (\y'. y = y' /\ MEM y' (MAP FST env)) y' = y' = y [15]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num"))),3,8,10,11;
          (@y'. y = y' /\ MEM y' (MAP FST env)) = y [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),3,8,10,15;
          (ASSOC :num->(num#term)list->term)
          (@y'. y = y' /\ MEM y' (MAP FST env)) =
          (ASSOC :num->(num#term)list->term) y [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),3,8,10,16;
          ASSOC (@y'. y = y' /\ MEM y' (MAP FST env)) env = ASSOC y env [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),3,8,10,17;
          istriv env x
          (ASSOC (@y'. y = y' /\ MEM y' (MAP FST env)) env) =
          istriv env x (ASSOC y env) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),3,8,10,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC []),3,8,10,19;
        ~MEM y (MAP FST env)
        ==> (if ?s. MEM (y,s) env /\ ~(istriv env x s = FF)
             then Exception
             else FF) =
            (if F then istriv env x (ASSOC y env) else FF) [20]
        proof
          assume ~MEM y (MAP FST env) [21];
          (?s. MEM (y,s) env /\ ~(istriv env x s = FF))
          ==> Exception = FF [22]
          proof
            assume ?s. MEM (y,s) env /\ ~(istriv env x s = FF) [23];
            !s. MEM (y,s) env ==> MEM y (MAP FST env) [24]
            proof
              let s be term;
              MEM (y,s) ([] :(num#term)list)
              ==> MEM y (MAP FST ([] :(num#term)list)) [25]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [MEM; MAP]),3,8,23;
              !h t.
                  (MEM (y,s) t ==> MEM y (MAP FST t))
                  ==> MEM (y,s) (CONS h t)
                  ==> MEM y (MAP FST (CONS h t)) [26]
              proof
                let h be num#term;
                let t be (num#term)list;
                assume MEM (y,s) t ==> MEM y (MAP FST t) [27];
                y = FST (y,s) \/ MEM y (MAP FST t) [28]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [FST]),3,8,23,27;
                MEM (y,s) t ==> y = FST h \/ MEM y (MAP FST t) [29]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [FST]),3,8,23,27;
                y,s = h \/ MEM (y,s) t
                ==> y = FST h \/ MEM y (MAP FST t) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ((o) SUBST1_TAC SYM) MP_TAC)),3,8,23,27,28,29;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MEM; MAP]),3,8,23,27,30;
              !env. MEM (y,s) env ==> MEM y (MAP FST env) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),3,8,23,25,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC
  ((parse_term "env:(num#term)list"), (parse_term "env:(num#term)list"))),3,8,23,31;
            MEM y (MAP FST env) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM (CHOOSE_THEN ((o) MP_TAC CONJUNCT1))),3,8,23,24;
            ~MEM y (MAP FST env) ==> Exception = FF [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a ==> ~a ==> b"))),3,8,23,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~MEM y (MAP FST (env:(num#term)list))")),3,8,21,23,33;
          ~(?s. MEM (y,s) env /\ ~(istriv env x s = FF)) ==> FF = FF [34]
          proof
            assume ~(?s. MEM (y,s) env /\ ~(istriv env x s = FF)) [35];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC []),3,8,21,35;
          (if ?s. MEM (y,s) env /\ ~(istriv env x s = FF)
           then Exception
           else FF) =
          FF [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),3,8,21,22,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC []),3,8,21,36;
        (if MEM y (MAP FST env)
         then istriv env x
              (ASSOC (@y'. y = y' /\ MEM y' (MAP FST env)) env)
         else if ?s. MEM (y,s) env /\ ~(istriv env x s = FF)
              then Exception
              else FF) =
        (if MEM y (MAP FST env) then istriv env x (ASSOC y env) else FF) [37]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,8,9,20;
        (if MEM y (MAP FST env)
         then istriv env x
              (ASSOC (@y'. y = y' /\ MEM y' (MAP FST env)) env)
         else if x IN FVT (V y)
              then Exception
              else if ?s y'.
                          y' IN FVT (V y) /\
                          MEM (y',s) env /\
                          ~(istriv env x s = FF)
                   then Exception
                   else FF) =
        (if MEM y (MAP FST env) then istriv env x (ASSOC y env) else FF) [38]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; UNWIND_THM2]),3,8,37;
        (if MEM y (MAP FST env)
         then istriv env x
              (ASSOC (@y'. y = y' /\ MEM y' (MAP FST env)) env)
         else if x IN FVT (V y)
              then Exception
              else if ?y' s.
                          y' IN FVT (V y) /\
                          MEM (y',s) env /\
                          ~(istriv env x s = FF)
                   then Exception
                   else FF) =
        (if MEM y (MAP FST env) then istriv env x (ASSOC y env) else FF) [39]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),3,8,38;
        (if ?y'. y = y' /\ MEM y' (MAP FST env)
         then istriv env x
              (ASSOC (@y'. y = y' /\ MEM y' (MAP FST env)) env)
         else if x IN FVT (V y)
              then Exception
              else if ?y' s.
                          y' IN FVT (V y) /\
                          MEM (y',s) env /\
                          ~(istriv env x s = FF)
                   then Exception
                   else FF) =
        (if MEM y (MAP FST env) then istriv env x (ASSOC y env) else FF) [40]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [UNWIND_THM1]),3,8,39;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),3,8,40;
      (if y = x
       then TT
       else if ?y'. y = y' /\ MEM y' (MAP FST env)
            then istriv env x
                 (ASSOC (@y'. y = y' /\ MEM y' (MAP FST env)) env)
            else if x IN FVT (V y)
                 then Exception
                 else if ?y' s.
                             y' IN FVT (V y) /\
                             MEM (y',s) env /\
                             ~(istriv env x s = FF)
                      then Exception
                      else FF) =
      (if y = x
       then TT
       else if MEM y (MAP FST env)
            then istriv env x (ASSOC y env)
            else FF) [41]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,5,7;
      (if V y = V x
       then TT
       else if ?y'. V y = V y' /\ MEM y' (MAP FST env)
            then istriv env x
                 (ASSOC (@y'. V y = V y' /\ MEM y' (MAP FST env)) env)
            else if x IN FVT (V y)
                 then Exception
                 else if ?y' s.
                             y' IN FVT (V y) /\
                             MEM (y',s) env /\
                             ~(istriv env x s = FF)
                      then Exception
                      else FF) =
      (if y = x
       then TT
       else if MEM y (MAP FST env)
            then istriv env x (ASSOC y env)
            else FF) [42]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),3,41;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [MATCH_MP istriv_raw th])),3,42;
    !f args.
    istriv env x (Fn f args) =
    (if EX (\a. ~(istriv env x a = FF)) args then Exception else FF) [43]
    proof
      let f be num;
      let args be (term)list;
      x IN FVT (Fn f args)
      ==> (if x IN FVT (Fn f args)
           then Exception
           else if ?y s.
                       y IN FVT (Fn f args) /\
                       MEM (y,s) env /\
                       ~(istriv env x s = FF)
                then Exception
                else FF) =
          (if EX (\a. ~(istriv env x a = FF)) args
           then Exception
           else FF) [44]
      proof
        assume x IN FVT (Fn f args) [45];
        EX (\a. ~(istriv env x a = FF)) args ==> Exception = Exception [46]
        proof
          assume EX (\a. ~(istriv env x a = FF)) args [47];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),3,45,47;
        ~EX (\a. ~(istriv env x a = FF)) args ==> Exception = FF [48]
        proof
          assume ~EX (\a. ~(istriv env x a = FF)) args [49];
          !v.
              MEM (V v) args /\ x IN FVT (V v)
              ==> ~(istriv env x (V v) = FF) [50]
          proof
            let v be num;
            x IN FVT (V v)
            ==> MEM (V v) args
            ==> ~(istriv env x (V v) = FF) [51]
            proof
              assume x IN FVT (V v) [52];
              assume MEM (V v) args [53];
              x = v
              ==> ~((if V v = V x
                     then TT
                     else if ?y. V v = V y /\ MEM y (MAP FST env)
                          then istriv env x
                               (ASSOC
                                (@y. V v = V y /\ MEM y (MAP FST env))
                               env)
                          else if x IN FVT (V v)
                               then Exception
                               else if ?y s.
                                           y IN FVT (V v) /\
                                           MEM (y,s) env /\
                                           ~(istriv env x s = FF)
                                    then Exception
                                    else FF) =
                    FF) [54]
              proof
                assume x = v [55];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [retval_DISTINCT]),3,53,55;
              ~((if V v = V x
                 then TT
                 else if ?y. V v = V y /\ MEM y (MAP FST env)
                      then istriv env x
                           (ASSOC
                            (@y. V v = V y /\ MEM y (MAP FST env))
                           env)
                      else if x IN FVT (V v)
                           then Exception
                           else if ?y s.
                                       y IN FVT (V v) /\
                                       MEM (y,s) env /\
                                       ~(istriv env x s = FF)
                                then Exception
                                else FF) =
                FF) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [FVT; IN_INSERT; NOT_IN_EMPTY])),3,53,52,54;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM (fun th -> ONCE_REWRITE_TAC [MATCH_MP istriv_raw th])),3,53,52,56;
          qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,51;
          !s l.
              ALL
              (\x'.
                   MEM x' args /\ x IN FVT x'
                   ==> ~(istriv env x x' = FF))
              l
              ==> MEM (Fn s l) args /\ x IN FVT (Fn s l)
              ==> ~(istriv env x (Fn s l) = FF) [57]
          proof
            let s be num;
            let l be (term)list;
            ALL
            (\x'.
                 MEM x' args /\ x IN FVT x' ==> ~(istriv env x x' = FF))
            l
            ==> MEM (Fn s l) args /\ x IN FVT (Fn s l)
            ==> ~(istriv env x (Fn s l) = FF) [58]
            proof
              assume ALL
                     (\x'.
                          MEM x' args /\ x IN FVT x'
                          ==> ~(istriv env x x' = FF))
                     l [59];
              x IN FVT (Fn s l)
              ==> MEM (Fn s l) args
              ==> ~(istriv env x (Fn s l) = FF) [60]
              proof
                assume x IN FVT (Fn s l) [61];
                assume MEM (Fn s l) args [62];
                ~((if Fn s l = V x
                   then TT
                   else if ?y. Fn s l = V y /\ MEM y (MAP FST env)
                        then istriv env x
                             (ASSOC
                              (@y. Fn s l = V y /\ MEM y (MAP FST env))
                             env)
                        else if x IN FVT (Fn s l)
                             then Exception
                             else if ?y s'.
                                         y IN FVT (Fn s l) /\
                                         MEM (y,s') env /\
                                         ~(istriv env x s' = FF)
                                  then Exception
                                  else FF) =
                  FF) [63]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [term_DISTINCT; retval_DISTINCT]),3,59,62,61;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> ONCE_REWRITE_TAC [MATCH_MP istriv_raw th])),3,59,62,61,63;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY (DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC))),3,59,60;
          qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,58;
          (!v.
               MEM (V v) args /\ x IN FVT (V v)
               ==> ~(istriv env x (V v) = FF)) /\
          (!s l.
               ALL
               (\x'.
                    MEM x' args /\ x IN FVT x'
                    ==> ~(istriv env x x' = FF))
               l
               ==> MEM (Fn s l) args /\ x IN FVT (Fn s l)
               ==> ~(istriv env x (Fn s l) = FF)) [64]
            by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,50,57;
          !x'. MEM x' args /\ x IN FVT x' ==> ~(istriv env x x' = FF) [65]
            by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC term_INDUCT),3,64;
          !x'.
              MEM x' args /\ ((\s. x IN s) o FVT) x'
              ==> (\a. ~(istriv env x a = FF)) x' [66]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [o_THM])),3,65;
          EX ((\s. x IN s) o FVT) args
          ==> EX (\a. ~(istriv env x a = FF)) args [67]
            by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ] EX_IMP)),3,66;
          x IN FVT (Fn f args) ==> EX (\a. ~(istriv env x a = FF)) args [68]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FVT; IN_LIST_UNION; EX_MAP]),3,67;
          EX (\a. ~(istriv env x a = FF)) args [69]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "x IN FVT (Fn f args)")),3,45,68;
          ~EX (\a. ~(istriv env x a = FF)) args ==> Exception = FF [70]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a ==> ~a ==> b"))),3,45,69;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~EX (\\a. ~(istriv env x a = FF)) args")),3,45,49,70;
        Exception =
        (if EX (\a. ~(istriv env x a = FF)) args then Exception else FF) [71]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,45,46,48;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,45,71;
      ~(x IN FVT (Fn f args))
      ==> (if x IN FVT (Fn f args)
           then Exception
           else if ?y s.
                       y IN FVT (Fn f args) /\
                       MEM (y,s) env /\
                       ~(istriv env x s = FF)
                then Exception
                else FF) =
          (if EX (\a. ~(istriv env x a = FF)) args
           then Exception
           else FF) [72]
      proof
        assume ~(x IN FVT (Fn f args)) [73];
        !t.
            ~((\s. x IN s) o FVT) t
            ==> (\s.
                     ?y s'.
                         y IN FVT s /\
                         MEM (y,s') env /\
                         ~(istriv env x s' = FF))
                t =
                (\a. ~(istriv env x a = FF)) t [74]
        proof
          let t be term;
          ~(x IN FVT t)
          ==> (?y s'.
                   y IN FVT t /\
                   MEM (y,s') env /\
                   ~(istriv env x s' = FF)) =
              ~(istriv env x t = FF) [75]
          proof
            assume ~(x IN FVT t) [76];
            t = V x
            ==> (?y s'.
                     y IN FVT t /\
                     MEM (y,s') env /\
                     ~(istriv env x s' = FF)) =
                ~(TT = FF) [77]
            proof
              assume t = V x [78];
              ~(x IN FVT t)
              ==> (?y s'.
                       y IN FVT t /\
                       MEM (y,s') env /\
                       ~(istriv env x s' = FF)) =
                  ~(TT = FF) [79]
                by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY]),3,78;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(x IN FVT t)")),3,76,78,79;
            ~(t = V x)
            ==> (?y s'.
                     y IN FVT t /\
                     MEM (y,s') env /\
                     ~(istriv env x s' = FF)) =
                ~((if ?y. t = V y /\ MEM y (MAP FST env)
                   then istriv env x
                        (ASSOC (@y. t = V y /\ MEM y (MAP FST env))
                        env)
                   else if x IN FVT t
                        then Exception
                        else if ?y s.
                                    y IN FVT t /\
                                    MEM (y,s) env /\
                                    ~(istriv env x s = FF)
                             then Exception
                             else FF) =
                  FF) [80]
            proof
              assume ~(t = V x) [81];
              (?y. t = V y /\ MEM y (MAP FST env))
              ==> (?y s'.
                       y IN FVT t /\
                       MEM (y,s') env /\
                       ~(istriv env x s' = FF)) =
                  ~((if ?y. t = V y /\ MEM y (MAP FST env)
                     then istriv env x
                          (ASSOC (@y. t = V y /\ MEM y (MAP FST env))
                          env)
                     else if ?y s.
                                 y IN FVT t /\
                                 MEM (y,s) env /\
                                 ~(istriv env x s = FF)
                          then Exception
                          else FF) =
                    FF) [82]
              proof
                assume ?y. t = V y /\ MEM y (MAP FST env) [83];
                !y.
                    MEM y (MAP FST env)
                    ==> t = V y
                    ==> (?y s'.
                             y IN FVT t /\
                             MEM (y,s') env /\
                             ~(istriv env x s' = FF)) =
                        ~(istriv env x
                          (ASSOC (@y. t = V y /\ MEM y (MAP FST env))
                          env) =
                          FF) [84]
                proof
                  let y be num;
                  assume MEM y (MAP FST env) [85];
                  assume t = V y [86];
                  !w. (\z. y = z /\ MEM z (MAP FST env)) w = w = y [87]
                  proof
                    let w be num;
                    y = w /\ MEM w (MAP FST env) ==> w = y [88]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC []),3,76,81,86,85;
                    w = y ==> y = w /\ MEM w (MAP FST env) [89]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC []),3,76,81,86,85;
                    (y = w /\ MEM w (MAP FST env)) = w = y [90]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (EQ_TAC),3,76,81,86,85,88,89;
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),3,76,81,86,85,90;
                  !y'. (\z. y = z /\ MEM z (MAP FST env)) y' = y' = y [91]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num"))),3,76,81,86,85,87;
                  (@z. y = z /\ MEM z (MAP FST env)) = y [92]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),3,76,81,86,85,91;
                  !s. MEM (y,s) env = s = ASSOC y env [93]
                  proof
                    let s be term;
                    CONFLICTFREE ([] :(num#term)list)
                    ==> MEM y (MAP FST ([] :(num#term)list))
                    ==> MEM (y,s) ([] :(num#term)list) =
                        s =
                        ASSOC y ([] :(num#term)list) [94]
                      from REWRITE_TAC [MEM; MAP];
                    !h t.
                        (CONFLICTFREE t
                         ==> MEM y (MAP FST t)
                         ==> MEM (y,s) t = s = ASSOC y t)
                        ==> CONFLICTFREE (CONS h t)
                        ==> MEM y (MAP FST (CONS h t))
                        ==> MEM (y,s) (CONS h t) =
                            s =
                            ASSOC y (CONS h t) [95]
                    proof
                      let h be num#term;
                      let t be (num#term)list;
                      assume CONFLICTFREE (t :(num#term)list)
                             ==> MEM y (MAP FST (t :(num#term)list))
                             ==> MEM (y,s) (t :(num#term)list) =
                                 s =
                                 ASSOC y (t :(num#term)list) [96];
                      !x t'.
                          CONFLICTFREE
                          (CONS (x,t') (t :(num#term)list))
                          ==> y = FST (x,t') \/
                              MEM y (MAP FST (t :(num#term)list))
                          ==> (y,s = x,t' \/
                               MEM (y,s) (t :(num#term)list)) =
                              s =
                              ASSOC y (CONS (x,t') (t :(num#term)list)) [97]
                      proof
                        let x be num;
                        let t be term;
                        x = y
                        ==> CONFLICTFREE
                            (CONS (x,(t :term)) (t :(num#term)list))
                        ==> y = x \/
                            MEM y (MAP FST (t :(num#term)list))
                        ==> (y = x /\ s = (t :term) \/
                             MEM (y,s) (t :(num#term)list)) =
                            s =
                            (if x = y
                             then (t :term)
                             else ASSOC y (t :(num#term)list)) [98]
                        proof
                          assume x = y [99];
                          MEM (y,s) (t :(num#term)list)
                          ==> ~CONFLICTFREE
                               (CONS (y,(t :term)) (t :(num#term)list)) [100]
                          proof
                            assume MEM (y,s) (t :(num#term)list) [101];
                            MEM (y,s)
                            (FILTER (\(y',s). y' = y)
                            (t :(num#term)list)) =
                            MEM (y,s) []
                            ==> F [102]
                              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MEM; MEM_FILTER]),96,99,101;
                            ~(FILTER (\(y',s). y' = y)
                              (t :(num#term)list) =
                              []) [103]
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "MEM (y:num,s:term)")))),96,99,101,102;
                            ~(LENGTH
                              (FILTER (\(y',s). y' = y)
                              (t :(num#term)list)) =
                              0) [104]
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH_EQ_NIL]),96,99,101,103;
                            ~(SUC
                              (LENGTH
                              (FILTER (\(y',s). y' = y)
                              (t :(num#term)list))) <=
                              1) [105]
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH; ARITH_RULE (parse_term "~(SUC n <= 1) <=> ~(n = 0)")]),96,99,101,104;
                            LENGTH
                            (FILTER (\(y',s). y' = y)
                            (CONS (y,(t :term)) (t :(num#term)list))) <=
                            1
                            ==> F [106]
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FILTER; LENGTH]),96,99,101,105;
                            ~(!x.
                                  LENGTH
                                  (FILTER (\(y,s). y = x)
                                  (CONS (y,(t :term))
                                  (t :(num#term)list))) <=
                                  1) [107]
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "y:num")))),96,99,101,106;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CONFLICTFREE]),96,99,101,107;
                          CONFLICTFREE
                          (CONS (y,(t :term)) (t :(num#term)list))
                          ==> (s = (t :term) \/
                               MEM (y,s) (t :(num#term)list)) =
                              s =
                              (t :term) [108]
                            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> ~a) ==> (a ==> (c \\/ b <=> c))"))),96,99,100;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),96,99,108;
                        ~(x = y)
                        ==> CONFLICTFREE
                            (CONS (x,(t :term)) (t :(num#term)list))
                        ==> y = x \/
                            MEM y (MAP FST (t :(num#term)list))
                        ==> (y = x /\ s = (t :term) \/
                             MEM (y,s) (t :(num#term)list)) =
                            s =
                            (if x = y
                             then (t :term)
                             else ASSOC y (t :(num#term)list)) [109]
                        proof
                          assume ~(x = y) [110];
                          CONFLICTFREE
                          (CONS (x,(t :term)) (t :(num#term)list))
                          ==> MEM y (MAP FST (t :(num#term)list))
                          ==> MEM (y,s) (t :(num#term)list) =
                              s =
                              ASSOC y (t :(num#term)list) [111]
                          proof
                            assume CONFLICTFREE
                                   (CONS (x,(t :term))
                                   (t :(num#term)list)) [112];
                            !x'.
                                LENGTH
                                (if x = x'
                                 then CONS (x,(t :term))
                                      (FILTER (\(y,s). y = x')
                                      (t :(num#term)list))
                                 else FILTER (\(y,s). y = x')
                                      (t :(num#term)list)) <=
                                1
                                ==> LENGTH
                                    (FILTER (\(y,s). y = x')
                                    (t :(num#term)list)) <=
                                    1 [113]
                            proof
                              let x' be num;
                              x = x'
                              ==> LENGTH
                                  (CONS (x,(t :term))
                                  (FILTER (\(y,s). y = x')
                                  (t :(num#term)list))) <=
                                  1
                              ==> LENGTH
                                  (FILTER (\(y,s). y = x')
                                  (t :(num#term)list)) <=
                                  1 [114]
                              proof
                                assume x = x' [115];
                                SUC
                                (LENGTH
                                (FILTER (\(y,s). y = x')
                                (t :(num#term)list))) <=
                                1
                                ==> LENGTH
                                    (FILTER (\(y,s). y = x')
                                    (t :(num#term)list)) <=
                                    1 [116]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),96,110,115;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH]),96,110,115,116;
                              ~(x = x')
                              ==> LENGTH
                                  (FILTER (\(y,s). y = x')
                                  (t :(num#term)list)) <=
                                  1
                              ==> LENGTH
                                  (FILTER (\(y,s). y = x')
                                  (t :(num#term)list)) <=
                                  1 [117]
                              proof
                                assume ~(x = x') [118];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LENGTH]),96,110,118;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),96,110,114,117;
                            (!x'.
                                 LENGTH
                                 (if x = x'
                                  then CONS (x,(t :term))
                                       (FILTER (\(y,s). y = x')
                                       (t :(num#term)list))
                                  else FILTER (\(y,s). y = x')
                                       (t :(num#term)list)) <=
                                 1)
                            ==> (!x.
                                     LENGTH
                                     (FILTER (\(y,s). y = x)
                                     (t :(num#term)list)) <=
                                     1) [119]
                              by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_FORALL),96,110,113;
                            (!x'.
                                 LENGTH
                                 (FILTER (\(y,s). y = x')
                                 (CONS (x,(t :term))
                                 (t :(num#term)list))) <=
                                 1)
                            ==> CONFLICTFREE (t :(num#term)list) [120]
                              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CONFLICTFREE; MEM; FILTER]),96,110,119;
                            CONFLICTFREE (t :(num#term)list) [121]
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CONFLICTFREE]))),96,110,112,120;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN (parse_term "CONFLICTFREE t") (fun th -> ASM_MESON_TAC [th])),96,110,112,121;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),96,110,111;
                        CONFLICTFREE
                        (CONS (x,(t :term)) (t :(num#term)list))
                        ==> y = x \/
                            MEM y (MAP FST (t :(num#term)list))
                        ==> (y = x /\ s = (t :term) \/
                             MEM (y,s) (t :(num#term)list)) =
                            s =
                            (if x = y
                             then (t :term)
                             else ASSOC y (t :(num#term)list)) [122]
                          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "x:num = y")),96,98,109;
                      qed
                        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FST; SND; PAIR_EQ; ASSOC]),96,122;
                      !p1 p2.
                          CONFLICTFREE
                          (CONS (p1,p2) (t :(num#term)list))
                          ==> y = FST (p1,p2) \/
                              MEM y (MAP FST (t :(num#term)list))
                          ==> (y,s = p1,p2 \/
                               MEM (y,s) (t :(num#term)list)) =
                              s =
                              ASSOC y
                              (CONS (p1,p2) (t :(num#term)list)) [123]
                        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "t:term"]),96,97;
                      !h.
                          CONFLICTFREE (CONS h (t :(num#term)list))
                          ==> y = FST h \/
                              MEM y (MAP FST (t :(num#term)list))
                          ==> (y,s = h \/
                               MEM (y,s) (t :(num#term)list)) =
                              s =
                              ASSOC y (CONS h (t :(num#term)list)) [124]
                        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [FORALL_PAIR_THM]),96,123;
                      CONFLICTFREE (CONS h (t :(num#term)list))
                      ==> y = FST h \/
                          MEM y (MAP FST (t :(num#term)list))
                      ==> (y,s = h \/ MEM (y,s) (t :(num#term)list)) =
                          s =
                          ASSOC y (CONS h (t :(num#term)list)) [125]
                        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "h:num#term"), (parse_term "h:num#term"))),96,124;
                    qed
                      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; MAP]),96,125;
                    !env.
                        CONFLICTFREE env
                        ==> MEM y (MAP FST env)
                        ==> MEM (y,s) env = s = ASSOC y env [126]
                      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),94,95;
                    CONFLICTFREE env
                    ==> MEM y (MAP FST env)
                    ==> MEM (y,s) env = s = ASSOC y env [127]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "env:(num#term)list"), (parse_term "env:(num#term)list"))),3,76,81,86,126;
                    MEM y (MAP FST env)
                    ==> MEM (y,s) env = s = ASSOC y env [128]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC CONJUNCT2)),3,76,81,86,127;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "MEM y (MAP FST (env:(num#term)list))")),3,76,81,86,85,128;
                  (?s'. MEM (y,s') env /\ ~(istriv env x s' = FF)) =
                  ~(istriv env x (ASSOC y env) = FF) [129] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!s. MEM (y:num,s:term) env <=> (s = ASSOC y env)")
  (fun th -> MESON_TAC [th])),3,76,81,86,85,93;
                  (?s'. MEM (y,s') env /\ ~(istriv env x s' = FF)) =
                  ~(istriv env x
                    (ASSOC (@y'. y = y' /\ MEM y' (MAP FST env)) env) =
                    FF) [130] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(@z. (y = z) /\\ MEM z (MAP FST (env:(num#term)list))) = y")
  SUBST1_TAC),3,76,81,86,85,92,129;
                  (?s' y'.
                       y' = y /\
                       MEM (y',s') env /\
                       ~(istriv env x s' = FF)) =
                  ~(istriv env x
                    (ASSOC (@y'. y = y' /\ MEM y' (MAP FST env)) env) =
                    FF) [131]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),3,76,81,86,85,130;
                  (?y' s'.
                       y' = y /\
                       MEM (y',s') env /\
                       ~(istriv env x s' = FF)) =
                  ~(istriv env x
                    (ASSOC (@y'. y = y' /\ MEM y' (MAP FST env)) env) =
                    FF) [132]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),3,76,81,86,85,131;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; term_INJ]),3,76,81,86,85,132;
                (?y s'.
                     y IN FVT t /\
                     MEM (y,s') env /\
                     ~(istriv env x s' = FF)) =
                ~(istriv env x
                  (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env) =
                  FF) [133]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "y:num") STRIP_ASSUME_TAC)),3,76,81,83,84;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,76,81,83,133;
              ~(?y. t = V y /\ MEM y (MAP FST env))
              ==> (?y s'.
                       y IN FVT t /\
                       MEM (y,s') env /\
                       ~(istriv env x s' = FF)) =
                  ~((if ?y. t = V y /\ MEM y (MAP FST env)
                     then istriv env x
                          (ASSOC (@y. t = V y /\ MEM y (MAP FST env))
                          env)
                     else if ?y s.
                                 y IN FVT t /\
                                 MEM (y,s) env /\
                                 ~(istriv env x s = FF)
                          then Exception
                          else FF) =
                    FF) [134]
              proof
                assume ~(?y. t = V y /\ MEM y (MAP FST env)) [135];
                (?y s.
                     y IN FVT t /\
                     MEM (y,s) env /\
                     ~(istriv env x s = FF))
                ==> T = ~(Exception = FF) [136]
                proof
                  assume ?y s.
                             y IN FVT t /\
                             MEM (y,s) env /\
                             ~(istriv env x s = FF) [137];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [retval_DISTINCT]),3,76,81,135,137;
                ~(?y s.
                      y IN FVT t /\
                      MEM (y,s) env /\
                      ~(istriv env x s = FF))
                ==> F = ~(FF = FF) [138]
                proof
                  assume ~(?y s.
                               y IN FVT t /\
                               MEM (y,s) env /\
                               ~(istriv env x s = FF)) [139];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [retval_DISTINCT]),3,76,81,135,139;
                (?y s'.
                     y IN FVT t /\
                     MEM (y,s') env /\
                     ~(istriv env x s' = FF)) =
                ~((if ?y s.
                          y IN FVT t /\
                          MEM (y,s) env /\
                          ~(istriv env x s = FF)
                   then Exception
                   else FF) =
                  FF) [140]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),3,76,81,135,136,138;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,76,81,135,140;
              (?y s'.
                   y IN FVT t /\
                   MEM (y,s') env /\
                   ~(istriv env x s' = FF)) =
              ~((if ?y. t = V y /\ MEM y (MAP FST env)
                 then istriv env x
                      (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env)
                 else if ?y s.
                             y IN FVT t /\
                             MEM (y,s) env /\
                             ~(istriv env x s = FF)
                      then Exception
                      else FF) =
                FF) [141]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term "?y. (t = V y) /\\ MEM y (MAP FST (env:(num#term)list))")),3,76,81,82,134;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,76,81,141;
            (?y s'.
                 y IN FVT t /\
                 MEM (y,s') env /\
                 ~(istriv env x s' = FF)) =
            ~((if t = V x
               then TT
               else if ?y. t = V y /\ MEM y (MAP FST env)
                    then istriv env x
                         (ASSOC (@y. t = V y /\ MEM y (MAP FST env))
                         env)
                    else if x IN FVT t
                         then Exception
                         else if ?y s.
                                     y IN FVT t /\
                                     MEM (y,s) env /\
                                     ~(istriv env x s = FF)
                              then Exception
                              else FF) =
              FF) [142]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,76,77,80;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  (fun th ->
     GEN_REWRITE_TAC ((o) ((o) RAND_CONV RAND_CONV) LAND_CONV)
       [MATCH_MP istriv_raw th])),3,76,142;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [o_THM])),3,75;
        !x'.
            ~((\s. x IN s) o FVT) x'
            ==> (\s.
                     ?y s'.
                         y IN FVT s /\
                         MEM (y,s') env /\
                         ~(istriv env x s' = FF))
                x' =
                (\a. ~(istriv env x a = FF)) x' [143]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "t:term"))),3,74;
        ~EX ((\s. x IN s) o FVT) args
        ==> EX
            (\s.
                 ?y s'.
                     y IN FVT s /\
                     MEM (y,s') env /\
                     ~(istriv env x s' = FF))
            args =
            EX (\a. ~(istriv env x a = FF)) args [144]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EX_ADHOC),3,143;
        ~(x IN FVT (Fn f args))
        ==> EX
            (\s.
                 ?y s'.
                     y IN FVT s /\
                     MEM (y,s') env /\
                     ~(istriv env x s' = FF))
            args =
            EX (\a. ~(istriv env x a = FF)) args [145]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FVT; IN_LIST_UNION; EX_MAP]),3,144;
        EX
        (\s.
             ?y s'.
                 y IN FVT s /\
                 MEM (y,s') env /\
                 ~(istriv env x s' = FF))
        args =
        EX (\a. ~(istriv env x a = FF)) args [146]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(x IN FVT (Fn f args))")),3,73,145;
        EX
        (\s.
             ?y s'.
                 ((\s. y IN s) o FVT) s /\
                 MEM (y,s') env /\
                 ~(istriv env x s' = FF))
        args =
        EX (\a. ~(istriv env x a = FF)) args [147]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [o_THM]),3,73,146;
        (?y s.
             EX
             (\x'.
                  ((\s. y IN s) o FVT) x' /\
                  MEM (y,s) env /\
                  ~(istriv env x s = FF))
             args) =
        EX (\a. ~(istriv env x a = FF)) args [148]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXISTS_EX]),3,73,147;
        (?y s.
             EX ((\s. y IN s) o FVT) args /\
             MEM (y,s) env /\
             ~(istriv env x s = FF)) =
        EX (\a. ~(istriv env x a = FF)) args [149]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_AND_EX_THM]),3,73,148;
        (?y s.
             y IN FVT (Fn f args) /\
             MEM (y,s) env /\
             ~(istriv env x s = FF)) =
        EX (\a. ~(istriv env x a = FF)) args [150]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FVT; IN_LIST_UNION; EX_MAP]),3,73,149;
        (COND :bool->retval->retval->retval)
        (?y s.
             y IN FVT (Fn f args) /\
             MEM (y,s) env /\
             ~(istriv env x s = FF)) =
        (COND :bool->retval->retval->retval)
        (EX (\a. ~(istriv env x a = FF)) args) [151]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),3,73,150;
        COND
        (?y s.
             y IN FVT (Fn f args) /\
             MEM (y,s) env /\
             ~(istriv env x s = FF))
        Exception =
        COND (EX (\a. ~(istriv env x a = FF)) args) Exception [152]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_THM_TAC),3,73,151;
        (if ?y s.
                y IN FVT (Fn f args) /\
                MEM (y,s) env /\
                ~(istriv env x s = FF)
         then Exception
         else FF) =
        (if EX (\a. ~(istriv env x a = FF)) args then Exception else FF) [153]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_THM_TAC),3,73,152;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,73,153;
      (if x IN FVT (Fn f args)
       then Exception
       else if ?y s.
                   y IN FVT (Fn f args) /\
                   MEM (y,s) env /\
                   ~(istriv env x s = FF)
            then Exception
            else FF) =
      (if EX (\a. ~(istriv env x a = FF)) args then Exception else FF) [154]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "x IN FVT(Fn f args)")),3,44,72;
      (if Fn f args = V x
       then TT
       else if ?y. Fn f args = V y /\ MEM y (MAP FST env)
            then istriv env x
                 (ASSOC (@y. Fn f args = V y /\ MEM y (MAP FST env))
                 env)
            else if x IN FVT (Fn f args)
                 then Exception
                 else if ?y s.
                             y IN FVT (Fn f args) /\
                             MEM (y,s) env /\
                             ~(istriv env x s = FF)
                      then Exception
                      else FF) =
      (if EX (\a. ~(istriv env x a = FF)) args then Exception else FF) [155]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),3,154;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [MATCH_MP istriv_raw th])),3,155;
  qed by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),3,4,43;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Prove that it works.                                                      *)
(* ------------------------------------------------------------------------- *)

let EQV = new_definition
  `EQV env x y = MEM (x,V y) env`;;

let EQV_IMP_OCC = Miz3_inline.prove
 (`!env x y. EQV env x y ==> OCC env x y`,
  ("@binding:Logic/unif.ml:733:4:EQV_IMP_OCC:0", {miz|!(env:(num#term)list) (x:num) (y:num).
    (EQV:(num#term)list->num->num->bool) (env:(num#term)list) (x:num)
    (y:num)
    ==> (OCC:(num#term)list->num->num->bool) (env:(num#term)list)
        (x:num)
        (y:num) [1]
proof
  !(env:(num#term)list) (x:num) (y:num).
      (MEM:num#term->(num#term)list->bool)
      ((x:num),(V:num->term) (y:num))
      (env:(num#term)list)
      ==> (?(t:term).
               (MEM:num#term->(num#term)list->bool) ((x:num),(t:term))
               (env:(num#term)list) /\
               (y:num) IN (FVT:term->num->bool) (t:term)) [2]
    by MESON_TAC [IN_INSERT; FVT];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EQV; OCC]),2;
|miz}));;

let ISTRIV_WORKS = Miz3_inline.prove
 (`!env x t. LOOPFREE(env) /\ CONFLICTFREE(env)
             ==> (istriv env x t =
                    if ?y. (t = V y) /\ RTC (EQV env) y x then TT
                    else if ?y. y IN FVT t /\ RTC (OCC env) y x then Exception
                    else FF)`,
  ("@binding:Logic/unif.ml:737:4:ISTRIV_WORKS:0", {miz|!env x t.
    LOOPFREE env /\ CONFLICTFREE env
    ==> istriv env x t =
        (if ?y. t = V y /\ RTC (EQV env) y x
         then TT
         else if ?y. y IN FVT t /\ RTC (OCC env) y x
              then Exception
              else FF) [1]
proof
  let env be (num#term)list;
  LOOPFREE env /\ CONFLICTFREE env
  ==> (!x t.
           istriv env x t =
           (if ?y. t = V y /\ RTC (EQV env) y x
            then TT
            else if ?y. y IN FVT t /\ RTC (OCC env) y x
                 then Exception
                 else FF)) [2]
  proof
    assume LOOPFREE env /\ CONFLICTFREE env [3];
    !x t.
    istriv env x t =
    (if ?y. t = V y /\ RTC (EQV env) y x
     then TT
     else if ?y. y IN FVT t /\ RTC (OCC env) y x then Exception else FF) [4]
    proof
      let x be num;
      !t.
          (!y.
               (?y'. y' IN FVT t /\ MEM (y',y) env)
               ==> istriv env x y =
                   (if ?y'. y = V y' /\ RTC (EQV env) y' x
                    then TT
                    else if ?y'. y' IN FVT y /\ RTC (OCC env) y' x
                         then Exception
                         else FF))
          ==> istriv env x t =
              (if ?y. t = V y /\ RTC (EQV env) y x
               then TT
               else if ?y. y IN FVT t /\ RTC (OCC env) y x
                    then Exception
                    else FF) [5]
      proof
        let t be term;
        (!y.
             (?y'. y' IN FVT t /\ MEM (y',y) env)
             ==> istriv env x y =
                 (if ?y'. y = V y' /\ RTC (EQV env) y' x
                  then TT
                  else if ?y'. y' IN FVT y /\ RTC (OCC env) y' x
                       then Exception
                       else FF))
        ==> istriv env x t =
            (if ?y. t = V y /\ RTC (EQV env) y x
             then TT
             else if ?y. y IN FVT t /\ RTC (OCC env) y x
                  then Exception
                  else FF) [6]
        proof
          assume !y.
                     (?y'. y' IN FVT t /\ MEM (y',y) env)
                     ==> istriv env x y =
                         (if ?y'. y = V y' /\ RTC (EQV env) y' x
                          then TT
                          else if ?y'.
                                      y' IN FVT y /\ RTC (OCC env) y' x
                               then Exception
                               else FF) [7];
          t = V x
          ==> (if t = V x
               then TT
               else if ?y. t = V y /\ MEM y (MAP FST env)
                    then istriv env x
                         (ASSOC (@y. t = V y /\ MEM y (MAP FST env))
                         env)
                    else if x IN FVT t
                         then Exception
                         else if ?y s.
                                     y IN FVT t /\
                                     MEM (y,s) env /\
                                     ~(istriv env x s = FF)
                              then Exception
                              else FF) =
              (if ?y. t = V y /\ RTC (EQV env) y x
               then TT
               else if ?y. y IN FVT t /\ RTC (OCC env) y x
                    then Exception
                    else FF) [8]
          proof
            assume t = V x [9];
            (?y. V x = V y /\ RTC (EQV env) y x) ==> TT = TT [10]
            proof
              assume ?y. V x = V y /\ RTC (EQV env) y x [11];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),3,7,9,11;
            ~(?y. V x = V y /\ RTC (EQV env) y x)
            ==> TT =
                (if ?y. y IN FVT (V x) /\ RTC (OCC env) y x
                 then Exception
                 else FF) [12]
            proof
              assume ~(?y. V x = V y /\ RTC (EQV env) y x) [13];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [term_INJ; RTC_REFL]),3,7,9,13;
            TT =
            (if ?y. V x = V y /\ RTC (EQV env) y x
             then TT
             else if ?y. y IN FVT (V x) /\ RTC (OCC env) y x
                  then Exception
                  else FF) [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),3,7,9,10,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,9,14;
          ~(t = V x)
          ==> (if t = V x
               then TT
               else if ?y. t = V y /\ MEM y (MAP FST env)
                    then istriv env x
                         (ASSOC (@y. t = V y /\ MEM y (MAP FST env))
                         env)
                    else if x IN FVT t
                         then Exception
                         else if ?y s.
                                     y IN FVT t /\
                                     MEM (y,s) env /\
                                     ~(istriv env x s = FF)
                              then Exception
                              else FF) =
              (if ?y. t = V y /\ RTC (EQV env) y x
               then TT
               else if ?y. y IN FVT t /\ RTC (OCC env) y x
                    then Exception
                    else FF) [15]
          proof
            assume ~(t = V x) [16];
            (?y. t = V y /\ MEM y (MAP FST env))
            ==> (if ?y. t = V y /\ MEM y (MAP FST env)
                 then istriv env x
                      (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env)
                 else if x IN FVT t
                      then Exception
                      else if ?y s.
                                  y IN FVT t /\
                                  MEM (y,s) env /\
                                  ~(istriv env x s = FF)
                           then Exception
                           else FF) =
                (if ?y. t = V y /\ RTC (EQV env) y x
                 then TT
                 else if ?y. y IN FVT t /\ RTC (OCC env) y x
                      then Exception
                      else FF) [17]
            proof
              assume ?y. t = V y /\ MEM y (MAP FST env) [18];
              !z.
                  MEM z (MAP FST env)
                  ==> t = V z
                  ==> istriv env x
                      (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env) =
                      (if ?y. t = V y /\ RTC (EQV env) y x
                       then TT
                       else if ?y. y IN FVT t /\ RTC (OCC env) y x
                            then Exception
                            else FF) [19]
              proof
                let z be num;
                assume MEM z (MAP FST env) [20];
                assume t = V z [21];
                !w. (\y. z = y /\ MEM y (MAP FST env)) w = w = z [22]
                proof
                  let w be num;
                  z = w /\ MEM w (MAP FST env) ==> w = z [23]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC []),3,7,16,21,20;
                  w = z ==> z = w /\ MEM w (MAP FST env) [24]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC []),3,7,16,21,20;
                  (z = w /\ MEM w (MAP FST env)) = w = z [25]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (EQ_TAC),3,7,16,21,20,23,24;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),3,7,16,21,20,25;
                !y. (\y. z = y /\ MEM y (MAP FST env)) y = y = z [26]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num"))),3,7,16,21,20,22;
                (@y. z = y /\ MEM y (MAP FST env)) = z [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),3,7,16,21,20,26;
                LENGTH (FILTER (\(y,s). y = z) ([] :(num#term)list)) <=
                1
                ==> MEM z (MAP FST ([] :(num#term)list))
                ==> MEM (z,ASSOC z ([] :(num#term)list))
                    ([] :(num#term)list) [28]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [MAP; MEM; ASSOC; FILTER]),3,16,21;
                !h t'.
                    (LENGTH (FILTER (\(y,(s :term)). y = z) t') <= 1
                     ==> MEM z (MAP FST t')
                     ==> MEM (z,ASSOC z t') t')
                    ==> LENGTH
                        (FILTER (\(y,(s :term)). y = z) (CONS h t')) <=
                        1
                    ==> MEM z (MAP FST (CONS h t'))
                    ==> MEM (z,ASSOC z (CONS h t')) (CONS h t') [29]
                proof
                  let h be num#term;
                  let t' be (num#term)list;
                  assume LENGTH (FILTER (\(y,s). y = z) t') <= 1
                         ==> MEM z (MAP FST t')
                         ==> MEM (z,ASSOC z t') t' [30];
                  !y s.
                      LENGTH
                      (if (\(y,s). y = z) (y,s)
                       then CONS (y,s) (FILTER (\(y,s). y = z) t')
                       else FILTER (\(y,s). y = z) t') <=
                      1
                      ==> z = FST (y,s) \/ MEM z (MAP FST t')
                      ==> z,
                          (if FST (y,s) = z
                           then SND (y,s)
                           else ASSOC z t') =
                          y,s \/
                          MEM
                          (z,
                           (if FST (y,s) = z
                            then SND (y,s)
                            else ASSOC z t'))
                          t' [31]
                  proof
                    let y be num;
                    let s be term;
                    y = z
                    ==> LENGTH
                        (if y = z
                         then CONS (y,s) (FILTER (\(y,s). y = z) t')
                         else FILTER (\(y,s). y = z) t') <=
                        1
                    ==> z = y \/ MEM z (MAP FST t')
                    ==> z,(if y = z then s else ASSOC z t') = y,s \/
                        MEM (z,(if y = z then s else ASSOC z t')) t' [32]
                    proof
                      assume y = z [33];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,16,21,30,33;
                    ~(y = z)
                    ==> LENGTH
                        (if y = z
                         then CONS (y,s) (FILTER (\(y,s). y = z) t')
                         else FILTER (\(y,s). y = z) t') <=
                        1
                    ==> z = y \/ MEM z (MAP FST t')
                    ==> z,(if y = z then s else ASSOC z t') = y,s \/
                        MEM (z,(if y = z then s else ASSOC z t')) t' [34]
                    proof
                      assume ~(y = z) [35];
                      LENGTH (FILTER (\(y,s). y = z) t') <= 1
                      ==> MEM z (MAP FST t')
                      ==> z,ASSOC z t' = y,s \/ MEM (z,ASSOC z t') t' [36]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,16,21,30,35;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,16,21,30,35,36;
                    LENGTH
                    (if y = z
                     then CONS (y,s) (FILTER (\(y,s). y = z) t')
                     else FILTER (\(y,s). y = z) t') <=
                    1
                    ==> z = y \/ MEM z (MAP FST t')
                    ==> z,(if y = z then s else ASSOC z t') = y,s \/
                        MEM (z,(if y = z then s else ASSOC z t')) t' [37]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y:num = z")),3,16,21,30,32,34;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FST; SND]),3,16,21,30,37;
                  !p1 p2.
                      LENGTH
                      (if (\(y,s). y = z) (p1,p2)
                       then CONS (p1,p2) (FILTER (\(y,s). y = z) t')
                       else FILTER (\(y,s). y = z) t') <=
                      1
                      ==> z = FST (p1,p2) \/ MEM z (MAP FST t')
                      ==> z,
                          (if FST (p1,p2) = z
                           then SND (p1,p2)
                           else ASSOC z t') =
                          p1,p2 \/
                          MEM
                          (z,
                           (if FST (p1,p2) = z
                            then SND (p1,p2)
                            else ASSOC z t'))
                          t' [38]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:num"; parse_term "s:term"]),3,16,21,30,31;
                  !h.
                      LENGTH
                      (if (\(y,s). y = z) h
                       then CONS h (FILTER (\(y,s). y = z) t')
                       else FILTER (\(y,s). y = z) t') <=
                      1
                      ==> z = FST h \/ MEM z (MAP FST t')
                      ==> z,(if FST h = z then SND h else ASSOC z t') =
                          h \/
                          MEM
                          (z,(if FST h = z then SND h else ASSOC z t'))
                          t' [39]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [FORALL_PAIR_THM]),3,16,21,30,38;
                  LENGTH
                  (if (\(y,s). y = z) h
                   then CONS h (FILTER (\(y,s). y = z) t')
                   else FILTER (\(y,s). y = z) t') <=
                  1
                  ==> z = FST h \/ MEM z (MAP FST t')
                  ==> z,(if FST h = z then SND h else ASSOC z t') = h \/
                      MEM (z,(if FST h = z then SND h else ASSOC z t'))
                      t' [40]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "h:num#term"), (parse_term "h:num#term"))),3,16,21,30,39;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MAP; MEM; ASSOC; FILTER]),3,16,21,30,40;
                !env.
                    LENGTH (FILTER (\(y,(s :term)). y = z) env) <= 1
                    ==> MEM z (MAP FST env)
                    ==> MEM (z,ASSOC z env) env [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),3,16,21,28,29;
                LENGTH (FILTER (\(y,s). y = z) env) <= 1
                ==> MEM z (MAP FST env)
                ==> MEM (z,ASSOC z env) env [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC
  ((parse_term "env:(num#term)list"), (parse_term "env:(num#term)list"))),3,16,21,41;
                (!x. LENGTH (FILTER (\(y,s). y = x) env) <= 1)
                ==> MEM z (MAP FST env)
                ==> MEM (z,ASSOC z env) env [43]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z:num")))),3,16,21,42;
                CONFLICTFREE env
                ==> MEM z (MAP FST env)
                ==> MEM (z,ASSOC z env) env [44]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CONFLICTFREE]),3,16,21,43;
                MEM z (MAP FST env) ==> MEM (z,ASSOC z env) env [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC CONJUNCT2)),3,16,21,44;
                MEM (z,ASSOC z env) env [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "MEM z (MAP FST (env:(num#term)list))")),3,16,21,20,45;
                z IN FVT t /\ MEM (z,ASSOC z env) env [47]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT]),3,16,21,20,46;
                ?y. y IN FVT t /\ MEM (y,ASSOC z env) env [48]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z:num")),3,16,21,20,47;
                x = z
                ==> (if ?y. ASSOC z env = V y /\ RTC (EQV env) y x
                     then TT
                     else if ?y.
                                 y IN FVT (ASSOC z env) /\
                                 RTC (OCC env) y x
                          then Exception
                          else FF) =
                    (if z = x \/ (?y. EQV env z y /\ RTC (EQV env) y x)
                     then TT
                     else if z = x \/
                             (?y. OCC env z y /\ RTC (OCC env) y x)
                          then Exception
                          else FF) [49]
                proof
                  assume x = z [50];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,16,21,20,50;
                ~(x = z)
                ==> (if ?y. ASSOC z env = V y /\ RTC (EQV env) y x
                     then TT
                     else if ?y.
                                 y IN FVT (ASSOC z env) /\
                                 RTC (OCC env) y x
                          then Exception
                          else FF) =
                    (if z = x \/ (?y. EQV env z y /\ RTC (EQV env) y x)
                     then TT
                     else if z = x \/
                             (?y. OCC env z y /\ RTC (OCC env) y x)
                          then Exception
                          else FF) [51]
                proof
                  assume ~(x = z) [52];
                  !s. MEM (z,s) env = s = ASSOC z env [53]
                  proof
                    let s be term;
                    CONFLICTFREE ([] :(num#term)list)
                    ==> MEM z (MAP FST ([] :(num#term)list))
                    ==> MEM (z,s) ([] :(num#term)list) =
                        s =
                        ASSOC z ([] :(num#term)list) [54]
                      from REWRITE_TAC [MEM; MAP];
                    !h t.
                        (CONFLICTFREE t
                         ==> MEM z (MAP FST t)
                         ==> MEM (z,s) t = s = ASSOC z t)
                        ==> CONFLICTFREE (CONS h t)
                        ==> MEM z (MAP FST (CONS h t))
                        ==> MEM (z,s) (CONS h t) =
                            s =
                            ASSOC z (CONS h t) [55]
                    proof
                      let h be num#term;
                      let t be (num#term)list;
                      assume CONFLICTFREE (t :(num#term)list)
                             ==> MEM z (MAP FST (t :(num#term)list))
                             ==> MEM (z,s) (t :(num#term)list) =
                                 s =
                                 ASSOC z (t :(num#term)list) [56];
                      !x t'.
                          CONFLICTFREE
                          (CONS (x,t') (t :(num#term)list))
                          ==> z = FST (x,t') \/
                              MEM z (MAP FST (t :(num#term)list))
                          ==> (z,s = x,t' \/
                               MEM (z,s) (t :(num#term)list)) =
                              s =
                              ASSOC z (CONS (x,t') (t :(num#term)list)) [57]
                      proof
                        let x be num;
                        let t be term;
                        x = z
                        ==> CONFLICTFREE
                            (CONS (x,(t :term)) (t :(num#term)list))
                        ==> z = x \/
                            MEM z (MAP FST (t :(num#term)list))
                        ==> (z = x /\ s = (t :term) \/
                             MEM (z,s) (t :(num#term)list)) =
                            s =
                            (if x = z
                             then (t :term)
                             else ASSOC z (t :(num#term)list)) [58]
                        proof
                          assume x = z [59];
                          MEM (z,s) (t :(num#term)list)
                          ==> ~CONFLICTFREE
                               (CONS (z,(t :term)) (t :(num#term)list)) [60]
                          proof
                            assume MEM (z,s) (t :(num#term)list) [61];
                            MEM (z,s)
                            (FILTER (\(y,s). y = z)
                            (t :(num#term)list)) =
                            MEM (z,s) []
                            ==> F [62]
                              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MEM; MEM_FILTER]),56,59,61;
                            ~(FILTER (\(y,s). y = z)
                              (t :(num#term)list) =
                              []) [63]
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "MEM (z:num,s:term)")))),56,59,61,62;
                            ~(LENGTH
                              (FILTER (\(y,s). y = z)
                              (t :(num#term)list)) =
                              0) [64]
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH_EQ_NIL]),56,59,61,63;
                            ~(SUC
                              (LENGTH
                              (FILTER (\(y,s). y = z)
                              (t :(num#term)list))) <=
                              1) [65]
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH; ARITH_RULE (parse_term "~(SUC n <= 1) <=> ~(n = 0)")]),56,59,61,64;
                            LENGTH
                            (FILTER (\(y,s). y = z)
                            (CONS (z,(t :term)) (t :(num#term)list))) <=
                            1
                            ==> F [66]
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FILTER; LENGTH]),56,59,61,65;
                            ~(!x.
                                  LENGTH
                                  (FILTER (\(y,s). y = x)
                                  (CONS (z,(t :term))
                                  (t :(num#term)list))) <=
                                  1) [67]
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z:num")))),56,59,61,66;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CONFLICTFREE]),56,59,61,67;
                          CONFLICTFREE
                          (CONS (z,(t :term)) (t :(num#term)list))
                          ==> (s = (t :term) \/
                               MEM (z,s) (t :(num#term)list)) =
                              s =
                              (t :term) [68]
                            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> ~a) ==> (a ==> (c \\/ b <=> c))"))),56,59,60;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),56,59,68;
                        ~(x = z)
                        ==> CONFLICTFREE
                            (CONS (x,(t :term)) (t :(num#term)list))
                        ==> z = x \/
                            MEM z (MAP FST (t :(num#term)list))
                        ==> (z = x /\ s = (t :term) \/
                             MEM (z,s) (t :(num#term)list)) =
                            s =
                            (if x = z
                             then (t :term)
                             else ASSOC z (t :(num#term)list)) [69]
                        proof
                          assume ~(x = z) [70];
                          CONFLICTFREE
                          (CONS (x,(t :term)) (t :(num#term)list))
                          ==> MEM z (MAP FST (t :(num#term)list))
                          ==> MEM (z,s) (t :(num#term)list) =
                              s =
                              ASSOC z (t :(num#term)list) [71]
                          proof
                            assume CONFLICTFREE
                                   (CONS (x,(t :term))
                                   (t :(num#term)list)) [72];
                            !x'.
                                LENGTH
                                (if x = x'
                                 then CONS (x,(t :term))
                                      (FILTER (\(y,s). y = x')
                                      (t :(num#term)list))
                                 else FILTER (\(y,s). y = x')
                                      (t :(num#term)list)) <=
                                1
                                ==> LENGTH
                                    (FILTER (\(y,s). y = x')
                                    (t :(num#term)list)) <=
                                    1 [73]
                            proof
                              let x' be num;
                              x = x'
                              ==> LENGTH
                                  (CONS (x,(t :term))
                                  (FILTER (\(y,s). y = x')
                                  (t :(num#term)list))) <=
                                  1
                              ==> LENGTH
                                  (FILTER (\(y,s). y = x')
                                  (t :(num#term)list)) <=
                                  1 [74]
                              proof
                                assume x = x' [75];
                                SUC
                                (LENGTH
                                (FILTER (\(y,s). y = x')
                                (t :(num#term)list))) <=
                                1
                                ==> LENGTH
                                    (FILTER (\(y,s). y = x')
                                    (t :(num#term)list)) <=
                                    1 [76]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),56,70,75;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH]),56,70,75,76;
                              ~(x = x')
                              ==> LENGTH
                                  (FILTER (\(y,s). y = x')
                                  (t :(num#term)list)) <=
                                  1
                              ==> LENGTH
                                  (FILTER (\(y,s). y = x')
                                  (t :(num#term)list)) <=
                                  1 [77]
                              proof
                                assume ~(x = x') [78];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LENGTH]),56,70,78;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),56,70,74,77;
                            (!x'.
                                 LENGTH
                                 (if x = x'
                                  then CONS (x,(t :term))
                                       (FILTER (\(y,s). y = x')
                                       (t :(num#term)list))
                                  else FILTER (\(y,s). y = x')
                                       (t :(num#term)list)) <=
                                 1)
                            ==> (!x.
                                     LENGTH
                                     (FILTER (\(y,s). y = x)
                                     (t :(num#term)list)) <=
                                     1) [79]
                              by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_FORALL),56,70,73;
                            (!x'.
                                 LENGTH
                                 (FILTER (\(y,s). y = x')
                                 (CONS (x,(t :term))
                                 (t :(num#term)list))) <=
                                 1)
                            ==> CONFLICTFREE (t :(num#term)list) [80]
                              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CONFLICTFREE; MEM; FILTER]),56,70,79;
                            CONFLICTFREE (t :(num#term)list) [81]
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [CONFLICTFREE]))),56,70,72,80;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN (parse_term "CONFLICTFREE t") (fun th -> ASM_MESON_TAC [th])),56,70,72,81;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),56,70,71;
                        CONFLICTFREE
                        (CONS (x,(t :term)) (t :(num#term)list))
                        ==> z = x \/
                            MEM z (MAP FST (t :(num#term)list))
                        ==> (z = x /\ s = (t :term) \/
                             MEM (z,s) (t :(num#term)list)) =
                            s =
                            (if x = z
                             then (t :term)
                             else ASSOC z (t :(num#term)list)) [82]
                          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "x:num = z")),56,58,69;
                      qed
                        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FST; SND; PAIR_EQ; ASSOC]),56,82;
                      !p1 p2.
                          CONFLICTFREE
                          (CONS (p1,p2) (t :(num#term)list))
                          ==> z = FST (p1,p2) \/
                              MEM z (MAP FST (t :(num#term)list))
                          ==> (z,s = p1,p2 \/
                               MEM (z,s) (t :(num#term)list)) =
                              s =
                              ASSOC z
                              (CONS (p1,p2) (t :(num#term)list)) [83]
                        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "t:term"]),56,57;
                      !h.
                          CONFLICTFREE (CONS h (t :(num#term)list))
                          ==> z = FST h \/
                              MEM z (MAP FST (t :(num#term)list))
                          ==> (z,s = h \/
                               MEM (z,s) (t :(num#term)list)) =
                              s =
                              ASSOC z (CONS h (t :(num#term)list)) [84]
                        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [FORALL_PAIR_THM]),56,83;
                      CONFLICTFREE (CONS h (t :(num#term)list))
                      ==> z = FST h \/
                          MEM z (MAP FST (t :(num#term)list))
                      ==> (z,s = h \/ MEM (z,s) (t :(num#term)list)) =
                          s =
                          ASSOC z (CONS h (t :(num#term)list)) [85]
                        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "h:num#term"), (parse_term "h:num#term"))),56,84;
                    qed
                      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; MAP]),56,85;
                    !env.
                        CONFLICTFREE env
                        ==> MEM z (MAP FST env)
                        ==> MEM (z,s) env = s = ASSOC z env [86]
                      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),54,55;
                    CONFLICTFREE env
                    ==> MEM z (MAP FST env)
                    ==> MEM (z,s) env = s = ASSOC z env [87]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "env:(num#term)list"), (parse_term "env:(num#term)list"))),3,16,21,52,86;
                    MEM z (MAP FST env)
                    ==> MEM (z,s) env = s = ASSOC z env [88]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC CONJUNCT2)),3,16,21,52,87;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "MEM z (MAP FST (env:(num#term)list))")),3,16,21,20,52,88;
                  (?y. V y = ASSOC z env /\ RTC (EQV env) y x)
                  ==> TT =
                      (if T
                       then TT
                       else if ?y.
                                   (?t. t = ASSOC z env /\ y IN FVT t) /\
                                   RTC (OCC env) y x
                            then Exception
                            else FF) [89]
                  proof
                    assume ?y. V y = ASSOC z env /\ RTC (EQV env) y x [90];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,16,21,20,52,90;
                  ~(?y. V y = ASSOC z env /\ RTC (EQV env) y x)
                  ==> (if ?y.
                              y IN FVT (ASSOC z env) /\
                              RTC (OCC env) y x
                       then Exception
                       else FF) =
                      (if F
                       then TT
                       else if ?y.
                                   (?t. t = ASSOC z env /\ y IN FVT t) /\
                                   RTC (OCC env) y x
                            then Exception
                            else FF) [91]
                  proof
                    assume ~(?y.
                                 V y = ASSOC z env /\ RTC (EQV env) y x) [92];
                    (if ?y. y IN FVT (ASSOC z env) /\ RTC (OCC env) y x
                     then Exception
                     else FF) =
                    (if ?y.
                            (?t. t = ASSOC z env /\ y IN FVT t) /\
                            RTC (OCC env) y x
                     then Exception
                     else FF) [93]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [UNWIND_THM2]),3,16,21,20,52,92;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,16,21,20,52,92,93;
                  (if ?y. V y = ASSOC z env /\ RTC (EQV env) y x
                   then TT
                   else if ?y.
                               y IN FVT (ASSOC z env) /\
                               RTC (OCC env) y x
                        then Exception
                        else FF) =
                  (if ?y. V y = ASSOC z env /\ RTC (EQV env) y x
                   then TT
                   else if ?y.
                               (?t. t = ASSOC z env /\ y IN FVT t) /\
                               RTC (OCC env) y x
                        then Exception
                        else FF) [94]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,16,21,20,52,89,91;
                  (if ?y. ASSOC z env = V y /\ RTC (EQV env) y x
                   then TT
                   else if ?y.
                               y IN FVT (ASSOC z env) /\
                               RTC (OCC env) y x
                        then Exception
                        else FF) =
                  (if ?y. V y = ASSOC z env /\ RTC (EQV env) y x
                   then TT
                   else if ?y.
                               (?t. t = ASSOC z env /\ y IN FVT t) /\
                               RTC (OCC env) y x
                        then Exception
                        else FF) [95] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC
  ((o) ((o) ((o) ((o) LAND_CONV RATOR_CONV) LAND_CONV) BINDER_CONV) LAND_CONV)
  [EQ_SYM_EQ]),3,16,21,20,52,94;
                  (if ?y. ASSOC z env = V y /\ RTC (EQV env) y x
                   then TT
                   else if ?y.
                               y IN FVT (ASSOC z env) /\
                               RTC (OCC env) y x
                        then Exception
                        else FF) =
                  (if ?y. MEM (z,V y) env /\ RTC (EQV env) y x
                   then TT
                   else if ?y.
                               (?t. MEM (z,t) env /\ y IN FVT t) /\
                               RTC (OCC env) y x
                        then Exception
                        else FF) [96] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!s. MEM (z:num,s:term) env = (s = ASSOC z env)")
  (fun th -> REWRITE_TAC [th])),3,16,21,20,52,53,95;
                  (if ?y. ASSOC z env = V y /\ RTC (EQV env) y x
                   then TT
                   else if ?y.
                               y IN FVT (ASSOC z env) /\
                               RTC (OCC env) y x
                        then Exception
                        else FF) =
                  (if ?y. EQV env z y /\ RTC (EQV env) y x
                   then TT
                   else if ?y. OCC env z y /\ RTC (OCC env) y x
                        then Exception
                        else FF) [97]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [OCC; EQV]),3,16,21,20,52,96;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,16,21,20,52,97;
                (if ?y. ASSOC z env = V y /\ RTC (EQV env) y x
                 then TT
                 else if ?y.
                             y IN FVT (ASSOC z env) /\
                             RTC (OCC env) y x
                      then Exception
                      else FF) =
                (if z = x \/ (?y. EQV env z y /\ RTC (EQV env) y x)
                 then TT
                 else if z = x \/
                         (?y. OCC env z y /\ RTC (OCC env) y x)
                      then Exception
                      else FF) [98]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:num = z")),3,16,21,20,49,51;
                (if ?y. ASSOC z env = V y /\ RTC (EQV env) y x
                 then TT
                 else if ?y.
                             y IN FVT (ASSOC z env) /\
                             RTC (OCC env) y x
                      then Exception
                      else FF) =
                (if RTC (EQV env) z x
                 then TT
                 else if RTC (OCC env) z x then Exception else FF) [99]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [RTC_CASES_R]),3,16,21,20,98;
                (if ?y. ASSOC z env = V y /\ RTC (EQV env) y x
                 then TT
                 else if ?y.
                             y IN FVT (ASSOC z env) /\
                             RTC (OCC env) y x
                      then Exception
                      else FF) =
                (if RTC (EQV env) z x
                 then TT
                 else if ?y. y IN FVT (V z) /\ RTC (OCC env) y x
                      then Exception
                      else FF) [100]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; UNWIND_THM2]),3,16,21,20,99;
                istriv env x (ASSOC z env) =
                (if ?y. ASSOC z env = V y /\ RTC (EQV env) y x
                 then TT
                 else if ?y.
                             y IN FVT (ASSOC z env) /\
                             RTC (OCC env) y x
                      then Exception
                      else FF)
                ==> istriv env x (ASSOC z env) =
                    (if RTC (EQV env) z x
                     then TT
                     else if ?y. y IN FVT (V z) /\ RTC (OCC env) y x
                          then Exception
                          else FF) [101]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),3,16,21,20,100;
                ((?y. y IN FVT t /\ MEM (y,ASSOC z env) env)
                 ==> istriv env x (ASSOC z env) =
                     (if ?y. ASSOC z env = V y /\ RTC (EQV env) y x
                      then TT
                      else if ?y.
                                  y IN FVT (ASSOC z env) /\
                                  RTC (OCC env) y x
                           then Exception
                           else FF))
                ==> istriv env x (ASSOC z env) =
                    (if RTC (EQV env) z x
                     then TT
                     else if ?y. y IN FVT (V z) /\ RTC (OCC env) y x
                          then Exception
                          else FF) [102]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),3,16,21,20,48,101;
                istriv env x (ASSOC z env) =
                (if RTC (EQV env) z x
                 then TT
                 else if ?y. y IN FVT (V z) /\ RTC (OCC env) y x
                      then Exception
                      else FF) [103]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "ASSOC z (env:(num#term)list)")))),3,7,16,21,20,102;
                istriv env x
                (ASSOC (@y. z = y /\ MEM y (MAP FST env)) env) =
                (if RTC (EQV env) z x
                 then TT
                 else if ?y. y IN FVT (V z) /\ RTC (OCC env) y x
                      then Exception
                      else FF) [104] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(@y. (z = y) /\\ MEM y (MAP FST (env:(num#term)list))) = z")
  SUBST1_TAC),3,7,16,21,20,27,103;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [term_INJ; UNWIND_THM1]),3,7,16,21,20,104;
              istriv env x
              (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env) =
              (if ?y. t = V y /\ RTC (EQV env) y x
               then TT
               else if ?y. y IN FVT t /\ RTC (OCC env) y x
                    then Exception
                    else FF) [105]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "z:num") STRIP_ASSUME_TAC)),3,7,16,18,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,16,18,105;
            ~(?y. t = V y /\ MEM y (MAP FST env))
            ==> (if ?y. t = V y /\ MEM y (MAP FST env)
                 then istriv env x
                      (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env)
                 else if x IN FVT t
                      then Exception
                      else if ?y s.
                                  y IN FVT t /\
                                  MEM (y,s) env /\
                                  ~(istriv env x s = FF)
                           then Exception
                           else FF) =
                (if ?y. t = V y /\ RTC (EQV env) y x
                 then TT
                 else if ?y. y IN FVT t /\ RTC (OCC env) y x
                      then Exception
                      else FF) [106]
            proof
              assume ~(?y. t = V y /\ MEM y (MAP FST env)) [107];
              !y.
                  t = V y /\
                  (y = x \/
                   (?y'. MEM (y,V y') env /\ RTC (EQV env) y' x))
                  ==> t = V y /\ MEM y (MAP FST env) [108]
              proof
                let y be num;
                y = x
                ==> t = V y /\
                    (y = x \/
                     (?y'. MEM (y,V y') env /\ RTC (EQV env) y' x))
                ==> t = V y /\ MEM y (MAP FST env) [109]
                proof
                  assume y = x [110];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),3,7,16,110;
                ~(y = x)
                ==> t = V y /\
                    (y = x \/
                     (?y'. MEM (y,V y') env /\ RTC (EQV env) y' x))
                ==> t = V y /\ MEM y (MAP FST env) [111]
                proof
                  assume ~(y = x) [112];
                  t = V y /\
                  (?y'. MEM (y,V y') env /\ RTC (EQV env) y' x)
                  ==> t = V y /\ (?x. MEM x env /\ y = FST x) [113]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [FST]),3,7,16,112;
                  t = V y /\
                  (?y'. MEM (y,V y') env /\ RTC (EQV env) y' x)
                  ==> t = V y /\ MEM y (MAP FST env) [114]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MEM_MAP]),3,7,16,112,113;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,16,112,114;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y = x:num")),3,7,16,109,111;
              (?y.
                   t = V y /\
                   (y = x \/
                    (?y'. MEM (y,V y') env /\ RTC (EQV env) y' x)))
              ==> (?y. t = V y /\ MEM y (MAP FST env)) [115]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,7,16,108;
              (?y.
                   t = V y /\
                   (y = x \/ (?y'. EQV env y y' /\ RTC (EQV env) y' x)))
              ==> (?y. t = V y /\ MEM y (MAP FST env)) [116]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EQV]),3,7,16,115;
              (?y. t = V y /\ RTC (EQV env) y x)
              ==> (?y. t = V y /\ MEM y (MAP FST env)) [117]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),3,7,16,116;
              ~(?y. t = V y /\ MEM y (MAP FST env))
              ==> ~(?y. t = V y /\ RTC (EQV env) y x) [118]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~a ==> ~b <=> b ==> a")]),3,7,16,117;
              ~(?y. t = V y /\ RTC (EQV env) y x) [119]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "~(?y. (t = V y) /\\ MEM y (MAP FST (env:(num#term)list)))")),3,7,16,107,118;
              ~(?y. t = V y /\ RTC (EQV env) y x)
              ==> (if x IN FVT t
                   then Exception
                   else if ?y s.
                               y IN FVT t /\
                               MEM (y,s) env /\
                               ~(istriv env x s = FF)
                        then Exception
                        else FF) =
                  (if ?y. t = V y /\ RTC (EQV env) y x
                   then TT
                   else if ?y. y IN FVT t /\ RTC (OCC env) y x
                        then Exception
                        else FF) [120]
              proof
                assume ~(?y. t = V y /\ RTC (EQV env) y x) [121];
                x IN FVT t
                ==> (if x IN FVT t
                     then Exception
                     else if ?y s.
                                 y IN FVT t /\
                                 MEM (y,s) env /\
                                 ~(istriv env x s = FF)
                          then Exception
                          else FF) =
                    (if ?y. y IN FVT t /\ RTC (OCC env) y x
                     then Exception
                     else FF) [122]
                proof
                  assume x IN FVT t [123];
                  ?y. y IN FVT t /\ RTC (OCC env) y x [124]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RTC_REFL]),3,7,16,107,121,123;
                  Exception =
                  (if ?y. y IN FVT t /\ RTC (OCC env) y x
                   then Exception
                   else FF) [125] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "?y. y IN FVT t /\\ RTC (OCC env) y x")
  (fun th -> REWRITE_TAC [th])),3,7,16,107,121,123,124;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,16,107,121,123,125;
                ~(x IN FVT t)
                ==> (if x IN FVT t
                     then Exception
                     else if ?y s.
                                 y IN FVT t /\
                                 MEM (y,s) env /\
                                 ~(istriv env x s = FF)
                          then Exception
                          else FF) =
                    (if ?y. y IN FVT t /\ RTC (OCC env) y x
                     then Exception
                     else FF) [126]
                proof
                  assume ~(x IN FVT t) [127];
                  !y.
                      (?s.
                           y IN FVT t /\
                           MEM (y,s) env /\
                           ~(istriv env x s = FF)) =
                      (y IN FVT t /\ RTC (OCC env) y x) [128]
                  proof
                    let y be num;
                    y IN FVT t
                    ==> (?s. MEM (y,s) env /\ ~(istriv env x s = FF)) =
                        RTC (OCC env) y x [129]
                    proof
                      assume y IN FVT t [130];
                      y = x
                      ==> (?s. MEM (y,s) env /\ ~(istriv env x s = FF)) =
                          (y = x \/
                           (?y'. OCC env y y' /\ RTC (OCC env) y' x)) [131]
                      proof
                        assume y = x [132];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,7,16,107,121,127,130,132;
                      ~(y = x)
                      ==> (?s. MEM (y,s) env /\ ~(istriv env x s = FF)) =
                          (y = x \/
                           (?y'. OCC env y y' /\ RTC (OCC env) y' x)) [133]
                      proof
                        assume ~(y = x) [134];
                        !s.
                            (MEM (y,s) env /\ ~(istriv env x s = FF)) =
                            (MEM (y,s) env /\
                             (?y'. y' IN FVT s /\ RTC (OCC env) y' x)) [135]
                        proof
                          let s be term;
                          MEM (y,s) env
                          ==> ~(istriv env x s = FF) =
                              (?y'. y' IN FVT s /\ RTC (OCC env) y' x) [136]
                          proof
                            assume MEM (y,s) env [137];
                            ?y. y IN FVT t /\ MEM (y,s) env [138]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,16,107,121,127,130,134,137;
                            (?y. s = V y /\ RTC (EQV env) y x)
                            ==> ~((if ?y. s = V y /\ RTC (EQV env) y x
                                   then TT
                                   else if ?y.
                                               y IN FVT s /\
                                               RTC (OCC env) y x
                                        then Exception
                                        else FF) =
                                  FF) =
                                (?y'.
                                     y' IN FVT s /\ RTC (OCC env) y' x) [139]
                            proof
                              assume ?y. s = V y /\ RTC (EQV env) y x [140];
                              !z.
                                  RTC (EQV env) z x
                                  ==> s = V z
                                  ==> (?y'.
                                           y' IN FVT s /\
                                           RTC (OCC env) y' x) [141]
                              proof
                                let z be num;
                                assume RTC (EQV env) z x [142];
                                assume s = V z [143];
                                RTC (OCC env) z x [144]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RTC_MONO; EQV_IMP_OCC]),3,16,107,121,127,130,134,137,143,142;
                                z IN FVT s /\ RTC (OCC env) z x [145]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT; IN_INSERT]),3,16,107,121,127,130,134,137,143,142,144;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z:num")),3,16,107,121,127,130,134,137,143,142,145;
                              ?y'. y' IN FVT s /\ RTC (OCC env) y' x [146]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "z:num") STRIP_ASSUME_TAC)),3,16,107,121,127,130,134,137,140,141;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [retval_DISTINCT]),3,16,107,121,127,130,134,137,140,146;
                            ~(?y. s = V y /\ RTC (EQV env) y x)
                            ==> ~((if ?y. s = V y /\ RTC (EQV env) y x
                                   then TT
                                   else if ?y.
                                               y IN FVT s /\
                                               RTC (OCC env) y x
                                        then Exception
                                        else FF) =
                                  FF) =
                                (?y'.
                                     y' IN FVT s /\ RTC (OCC env) y' x) [147]
                            proof
                              assume ~(?y.
                                           s = V y /\ RTC (EQV env) y x) [148];
                              (?y. y IN FVT s /\ RTC (OCC env) y x)
                              ==> ~(Exception = FF) = T [149]
                              proof
                                assume ?y.
                                           y IN FVT s /\
                                           RTC (OCC env) y x [150];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [retval_DISTINCT]),3,16,107,121,127,130,134,137,148,150;
                              ~(?y. y IN FVT s /\ RTC (OCC env) y x)
                              ==> ~(FF = FF) = F [151]
                              proof
                                assume ~(?y.
                                             y IN FVT s /\
                                             RTC (OCC env) y x) [152];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [retval_DISTINCT]),3,16,107,121,127,130,134,137,148,152;
                              ~((if ?y. y IN FVT s /\ RTC (OCC env) y x
                                 then Exception
                                 else FF) =
                                FF) =
                              (?y'. y' IN FVT s /\ RTC (OCC env) y' x) [153]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,16,107,121,127,130,134,137,148,149,151;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [retval_DISTINCT]),3,16,107,121,127,130,134,137,148,153;
                            ~((if ?y. s = V y /\ RTC (EQV env) y x
                               then TT
                               else if ?y.
                                           y IN FVT s /\
                                           RTC (OCC env) y x
                                    then Exception
                                    else FF) =
                              FF) =
                            (?y'. y' IN FVT s /\ RTC (OCC env) y' x) [154]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?y. (s = V y) /\\ RTC (EQV env) y x")),3,16,107,121,127,130,134,137,139,147;
                            istriv env x s =
                            (if ?y. s = V y /\ RTC (EQV env) y x
                             then TT
                             else if ?y.
                                         y IN FVT s /\
                                         RTC (OCC env) y x
                                  then Exception
                                  else FF)
                            ==> ~(istriv env x s = FF) =
                                (?y'.
                                     y' IN FVT s /\ RTC (OCC env) y' x) [155]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),3,16,107,121,127,130,134,137,154;
                            ((?y. y IN FVT t /\ MEM (y,s) env)
                             ==> istriv env x s =
                                 (if ?y. s = V y /\ RTC (EQV env) y x
                                  then TT
                                  else if ?y.
                                              y IN FVT s /\
                                              RTC (OCC env) y x
                                       then Exception
                                       else FF))
                            ==> ~(istriv env x s = FF) =
                                (?y'.
                                     y' IN FVT s /\ RTC (OCC env) y' x) [156]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,16,107,121,127,130,134,137,138,155;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "s:term")))),3,7,16,107,121,127,130,134,137,156;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> (a /\\ b <=> a /\\ c)"))),3,7,16,107,121,127,130,134,136;
                        !x'.
                            (MEM (y,x') env /\ ~(istriv env x x' = FF)) =
                            (MEM (y,x') env /\
                             (?y'. y' IN FVT x' /\ RTC (OCC env) y' x)) [157]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "s:term")),3,7,16,107,121,127,130,134,135;
                        (\s. MEM (y,s) env /\ ~(istriv env x s = FF)) =
                        (\t.
                             MEM (y,t) env /\
                             (?y'. y' IN FVT t /\ RTC (OCC env) y' x)) [158]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),3,7,16,107,121,127,130,134,157;
                        (?s. MEM (y,s) env /\ ~(istriv env x s = FF)) =
                        (?t.
                             MEM (y,t) env /\
                             (?y'. y' IN FVT t /\ RTC (OCC env) y' x)) [159]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,7,16,107,121,127,130,134,158;
                        (?s. MEM (y,s) env /\ ~(istriv env x s = FF)) =
                        (?t y'.
                             (MEM (y,t) env /\ y' IN FVT t) /\
                             RTC (OCC env) y' x) [160]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM]),3,7,16,107,121,127,130,134,159;
                        (?s. MEM (y,s) env /\ ~(istriv env x s = FF)) =
                        (?y' t.
                             (MEM (y,t) env /\ y' IN FVT t) /\
                             RTC (OCC env) y' x) [161]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),3,7,16,107,121,127,130,134,160;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [OCC; LEFT_AND_EXISTS_THM]),3,7,16,107,121,127,130,134,161;
                      (?s. MEM (y,s) env /\ ~(istriv env x s = FF)) =
                      (y = x \/
                       (?y'. OCC env y y' /\ RTC (OCC env) y' x)) [162]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y = x:num")),3,7,16,107,121,127,130,131,133;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [RTC_CASES_R]),3,7,16,107,121,127,130,162;
                    (y IN FVT t /\
                     (?s. MEM (y,s) env /\ ~(istriv env x s = FF))) =
                    (y IN FVT t /\ RTC (OCC env) y x) [163]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> (a /\\ b <=> a /\\ c)"))),3,7,16,107,121,127,129;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM]),3,7,16,107,121,127,163;
                  !x'.
                      (?s.
                           x' IN FVT t /\
                           MEM (x',s) env /\
                           ~(istriv env x s = FF)) =
                      (x' IN FVT t /\ RTC (OCC env) x' x) [164]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),3,7,16,107,121,127,128;
                  (\y.
                       ?s.
                           y IN FVT t /\
                           MEM (y,s) env /\
                           ~(istriv env x s = FF)) =
                  (\y. y IN FVT t /\ RTC (OCC env) y x) [165]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),3,7,16,107,121,127,164;
                  (?y s.
                       y IN FVT t /\
                       MEM (y,s) env /\
                       ~(istriv env x s = FF)) =
                  (?y. y IN FVT t /\ RTC (OCC env) y x) [166]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,7,16,107,121,127,165;
                  (COND :bool->retval->retval->retval)
                  (?y s.
                       y IN FVT t /\
                       MEM (y,s) env /\
                       ~(istriv env x s = FF)) =
                  (COND :bool->retval->retval->retval)
                  (?y. y IN FVT t /\ RTC (OCC env) y x) [167]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,7,16,107,121,127,166;
                  COND
                  (?y s.
                       y IN FVT t /\
                       MEM (y,s) env /\
                       ~(istriv env x s = FF))
                  Exception =
                  COND (?y. y IN FVT t /\ RTC (OCC env) y x) Exception [168]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),3,7,16,107,121,127,167;
                  (if ?y s.
                          y IN FVT t /\
                          MEM (y,s) env /\
                          ~(istriv env x s = FF)
                   then Exception
                   else FF) =
                  (if ?y. y IN FVT t /\ RTC (OCC env) y x
                   then Exception
                   else FF) [169]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),3,7,16,107,121,127,168;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,16,107,121,127,169;
                (if x IN FVT t
                 then Exception
                 else if ?y s.
                             y IN FVT t /\
                             MEM (y,s) env /\
                             ~(istriv env x s = FF)
                      then Exception
                      else FF) =
                (if ?y. y IN FVT t /\ RTC (OCC env) y x
                 then Exception
                 else FF) [170]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x IN FVT(t)")),3,7,16,107,121,122,126;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,16,107,121,170;
              (if x IN FVT t
               then Exception
               else if ?y s.
                           y IN FVT t /\
                           MEM (y,s) env /\
                           ~(istriv env x s = FF)
                    then Exception
                    else FF) =
              (if ?y. t = V y /\ RTC (EQV env) y x
               then TT
               else if ?y. y IN FVT t /\ RTC (OCC env) y x
                    then Exception
                    else FF) [171]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(?y. (t = V y) /\\ RTC (EQV env) y x)") ASSUME_TAC),3,7,16,107,119,120;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,16,107,171;
            (if ?y. t = V y /\ MEM y (MAP FST env)
             then istriv env x
                  (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env)
             else if x IN FVT t
                  then Exception
                  else if ?y s.
                              y IN FVT t /\
                              MEM (y,s) env /\
                              ~(istriv env x s = FF)
                       then Exception
                       else FF) =
            (if ?y. t = V y /\ RTC (EQV env) y x
             then TT
             else if ?y. y IN FVT t /\ RTC (OCC env) y x
                  then Exception
                  else FF) [172]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term "?y. (t = V y) /\\ MEM y (MAP FST (env:(num#term)list))")),3,7,16,17,106;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,16,172;
          (if t = V x
           then TT
           else if ?y. t = V y /\ MEM y (MAP FST env)
                then istriv env x
                     (ASSOC (@y. t = V y /\ MEM y (MAP FST env)) env)
                else if x IN FVT t
                     then Exception
                     else if ?y s.
                                 y IN FVT t /\
                                 MEM (y,s) env /\
                                 ~(istriv env x s = FF)
                          then Exception
                          else FF) =
          (if ?y. t = V y /\ RTC (EQV env) y x
           then TT
           else if ?y. y IN FVT t /\ RTC (OCC env) y x
                then Exception
                else FF) [173]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "t = V x")),3,7,8,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM (fun th -> ONCE_REWRITE_TAC [MATCH_MP istriv_raw th])),3,7,173;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),3,6;
      (!P.
           (!x.
                (!y. (?y'. y' IN FVT x /\ MEM (y',y) env) ==> P y)
                ==> P x)
           ==> (!x. P x))
      ==> (!t.
               istriv env x t =
               (if ?y. t = V y /\ RTC (EQV env) y x
                then TT
                else if ?y. y IN FVT t /\ RTC (OCC env) y x
                     then Exception
                     else FF)) [174]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN MATCH_MP_TAC),3,5;
      WF (\s t. ?y. y IN FVT t /\ MEM (y,s) env)
      ==> (!t.
               istriv env x t =
               (if ?y. t = V y /\ RTC (EQV env) y x
                then TT
                else if ?y. y IN FVT t /\ RTC (OCC env) y x
                     then Exception
                     else FF)) [175]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [WF_IND]),3,174;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) ((o) MP_TAC (MATCH_MP LOOPFREE_WF_TERM)) CONJUNCT1)),3,175;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Wellfoundedness lemmas.                                                   *)
(* ------------------------------------------------------------------------- *)

let SUB1 = new_definition
  `SUB1 s t <=> ?f args. (t = Fn f args) /\ MEM s args`;;

let WF_SUB1 = Miz3_inline.prove
 (`WF(SUB1)`,
  ("@binding:Logic/unif.ml:859:4:WF_SUB1:0", {miz|WF SUB1 [1]
proof
  !P.
      (!x. (!y f args. x = Fn f args /\ MEM y args ==> P y) ==> P x)
      ==> (!x. P x) [2]
  proof
    let P be term->bool;
    (!x. (!y f args. x = Fn f args /\ MEM y args ==> P y) ==> P x) ==> (!x. P x) [3]
    proof
      assume !x.
                 (!y f args. x = Fn f args /\ MEM y args ==> P y)
                 ==> P x [4];
      !v. P (V v) [5]
      proof
        let v be num;
        !y f args. V v = Fn f args /\ MEM y args ==> P y [6]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [term_DISTINCT; term_INJ]),4;
      qed by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,6;
      !s l. ALL P l ==> P (Fn s l) [7]
      proof
        let s be num;
        let l be (term)list;
        assume ALL P l [8];
        (!x. MEM x l ==> P x)
        ==> (!y f args. (s = f /\ l = args) /\ MEM y args ==> P y) [9]
        proof
          assume !x. MEM x l ==> P x [10];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,10;
        !y f args. (s = f /\ l = args) /\ MEM y args ==> P y [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM ALL_MEM])),4,8,9;
        !y f args. Fn s l = Fn f args /\ MEM y args ==> P y [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [term_DISTINCT; term_INJ]),4,8,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,8,12;
      (!v. P (V v)) /\ (!s l. ALL P l ==> P (Fn s l)) [13]
        by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),4,5,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC term_INDUCT),4,13;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [WF_IND; SUB1; LEFT_IMP_EXISTS_THM]),2;
|miz}));;

let RTC_SUB1 = Miz3_inline.prove
 (`!x t. RTC(SUB1) (V x) t <=> x IN FVT(t)`,
  ("@binding:Logic/unif.ml:867:4:RTC_SUB1:0", {miz|forall x t. RTC SUB1 (V x) t <=> x IN FVT t
proof
  let x be num;
  (forall v. RTC SUB1 (V x) (V v) <=> x = v) /\
  (forall s l.
       ALL (\t. RTC SUB1 (V x) t <=> x IN FVT t) l
       ==> (RTC SUB1 (V x) (Fn s l) <=> EX (\s. x IN s) (MAP FVT l))) [sufficient2]
  proof
    thus forall v. RTC SUB1 (V x) (V v) <=> x = v
    proof
      let v be num;
    qed by (ONCE_REWRITE_TAC [RTC_CASES_L] THEN REWRITE_TAC [SUB1; term_INJ; term_DISTINCT]);
    thus forall s l.
        ALL (\t. RTC SUB1 (V x) t <=> x IN FVT t) l
        ==> (RTC SUB1 (V x) (Fn s l) <=> EX (\s. x IN s) (MAP FVT l))
    proof
      let s be num;
      let l be (term)list;
      assume ALL (\t. RTC SUB1 (V x) t <=> x IN FVT t) l [hyp];
      exists y.
          ((exists y.
                RTC SUB1 (V x) y /\
                (exists f args. (s = f /\ l = args) /\ MEM y args)) <=>
           y) /\
          (y <=> EX (\s. x IN s) (MAP FVT l)) [sufficient5]
      proof
        take exists y. RTC SUB1 (V x) y /\ MEM y l;
        thus (exists y.
             RTC SUB1 (V x) y /\
             (exists f args. (s = f /\ l = args) /\ MEM y args)) <=>
        (exists y. RTC SUB1 (V x) y /\ MEM y l) by MESON_TAC [], hyp;
        thus (exists y. RTC SUB1 (V x) y /\ MEM y l) <=> EX (\s. x IN s) (MAP FVT l)
        proof
          (exists y. RTC SUB1 (V x) y /\ MEM y l) <=> EX (\x'. x IN FVT x') l [sufficient6] by (FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (MATCH_MP ALL_ADHOC)) THEN REWRITE_TAC [EX_MEM]), hyp;
        qed by REWRITE_TAC [EX_MAP; o_DEF], sufficient6;
      end;
      (exists y.
           RTC SUB1 (V x) y /\
           (exists f args. (s = f /\ l = args) /\ MEM y args)) <=>
      EX (\s. x IN s) (MAP FVT l) [sufficient4] by MATCH_MP_TAC EQ_TRANS, sufficient5;
      V x = Fn s l \/ (exists y. RTC SUB1 (V x) y /\ SUB1 y (Fn s l)) <=>
      EX (\s. x IN s) (MAP FVT l) [sufficient3] by REWRITE_TAC [SUB1; term_INJ; term_DISTINCT], sufficient4;
    qed by ONCE_REWRITE_TAC [RTC_CASES_L], sufficient3;
  end;
  (forall v. RTC SUB1 (V x) (V v) <=> x IN FVT (V v)) /\
  (forall s l.
       ALL (\t. RTC SUB1 (V x) t <=> x IN FVT t) l
       ==> (RTC SUB1 (V x) (Fn s l) <=> x IN FVT (Fn s l))) [sufficient] by REWRITE_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; IN_LIST_UNION], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let WF_SUBCOMPONENT = Miz3_inline.prove
 (`LOOPFREE(env) ==> WF(\s t. ?x. MEM (x,s) env /\ RTC(SUB1) (V x) t)`,
  ("@binding:Logic/unif.ml:880:4:WF_SUBCOMPONENT:0", {miz|parameter env be (num#term)list;
LOOPFREE env ==> WF (\s t. exists x. MEM (x,s) env /\ RTC SUB1 (V x) t)
proof
  LOOPFREE env ==> WF (\s t. exists x. MEM (x,s) env /\ x IN FVT t) [sufficient] by (ONCE_REWRITE_TAC [CONJ_SYM] THEN REWRITE_TAC [LOOPFREE_WF_TERM]);
qed by REWRITE_TAC [RTC_SUB1], sufficient;
|miz}));;

let WF_DESCENT = Miz3_inline.prove
 (`LOOPFREE(env)
   ==> WF(\s t. (?x. (t = V x) /\ MEM (x,s) env) \/
                (?f args. (t = Fn f args) /\ MEM s args))`,
  ("@binding:Logic/unif.ml:885:4:WF_DESCENT:0", {miz|parameter env be (num#term)list;
LOOPFREE env
==> WF
    (\s t.
         (exists x. t = V x /\ MEM (x,s) env) \/
         (exists f args. t = Fn f args /\ MEM s args))
proof
  assume LOOPFREE env [hyp];
  WF (\s t. exists x z. (z = V x /\ MEM (x,s) env) /\ RTC SUB1 z t) [sufficient7] by (REWRITE_TAC [GSYM CONJ_ASSOC; UNWIND_THM2] THEN ASM_SIMP_TAC [WF_SUBCOMPONENT]), hyp;
  WF (\s t. exists z x. (z = V x /\ MEM (x,s) env) /\ RTC SUB1 z t) [sufficient6] by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient7;
  WF
  (\s t. exists z. (exists x. z = V x /\ MEM (x,s) env) /\ RTC SUB1 z t) [sufficient5] by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient6;
  WF SUB1 /\
  WF
  (\s t. exists z. (exists x. z = V x /\ MEM (x,s) env) /\ RTC SUB1 z t) [sufficient4] by REWRITE_TAC [WF_SUB1], sufficient5;
  WF (\s t. SUB1 s t) /\
  WF
  (\s t.
       exists z.
           (exists x. z = V x /\ MEM (x,s) env) /\
           RTC (\s t. SUB1 s t) z t) [sufficient3] by CONV_TAC (TOP_DEPTH_CONV ETA_CONV), hyp, sufficient4;
  WF (\s t. exists f args. t = Fn f args /\ MEM s args) /\
  WF
  (\s t.
       exists z.
           (exists x. z = V x /\ MEM (x,s) env) /\
           RTC (\s t. exists f args. t = Fn f args /\ MEM s args) z t) [sufficient2] by REWRITE_TAC [GSYM SUB1], sufficient3;
  WF
  (\s t.
       (exists f args. t = Fn f args /\ MEM s args) \/
       (exists x. t = V x /\ MEM (x,s) env)) [sufficient] by MATCH_MP_TAC WF_DISJ, sufficient2;
qed by ONCE_REWRITE_TAC [DISJ_SYM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Existence of unify.                                                       *)
(* ------------------------------------------------------------------------- *)

let termcases = new_recursive_definition term_RECURSION
  `(termcases cv cf (V v) = cv v) /\
   (termcases cv cf (Fn f args) = cf f args)`;;

let tpcases_def = new_definition
  `tpcases c1 c2 c3 (t1,t2) =
        termcases (\v1. termcases
                            (\v2. c2 v1 (V v2))
                            (\f2 args2. c2 v1 (Fn f2 args2)) t2)
                  (\f1 args1. termcases
                                (\v2. c3 f1 args1 v2)
                                (\f2 args2. c1 f1 args1 f2 args2) t2)
                  t1`;;

let tpcases = Miz3_inline.prove
 (`(tpcases c1 c2 c3 (Fn f1 args1,Fn f2 args2) = c1 f1 args1 f2 args2) /\
   (tpcases c1 c2 c3 (V v1,t2) = c2 v1 t2) /\
   (tpcases c1 c2 c3 (Fn f1 args1,V v2) = c3 f1 args1 v2)`,
  ("@binding:Logic/unif.ml:914:4:tpcases:0", {miz|parameter f2 v1 f1 v2 be num;
parameter args2 args1 be (term)list;
parameter t2 be term;
parameter c1 be num->(term)list->num->(term)list->?209580;
parameter c2 be num->term->?209580;
parameter c3 be num->(term)list->num->?209580;
tpcases c1 c2 c3 (Fn f1 args1,Fn f2 args2) = c1 f1 args1 f2 args2 /\
tpcases c1 c2 c3 (V v1,t2) = c2 v1 t2 /\
tpcases c1 c2 c3 (Fn f1 args1,V v2) = c3 f1 args1 v2
proof
  (forall v.
       tpcases c1 c2 c3 (Fn f1 args1,Fn f2 args2) = c1 f1 args1 f2 args2 /\
       tpcases c1 c2 c3 (V v1,V v) = c2 v1 (V v) /\
       tpcases c1 c2 c3 (Fn f1 args1,V v2) = c3 f1 args1 v2) /\
  (forall s l.
       ALL
       (\t2.
            tpcases c1 c2 c3 (Fn f1 args1,Fn f2 args2) =
            c1 f1 args1 f2 args2 /\
            tpcases c1 c2 c3 (V v1,t2) = c2 v1 t2 /\
            tpcases c1 c2 c3 (Fn f1 args1,V v2) = c3 f1 args1 v2)
       l
       ==> tpcases c1 c2 c3 (Fn f1 args1,Fn f2 args2) =
           c1 f1 args1 f2 args2 /\
           tpcases c1 c2 c3 (V v1,Fn s l) = c2 v1 (Fn s l) /\
           tpcases c1 c2 c3 (Fn f1 args1,V v2) = c3 f1 args1 v2) [sufficient2] by REWRITE_TAC [tpcases_def; termcases];
  forall t2.
      tpcases c1 c2 c3 (Fn f1 args1,Fn f2 args2) = c1 f1 args1 f2 args2 /\
      tpcases c1 c2 c3 (V v1,t2) = c2 v1 t2 /\
      tpcases c1 c2 c3 (Fn f1 args1,V v2) = c3 f1 args1 v2 [sufficient] by MATCH_MP_TAC term_INDUCT, sufficient2;
qed by SPEC_TAC (`t2:term`, `t2:term`), sufficient;
|miz}));;

let MLEFT = new_definition
  `MLEFT (env,eqs) =
       CARD(FVT(Fn 0 (MAP FST eqs)) UNION
            FVT(Fn 0 (MAP SND eqs)) UNION
            FVT(Fn 0 (MAP SND env)) UNION
            FVT(Fn 0 (MAP (V o FST) env))) -
       CARD(FVT(Fn 0 (MAP (V o FST) env)))`;;

let CRIGHT = new_definition
  `CRIGHT (env',eqs') (env,eqs) <=>
         LOOPFREE(env) /\
         (env' = env) /\
         ((?f args1 args2 oth.
                (LENGTH args1 = LENGTH args2) /\
                (eqs = CONS (Fn f args1,Fn f args2) oth) /\
                (eqs' = APPEND (ZIP args1 args2) oth)) \/
          (?x t oth. (eqs = CONS (V x,t) oth) /\
                     (MEM x (MAP FST env) /\
                      (eqs' = CONS (ASSOC x env,t) oth) \/
                      ~(MEM x (MAP FST env)) /\
                      (istriv env x t = TT) /\
                      (eqs' = oth))) \/
          (?x f args oth. (eqs = CONS (Fn f args,V x) oth) /\
                          (eqs' = CONS (V x,Fn f args) oth)))`;;

let CALLORDER = new_definition
  `CALLORDER (env',eqs') (env,eqs) <=>
        MEASURE MLEFT (env',eqs') (env,eqs) \/
        CRIGHT (env',eqs') (env,eqs)`;;

let PAIRED_ETA_THM = Miz3_inline.prove
 (`!g:A#B->C. (\(p1,p2). g (p1,p2)) = g`,
  ("@binding:Logic/unif.ml:951:4:PAIRED_ETA_THM:0", {miz|!(g:A#B->C). ((\(p1,p2). g (p1,p2)) = g) by REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM];
|miz}));;

let WF_CRIGHT = Miz3_inline.prove
 (`WF CRIGHT`,
  ("@binding:Logic/unif.ml:956:4:WF_CRIGHT:0", {miz|WF CRIGHT
proof
  CRIGHT = (\(env',eqs') (env,eqs). CRIGHT (env',eqs') (env,eqs)) [first]
  proof
    ((((=) :((num#term)list#(term#term)list->(num#term)list#(term#term)list->bool)->((num#term)list#(term#term)list->(num#term)list#(term#term)list->bool)->bool)
      (CRIGHT :(num#term)list#(term#term)list->(num#term)list#(term#term)list->bool))
     (\(_613719 :(num#term)list#(term#term)list).
      (\(_613721 :(num#term)list#(term#term)list).
       (((CRIGHT :(num#term)list#(term#term)list->(num#term)list#(term#term)list->bool)
         (_613719 :(num#term)list#(term#term)list))
        (_613721 :(num#term)list#(term#term)list))))) [sufficient] by (CONV_TAC (TOP_DEPTH_CONV ETA_CONV) THEN REFL_TAC);
  qed by REWRITE_TAC [PAIRED_ETA_THM], sufficient;
  WF (\(env',eqs') (env,eqs). CRIGHT (env',eqs') (env,eqs)) [second]
  proof
    forall env.
        LOOPFREE env
        ==> WF
            ((\env eqs' eqs.
                  (exists f args1 args2 oth.
                       LENGTH args1 = LENGTH args2 /\
                       eqs = CONS (Fn f args1,Fn f args2) oth /\
                       eqs' = APPEND (ZIP args1 args2) oth) \/
                  (exists x t oth.
                       eqs = CONS (V x,t) oth /\
                       (MEM x (MAP FST env) /\
                        eqs' = CONS (ASSOC x env,t) oth \/
                        ~MEM x (MAP FST env) /\
                        istriv env x t = TT /\
                        eqs' = oth)) \/
                  (exists x f args oth.
                       eqs = CONS (Fn f args,V x) oth /\
                       eqs' = CONS (V x,Fn f args) oth))
            env) [sufficient3]
    proof
      let env be (num#term)list;
      assume LOOPFREE env [hyp];
      WF
      (\s t.
           (exists x. t = V x /\ MEM (x,s) env) \/
           (exists f args. t = Fn f args /\ MEM s args)) [fact] by MATCH_MP WF_DESCENT, hyp;
      forall s t z.
          ~(((exists f args. s = Fn f args) /\ (exists x. t = V x)) /\
            (exists f args. t = Fn f args) /\
            (exists x. z = V x)) [first2] by MESON_TAC [term_DISTINCT], hyp;
      WF
      (\(x1,y1) (x2,y2).
           (exists f args. x2 = Fn f args /\ MEM x1 args) /\
           (exists f args. y2 = Fn f args /\ MEM y1 args) \/
           (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
           ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
           x1 = y2 /\
           x2 = y1)
      ==> WF
          (\eqs' eqs.
               (exists f args1 args2 oth.
                    LENGTH args1 = LENGTH args2 /\
                    eqs = CONS (Fn f args1,Fn f args2) oth /\
                    eqs' = APPEND (ZIP args1 args2) oth) \/
               (exists x t oth.
                    eqs = CONS (V x,t) oth /\
                    (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
                     ~MEM x (MAP FST env) /\
                     istriv env x t = TT /\
                     eqs' = oth)) \/
               (exists x f args oth.
                    eqs = CONS (Fn f args,V x) oth /\
                    eqs' = CONS (V x,Fn f args) oth)) [second2]
      proof
        now [sufficient11]
          let eqs2 eqs1 be (term#term)list;
          thus (\eqs' eqs.
               (exists f args1 args2 oth.
                    LENGTH args1 = LENGTH args2 /\
                    eqs = CONS (Fn f args1,Fn f args2) oth /\
                    eqs' = APPEND (ZIP args1 args2) oth) \/
               (exists x t oth.
                    eqs = CONS (V x,t) oth /\
                    (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
                     ~MEM x (MAP FST env) /\ istriv env x t = TT /\ eqs' = oth)) \/
               (exists x f args oth.
                    eqs = CONS (Fn f args,V x) oth /\
                    eqs' = CONS (V x,Fn f args) oth))
          eqs2
          eqs1
          ==> (\l1 l2.
                   exists h t l0.
                       l2 = CONS h t /\
                       l1 = APPEND l0 t /\
                       (forall k.
                            MEM k l0
                            ==> (\(x1,y1) (x2,y2).
                                     (exists f args.
                                          x2 = Fn f args /\ MEM x1 args) /\
                                     (exists f args.
                                          y2 = Fn f args /\ MEM y1 args) \/
                                     (exists x. x2 = V x /\ MEM (x,x1) env) /\
                                     y1 = y2 \/
                                     ((exists f args. x2 = Fn f args) /\
                                      (exists x. y2 = V x)) /\
                                     x1 = y2 /\
                                     x2 = y1)
                                k
                                h))
              eqs2
              eqs1
          proof
            now [branch]
              let f be num;
              let oth be (term#term)list;
              let args1 args2 be (term)list;
              assume LENGTH args1 = LENGTH args2 [hyp2];
              assume eqs1 = CONS (Fn f args1,Fn f args2) oth [hyp3];
              assume eqs2 = APPEND (ZIP args1 args2) oth [hyp4];
              thus exists h t l0.
                  eqs1 = CONS h t /\
                  eqs2 = APPEND l0 t /\
                  (forall k.
                       MEM k l0
                       ==> (\(x1,y1) (x2,y2).
                                (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                                (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                                (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                                ((exists f args. x2 = Fn f args) /\
                                 (exists x. y2 = V x)) /\
                                x1 = y2 /\
                                x2 = y1)
                           k
                           h)
              proof
                now [sufficient16]
                  let s t be term;
                  thus MEM (s,t) (ZIP args1 args2)
                  ==> (\(x1,y1) (x2,y2).
                           (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                           (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                           (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                           ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                           x1 = y2 /\
                           x2 = y1)
                      (s,t)
                      (Fn f args1,Fn f args2)
                  proof
                    MEM (s,t) (ZIP args1 args2)
                    ==> (exists f' args. Fn f args1 = Fn f' args /\ MEM s args) /\
                        (exists f' args. Fn f args2 = Fn f' args /\ MEM t args) \/
                        (exists x. Fn f args1 = V x /\ MEM (x,s) env) /\ t = Fn f args2 \/
                        ((exists f' args. Fn f args1 = Fn f' args) /\
                         (exists x. Fn f args2 = V x)) /\
                        s = Fn f args2 /\
                        Fn f args1 = t [sufficient17]
                    proof
                      assume MEM (s,t) (ZIP args1 args2) [hyp5];
                      MEM s args1 /\ MEM t args2 [sufficient21]
                      proof
                        thus MEM s args1
                        proof
                          MEM s (MAP FST (ZIP args1 args2)) [sufficient23] by (REWRITE_TAC [MEM_MAP] THEN ASM_MESON_TAC [FST; SND]), hyp, hyp2, hyp3, hyp4, hyp5;
                        qed by FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (MATCH_MP MAP_FST_ZIP)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient23;
                        thus MEM t args2
                        proof
                          MEM t (MAP SND (ZIP args1 args2)) [sufficient22] by (REWRITE_TAC [MEM_MAP] THEN ASM_MESON_TAC [FST; SND]), hyp, hyp2, hyp3, hyp4, hyp5;
                        qed by FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (MATCH_MP MAP_SND_ZIP)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient22;
                      end;
                      (Fn f args1 = Fn f args1 /\ MEM s args1) /\
                      Fn f args2 = Fn f args2 /\
                      MEM t args2 [sufficient20] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient21;
                      exists f' args f'' args'.
                          (Fn f args1 = Fn f' args /\ MEM s args) /\
                          Fn f args2 = Fn f'' args' /\
                          MEM t args' [sufficient19] by MAP_EVERY EXISTS_TAC
                        [`f:num`;
                        `args1:term list`;
                        `f:num`;
                        `args2:term list`], hyp, hyp2, hyp3, hyp4, hyp5, sufficient20;
                      (exists f' args. Fn f args1 = Fn f' args /\ MEM s args) /\
                      (exists f' args. Fn f args2 = Fn f' args /\ MEM t args) [sufficient18] by REWRITE_TAC [LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM], sufficient19;
                    qed by DISJ1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, sufficient18;
                  qed by CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV), hyp, hyp2, hyp3, hyp4, sufficient17;
                end;
                forall p1 p2.
                    MEM (p1,p2) (ZIP args1 args2)
                    ==> (\(x1,y1) (x2,y2).
                             (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                             (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                             (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                             ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                             x1 = y2 /\
                             x2 = y1)
                        (p1,p2)
                        (Fn f args1,Fn f args2) [sufficient15] by MAP_EVERY X_GEN_TAC [`s:term`; `t:term`], hyp, hyp2, hyp3, hyp4, sufficient16;
                forall k.
                    MEM k (ZIP args1 args2)
                    ==> (\(x1,y1) (x2,y2).
                             (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                             (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                             (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                             ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                             x1 = y2 /\
                             x2 = y1)
                        k
                        (Fn f args1,Fn f args2) [sufficient14] by GEN_REWRITE_TAC I [FORALL_PAIR_THM], hyp, hyp2, hyp3, hyp4, sufficient15;
                eqs1 = CONS (Fn f args1,Fn f args2) oth /\
                eqs2 = APPEND (ZIP args1 args2) oth /\
                (forall k.
                     MEM k (ZIP args1 args2)
                     ==> (\(x1,y1) (x2,y2).
                              (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                              (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                              (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                              ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                              x1 = y2 /\
                              x2 = y1)
                         k
                         (Fn f args1,Fn f args2)) [sufficient13] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient14;
              qed by MAP_EVERY EXISTS_TAC
                [`(Fn f args1,Fn f args2)`;
                `oth:(term#term)list`;
                `(ZIP args1 args2):(term#term)list`], hyp, hyp2, hyp3, hyp4, sufficient13;
            end;
            now [branch2]
              let x be num;
              let t be term;
              let oth be (term#term)list;
              assume eqs1 = CONS (V x,t) oth [hyp6];
              assume MEM x (MAP FST env) [hyp7];
              assume eqs2 = CONS (ASSOC x env,t) oth [hyp8];
              thus exists h t l0.
                  eqs1 = CONS h t /\
                  eqs2 = APPEND l0 t /\
                  (forall k.
                       MEM k l0
                       ==> (\(x1,y1) (x2,y2).
                                (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                                (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                                (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                                ((exists f args. x2 = Fn f args) /\
                                 (exists x. y2 = V x)) /\
                                x1 = y2 /\
                                x2 = y1)
                           k
                           h)
              proof
                now [sufficient27]
                  let s u be term;
                  thus MEM (s,u) [ASSOC x env,t]
                  ==> (\(x1,y1) (x2,y2).
                           (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                           (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                           (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                           ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                           x1 = y2 /\
                           x2 = y1)
                      (s,u)
                      (V x,t)
                  proof
                    exists x'. V x = V x' /\ MEM (x',ASSOC x env) env [sufficient33]
                    proof
                      take x;
                    qed by ASM_REWRITE_TAC [MEM_ASSOC], hyp7;
                    (exists x'. V x = V x' /\ MEM (x',ASSOC x env) env) /\ t = t [sufficient32] by REWRITE_TAC [], sufficient33;
                    (exists x'. V x = V x' /\ MEM (x',ASSOC x env) env) /\ t = t \/
                    ((exists f args. V x = Fn f args) /\ (exists x. t = V x)) /\
                    ASSOC x env = t /\
                    V x = t [sufficient31] by DISJ1_TAC, hyp, hyp6, hyp7, hyp8, sufficient32;
                    (exists f args. V x = Fn f args /\ MEM (ASSOC x env) args) /\
                    (exists f args. t = Fn f args /\ MEM t args) \/
                    (exists x'. V x = V x' /\ MEM (x',ASSOC x env) env) /\ t = t \/
                    ((exists f args. V x = Fn f args) /\ (exists x. t = V x)) /\
                    ASSOC x env = t /\
                    V x = t [sufficient30] by DISJ2_TAC, hyp, hyp6, hyp7, hyp8, sufficient31;
                    s = ASSOC x env /\ u = t
                    ==> (exists f args. V x = Fn f args /\ MEM s args) /\
                        (exists f args. t = Fn f args /\ MEM u args) \/
                        (exists x'. V x = V x' /\ MEM (x',s) env) /\ u = t \/
                        ((exists f args. V x = Fn f args) /\ (exists x. t = V x)) /\
                        s = t /\
                        V x = u [sufficient29] by DISCH_THEN (CONJUNCTS_THEN SUBST_ALL_TAC), hyp, hyp6, hyp7, hyp8, sufficient30;
                    MEM (s,u) [ASSOC x env,t]
                    ==> (exists f args. V x = Fn f args /\ MEM s args) /\
                        (exists f args. t = Fn f args /\ MEM u args) \/
                        (exists x'. V x = V x' /\ MEM (x',s) env) /\ u = t \/
                        ((exists f args. V x = Fn f args) /\ (exists x. t = V x)) /\
                        s = t /\
                        V x = u [sufficient28] by REWRITE_TAC [MEM; PAIR_EQ], sufficient29;
                  qed by CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV), hyp, hyp6, hyp7, hyp8, sufficient28;
                end;
                forall p1 p2.
                    MEM (p1,p2) [ASSOC x env,t]
                    ==> (\(x1,y1) (x2,y2).
                             (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                             (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                             (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                             ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                             x1 = y2 /\
                             x2 = y1)
                        (p1,p2)
                        (V x,t) [sufficient26] by MAP_EVERY X_GEN_TAC [`s:term`; `u:term`], hyp, hyp6, hyp7, hyp8, sufficient27;
                forall k.
                    MEM k [ASSOC x env,t]
                    ==> (\(x1,y1) (x2,y2).
                             (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                             (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                             (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                             ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                             x1 = y2 /\
                             x2 = y1)
                        k
                        (V x,t) [sufficient25] by GEN_REWRITE_TAC I [FORALL_PAIR_THM], hyp, hyp6, hyp7, hyp8, sufficient26;
                eqs1 = CONS (V x,t) oth /\
                eqs2 = APPEND [ASSOC x env,t] oth /\
                (forall k.
                     MEM k [ASSOC x env,t]
                     ==> (\(x1,y1) (x2,y2).
                              (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                              (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                              (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                              ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                              x1 = y2 /\
                              x2 = y1)
                         k
                         (V x,t)) [sufficient24] by ASM_REWRITE_TAC [APPEND], hyp, hyp6, hyp7, hyp8, sufficient25;
              qed by MAP_EVERY EXISTS_TAC
                [`(V x,t:term)`;
                `oth:(term#term)list`;
                `[ASSOC x (env:(num#term)list),t:term]`], hyp, hyp6, hyp7, hyp8, sufficient24;
            end;
            now [branch3]
              let x be num;
              let t be term;
              let oth be (term#term)list;
              assume eqs1 = CONS (V x,t) oth [hyp9];
              assume ~MEM x (MAP FST env) [hyp10];
              assume istriv env x t = TT [hyp11];
              assume eqs2 = oth [hyp12];
              thus exists h t l0.
                  eqs1 = CONS h t /\
                  eqs2 = APPEND l0 t /\
                  (forall k.
                       MEM k l0
                       ==> (\(x1,y1) (x2,y2).
                                (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                                (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                                (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                                ((exists f args. x2 = Fn f args) /\
                                 (exists x. y2 = V x)) /\
                                x1 = y2 /\
                                x2 = y1)
                           k
                           h)
              proof
                eqs1 = CONS (V x,t) oth /\
                eqs2 = APPEND [] oth /\
                (forall k.
                     MEM k []
                     ==> (\(x1,y1) (x2,y2).
                              (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                              (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                              (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                              ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                              x1 = y2 /\
                              x2 = y1)
                         k
                         (V x,t)) [sufficient34] by ASM_REWRITE_TAC [APPEND; MEM], hyp9, hyp12;
              qed by MAP_EVERY EXISTS_TAC
                [`(V x,t:term)`;
                `oth:(term#term)list`;
                `[]:(term#term)list`], hyp, hyp9, hyp10, hyp11, hyp12, sufficient34;
            end;
            now [branch4]
              let f x be num;
              let args be (term)list;
              let oth be (term#term)list;
              assume eqs1 = CONS (Fn f args,V x) oth [hyp13];
              assume eqs2 = CONS (V x,Fn f args) oth [hyp14];
              thus exists h t l0.
                  eqs1 = CONS h t /\
                  eqs2 = APPEND l0 t /\
                  (forall k.
                       MEM k l0
                       ==> (\(x1,y1) (x2,y2).
                                (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                                (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                                (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                                ((exists f args. x2 = Fn f args) /\
                                 (exists x. y2 = V x)) /\
                                x1 = y2 /\
                                x2 = y1)
                           k
                           h)
              proof
                now [sufficient38]
                  let s u be term;
                  thus MEM (s,u) [V x,Fn f args]
                  ==> (\(x1,y1) (x2,y2).
                           (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                           (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                           (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                           ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                           x1 = y2 /\
                           x2 = y1)
                      (s,u)
                      (Fn f args,V x)
                  proof
                    (exists f' args'. Fn f args = Fn f' args' /\ MEM (V x) args') /\
                    (exists f' args'. V x = Fn f' args' /\ MEM (Fn f args) args') \/
                    (exists x'. Fn f args = V x' /\ MEM (x',V x) env) /\ Fn f args = V x \/
                    (exists f' args'. Fn f args = Fn f' args') /\ (exists x'. V x = V x') [sufficient42] by (REPEAT DISJ2_TAC THEN MESON_TAC []), hyp, hyp13, hyp14;
                    (exists f' args'. Fn f args = Fn f' args' /\ MEM (V x) args') /\
                    (exists f' args'. V x = Fn f' args' /\ MEM (Fn f args) args') \/
                    (exists x'. Fn f args = V x' /\ MEM (x',V x) env) /\ Fn f args = V x \/
                    ((exists f' args'. Fn f args = Fn f' args') /\ (exists x'. V x = V x')) /\
                    V x = V x /\
                    Fn f args = Fn f args [sufficient41] by REWRITE_TAC [], sufficient42;
                    s = V x /\ u = Fn f args
                    ==> (exists f' args'. Fn f args = Fn f' args' /\ MEM s args') /\
                        (exists f args. V x = Fn f args /\ MEM u args) \/
                        (exists x. Fn f args = V x /\ MEM (x,s) env) /\ u = V x \/
                        ((exists f' args'. Fn f args = Fn f' args') /\
                         (exists x'. V x = V x')) /\
                        s = V x /\
                        Fn f args = u [sufficient40] by DISCH_THEN (CONJUNCTS_THEN SUBST_ALL_TAC), hyp, hyp13, hyp14, sufficient41;
                    MEM (s,u) [V x,Fn f args]
                    ==> (exists f' args'. Fn f args = Fn f' args' /\ MEM s args') /\
                        (exists f args. V x = Fn f args /\ MEM u args) \/
                        (exists x. Fn f args = V x /\ MEM (x,s) env) /\ u = V x \/
                        ((exists f' args'. Fn f args = Fn f' args') /\
                         (exists x'. V x = V x')) /\
                        s = V x /\
                        Fn f args = u [sufficient39] by REWRITE_TAC [MEM; PAIR_EQ], sufficient40;
                  qed by CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV), hyp, hyp13, hyp14, sufficient39;
                end;
                forall p1 p2.
                    MEM (p1,p2) [V x,Fn f args]
                    ==> (\(x1,y1) (x2,y2).
                             (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                             (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                             (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                             ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                             x1 = y2 /\
                             x2 = y1)
                        (p1,p2)
                        (Fn f args,V x) [sufficient37] by MAP_EVERY X_GEN_TAC [`s:term`; `u:term`], hyp, hyp13, hyp14, sufficient38;
                forall k.
                    MEM k [V x,Fn f args]
                    ==> (\(x1,y1) (x2,y2).
                             (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                             (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                             (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                             ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                             x1 = y2 /\
                             x2 = y1)
                        k
                        (Fn f args,V x) [sufficient36] by GEN_REWRITE_TAC I [FORALL_PAIR_THM], hyp, hyp13, hyp14, sufficient37;
                eqs1 = CONS (Fn f args,V x) oth /\
                eqs2 = APPEND [V x,Fn f args] oth /\
                (forall k.
                     MEM k [V x,Fn f args]
                     ==> (\(x1,y1) (x2,y2).
                              (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                              (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                              (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                              ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                              x1 = y2 /\
                              x2 = y1)
                         k
                         (Fn f args,V x)) [sufficient35] by ASM_REWRITE_TAC [APPEND], hyp, hyp13, hyp14, sufficient36;
              qed by MAP_EVERY EXISTS_TAC
                [`(Fn f args,V x)`;
                `oth:(term#term)list`;
                `[V x,Fn f args]`], hyp, hyp13, hyp14, sufficient35;
            end;
            (exists f args1 args2 oth.
                 LENGTH args1 = LENGTH args2 /\
                 eqs1 = CONS (Fn f args1,Fn f args2) oth /\
                 eqs2 = APPEND (ZIP args1 args2) oth) \/
            (exists x t oth.
                 eqs1 = CONS (V x,t) oth /\
                 (MEM x (MAP FST env) /\ eqs2 = CONS (ASSOC x env,t) oth \/
                  ~MEM x (MAP FST env) /\ istriv env x t = TT /\ eqs2 = oth)) \/
            (exists x f args oth.
                 eqs1 = CONS (Fn f args,V x) oth /\ eqs2 = CONS (V x,Fn f args) oth)
            ==> (exists h t l0.
                     eqs1 = CONS h t /\
                     eqs2 = APPEND l0 t /\
                     (forall k.
                          MEM k l0
                          ==> (\(x1,y1) (x2,y2).
                                   (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                                   (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                                   (exists x. x2 = V x /\ MEM (x,x1) env) /\
                                   y1 = y2 \/
                                   ((exists f args. x2 = Fn f args) /\
                                    (exists x. y2 = V x)) /\
                                   x1 = y2 /\
                                   x2 = y1)
                              k
                              h)) [sufficient12] by STRIP_TAC, hyp, branch, branch2, branch3, branch4;
          qed by REWRITE_TAC [], sufficient12;
        end;
        forall x y.
            (\eqs' eqs.
                 (exists f args1 args2 oth.
                      LENGTH args1 = LENGTH args2 /\
                      eqs = CONS (Fn f args1,Fn f args2) oth /\
                      eqs' = APPEND (ZIP args1 args2) oth) \/
                 (exists x t oth.
                      eqs = CONS (V x,t) oth /\
                      (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
                       ~MEM x (MAP FST env) /\
                       istriv env x t = TT /\
                       eqs' = oth)) \/
                 (exists x f args oth.
                      eqs = CONS (Fn f args,V x) oth /\
                      eqs' = CONS (V x,Fn f args) oth))
            x
            y
            ==> (\l1 l2.
                     exists h t l0.
                         l2 = CONS h t /\
                         l1 = APPEND l0 t /\
                         (forall k.
                              MEM k l0
                              ==> (\(x1,y1) (x2,y2).
                                       (exists f args.
                                            x2 = Fn f args /\ MEM x1 args) /\
                                       (exists f args.
                                            y2 = Fn f args /\ MEM y1 args) \/
                                       (exists x. x2 = V x /\ MEM (x,x1) env) /\
                                       y1 = y2 \/
                                       ((exists f args. x2 = Fn f args) /\
                                        (exists x. y2 = V x)) /\
                                       x1 = y2 /\
                                       x2 = y1)
                                  k
                                  h))
                x
                y [sufficient10] by MAP_EVERY X_GEN_TAC
          [`eqs2:(term#term)list`; `eqs1:(term#term)list`], hyp, sufficient11;
        WF
        (\l1 l2.
             exists h t l0.
                 l2 = CONS h t /\
                 l1 = APPEND l0 t /\
                 (forall k.
                      MEM k l0
                      ==> (\(x1,y1) (x2,y2).
                               (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                               (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                               (exists x. x2 = V x /\ MEM (x,x1) env) /\
                               y1 = y2 \/
                               ((exists f args. x2 = Fn f args) /\
                                (exists x. y2 = V x)) /\
                               x1 = y2 /\
                               x2 = y1)
                          k
                          h))
        ==> WF
            (\eqs' eqs.
                 (exists f args1 args2 oth.
                      LENGTH args1 = LENGTH args2 /\
                      eqs = CONS (Fn f args1,Fn f args2) oth /\
                      eqs' = APPEND (ZIP args1 args2) oth) \/
                 (exists x t oth.
                      eqs = CONS (V x,t) oth /\
                      (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
                       ~MEM x (MAP FST env) /\
                       istriv env x t = TT /\
                       eqs' = oth)) \/
                 (exists x f args oth.
                      eqs = CONS (Fn f args,V x) oth /\
                      eqs' = CONS (V x,Fn f args) oth)) [sufficient9] by MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ] WF_SUBSET), sufficient10;
      qed by DISCH_THEN ((o) MP_TAC (MATCH_MP WF_MULTIZIP)), hyp, sufficient9;
      ((forall s t z.
            ~(((exists f args. s = Fn f args) /\ (exists x. t = V x)) /\
              (exists f args. t = Fn f args) /\
              (exists x. z = V x)))
       ==> WF
           (\(x1,y1) (x2,y2).
                (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                ((exists f args. x2 = Fn f args) /\ (exists x. y2 = V x)) /\
                x1 = y2 /\
                x2 = y1))
      ==> WF
          (\eqs' eqs.
               (exists f args1 args2 oth.
                    LENGTH args1 = LENGTH args2 /\
                    eqs = CONS (Fn f args1,Fn f args2) oth /\
                    eqs' = APPEND (ZIP args1 args2) oth) \/
               (exists x t oth.
                    eqs = CONS (V x,t) oth /\
                    (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
                     ~MEM x (MAP FST env) /\
                     istriv env x t = TT /\
                     eqs' = oth)) \/
               (exists x f args oth.
                    eqs = CONS (Fn f args,V x) oth /\
                    eqs' = CONS (V x,Fn f args) oth)) [sufficient8] by ANTS_TAC, hyp, first2, second2;
      ((forall s t z.
            ~((\s t. (exists f args. s = Fn f args) /\ (exists x. t = V x)) s
              t /\
              (\s t. (exists f args. s = Fn f args) /\ (exists x. t = V x)) t
              z))
       ==> WF
           (\(x1,y1) (x2,y2).
                (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                (\s t. (exists f args. s = Fn f args) /\ (exists x. t = V x))
                x2
                y2 /\
                x1 = y2 /\
                x2 = y1))
      ==> WF
          (\eqs' eqs.
               (exists f args1 args2 oth.
                    LENGTH args1 = LENGTH args2 /\
                    eqs = CONS (Fn f args1,Fn f args2) oth /\
                    eqs' = APPEND (ZIP args1 args2) oth) \/
               (exists x t oth.
                    eqs = CONS (V x,t) oth /\
                    (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
                     ~MEM x (MAP FST env) /\
                     istriv env x t = TT /\
                     eqs' = oth)) \/
               (exists x f args oth.
                    eqs = CONS (Fn f args,V x) oth /\
                    eqs' = CONS (V x,Fn f args) oth)) [sufficient7] by REWRITE_TAC [], sufficient8;
      (forall P.
           (forall s t z. ~(P s t /\ P t z))
           ==> WF
               (\(x1,y1) (x2,y2).
                    (exists f args. x2 = Fn f args /\ MEM x1 args) /\
                    (exists f args. y2 = Fn f args /\ MEM y1 args) \/
                    (exists x. x2 = V x /\ MEM (x,x1) env) /\ y1 = y2 \/
                    P x2 y2 /\ x1 = y2 /\ x2 = y1))
      ==> WF
          (\eqs' eqs.
               (exists f args1 args2 oth.
                    LENGTH args1 = LENGTH args2 /\
                    eqs = CONS (Fn f args1,Fn f args2) oth /\
                    eqs' = APPEND (ZIP args1 args2) oth) \/
               (exists x t oth.
                    eqs = CONS (V x,t) oth /\
                    (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
                     ~MEM x (MAP FST env) /\
                     istriv env x t = TT /\
                     eqs' = oth)) \/
               (exists x f args oth.
                    eqs = CONS (Fn f args,V x) oth /\
                    eqs' = CONS (V x,Fn f args) oth)) [sufficient6] by DISCH_THEN
        ((o) MP_TAC
           (SPEC `\s t. (?f args. s = Fn f args) /\ (?x. t = V x)`)), hyp, sufficient7;
      WF
      (\s t.
           (exists x. t = V x /\ MEM (x,s) env) \/
           (exists f args. t = Fn f args /\ MEM s args))
      ==> WF
          (\eqs' eqs.
               (exists f args1 args2 oth.
                    LENGTH args1 = LENGTH args2 /\
                    eqs = CONS (Fn f args1,Fn f args2) oth /\
                    eqs' = APPEND (ZIP args1 args2) oth) \/
               (exists x t oth.
                    eqs = CONS (V x,t) oth /\
                    (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
                     ~MEM x (MAP FST env) /\
                     istriv env x t = TT /\
                     eqs' = oth)) \/
               (exists x f args oth.
                    eqs = CONS (Fn f args,V x) oth /\
                    eqs' = CONS (V x,Fn f args) oth)) [sufficient5] by DISCH_THEN
        ((o) ((o) MP_TAC GEN_ALL)
           (MATCH_MP (ONCE_REWRITE_RULE [IMP_CONJ] WF_ALTERNATION))), hyp, sufficient6;
      WF
      (\eqs' eqs.
           (exists f args1 args2 oth.
                LENGTH args1 = LENGTH args2 /\
                eqs = CONS (Fn f args1,Fn f args2) oth /\
                eqs' = APPEND (ZIP args1 args2) oth) \/
           (exists x t oth.
                eqs = CONS (V x,t) oth /\
                (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
                 ~MEM x (MAP FST env) /\ istriv env x t = TT /\ eqs' = oth)) \/
           (exists x f args oth.
                eqs = CONS (Fn f args,V x) oth /\
                eqs' = CONS (V x,Fn f args) oth)) [sufficient4] by MATCH_MP_TAC, sufficient5, fact;
    qed by REWRITE_TAC [], sufficient4;
    WF
    (\(env',eqs') (env,eqs).
         LOOPFREE env /\
         env' = env /\
         ((exists f args1 args2 oth.
               LENGTH args1 = LENGTH args2 /\
               eqs = CONS (Fn f args1,Fn f args2) oth /\
               eqs' = APPEND (ZIP args1 args2) oth) \/
          (exists x t oth.
               eqs = CONS (V x,t) oth /\
               (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
                ~MEM x (MAP FST env) /\ istriv env x t = TT /\ eqs' = oth)) \/
          (exists x f args oth.
               eqs = CONS (Fn f args,V x) oth /\
               eqs' = CONS (V x,Fn f args) oth))) [sufficient2] by MATCH_MP_TAC WF_PROJ_EQ, sufficient3;
  qed by REWRITE_TAC [CRIGHT], sufficient2;
qed by SUBGOAL_THEN
  `CRIGHT = \(env',eqs') (env,eqs). CRIGHT (env',eqs') (env,eqs)`
  SUBST1_TAC, first, second;
|miz}));;

let WF_CALLORDER = Miz3_inline.prove
 (`WF CALLORDER`,
  ("@binding:Logic/unif.ml:1013:4:WF_CALLORDER:0", {miz|WF CALLORDER [1]
proof
  CALLORDER = CALLORDER [2] by REFL_TAC;
  (CALLORDER:(num#term)list#(term#term)list->(num#term)list#(term#term)list->bool) =
  (\(_613777:(num#term)list#(term#term)list) (_613779:(num#term)list#(term#term)list).
       (CALLORDER:(num#term)list#(term#term)list->(num#term)list#(term#term)list->bool)
       (_613777:(num#term)list#(term#term)list)
       (_613779:(num#term)list#(term#term)list)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (TOP_DEPTH_CONV ETA_CONV)),2;
  CALLORDER = (\(env',eqs') (env,eqs). CALLORDER (env',eqs') (env,eqs)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PAIRED_ETA_THM]),3;
  !env' env eqs' eqs.
      CRIGHT (env',eqs') (env,eqs)
      ==> MLEFT (env',eqs') <= MLEFT (env,eqs) [5]
  proof
    let env' env be (num#term)list;
    let eqs' eqs be (term#term)list;
    LOOPFREE env
    ==> env' = env /\
    ((?f args1 args2 oth.
    LENGTH args1 = LENGTH args2 /\
    eqs = CONS (Fn f args1,Fn f args2) oth /\
    eqs' = APPEND (ZIP args1 args2) oth) \/
    (?x t oth.
    eqs = CONS (V x,t) oth /\
    (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
     ~MEM x (MAP FST env) /\ istriv env x t = TT /\ eqs' = oth)) \/
    (?x f args oth.
    eqs = CONS (Fn f args,V x) oth /\ eqs' = CONS (V x,Fn f args) oth))
    ==> CARD
    (FVT (Fn 0 (MAP FST eqs')) UNION
    FVT (Fn 0 (MAP SND eqs')) UNION
    FVT (Fn 0 (MAP SND env')) UNION
    FVT (Fn 0 (MAP (V o FST) env'))) -
    CARD (FVT (Fn 0 (MAP (V o FST) env'))) <=
    CARD
    (FVT (Fn 0 (MAP FST eqs)) UNION
    FVT (Fn 0 (MAP SND eqs)) UNION
    FVT (Fn 0 (MAP SND env)) UNION
    FVT (Fn 0 (MAP (V o FST) env))) -
    CARD (FVT (Fn 0 (MAP (V o FST) env))) [6]
    proof
      assume LOOPFREE env [7];
      (?f args1 args2 oth.
           LENGTH args1 = LENGTH args2 /\
           eqs = CONS (Fn f args1,Fn f args2) oth /\
           eqs' = APPEND (ZIP args1 args2) oth) \/
      (?x t oth.
           eqs = CONS (V x,t) oth /\
           (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
            ~MEM x (MAP FST env) /\ istriv env x t = TT /\ eqs' = oth)) \/
      (?x f args oth.
           eqs = CONS (Fn f args,V x) oth /\
           eqs' = CONS (V x,Fn f args) oth)
      ==> CARD
          (FVT (Fn 0 (MAP FST eqs')) UNION
           FVT (Fn 0 (MAP SND eqs')) UNION
           FVT (Fn 0 (MAP SND env)) UNION
           FVT (Fn 0 (MAP (V o FST) env))) -
          CARD (FVT (Fn 0 (MAP (V o FST) env))) <=
          CARD
          (FVT (Fn 0 (MAP FST eqs)) UNION
           FVT (Fn 0 (MAP SND eqs)) UNION
           FVT (Fn 0 (MAP SND env)) UNION
           FVT (Fn 0 (MAP (V o FST) env))) -
          CARD (FVT (Fn 0 (MAP (V o FST) env))) [8]
      proof
        assume (?f args1 args2 oth.
                    LENGTH args1 = LENGTH args2 /\
                    eqs = CONS (Fn f args1,Fn f args2) oth /\
                    eqs' = APPEND (ZIP args1 args2) oth) \/
               (?x t oth.
                    eqs = CONS (V x,t) oth /\
                    (MEM x (MAP FST env) /\
                     eqs' = CONS (ASSOC x env,t) oth \/
                     ~MEM x (MAP FST env) /\
                     istriv env x t = TT /\
                     eqs' = oth)) \/
               (?x f args oth.
                    eqs = CONS (Fn f args,V x) oth /\
                    eqs' = CONS (V x,Fn f args) oth) [9];
        !x.
            x IN FVT (Fn 0 (MAP FST eqs')) \/
            x IN FVT (Fn 0 (MAP SND eqs')) \/
            x IN FVT (Fn 0 (MAP SND env)) \/
            x IN FVT (Fn 0 (MAP (V o FST) env))
            ==> x IN FVT (Fn 0 (MAP FST eqs)) \/
                x IN FVT (Fn 0 (MAP SND eqs)) \/
                x IN FVT (Fn 0 (MAP SND env)) \/
                x IN FVT (Fn 0 (MAP (V o FST) env)) [10]
        proof
          let x be num;
          !f oth args1 args2.
              eqs' = APPEND (ZIP args1 args2) oth
              ==> eqs = CONS (Fn f args1,Fn f args2) oth
              ==> LENGTH args1 = LENGTH args2
              ==> x IN FVT (Fn 0 (MAP FST eqs')) \/
                  x IN FVT (Fn 0 (MAP SND eqs')) \/
                  x IN FVT (Fn 0 (MAP SND env)) \/
                  x IN FVT (Fn 0 (MAP (V o FST) env))
              ==> x IN FVT (Fn 0 (MAP FST eqs)) \/
                  x IN FVT (Fn 0 (MAP SND eqs)) \/
                  x IN FVT (Fn 0 (MAP SND env)) \/
                  x IN FVT (Fn 0 (MAP (V o FST) env)) [11]
          proof
            let f be num;
            let oth be (term#term)list;
            let args1 args2 be (term)list;
            assume eqs' = APPEND (ZIP args1 args2) oth [12];
            assume eqs = CONS (Fn f args1,Fn f args2) oth [13];
            assume LENGTH args1 = LENGTH args2 [14];
            (x IN LIST_UNION (MAP FVT args1)) =
            (x IN LIST_UNION (MAP FVT (MAP FST (ZIP args1 args2)))) /\
            (x IN LIST_UNION (MAP FVT args2)) =
            (x IN LIST_UNION (MAP FVT (MAP SND (ZIP args1 args2)))) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [MAP_FST_ZIP; MAP_SND_ZIP]),7,14,13,12;
            x IN LIST_UNION (MAP FVT (MAP FST (ZIP args1 args2))) \/
            x IN LIST_UNION (MAP FVT (MAP FST oth)) \/
            x IN LIST_UNION (MAP FVT (MAP SND (ZIP args1 args2))) \/
            x IN LIST_UNION (MAP FVT (MAP SND oth)) \/
            x IN LIST_UNION (MAP FVT (MAP SND env)) \/
            x IN LIST_UNION (MAP FVT (MAP (V o FST) env))
            ==> x IN LIST_UNION (MAP FVT args1) \/
                x IN LIST_UNION (MAP FVT (MAP FST oth)) \/
                x IN LIST_UNION (MAP FVT args2) \/
                x IN LIST_UNION (MAP FVT (MAP SND oth)) \/
                x IN LIST_UNION (MAP FVT (MAP SND env)) \/
                x IN LIST_UNION (MAP FVT (MAP (V o FST) env)) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(a' <=> a) /\\ (c' <=> c)\n                       ==> a \\/ b \\/ c \\/ d ==> a' \\/ b \\/ c' \\/ d"))),7,14,13,12,15;
            x IN
            LIST_UNION (MAP FVT (MAP FST (ZIP args1 args2))) UNION
            LIST_UNION (MAP FVT (MAP FST oth)) \/
            x IN
            LIST_UNION (MAP FVT (MAP SND (ZIP args1 args2))) UNION
            LIST_UNION (MAP FVT (MAP SND oth)) \/
            x IN LIST_UNION (MAP FVT (MAP SND env)) \/
            x IN LIST_UNION (MAP FVT (MAP (V o FST) env))
            ==> x IN
                LIST_UNION (MAP FVT args1) UNION
                LIST_UNION (MAP FVT (MAP FST oth)) \/
                x IN
                LIST_UNION (MAP FVT args2) UNION
                LIST_UNION (MAP FVT (MAP SND oth)) \/
                x IN LIST_UNION (MAP FVT (MAP SND env)) \/
                x IN LIST_UNION (MAP FVT (MAP (V o FST) env)) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; GSYM DISJ_ASSOC]),7,14,13,12,16;
            x IN FVT (Fn 0 (MAP FST (APPEND (ZIP args1 args2) oth))) \/
            x IN FVT (Fn 0 (MAP SND (APPEND (ZIP args1 args2) oth))) \/
            x IN FVT (Fn 0 (MAP SND env)) \/
            x IN FVT (Fn 0 (MAP (V o FST) env))
            ==> x IN
                FVT (Fn 0 (MAP FST (CONS (Fn f args1,Fn f args2) oth))) \/
                x IN
                FVT (Fn 0 (MAP SND (CONS (Fn f args1,Fn f args2) oth))) \/
                x IN FVT (Fn 0 (MAP SND env)) \/
                x IN FVT (Fn 0 (MAP (V o FST) env)) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MAP; MAP_APPEND; FVT; LIST_UNION; LIST_UNION_APPEND]),7,14,13,12,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,14,13,12,18;
          !x' t oth.
              eqs' = CONS (ASSOC x' env,t) oth
              ==> MEM x' (MAP FST env)
              ==> eqs = CONS (V x',t) oth
              ==> x IN FVT (Fn 0 (MAP FST eqs')) \/
                  x IN FVT (Fn 0 (MAP SND eqs')) \/
                  x IN FVT (Fn 0 (MAP SND env)) \/
                  x IN FVT (Fn 0 (MAP (V o FST) env))
              ==> x IN FVT (Fn 0 (MAP FST eqs)) \/
                  x IN FVT (Fn 0 (MAP SND eqs)) \/
                  x IN FVT (Fn 0 (MAP SND env)) \/
                  x IN FVT (Fn 0 (MAP (V o FST) env)) [19]
          proof
            let x' be num;
            let t be term;
            let oth be (term#term)list;
            assume eqs' = CONS (ASSOC x' env,t) oth [20];
            assume MEM x' (MAP FST env) [21];
            assume eqs = CONS (V x',t) oth [22];
            MEM x' (MAP FST ([] :(num#term)list))
            ==> x IN FVT (ASSOC x' ([] :(num#term)list))
            ==> x IN
                LIST_UNION (MAP FVT (MAP SND ([] :(num#term)list))) [23]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [MEM; MAP; ASSOC]),7,22,20;
            !h t'.
                (MEM x' (MAP FST t')
                 ==> x IN FVT (ASSOC x' t')
                 ==> x IN LIST_UNION (MAP FVT (MAP SND t')))
                ==> MEM x' (MAP FST (CONS h t'))
                ==> x IN FVT (ASSOC x' (CONS h t'))
                ==> x IN LIST_UNION (MAP FVT (MAP SND (CONS h t'))) [24]
            proof
              let h be num#term;
              let t' be (num#term)list;
              assume MEM x' (MAP FST t')
                     ==> x IN FVT (ASSOC x' t')
                     ==> x IN LIST_UNION (MAP FVT (MAP SND t')) [25];
              FST h = x'
              ==> x' = FST h \/ MEM x' (MAP FST t')
              ==> x IN FVT (SND h)
              ==> x IN
                  LIST_UNION
                  (CONS (FVT (SND h)) (MAP FVT (MAP SND t'))) [26]
              proof
                assume FST h = x' [27];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [LIST_UNION; IN_UNION]),7,22,20,25,27;
              ~(FST h = x')
              ==> x' = FST h \/ MEM x' (MAP FST t')
              ==> x IN FVT (ASSOC x' t')
              ==> x IN
                  LIST_UNION
                  (CONS (FVT (SND h)) (MAP FVT (MAP SND t'))) [28]
              proof
                assume ~(FST h = x') [29];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [LIST_UNION; IN_UNION]),7,22,20,25,29;
              x' = FST h \/ MEM x' (MAP FST t')
              ==> x IN FVT (if FST h = x' then SND h else ASSOC x' t')
              ==> x IN
                  LIST_UNION
                  (CONS (FVT (SND h)) (MAP FVT (MAP SND t'))) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),7,22,20,25,26,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MEM; MAP; ASSOC]),7,22,20,25,30;
            !env.
                MEM x' (MAP FST env)
                ==> x IN FVT (ASSOC x' env)
                ==> x IN LIST_UNION (MAP FVT (MAP SND env)) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),7,22,20,23,24;
            MEM x' (MAP FST env)
            ==> x IN FVT (ASSOC x' env)
            ==> x IN LIST_UNION (MAP FVT (MAP SND env)) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC
  ((parse_term "env:(num#term)list"), (parse_term "env:(num#term)list"))),7,22,20,31;
            x IN FVT (ASSOC x' env)
            ==> x IN LIST_UNION (MAP FVT (MAP SND env)) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "MEM x' (MAP FST (env:(num#term)list))")),7,22,21,20,32;
            x IN FVT (ASSOC x' env) \/
            x IN LIST_UNION (MAP FVT (MAP FST oth)) \/
            x IN FVT t \/
            x IN LIST_UNION (MAP FVT (MAP SND oth)) \/
            x IN LIST_UNION (MAP FVT (MAP SND env)) \/
            x IN LIST_UNION (MAP FVT (MAP (V o FST) env))
            ==> x IN {x'} \/
                x IN LIST_UNION (MAP FVT (MAP FST oth)) \/
                x IN FVT t \/
                x IN LIST_UNION (MAP FVT (MAP SND oth)) \/
                x IN LIST_UNION (MAP FVT (MAP SND env)) \/
                x IN LIST_UNION (MAP FVT (MAP (V o FST) env)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(a ==> e)\n       ==> a \\/ b \\/ c \\/ d \\/ e \\/ f\n           ==> a' \\/ b \\/ c \\/ d \\/ e \\/ f"))),7,22,21,20,33;
            x IN
            FVT (ASSOC x' env) UNION LIST_UNION (MAP FVT (MAP FST oth)) \/
            x IN FVT t UNION LIST_UNION (MAP FVT (MAP SND oth)) \/
            x IN LIST_UNION (MAP FVT (MAP SND env)) \/
            x IN LIST_UNION (MAP FVT (MAP (V o FST) env))
            ==> x IN {x'} UNION LIST_UNION (MAP FVT (MAP FST oth)) \/
                x IN FVT t UNION LIST_UNION (MAP FVT (MAP SND oth)) \/
                x IN LIST_UNION (MAP FVT (MAP SND env)) \/
                x IN LIST_UNION (MAP FVT (MAP (V o FST) env)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; GSYM DISJ_ASSOC]),7,22,21,20,34;
            x IN FVT (Fn 0 (MAP FST (CONS (ASSOC x' env,t) oth))) \/
            x IN FVT (Fn 0 (MAP SND (CONS (ASSOC x' env,t) oth))) \/
            x IN FVT (Fn 0 (MAP SND env)) \/
            x IN FVT (Fn 0 (MAP (V o FST) env))
            ==> x IN FVT (Fn 0 (MAP FST (CONS (V x',t) oth))) \/
                x IN FVT (Fn 0 (MAP SND (CONS (V x',t) oth))) \/
                x IN FVT (Fn 0 (MAP SND env)) \/
                x IN FVT (Fn 0 (MAP (V o FST) env)) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MAP; MAP_APPEND; FVT; LIST_UNION; LIST_UNION_APPEND]),7,22,21,20,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,22,21,20,36;
          !x' t oth.
              eqs' = oth
              ==> istriv env x' t = TT
              ==> ~MEM x' (MAP FST env)
              ==> eqs = CONS (V x',t) oth
              ==> x IN FVT (Fn 0 (MAP FST eqs')) \/
                  x IN FVT (Fn 0 (MAP SND eqs')) \/
                  x IN FVT (Fn 0 (MAP SND env)) \/
                  x IN FVT (Fn 0 (MAP (V o FST) env))
              ==> x IN FVT (Fn 0 (MAP FST eqs)) \/
                  x IN FVT (Fn 0 (MAP SND eqs)) \/
                  x IN FVT (Fn 0 (MAP SND env)) \/
                  x IN FVT (Fn 0 (MAP (V o FST) env)) [37]
          proof
            let x' be num;
            let t be term;
            let oth be (term#term)list;
            assume eqs' = oth [38];
            assume istriv env x' t = TT [39];
            assume ~MEM x' (MAP FST env) [40];
            assume eqs = CONS (V x',t) oth [41];
            x IN LIST_UNION (MAP FVT (MAP FST oth)) \/
            x IN LIST_UNION (MAP FVT (MAP SND oth)) \/
            x IN LIST_UNION (MAP FVT (MAP SND env)) \/
            x IN LIST_UNION (MAP FVT (MAP (V o FST) env))
            ==> x IN {x'} \/
                x IN LIST_UNION (MAP FVT (MAP FST oth)) \/
                x IN FVT t \/
                x IN LIST_UNION (MAP FVT (MAP SND oth)) \/
                x IN LIST_UNION (MAP FVT (MAP SND env)) \/
                x IN LIST_UNION (MAP FVT (MAP (V o FST) env)) [42]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC TAUT),7,41,40,39,38;
            x IN LIST_UNION (MAP FVT (MAP FST oth)) \/
            x IN LIST_UNION (MAP FVT (MAP SND oth)) \/
            x IN LIST_UNION (MAP FVT (MAP SND env)) \/
            x IN LIST_UNION (MAP FVT (MAP (V o FST) env))
            ==> x IN {x'} UNION LIST_UNION (MAP FVT (MAP FST oth)) \/
                x IN FVT t UNION LIST_UNION (MAP FVT (MAP SND oth)) \/
                x IN LIST_UNION (MAP FVT (MAP SND env)) \/
                x IN LIST_UNION (MAP FVT (MAP (V o FST) env)) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; GSYM DISJ_ASSOC]),7,41,40,39,38,42;
            x IN FVT (Fn 0 (MAP FST oth)) \/
            x IN FVT (Fn 0 (MAP SND oth)) \/
            x IN FVT (Fn 0 (MAP SND env)) \/
            x IN FVT (Fn 0 (MAP (V o FST) env))
            ==> x IN FVT (Fn 0 (MAP FST (CONS (V x',t) oth))) \/
                x IN FVT (Fn 0 (MAP SND (CONS (V x',t) oth))) \/
                x IN FVT (Fn 0 (MAP SND env)) \/
                x IN FVT (Fn 0 (MAP (V o FST) env)) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MAP; MAP_APPEND; FVT; LIST_UNION; LIST_UNION_APPEND]),7,41,40,39,38,43;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,41,40,39,38,44;
          !f x' args oth.
              eqs' = CONS (V x',Fn f args) oth
              ==> eqs = CONS (Fn f args,V x') oth
              ==> x IN FVT (Fn 0 (MAP FST eqs')) \/
                  x IN FVT (Fn 0 (MAP SND eqs')) \/
                  x IN FVT (Fn 0 (MAP SND env)) \/
                  x IN FVT (Fn 0 (MAP (V o FST) env))
              ==> x IN FVT (Fn 0 (MAP FST eqs)) \/
                  x IN FVT (Fn 0 (MAP SND eqs)) \/
                  x IN FVT (Fn 0 (MAP SND env)) \/
                  x IN FVT (Fn 0 (MAP (V o FST) env)) [45]
          proof
            let f x' be num;
            let args be (term)list;
            let oth be (term#term)list;
            assume eqs' = CONS (V x',Fn f args) oth [46];
            assume eqs = CONS (Fn f args,V x') oth [47];
            x IN {x'} \/
            x IN LIST_UNION (MAP FVT (MAP FST oth)) \/
            x IN LIST_UNION (MAP FVT args) \/
            x IN LIST_UNION (MAP FVT (MAP SND oth)) \/
            x IN LIST_UNION (MAP FVT (MAP SND env)) \/
            x IN LIST_UNION (MAP FVT (MAP (V o FST) env))
            ==> x IN LIST_UNION (MAP FVT args) \/
                x IN LIST_UNION (MAP FVT (MAP FST oth)) \/
                x IN {x'} \/
                x IN LIST_UNION (MAP FVT (MAP SND oth)) \/
                x IN LIST_UNION (MAP FVT (MAP SND env)) \/
                x IN LIST_UNION (MAP FVT (MAP (V o FST) env)) [48]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC TAUT),7,47,46;
            x IN {x'} UNION LIST_UNION (MAP FVT (MAP FST oth)) \/
            x IN
            LIST_UNION (MAP FVT args) UNION
            LIST_UNION (MAP FVT (MAP SND oth)) \/
            x IN LIST_UNION (MAP FVT (MAP SND env)) \/
            x IN LIST_UNION (MAP FVT (MAP (V o FST) env))
            ==> x IN
                LIST_UNION (MAP FVT args) UNION
                LIST_UNION (MAP FVT (MAP FST oth)) \/
                x IN {x'} UNION LIST_UNION (MAP FVT (MAP SND oth)) \/
                x IN LIST_UNION (MAP FVT (MAP SND env)) \/
                x IN LIST_UNION (MAP FVT (MAP (V o FST) env)) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_UNION; GSYM DISJ_ASSOC]),7,47,46,48;
            x IN FVT (Fn 0 (MAP FST (CONS (V x',Fn f args) oth))) \/
            x IN FVT (Fn 0 (MAP SND (CONS (V x',Fn f args) oth))) \/
            x IN FVT (Fn 0 (MAP SND env)) \/
            x IN FVT (Fn 0 (MAP (V o FST) env))
            ==> x IN FVT (Fn 0 (MAP FST (CONS (Fn f args,V x') oth))) \/
                x IN FVT (Fn 0 (MAP SND (CONS (Fn f args,V x') oth))) \/
                x IN FVT (Fn 0 (MAP SND env)) \/
                x IN FVT (Fn 0 (MAP (V o FST) env)) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MAP; MAP_APPEND; FVT; LIST_UNION; LIST_UNION_APPEND]),7,47,46,49;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),7,47,46,50;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 4 (FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC)),7,9,11,19,37,45;
        FVT (Fn 0 (MAP FST eqs')) UNION
        FVT (Fn 0 (MAP SND eqs')) UNION
        FVT (Fn 0 (MAP SND env)) UNION
        FVT (Fn 0 (MAP (V o FST) env)) SUBSET
        FVT (Fn 0 (MAP FST eqs)) UNION
        FVT (Fn 0 (MAP SND eqs)) UNION
        FVT (Fn 0 (MAP SND env)) UNION
        FVT (Fn 0 (MAP (V o FST) env)) [51]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNION]),7,9,10;
        FVT (Fn 0 (MAP FST eqs')) UNION
        FVT (Fn 0 (MAP SND eqs')) UNION
        FVT (Fn 0 (MAP SND env)) UNION
        FVT (Fn 0 (MAP (V o FST) env)) SUBSET
        FVT (Fn 0 (MAP FST eqs)) UNION
        FVT (Fn 0 (MAP SND eqs)) UNION
        FVT (Fn 0 (MAP SND env)) UNION
        FVT (Fn 0 (MAP (V o FST) env)) /\
        FINITE
        (FVT (Fn 0 (MAP FST eqs)) UNION
         FVT (Fn 0 (MAP SND eqs)) UNION
         FVT (Fn 0 (MAP SND env)) UNION
         FVT (Fn 0 (MAP (V o FST) env))) [52]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FINITE_UNION; FVT_FINITE]),7,9,51;
        CARD
        (FVT (Fn 0 (MAP FST eqs')) UNION
         FVT (Fn 0 (MAP SND eqs')) UNION
         FVT (Fn 0 (MAP SND env)) UNION
         FVT (Fn 0 (MAP (V o FST) env))) <=
        CARD
        (FVT (Fn 0 (MAP FST eqs)) UNION
         FVT (Fn 0 (MAP SND eqs)) UNION
         FVT (Fn 0 (MAP SND env)) UNION
         FVT (Fn 0 (MAP (V o FST) env))) [53]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),7,9,52;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "a <= c:num ==> a - b <= c - b"))),7,9,53;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)),7,8;
    LOOPFREE env /\
    env' = env /\
    ((?f args1 args2 oth.
    LENGTH args1 = LENGTH args2 /\
    eqs = CONS (Fn f args1,Fn f args2) oth /\
    eqs' = APPEND (ZIP args1 args2) oth) \/
    (?x t oth.
    eqs = CONS (V x,t) oth /\
    (MEM x (MAP FST env) /\ eqs' = CONS (ASSOC x env,t) oth \/
    ~MEM x (MAP FST env) /\ istriv env x t = TT /\ eqs' = oth)) \/
    (?x f args oth.
    eqs = CONS (Fn f args,V x) oth /\ eqs' = CONS (V x,Fn f args) oth))
    ==> CARD
    (FVT (Fn 0 (MAP FST eqs')) UNION
    FVT (Fn 0 (MAP SND eqs')) UNION
    FVT (Fn 0 (MAP SND env')) UNION
    FVT (Fn 0 (MAP (V o FST) env'))) -
    CARD (FVT (Fn 0 (MAP (V o FST) env'))) <=
    CARD
    (FVT (Fn 0 (MAP FST eqs)) UNION
    FVT (Fn 0 (MAP SND eqs)) UNION
    FVT (Fn 0 (MAP SND env)) UNION
    FVT (Fn 0 (MAP (V o FST) env))) -
    CARD (FVT (Fn 0 (MAP (V o FST) env))) [54]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CRIGHT; MLEFT]),54;
  !p1 p2 p1' p2'.
      CRIGHT (p1,p2) (p1',p2') ==> MLEFT (p1,p2) <= MLEFT (p1',p2') [55] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "env':(num#term)list";
  parse_term "eqs':(term#term)list";
  parse_term "env:(num#term)list";
  parse_term "eqs:(term#term)list"]),5;
  (WF:((num#term)list#(term#term)list->(num#term)list#(term#term)list->bool)->bool)
  (CRIGHT:(num#term)list#(term#term)list->(num#term)list#(term#term)list->bool) /\
  (!(_613781:(num#term)list#(term#term)list) (_613783:(num#term)list#(term#term)list).
       (CRIGHT:(num#term)list#(term#term)list->(num#term)list#(term#term)list->bool)
       (_613781:(num#term)list#(term#term)list)
       (_613783:(num#term)list#(term#term)list)
       ==> (MLEFT:(num#term)list#(term#term)list->num)
           (_613781:(num#term)list#(term#term)list) <=
           (MLEFT:(num#term)list#(term#term)list->num)
           (_613783:(num#term)list#(term#term)list)) [56]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_CRIGHT; FORALL_PAIR_THM]),55;
  (WF:((num#term)list#(term#term)list->(num#term)list#(term#term)list->bool)->bool)
  (\(_613781:(num#term)list#(term#term)list) (_613783:(num#term)list#(term#term)list).
       (MEASURE:((num#term)list#(term#term)list->num)->(num#term)list#(term#term)list->(num#term)list#(term#term)list->bool)
       (MLEFT:(num#term)list#(term#term)list->num)
       (_613781:(num#term)list#(term#term)list)
       (_613783:(num#term)list#(term#term)list) \/
       (CRIGHT:(num#term)list#(term#term)list->(num#term)list#(term#term)list->bool)
       (_613781:(num#term)list#(term#term)list)
       (_613783:(num#term)list#(term#term)list)) [57]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WF_MEASURE_OR_NONINC),56;
  WF
  (\(env',eqs') (env,eqs).
       MEASURE MLEFT (env',eqs') (env,eqs) \/
       CRIGHT (env',eqs') (env,eqs)) [58]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PAIRED_ETA_THM]),57;
  WF (\(env',eqs') (env,eqs). CALLORDER (env',eqs') (env,eqs)) [59]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CALLORDER]),58;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "CALLORDER = \\(env',eqs') (env,eqs). CALLORDER (env',eqs') (env,eqs)")
  SUBST1_TAC),4,59;
|miz}));;

let UNIFY_EXISTS_RAW = Miz3_inline.prove
 (`?unify.
      !pr. unify pr =
              if ~LOOPFREE(FST pr) then NONE
              else if SND pr = [] then SOME(FST pr)
              else tpcases
                        (\f fargs g gargs.
                                if (f = g) /\ (LENGTH fargs = LENGTH gargs)
                                then unify (FST pr,APPEND (ZIP fargs gargs)
                                                          (TL(SND pr)))
                                else NONE)
                        (\x t. if MEM x (MAP FST (FST pr)) then
                                  unify (FST pr,CONS (ASSOC x (FST pr),t)
                                                     (TL(SND pr)))
                               else if istriv (FST pr) x t = Exception then
                                  NONE
                               else if istriv (FST pr) x t = TT then
                                  unify(FST pr,TL(SND pr))
                               else
                                  unify(CONS (x,t) (FST pr),TL(SND pr)))
                        (\f args x. unify (FST pr,
                                           CONS (V x,Fn f args)
                                                (TL(SND pr))))
                        (HD(SND pr))`,
  ("@binding:Logic/unif.ml:1051:4:UNIFY_EXISTS_RAW:0", {miz|?unify.
    !pr.
        unify pr =
        (if ~LOOPFREE (FST pr)
         then NONE
         else if SND pr = []
              then SOME (FST pr)
              else tpcases
                   (\f fargs g gargs.
                        if f = g /\ LENGTH fargs = LENGTH gargs
                        then unify
                             (FST pr,
                              APPEND (ZIP fargs gargs) (TL (SND pr)))
                        else NONE)
                   (\x t.
                        if MEM x (MAP FST (FST pr))
                        then unify
                             (FST pr,
                              CONS (ASSOC x (FST pr),t) (TL (SND pr)))
                        else if istriv (FST pr) x t = Exception
                             then NONE
                             else if istriv (FST pr) x t = TT
                                  then unify (FST pr,TL (SND pr))
                                  else unify
                                       (CONS (x,t) (FST pr),
                                        TL (SND pr)))
                   (\f args x.
                        unify
                        (FST pr,CONS (V x,Fn f args) (TL (SND pr))))
                   (HD (SND pr))) [1]
proof
  !unify1 unify2 pr.
      (!z. CALLORDER z pr ==> unify1 z = unify2 z)
      ==> (if ~LOOPFREE (FST pr)
           then NONE
           else if SND pr = []
                then SOME (FST pr)
                else tpcases
                     (\f fargs g gargs.
                          if f = g /\ LENGTH fargs = LENGTH gargs
                          then unify1
                               (FST pr,
                                APPEND (ZIP fargs gargs) (TL (SND pr)))
                          else NONE)
                     (\x t.
                          if MEM x (MAP FST (FST pr))
                          then unify1
                               (FST pr,
                                CONS (ASSOC x (FST pr),t) (TL (SND pr)))
                          else if istriv (FST pr) x t = Exception
                               then NONE
                               else if istriv (FST pr) x t = TT
                                    then unify1 (FST pr,TL (SND pr))
                                    else unify1
                                         (CONS (x,t) (FST pr),
                                          TL (SND pr)))
                     (\f args x.
                          unify1
                          (FST pr,CONS (V x,Fn f args) (TL (SND pr))))
                     (HD (SND pr))) =
          (if ~LOOPFREE (FST pr)
           then NONE
           else if SND pr = []
                then SOME (FST pr)
                else tpcases
                     (\f fargs g gargs.
                          if f = g /\ LENGTH fargs = LENGTH gargs
                          then unify2
                               (FST pr,
                                APPEND (ZIP fargs gargs) (TL (SND pr)))
                          else NONE)
                     (\x t.
                          if MEM x (MAP FST (FST pr))
                          then unify2
                               (FST pr,
                                CONS (ASSOC x (FST pr),t) (TL (SND pr)))
                          else if istriv (FST pr) x t = Exception
                               then NONE
                               else if istriv (FST pr) x t = TT
                                    then unify2 (FST pr,TL (SND pr))
                                    else unify2
                                         (CONS (x,t) (FST pr),
                                          TL (SND pr)))
                     (\f args x.
                          unify2
                          (FST pr,CONS (V x,Fn f args) (TL (SND pr))))
                     (HD (SND pr))) [2]
  proof
    let unify1 unify2 be (num#term)list#(term#term)list->((num#term)list)option;
    !env1 eqs1.
    (!z. CALLORDER z (env1,eqs1) ==> unify1 z = unify2 z)
    ==> (if ~LOOPFREE (FST (env1,eqs1))
     then NONE
     else if SND (env1,eqs1) = []
        then SOME (FST (env1,eqs1))
        else tpcases
             (\f fargs g gargs.
                  if f = g /\ LENGTH fargs = LENGTH gargs
                  then unify1
                       (FST (env1,eqs1),
                        APPEND (ZIP fargs gargs) (TL (SND (env1,eqs1))))
                  else NONE)
             (\x t.
                  if MEM x (MAP FST (FST (env1,eqs1)))
                  then unify1
                       (FST (env1,eqs1),
                        CONS (ASSOC x (FST (env1,eqs1)),t)
                        (TL (SND (env1,eqs1))))
                  else if istriv (FST (env1,eqs1)) x t = Exception
                       then NONE
                       else if istriv (FST (env1,eqs1)) x t = TT
                            then unify1
                                 (FST (env1,eqs1),TL (SND (env1,eqs1)))
                            else unify1
                                 (CONS (x,t) (FST (env1,eqs1)),
                                  TL (SND (env1,eqs1))))
             (\f args x.
                  unify1
                  (FST (env1,eqs1),
                   CONS (V x,Fn f args) (TL (SND (env1,eqs1)))))
             (HD (SND (env1,eqs1)))) =
    (if ~LOOPFREE (FST (env1,eqs1))
     then NONE
     else if SND (env1,eqs1) = []
        then SOME (FST (env1,eqs1))
        else tpcases
             (\f fargs g gargs.
                  if f = g /\ LENGTH fargs = LENGTH gargs
                  then unify2
                       (FST (env1,eqs1),
                        APPEND (ZIP fargs gargs) (TL (SND (env1,eqs1))))
                  else NONE)
             (\x t.
                  if MEM x (MAP FST (FST (env1,eqs1)))
                  then unify2
                       (FST (env1,eqs1),
                        CONS (ASSOC x (FST (env1,eqs1)),t)
                        (TL (SND (env1,eqs1))))
                  else if istriv (FST (env1,eqs1)) x t = Exception
                       then NONE
                       else if istriv (FST (env1,eqs1)) x t = TT
                            then unify2
                                 (FST (env1,eqs1),TL (SND (env1,eqs1)))
                            else unify2
                                 (CONS (x,t) (FST (env1,eqs1)),
                                  TL (SND (env1,eqs1))))
             (\f args x.
                  unify2
                  (FST (env1,eqs1),
                   CONS (V x,Fn f args) (TL (SND (env1,eqs1)))))
             (HD (SND (env1,eqs1)))) [3]
    proof
      let env1 be (num#term)list;
      let eqs1 be (term#term)list;
      (!env2 eqs2.
           CALLORDER (env2,eqs2) (env1,eqs1)
           ==> unify1 (env2,eqs2) = unify2 (env2,eqs2))
      ==> (if ~LOOPFREE env1
           then NONE
           else if eqs1 = []
                then SOME env1
                else tpcases
                     (\f fargs g gargs.
                          if f = g /\ LENGTH fargs = LENGTH gargs
                          then unify1
                               (env1,
                                APPEND (ZIP fargs gargs) (TL eqs1))
                          else NONE)
                     (\x t.
                          if MEM x (MAP FST env1)
                          then unify1
                               (env1,CONS (ASSOC x env1,t) (TL eqs1))
                          else if istriv env1 x t = Exception
                               then NONE
                               else if istriv env1 x t = TT
                                    then unify1 (env1,TL eqs1)
                                    else unify1
                                         (CONS (x,t) env1,TL eqs1))
                     (\f args x.
                          unify1 (env1,CONS (V x,Fn f args) (TL eqs1)))
                     (HD eqs1)) =
          (if ~LOOPFREE env1
           then NONE
           else if eqs1 = []
                then SOME env1
                else tpcases
                     (\f fargs g gargs.
                          if f = g /\ LENGTH fargs = LENGTH gargs
                          then unify2
                               (env1,
                                APPEND (ZIP fargs gargs) (TL eqs1))
                          else NONE)
                     (\x t.
                          if MEM x (MAP FST env1)
                          then unify2
                               (env1,CONS (ASSOC x env1,t) (TL eqs1))
                          else if istriv env1 x t = Exception
                               then NONE
                               else if istriv env1 x t = TT
                                    then unify2 (env1,TL eqs1)
                                    else unify2
                                         (CONS (x,t) env1,TL eqs1))
                     (\f args x.
                          unify2 (env1,CONS (V x,Fn f args) (TL eqs1)))
                     (HD eqs1)) [4]
      proof
        assume !env2 eqs2.
                   CALLORDER (env2,eqs2) (env1,eqs1)
                   ==> unify1 (env2,eqs2) = unify2 (env2,eqs2) [5];
        LOOPFREE env1
        ==> (if ~LOOPFREE env1
             then NONE
             else if eqs1 = []
                  then SOME env1
                  else tpcases
                       (\f fargs g gargs.
                            if f = g /\ LENGTH fargs = LENGTH gargs
                            then unify1
                                 (env1,
                                  APPEND (ZIP fargs gargs) (TL eqs1))
                            else NONE)
                       (\x t.
                            if MEM x (MAP FST env1)
                            then unify1
                                 (env1,CONS (ASSOC x env1,t) (TL eqs1))
                            else if istriv env1 x t = Exception
                                 then NONE
                                 else if istriv env1 x t = TT
                                      then unify1 (env1,TL eqs1)
                                      else unify1
                                           (CONS (x,t) env1,TL eqs1))
                       (\f args x.
                            unify1
                            (env1,CONS (V x,Fn f args) (TL eqs1)))
                       (HD eqs1)) =
            (if ~LOOPFREE env1
             then NONE
             else if eqs1 = []
                  then SOME env1
                  else tpcases
                       (\f fargs g gargs.
                            if f = g /\ LENGTH fargs = LENGTH gargs
                            then unify2
                                 (env1,
                                  APPEND (ZIP fargs gargs) (TL eqs1))
                            else NONE)
                       (\x t.
                            if MEM x (MAP FST env1)
                            then unify2
                                 (env1,CONS (ASSOC x env1,t) (TL eqs1))
                            else if istriv env1 x t = Exception
                                 then NONE
                                 else if istriv env1 x t = TT
                                      then unify2 (env1,TL eqs1)
                                      else unify2
                                           (CONS (x,t) env1,TL eqs1))
                       (\f args x.
                            unify2
                            (env1,CONS (V x,Fn f args) (TL eqs1)))
                       (HD eqs1)) [6]
        proof
          assume LOOPFREE env1 [7];
          (if ([] :(term#term)list) = ([] :(term#term)list)
           then SOME env1
           else tpcases
                (\f fargs g gargs.
                     if f = g /\ LENGTH fargs = LENGTH gargs
                     then unify1
                          (env1,
                           APPEND (ZIP fargs gargs)
                           (TL ([] :(term#term)list)))
                     else NONE)
                (\x t.
                     if MEM x (MAP FST env1)
                     then unify1
                          (env1,
                           CONS (ASSOC x env1,t)
                           (TL ([] :(term#term)list)))
                     else if istriv env1 x t = Exception
                          then NONE
                          else if istriv env1 x t = TT
                               then unify1
                                    (env1,TL ([] :(term#term)list))
                               else unify1
                                    (CONS (x,t) env1,
                                     TL ([] :(term#term)list)))
                (\f args x.
                     unify1
                     (env1,
                      CONS (V x,Fn f args) (TL ([] :(term#term)list))))
                (HD ([] :(term#term)list))) =
          (if ([] :(term#term)list) = ([] :(term#term)list)
           then SOME env1
           else tpcases
                (\f fargs g gargs.
                     if f = g /\ LENGTH fargs = LENGTH gargs
                     then unify2
                          (env1,
                           APPEND (ZIP fargs gargs)
                           (TL ([] :(term#term)list)))
                     else NONE)
                (\x t.
                     if MEM x (MAP FST env1)
                     then unify2
                          (env1,
                           CONS (ASSOC x env1,t)
                           (TL ([] :(term#term)list)))
                     else if istriv env1 x t = Exception
                          then NONE
                          else if istriv env1 x t = TT
                               then unify2
                                    (env1,TL ([] :(term#term)list))
                               else unify2
                                    (CONS (x,t) env1,
                                     TL ([] :(term#term)list)))
                (\f args x.
                     unify2
                     (env1,
                      CONS (V x,Fn f args) (TL ([] :(term#term)list))))
                (HD ([] :(term#term)list))) [8]
            by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC []),5,7;
          !hpr oth.
              LOOPFREE env1
              ==> (!env2 eqs2.
                       CALLORDER (env2,eqs2) (env1,CONS hpr oth)
                       ==> unify1 (env2,eqs2) = unify2 (env2,eqs2))
              ==> (if CONS hpr oth = []
                   then SOME env1
                   else tpcases
                        (\f fargs g gargs.
                             if f = g /\ LENGTH fargs = LENGTH gargs
                             then unify1
                                  (env1,
                                   APPEND (ZIP fargs gargs)
                                   (TL (CONS hpr oth)))
                             else NONE)
                        (\x t.
                             if MEM x (MAP FST env1)
                             then unify1
                                  (env1,
                                   CONS (ASSOC x env1,t)
                                   (TL (CONS hpr oth)))
                             else if istriv env1 x t = Exception
                                  then NONE
                                  else if istriv env1 x t = TT
                                       then unify1
                                            (env1,TL (CONS hpr oth))
                                       else unify1
                                            (CONS (x,t) env1,
                                             TL (CONS hpr oth)))
                        (\f args x.
                             unify1
                             (env1,
                              CONS (V x,Fn f args) (TL (CONS hpr oth))))
                        (HD (CONS hpr oth))) =
                  (if CONS hpr oth = []
                   then SOME env1
                   else tpcases
                        (\f fargs g gargs.
                             if f = g /\ LENGTH fargs = LENGTH gargs
                             then unify2
                                  (env1,
                                   APPEND (ZIP fargs gargs)
                                   (TL (CONS hpr oth)))
                             else NONE)
                        (\x t.
                             if MEM x (MAP FST env1)
                             then unify2
                                  (env1,
                                   CONS (ASSOC x env1,t)
                                   (TL (CONS hpr oth)))
                             else if istriv env1 x t = Exception
                                  then NONE
                                  else if istriv env1 x t = TT
                                       then unify2
                                            (env1,TL (CONS hpr oth))
                                       else unify2
                                            (CONS (x,t) env1,
                                             TL (CONS hpr oth)))
                        (\f args x.
                             unify2
                             (env1,
                              CONS (V x,Fn f args) (TL (CONS hpr oth))))
                        (HD (CONS hpr oth))) [9]
          proof
            let hpr be term#term;
            let oth be (term#term)list;
            assume LOOPFREE env1 [10];
            assume !env2 eqs2.
                       CALLORDER (env2,eqs2) (env1,CONS hpr oth)
                       ==> unify1 (env2,eqs2) = unify2 (env2,eqs2) [11];
            LOOPFREE env1
            ==> (!env2 eqs2.
                     CALLORDER (env2,eqs2)
                     (env1,CONS (FST hpr,SND hpr) oth)
                     ==> unify1 (env2,eqs2) = unify2 (env2,eqs2))
            ==> tpcases
                (\f fargs g gargs.
                     if f = g /\ LENGTH fargs = LENGTH gargs
                     then unify1 (env1,APPEND (ZIP fargs gargs) oth)
                     else NONE)
                (\x t.
                     if MEM x (MAP FST env1)
                     then unify1 (env1,CONS (ASSOC x env1,t) oth)
                     else if istriv env1 x t = Exception
                          then NONE
                          else if istriv env1 x t = TT
                               then unify1 (env1,oth)
                               else unify1 (CONS (x,t) env1,oth))
                (\f args x. unify1 (env1,CONS (V x,Fn f args) oth))
                (FST hpr,SND hpr) =
                tpcases
                (\f fargs g gargs.
                     if f = g /\ LENGTH fargs = LENGTH gargs
                     then unify2 (env1,APPEND (ZIP fargs gargs) oth)
                     else NONE)
                (\x t.
                     if MEM x (MAP FST env1)
                     then unify2 (env1,CONS (ASSOC x env1,t) oth)
                     else if istriv env1 x t = Exception
                          then NONE
                          else if istriv env1 x t = TT
                               then unify2 (env1,oth)
                               else unify2 (CONS (x,t) env1,oth))
                (\f args x. unify2 (env1,CONS (V x,Fn f args) oth))
                (FST hpr,SND hpr) [12]
            proof
              assume LOOPFREE env1 [13];
              assume !env2 eqs2.
                         CALLORDER (env2,eqs2)
                         (env1,CONS (FST hpr,SND hpr) oth)
                         ==> unify1 (env2,eqs2) = unify2 (env2,eqs2) [14];
              !x.
                  LOOPFREE env1
                  ==> (!env2 eqs2.
                           CALLORDER (env2,eqs2)
                           (env1,CONS (V x,SND hpr) oth)
                           ==> unify1 (env2,eqs2) = unify2 (env2,eqs2))
                  ==> tpcases
                      (\f fargs g gargs.
                           if f = g /\ LENGTH fargs = LENGTH gargs
                           then unify1
                                (env1,APPEND (ZIP fargs gargs) oth)
                           else NONE)
                      (\x t.
                           if MEM x (MAP FST env1)
                           then unify1 (env1,CONS (ASSOC x env1,t) oth)
                           else if istriv env1 x t = Exception
                                then NONE
                                else if istriv env1 x t = TT
                                     then unify1 (env1,oth)
                                     else unify1 (CONS (x,t) env1,oth))
                      (\f args x.
                           unify1 (env1,CONS (V x,Fn f args) oth))
                      (V x,SND hpr) =
                      tpcases
                      (\f fargs g gargs.
                           if f = g /\ LENGTH fargs = LENGTH gargs
                           then unify2
                                (env1,APPEND (ZIP fargs gargs) oth)
                           else NONE)
                      (\x t.
                           if MEM x (MAP FST env1)
                           then unify2 (env1,CONS (ASSOC x env1,t) oth)
                           else if istriv env1 x t = Exception
                                then NONE
                                else if istriv env1 x t = TT
                                     then unify2 (env1,oth)
                                     else unify2 (CONS (x,t) env1,oth))
                      (\f args x.
                           unify2 (env1,CONS (V x,Fn f args) oth))
                      (V x,SND hpr) [15]
              proof
                let x be num;
                assume LOOPFREE env1 [16];
                assume !env2 eqs2.
                           CALLORDER (env2,eqs2)
                           (env1,CONS (V x,SND hpr) oth)
                           ==> unify1 (env2,eqs2) = unify2 (env2,eqs2) [17];
                !t.
                    SND hpr = t
                    ==> LOOPFREE env1
                    ==> (!env2 eqs2.
                             CALLORDER (env2,eqs2)
                             (env1,CONS (V x,t) oth)
                             ==> unify1 (env2,eqs2) =
                                 unify2 (env2,eqs2))
                    ==> tpcases
                        (\f fargs g gargs.
                             if f = g /\ LENGTH fargs = LENGTH gargs
                             then unify1
                                  (env1,APPEND (ZIP fargs gargs) oth)
                             else NONE)
                        (\x t.
                             if MEM x (MAP FST env1)
                             then unify1
                                  (env1,CONS (ASSOC x env1,t) oth)
                             else if istriv env1 x t = Exception
                                  then NONE
                                  else if istriv env1 x t = TT
                                       then unify1 (env1,oth)
                                       else unify1
                                            (CONS (x,t) env1,oth))
                        (\f args x.
                             unify1 (env1,CONS (V x,Fn f args) oth))
                        (V x,t) =
                        tpcases
                        (\f fargs g gargs.
                             if f = g /\ LENGTH fargs = LENGTH gargs
                             then unify2
                                  (env1,APPEND (ZIP fargs gargs) oth)
                             else NONE)
                        (\x t.
                             if MEM x (MAP FST env1)
                             then unify2
                                  (env1,CONS (ASSOC x env1,t) oth)
                             else if istriv env1 x t = Exception
                                  then NONE
                                  else if istriv env1 x t = TT
                                       then unify2 (env1,oth)
                                       else unify2
                                            (CONS (x,t) env1,oth))
                        (\f args x.
                             unify2 (env1,CONS (V x,Fn f args) oth))
                        (V x,t) [18]
                proof
                  let t be term;
                  assume SND hpr = t [19];
                  assume LOOPFREE env1 [20];
                  assume !env2 eqs2.
                             CALLORDER (env2,eqs2)
                             (env1,CONS (V x,t) oth)
                             ==> unify1 (env2,eqs2) =
                                 unify2 (env2,eqs2) [21];
                  MEM x (MAP FST env1)
                  ==> (if MEM x (MAP FST env1)
                       then unify1 (env1,CONS (ASSOC x env1,t) oth)
                       else if istriv env1 x t = Exception
                            then NONE
                            else if istriv env1 x t = TT
                                 then unify1 (env1,oth)
                                 else unify1 (CONS (x,t) env1,oth)) =
                      (if MEM x (MAP FST env1)
                       then unify2 (env1,CONS (ASSOC x env1,t) oth)
                       else if istriv env1 x t = Exception
                            then NONE
                            else if istriv env1 x t = TT
                                 then unify2 (env1,oth)
                                 else unify2 (CONS (x,t) env1,oth)) [22]
                  proof
                    assume MEM x (MAP FST env1) [23];
                    ?x' t' oth'.
                        CONS (V x,t) oth = CONS (V x',t') oth' /\
                        (MEM x' (MAP FST env1) /\
                         CONS (ASSOC x env1,t) oth =
                         CONS (ASSOC x' env1,t') oth' \/
                         ~MEM x' (MAP FST env1) /\
                         istriv env1 x' t' = TT /\
                         CONS (ASSOC x env1,t) oth = oth') [24]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),21,20,19,23;
                    (?x' t' oth'.
                         CONS (V x,t) oth = CONS (V x',t') oth' /\
                         (MEM x' (MAP FST env1) /\
                          CONS (ASSOC x env1,t) oth =
                          CONS (ASSOC x' env1,t') oth' \/
                          ~MEM x' (MAP FST env1) /\
                          istriv env1 x' t' = TT /\
                          CONS (ASSOC x env1,t) oth = oth')) \/
                    (?x' f args oth'.
                         CONS (V x,t) oth = CONS (Fn f args,V x') oth' /\
                         CONS (ASSOC x env1,t) oth =
                         CONS (V x',Fn f args) oth') [25]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ1_TAC),21,20,19,23,24;
                    (?f args1 args2 oth'.
                         LENGTH args1 = LENGTH args2 /\
                         CONS (V x,t) oth =
                         CONS (Fn f args1,Fn f args2) oth' /\
                         CONS (ASSOC x env1,t) oth =
                         APPEND (ZIP args1 args2) oth') \/
                    (?x' t' oth'.
                         CONS (V x,t) oth = CONS (V x',t') oth' /\
                         (MEM x' (MAP FST env1) /\
                          CONS (ASSOC x env1,t) oth =
                          CONS (ASSOC x' env1,t') oth' \/
                          ~MEM x' (MAP FST env1) /\
                          istriv env1 x' t' = TT /\
                          CONS (ASSOC x env1,t) oth = oth')) \/
                    (?x' f args oth'.
                         CONS (V x,t) oth = CONS (Fn f args,V x') oth' /\
                         CONS (ASSOC x env1,t) oth =
                         CONS (V x',Fn f args) oth') [26]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),21,20,19,23,25;
                    CRIGHT (env1,CONS (ASSOC x env1,t) oth)
                    (env1,CONS (V x,t) oth) [27]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CRIGHT]),21,20,19,23,26;
                    MEASURE MLEFT (env1,CONS (ASSOC x env1,t) oth)
                    (env1,CONS (V x,t) oth) \/
                    CRIGHT (env1,CONS (ASSOC x env1,t) oth)
                    (env1,CONS (V x,t) oth) [28]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),21,20,19,23,27;
                    CALLORDER (env1,CONS (ASSOC x env1,t) oth)
                    (env1,CONS (V x,t) oth) [29]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [CALLORDER]),21,20,19,23,28;
                    unify1 (env1,CONS (ASSOC x env1,t) oth) =
                    unify2 (env1,CONS (ASSOC x env1,t) oth) [30]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),21,20,19,23,29;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),21,20,19,23,30;
                  ~MEM x (MAP FST env1)
                  ==> (if MEM x (MAP FST env1)
                       then unify1 (env1,CONS (ASSOC x env1,t) oth)
                       else if istriv env1 x t = Exception
                            then NONE
                            else if istriv env1 x t = TT
                                 then unify1 (env1,oth)
                                 else unify1 (CONS (x,t) env1,oth)) =
                      (if MEM x (MAP FST env1)
                       then unify2 (env1,CONS (ASSOC x env1,t) oth)
                       else if istriv env1 x t = Exception
                            then NONE
                            else if istriv env1 x t = TT
                                 then unify2 (env1,oth)
                                 else unify2 (CONS (x,t) env1,oth)) [31]
                  proof
                    assume ~MEM x (MAP FST env1) [32];
                    istriv env1 x t = Exception
                    ==> (if istriv env1 x t = Exception
                         then NONE
                         else if istriv env1 x t = TT
                              then unify1 (env1,oth)
                              else unify1 (CONS (x,t) env1,oth)) =
                        (if istriv env1 x t = Exception
                         then NONE
                         else if istriv env1 x t = TT
                              then unify2 (env1,oth)
                              else unify2 (CONS (x,t) env1,oth)) [33]
                    proof
                      assume istriv env1 x t = Exception [34];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),21,20,19,32,34;
                    ~(istriv env1 x t = Exception)
                    ==> (if istriv env1 x t = Exception
                         then NONE
                         else if istriv env1 x t = TT
                              then unify1 (env1,oth)
                              else unify1 (CONS (x,t) env1,oth)) =
                        (if istriv env1 x t = Exception
                         then NONE
                         else if istriv env1 x t = TT
                              then unify2 (env1,oth)
                              else unify2 (CONS (x,t) env1,oth)) [35]
                    proof
                      assume ~(istriv env1 x t = Exception) [36];
                      istriv env1 x t = TT
                      ==> (if istriv env1 x t = TT
                           then unify1 (env1,oth)
                           else unify1 (CONS (x,t) env1,oth)) =
                          (if istriv env1 x t = TT
                           then unify2 (env1,oth)
                           else unify2 (CONS (x,t) env1,oth)) [37]
                      proof
                        assume istriv env1 x t = TT [38];
                        ?x' t' oth'.
                            CONS (V x,t) oth = CONS (V x',t') oth' /\
                            (MEM x' (MAP FST env1) /\
                             oth = CONS (ASSOC x' env1,t') oth' \/
                             ~MEM x' (MAP FST env1) /\
                             istriv env1 x' t' = TT /\
                             oth = oth') [39]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),21,20,19,32,36,38;
                        (?x' t' oth'.
                             CONS (V x,t) oth = CONS (V x',t') oth' /\
                             (MEM x' (MAP FST env1) /\
                              oth = CONS (ASSOC x' env1,t') oth' \/
                              ~MEM x' (MAP FST env1) /\
                              istriv env1 x' t' = TT /\
                              oth = oth')) \/
                        (?x' f args oth'.
                             CONS (V x,t) oth =
                             CONS (Fn f args,V x') oth' /\
                             oth = CONS (V x',Fn f args) oth') [40]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),21,20,19,32,36,38,39;
                        (?f args1 args2 oth'.
                             LENGTH args1 = LENGTH args2 /\
                             CONS (V x,t) oth =
                             CONS (Fn f args1,Fn f args2) oth' /\
                             oth = APPEND (ZIP args1 args2) oth') \/
                        (?x' t' oth'.
                             CONS (V x,t) oth = CONS (V x',t') oth' /\
                             (MEM x' (MAP FST env1) /\
                              oth = CONS (ASSOC x' env1,t') oth' \/
                              ~MEM x' (MAP FST env1) /\
                              istriv env1 x' t' = TT /\
                              oth = oth')) \/
                        (?x' f args oth'.
                             CONS (V x,t) oth =
                             CONS (Fn f args,V x') oth' /\
                             oth = CONS (V x',Fn f args) oth') [41]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),21,20,19,32,36,38,40;
                        CRIGHT (env1,oth) (env1,CONS (V x,t) oth) [42]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CRIGHT]),21,20,19,32,36,38,41;
                        MEASURE MLEFT (env1,oth)
                        (env1,CONS (V x,t) oth) \/
                        CRIGHT (env1,oth) (env1,CONS (V x,t) oth) [43]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),21,20,19,32,36,38,42;
                        CALLORDER (env1,oth) (env1,CONS (V x,t) oth) [44]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CALLORDER]),21,20,19,32,36,38,43;
                        unify1 (env1,oth) = unify2 (env1,oth) [45]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),21,20,19,32,36,38,44;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),21,20,19,32,36,38,45;
                      ~(istriv env1 x t = TT)
                      ==> (if istriv env1 x t = TT
                           then unify1 (env1,oth)
                           else unify1 (CONS (x,t) env1,oth)) =
                          (if istriv env1 x t = TT
                           then unify2 (env1,oth)
                           else unify2 (CONS (x,t) env1,oth)) [46]
                      proof
                        assume ~(istriv env1 x t = TT) [47];
                        {x} UNION
                        LIST_UNION (MAP FVT (MAP (V o FST) env1)) =
                        x INSERT
                        LIST_UNION (MAP FVT (MAP (V o FST) env1)) [48]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SET_TAC []),21,20,19,32,36,47;
                        FVT
                        (Fn 0
                        (CONS ((V o FST) (x,t)) (MAP (V o FST) env1))) =
                        x INSERT FVT (Fn 0 (MAP (V o FST) env1)) [49]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVT; MAP; LIST_UNION; o_THM; FST]),21,20,19,32,36,47,48;
                        {x} UNION LIST_UNION (MAP FVT (MAP FST oth)) =
                        x INSERT LIST_UNION (MAP FVT (MAP FST oth)) [50]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SET_TAC []),21,20,19,32,36,47;
                        FVT (Fn 0 (CONS (V x) (MAP FST oth))) =
                        x INSERT FVT (Fn 0 (MAP FST oth)) [51]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVT; MAP; LIST_UNION; o_THM; FST]),21,20,19,32,36,47,50;
                        FVT (Fn 0 (CONS t (MAP SND env1))) =
                        FVT t UNION FVT (Fn 0 (MAP SND env1)) [52]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [FVT; MAP; LIST_UNION; o_THM; FST]),21,20,19,32,36,47;
                        FVT (Fn 0 (CONS t (MAP SND oth))) =
                        FVT t UNION FVT (Fn 0 (MAP SND oth)) [53]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [FVT; MAP; LIST_UNION; o_THM; FST]),21,20,19,32,36,47;
                        FVT (Fn 0 (MAP FST oth)) UNION
                        FVT (Fn 0 (MAP SND oth)) UNION
                        (FVT t UNION FVT (Fn 0 (MAP SND env1))) UNION
                        x INSERT FVT (Fn 0 (MAP (V o FST) env1)) =
                        x INSERT FVT (Fn 0 (MAP FST oth)) UNION
                        (FVT t UNION FVT (Fn 0 (MAP SND oth))) UNION
                        FVT (Fn 0 (MAP SND env1)) UNION
                        FVT (Fn 0 (MAP (V o FST) env1)) [54]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [EXTENSION; IN_UNION; DISJ_ACI; IN_INSERT]),21,20,19,32,36,47;
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         (FVT t UNION FVT (Fn 0 (MAP SND env1))) UNION
                         x INSERT FVT (Fn 0 (MAP (V o FST) env1))) =
                        CARD
                        (x INSERT FVT (Fn 0 (MAP FST oth)) UNION
                         (FVT t UNION FVT (Fn 0 (MAP SND oth))) UNION
                         FVT (Fn 0 (MAP SND env1)) UNION
                         FVT (Fn 0 (MAP (V o FST) env1))) [55]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),21,20,19,32,36,47,54;
                        x IN FVT (Fn 0 (MAP (V o FST) env1))
                        ==> CARD (FVT (Fn 0 (MAP (V o FST) env1))) =
                            CARD (FVT (Fn 0 (MAP (V o FST) env1))) + 1 [56]
                        proof
                          assume x IN FVT (Fn 0 (MAP (V o FST) env1)) [57];
                          x IN
                          LIST_UNION
                          (MAP FVT
                          (MAP (V o FST) ([] :(num#term)list)))
                          ==> MEM x (MAP FST ([] :(num#term)list)) [58]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [LIST_UNION; MEM; MAP; NOT_IN_EMPTY]),21,20,19,36,47;
                          !h t'.
                              (x IN
                               LIST_UNION
                               (MAP FVT
                               ((MAP :(num#term->term)->(num#term)list->(term)list)
                                (V o FST)
                               t'))
                               ==> MEM x (MAP FST t'))
                              ==> x IN
                                  LIST_UNION
                                  (MAP FVT
                                  ((MAP :(num#term->term)->(num#term)list->(term)list)
                                   (V o FST)
                                  (CONS h t')))
                              ==> MEM x (MAP FST (CONS h t')) [59]
                          proof
                            let h be num#term;
                            let t' be (num#term)list;
                            assume x IN
                                   LIST_UNION
                                   (MAP FVT (MAP (V o FST) t'))
                                   ==> MEM x (MAP FST t') [60];
                            x = FST h
                            ==> x = FST h \/ MEM x (MAP FST t') [61]
                            proof
                              assume x = FST h [62];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),21,20,19,36,47,60,62;
                            x IN
                            LIST_UNION (MAP FVT (MAP (V o FST) t'))
                            ==> x = FST h \/ MEM x (MAP FST t') [63]
                            proof
                              assume x IN
                                     LIST_UNION
                                     (MAP FVT (MAP (V o FST) t')) [64];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),21,20,19,36,47,60,64;
                            x = FST h \/
                            x IN
                            LIST_UNION (MAP FVT (MAP (V o FST) t'))
                            ==> x = FST h \/ MEM x (MAP FST t') [65]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),21,20,19,36,47,60,61,63;
                            x IN
                            FVT ((V o FST) h) UNION
                            LIST_UNION (MAP FVT (MAP (V o FST) t'))
                            ==> x = FST h \/ MEM x (MAP FST t') [66]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; FVT; IN_UNION; IN_INSERT; NOT_IN_EMPTY]),21,20,19,36,47,60,65;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIST_UNION; MEM; MAP; NOT_IN_EMPTY]),21,20,19,36,47,60,66;
                          !env1.
                              x IN
                              LIST_UNION
                              (MAP FVT
                              ((MAP :(num#term->term)->(num#term)list->(term)list)
                               (V o FST)
                              env1))
                              ==> MEM x (MAP FST env1) [67]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),21,20,19,36,47,58,59;
                          !env1.
                              x IN
                              FVT
                              (Fn 0
                              ((MAP :(num#term->term)->(num#term)list->(term)list)
                               (V o FST)
                              env1))
                              ==> MEM x (MAP FST env1) [68]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVT]),21,20,19,36,47,67;
                          x IN FVT (Fn 0 (MAP (V o FST) env1))
                          ==> MEM x (MAP FST env1) [69]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "env1:(num#term)list"), (parse_term "env1:(num#term)list"))),21,20,19,36,47,68;
                          ~MEM x (MAP FST env1)
                          ==> x IN FVT (Fn 0 (MAP (V o FST) env1))
                          ==> CARD (FVT (Fn 0 (MAP (V o FST) env1))) =
                              CARD (FVT (Fn 0 (MAP (V o FST) env1))) +
                              1 [70]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> a) ==> ~a ==> b ==> c"))),21,20,19,36,47,69;
                          x IN FVT (Fn 0 (MAP (V o FST) env1))
                          ==> CARD (FVT (Fn 0 (MAP (V o FST) env1))) =
                              CARD (FVT (Fn 0 (MAP (V o FST) env1))) +
                              1 [71]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~MEM x (MAP FST (env1:(num#term)list))")),21,20,19,32,36,47,70;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "x IN FVT (Fn 0 (MAP (V o FST) (env1:(num#term)list)))")),21,20,19,32,36,47,57,71;
                        ~(x IN FVT (Fn 0 (MAP (V o FST) env1)))
                        ==> CARD (FVT (Fn 0 (MAP (V o FST) env1))) + 1 =
                            CARD (FVT (Fn 0 (MAP (V o FST) env1))) + 1 [72]
                        proof
                          assume ~(x IN
                                   FVT (Fn 0 (MAP (V o FST) env1))) [73];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),21,20,19,32,36,47,73;
                        (if x IN FVT (Fn 0 (MAP (V o FST) env1))
                         then CARD (FVT (Fn 0 (MAP (V o FST) env1)))
                         else CARD (FVT (Fn 0 (MAP (V o FST) env1))) +
                              1) =
                        CARD (FVT (Fn 0 (MAP (V o FST) env1))) + 1 [74]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),21,20,19,32,36,47,56,72;
                        CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env1))) =
                        CARD (FVT (Fn 0 (MAP (V o FST) env1))) + 1 [75]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [CARD_CLAUSES; FVT_FINITE; ADD1]),21,20,19,32,36,47,74;
                        !x'.
                            x' = x
                            ==> x' IN FVT (Fn 0 (MAP FST oth)) \/
                                x' IN FVT (Fn 0 (MAP SND oth)) \/
                                (x' IN FVT t \/
                                 x' IN FVT (Fn 0 (MAP SND env1))) \/
                                x' = x \/
                                x' IN FVT (Fn 0 (MAP (V o FST) env1)) [76]
                        proof
                          let x' be num;
                          assume x' = x [77];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),21,20,19,32,36,47,77;
                        !x'.
                            x' IN FVT (Fn 0 (MAP (V o FST) env1))
                            ==> x' IN FVT (Fn 0 (MAP FST oth)) \/
                                x' IN FVT (Fn 0 (MAP SND oth)) \/
                                (x' IN FVT t \/
                                 x' IN FVT (Fn 0 (MAP SND env1))) \/
                                x' = x \/
                                x' IN FVT (Fn 0 (MAP (V o FST) env1)) [78]
                        proof
                          let x' be num;
                          assume x' IN FVT (Fn 0 (MAP (V o FST) env1)) [79];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),21,20,19,32,36,47,79;
                        !x'.
                            x' = x \/
                            x' IN FVT (Fn 0 (MAP (V o FST) env1))
                            ==> x' IN FVT (Fn 0 (MAP FST oth)) \/
                                x' IN FVT (Fn 0 (MAP SND oth)) \/
                                (x' IN FVT t \/
                                 x' IN FVT (Fn 0 (MAP SND env1))) \/
                                x' = x \/
                                x' IN FVT (Fn 0 (MAP (V o FST) env1)) [80]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),21,20,19,32,36,47,76,78;
                        x INSERT FVT (Fn 0 (MAP (V o FST) env1)) SUBSET
                        FVT (Fn 0 (MAP FST oth)) UNION
                        FVT (Fn 0 (MAP SND oth)) UNION
                        (FVT t UNION FVT (Fn 0 (MAP SND env1))) UNION
                        x INSERT FVT (Fn 0 (MAP (V o FST) env1)) [81]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNION; IN_INSERT]),21,20,19,32,36,47,80;
                        x INSERT FVT (Fn 0 (MAP (V o FST) env1)) SUBSET
                        FVT (Fn 0 (MAP FST oth)) UNION
                        FVT (Fn 0 (MAP SND oth)) UNION
                        (FVT t UNION FVT (Fn 0 (MAP SND env1))) UNION
                        x INSERT FVT (Fn 0 (MAP (V o FST) env1)) /\
                        FINITE
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         (FVT t UNION FVT (Fn 0 (MAP SND env1))) UNION
                         x INSERT FVT (Fn 0 (MAP (V o FST) env1))) [82]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_UNION; FVT_FINITE; FINITE_INSERT]),21,20,19,32,36,47,81;
                        CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env1))) <=
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         (FVT t UNION FVT (Fn 0 (MAP SND env1))) UNION
                         x INSERT FVT (Fn 0 (MAP (V o FST) env1))) [83]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),21,20,19,32,36,47,82;
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         (FVT t UNION FVT (Fn 0 (MAP SND env1))) UNION
                         x INSERT FVT (Fn 0 (MAP (V o FST) env1))) =
                        CARD
                        (x INSERT FVT (Fn 0 (MAP FST oth)) UNION
                         (FVT t UNION FVT (Fn 0 (MAP SND oth))) UNION
                         FVT (Fn 0 (MAP SND env1)) UNION
                         FVT (Fn 0 (MAP (V o FST) env1))) /\
                        CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env1))) =
                        CARD (FVT (Fn 0 (MAP (V o FST) env1))) + 1 /\
                        CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env1))) <=
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         (FVT t UNION FVT (Fn 0 (MAP SND env1))) UNION
                         x INSERT FVT (Fn 0 (MAP (V o FST) env1))) [84]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),21,20,19,32,36,47,55,75,83;
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         (FVT t UNION FVT (Fn 0 (MAP SND env1))) UNION
                         x INSERT FVT (Fn 0 (MAP (V o FST) env1))) =
                        CARD
                        (x INSERT FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (CONS t (MAP SND oth))) UNION
                         FVT (Fn 0 (MAP SND env1)) UNION
                         FVT (Fn 0 (MAP (V o FST) env1))) /\
                        CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env1))) =
                        CARD (FVT (Fn 0 (MAP (V o FST) env1))) + 1 /\
                        CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env1))) <=
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         (FVT t UNION FVT (Fn 0 (MAP SND env1))) UNION
                         x INSERT FVT (Fn 0 (MAP (V o FST) env1))) [85] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FVT(Fn 0 (CONS t (MAP SND oth))) =\n    FVT(t) UNION FVT(Fn 0 (MAP SND (oth:(term#term)list)))")
  SUBST1_TAC),21,20,19,32,36,47,53,84;
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         FVT (Fn 0 (CONS t (MAP SND env1))) UNION
                         x INSERT FVT (Fn 0 (MAP (V o FST) env1))) =
                        CARD
                        (x INSERT FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (CONS t (MAP SND oth))) UNION
                         FVT (Fn 0 (MAP SND env1)) UNION
                         FVT (Fn 0 (MAP (V o FST) env1))) /\
                        CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env1))) =
                        CARD (FVT (Fn 0 (MAP (V o FST) env1))) + 1 /\
                        CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env1))) <=
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         FVT (Fn 0 (CONS t (MAP SND env1))) UNION
                         x INSERT FVT (Fn 0 (MAP (V o FST) env1))) [86] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FVT(Fn 0 (CONS t (MAP SND env1))) =\n    FVT(t) UNION FVT(Fn 0 (MAP SND (env1:(num#term)list)))")
  SUBST1_TAC),21,20,19,32,36,47,52,85;
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         FVT (Fn 0 (CONS t (MAP SND env1))) UNION
                         x INSERT FVT (Fn 0 (MAP (V o FST) env1))) =
                        CARD
                        (FVT (Fn 0 (CONS (V x) (MAP FST oth))) UNION
                         FVT (Fn 0 (CONS t (MAP SND oth))) UNION
                         FVT (Fn 0 (MAP SND env1)) UNION
                         FVT (Fn 0 (MAP (V o FST) env1))) /\
                        CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env1))) =
                        CARD (FVT (Fn 0 (MAP (V o FST) env1))) + 1 /\
                        CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env1))) <=
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         FVT (Fn 0 (CONS t (MAP SND env1))) UNION
                         x INSERT FVT (Fn 0 (MAP (V o FST) env1))) [87] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FVT(Fn 0 (CONS (V x) (MAP FST (oth:(term#term)list)))) =\n    x INSERT FVT(Fn 0 (MAP FST oth))")
  SUBST1_TAC),21,20,19,32,36,47,51,86;
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         FVT (Fn 0 (CONS t (MAP SND env1))) UNION
                         FVT
                         (Fn 0
                         (CONS ((V o FST) (x,t)) (MAP (V o FST) env1)))) =
                        CARD
                        (FVT (Fn 0 (CONS (V x) (MAP FST oth))) UNION
                         FVT (Fn 0 (CONS t (MAP SND oth))) UNION
                         FVT (Fn 0 (MAP SND env1)) UNION
                         FVT (Fn 0 (MAP (V o FST) env1))) /\
                        CARD
                        (FVT
                        (Fn 0
                        (CONS ((V o FST) (x,t)) (MAP (V o FST) env1)))) =
                        CARD (FVT (Fn 0 (MAP (V o FST) env1))) + 1 /\
                        CARD
                        (FVT
                        (Fn 0
                        (CONS ((V o FST) (x,t)) (MAP (V o FST) env1)))) <=
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         FVT (Fn 0 (CONS t (MAP SND env1))) UNION
                         FVT
                         (Fn 0
                         (CONS ((V o FST) (x,t)) (MAP (V o FST) env1)))) [88] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FVT(Fn 0 (CONS ((V o FST) (x,t:term)) (MAP (V o FST) env1))) =\n    x INSERT FVT(Fn 0 (MAP (V o FST) (env1:(num#term)list)))")
  SUBST1_TAC),21,20,19,32,36,47,49,87;
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         FVT (Fn 0 (CONS t (MAP SND env1))) UNION
                         FVT
                         (Fn 0
                         (CONS ((V o FST) (x,t)) (MAP (V o FST) env1)))) -
                        CARD
                        (FVT
                        (Fn 0
                        (CONS ((V o FST) (x,t)) (MAP (V o FST) env1)))) <
                        CARD
                        (FVT (Fn 0 (CONS (V x) (MAP FST oth))) UNION
                         FVT (Fn 0 (CONS t (MAP SND oth))) UNION
                         FVT (Fn 0 (MAP SND env1)) UNION
                         FVT (Fn 0 (MAP (V o FST) env1))) -
                        CARD (FVT (Fn 0 (MAP (V o FST) env1))) [89]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "(a' = a) /\\ (b' = b + 1) /\\ b' <= a' ==> a' - b' < a - b"))),21,20,19,32,36,47,88;
                        CARD
                        (FVT (Fn 0 (MAP FST oth)) UNION
                         FVT (Fn 0 (MAP SND oth)) UNION
                         FVT (Fn 0 (MAP SND (CONS (x,t) env1))) UNION
                         FVT (Fn 0 (MAP (V o FST) (CONS (x,t) env1)))) -
                        CARD
                        (FVT (Fn 0 (MAP (V o FST) (CONS (x,t) env1)))) <
                        CARD
                        (FVT (Fn 0 (MAP FST (CONS (V x,t) oth))) UNION
                         FVT (Fn 0 (MAP SND (CONS (V x,t) oth))) UNION
                         FVT (Fn 0 (MAP SND env1)) UNION
                         FVT (Fn 0 (MAP (V o FST) env1))) -
                        CARD (FVT (Fn 0 (MAP (V o FST) env1))) [90]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MAP; FST; SND; LENGTH]),21,20,19,32,36,47,89;
                        MEASURE MLEFT (CONS (x,t) env1,oth)
                        (env1,CONS (V x,t) oth) [91]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEASURE; MLEFT]),21,20,19,32,36,47,90;
                        MEASURE MLEFT (CONS (x,t) env1,oth)
                        (env1,CONS (V x,t) oth) \/
                        CRIGHT (CONS (x,t) env1,oth)
                        (env1,CONS (V x,t) oth) [92]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),21,20,19,32,36,47,91;
                        CALLORDER (CONS (x,t) env1,oth)
                        (env1,CONS (V x,t) oth) [93]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CALLORDER]),21,20,19,32,36,47,92;
                        unify1 (CONS (x,t) env1,oth) =
                        unify2 (CONS (x,t) env1,oth) [94]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),21,20,19,32,36,47,93;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),21,20,19,32,36,47,94;
                      (if istriv env1 x t = TT
                       then unify1 (env1,oth)
                       else unify1 (CONS (x,t) env1,oth)) =
                      (if istriv env1 x t = TT
                       then unify2 (env1,oth)
                       else unify2 (CONS (x,t) env1,oth)) [95]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "istriv env1 x t = TT")),21,20,19,32,36,37,46;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),21,20,19,32,36,95;
                    (if istriv env1 x t = Exception
                     then NONE
                     else if istriv env1 x t = TT
                          then unify1 (env1,oth)
                          else unify1 (CONS (x,t) env1,oth)) =
                    (if istriv env1 x t = Exception
                     then NONE
                     else if istriv env1 x t = TT
                          then unify2 (env1,oth)
                          else unify2 (CONS (x,t) env1,oth)) [96]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "istriv env1 x t = Exception")),21,20,19,32,33,35;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),21,20,19,32,96;
                  (if MEM x (MAP FST env1)
                   then unify1 (env1,CONS (ASSOC x env1,t) oth)
                   else if istriv env1 x t = Exception
                        then NONE
                        else if istriv env1 x t = TT
                             then unify1 (env1,oth)
                             else unify1 (CONS (x,t) env1,oth)) =
                  (if MEM x (MAP FST env1)
                   then unify2 (env1,CONS (ASSOC x env1,t) oth)
                   else if istriv env1 x t = Exception
                        then NONE
                        else if istriv env1 x t = TT
                             then unify2 (env1,oth)
                             else unify2 (CONS (x,t) env1,oth)) [97]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "MEM x (MAP FST (env1:(num#term)list))")),21,20,19,22,31;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [tpcases]),21,20,19,97;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "t = SND(hpr:term#term)")),17,16,18;
              !f fargs.
                  LOOPFREE env1
                  ==> (!env2 eqs2.
                           CALLORDER (env2,eqs2)
                           (env1,CONS (Fn f fargs,SND hpr) oth)
                           ==> unify1 (env2,eqs2) = unify2 (env2,eqs2))
                  ==> tpcases
                      (\f fargs g gargs.
                           if f = g /\ LENGTH fargs = LENGTH gargs
                           then unify1
                                (env1,APPEND (ZIP fargs gargs) oth)
                           else NONE)
                      (\x t.
                           if MEM x (MAP FST env1)
                           then unify1 (env1,CONS (ASSOC x env1,t) oth)
                           else if istriv env1 x t = Exception
                                then NONE
                                else if istriv env1 x t = TT
                                     then unify1 (env1,oth)
                                     else unify1 (CONS (x,t) env1,oth))
                      (\f args x.
                           unify1 (env1,CONS (V x,Fn f args) oth))
                      (Fn f fargs,SND hpr) =
                      tpcases
                      (\f fargs g gargs.
                           if f = g /\ LENGTH fargs = LENGTH gargs
                           then unify2
                                (env1,APPEND (ZIP fargs gargs) oth)
                           else NONE)
                      (\x t.
                           if MEM x (MAP FST env1)
                           then unify2 (env1,CONS (ASSOC x env1,t) oth)
                           else if istriv env1 x t = Exception
                                then NONE
                                else if istriv env1 x t = TT
                                     then unify2 (env1,oth)
                                     else unify2 (CONS (x,t) env1,oth))
                      (\f args x.
                           unify2 (env1,CONS (V x,Fn f args) oth))
                      (Fn f fargs,SND hpr) [98]
              proof
                let f be num;
                let fargs be (term)list;
                assume LOOPFREE env1 [99];
                assume !env2 eqs2.
                           CALLORDER (env2,eqs2)
                           (env1,CONS (Fn f fargs,SND hpr) oth)
                           ==> unify1 (env2,eqs2) = unify2 (env2,eqs2) [100];
                !x.
                    LOOPFREE env1
                    ==> (!env2 eqs2.
                             CALLORDER (env2,eqs2)
                             (env1,CONS (Fn f fargs,V x) oth)
                             ==> unify1 (env2,eqs2) =
                                 unify2 (env2,eqs2))
                    ==> tpcases
                        (\f fargs g gargs.
                             if f = g /\ LENGTH fargs = LENGTH gargs
                             then unify1
                                  (env1,APPEND (ZIP fargs gargs) oth)
                             else NONE)
                        (\x t.
                             if MEM x (MAP FST env1)
                             then unify1
                                  (env1,CONS (ASSOC x env1,t) oth)
                             else if istriv env1 x t = Exception
                                  then NONE
                                  else if istriv env1 x t = TT
                                       then unify1 (env1,oth)
                                       else unify1
                                            (CONS (x,t) env1,oth))
                        (\f args x.
                             unify1 (env1,CONS (V x,Fn f args) oth))
                        (Fn f fargs,V x) =
                        tpcases
                        (\f fargs g gargs.
                             if f = g /\ LENGTH fargs = LENGTH gargs
                             then unify2
                                  (env1,APPEND (ZIP fargs gargs) oth)
                             else NONE)
                        (\x t.
                             if MEM x (MAP FST env1)
                             then unify2
                                  (env1,CONS (ASSOC x env1,t) oth)
                             else if istriv env1 x t = Exception
                                  then NONE
                                  else if istriv env1 x t = TT
                                       then unify2 (env1,oth)
                                       else unify2
                                            (CONS (x,t) env1,oth))
                        (\f args x.
                             unify2 (env1,CONS (V x,Fn f args) oth))
                        (Fn f fargs,V x) [101]
                proof
                  let x be num;
                  assume LOOPFREE env1 [102];
                  assume !env2 eqs2.
                             CALLORDER (env2,eqs2)
                             (env1,CONS (Fn f fargs,V x) oth)
                             ==> unify1 (env2,eqs2) =
                                 unify2 (env2,eqs2) [103];
                  ?x' f' args oth'.
                      CONS (Fn f fargs,V x) oth =
                      CONS (Fn f' args,V x') oth' /\
                      CONS (V x,Fn f fargs) oth =
                      CONS (V x',Fn f' args) oth' [104]
                    by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),103,102;
                  (?f' args1 args2 oth'.
                       LENGTH args1 = LENGTH args2 /\
                       CONS (Fn f fargs,V x) oth =
                       CONS (Fn f' args1,Fn f' args2) oth' /\
                       CONS (V x,Fn f fargs) oth =
                       APPEND (ZIP args1 args2) oth') \/
                  (?x' t oth'.
                       CONS (Fn f fargs,V x) oth = CONS (V x',t) oth' /\
                       (MEM x' (MAP FST env1) /\
                        CONS (V x,Fn f fargs) oth =
                        CONS (ASSOC x' env1,t) oth' \/
                        ~MEM x' (MAP FST env1) /\
                        istriv env1 x' t = TT /\
                        CONS (V x,Fn f fargs) oth = oth')) \/
                  (?x' f' args oth'.
                       CONS (Fn f fargs,V x) oth =
                       CONS (Fn f' args,V x') oth' /\
                       CONS (V x,Fn f fargs) oth =
                       CONS (V x',Fn f' args) oth') [105]
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT DISJ2_TAC),103,102,104;
                  CRIGHT (env1,CONS (V x,Fn f fargs) oth)
                  (env1,CONS (Fn f fargs,V x) oth) [106]
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [CRIGHT]),103,102,105;
                  MEASURE MLEFT (env1,CONS (V x,Fn f fargs) oth)
                  (env1,CONS (Fn f fargs,V x) oth) \/
                  CRIGHT (env1,CONS (V x,Fn f fargs) oth)
                  (env1,CONS (Fn f fargs,V x) oth) [107]
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),103,102,106;
                  CALLORDER (env1,CONS (V x,Fn f fargs) oth)
                  (env1,CONS (Fn f fargs,V x) oth) [108]
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CALLORDER]),103,102,107;
                  unify1 (env1,CONS (V x,Fn f fargs) oth) =
                  unify2 (env1,CONS (V x,Fn f fargs) oth) [109]
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),103,102,108;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [tpcases]),103,102,109;
                !g gargs.
                    LOOPFREE env1
                    ==> (!env2 eqs2.
                             CALLORDER (env2,eqs2)
                             (env1,CONS (Fn f fargs,Fn g gargs) oth)
                             ==> unify1 (env2,eqs2) =
                                 unify2 (env2,eqs2))
                    ==> tpcases
                        (\f fargs g gargs.
                             if f = g /\ LENGTH fargs = LENGTH gargs
                             then unify1
                                  (env1,APPEND (ZIP fargs gargs) oth)
                             else NONE)
                        (\x t.
                             if MEM x (MAP FST env1)
                             then unify1
                                  (env1,CONS (ASSOC x env1,t) oth)
                             else if istriv env1 x t = Exception
                                  then NONE
                                  else if istriv env1 x t = TT
                                       then unify1 (env1,oth)
                                       else unify1
                                            (CONS (x,t) env1,oth))
                        (\f args x.
                             unify1 (env1,CONS (V x,Fn f args) oth))
                        (Fn f fargs,Fn g gargs) =
                        tpcases
                        (\f fargs g gargs.
                             if f = g /\ LENGTH fargs = LENGTH gargs
                             then unify2
                                  (env1,APPEND (ZIP fargs gargs) oth)
                             else NONE)
                        (\x t.
                             if MEM x (MAP FST env1)
                             then unify2
                                  (env1,CONS (ASSOC x env1,t) oth)
                             else if istriv env1 x t = Exception
                                  then NONE
                                  else if istriv env1 x t = TT
                                       then unify2 (env1,oth)
                                       else unify2
                                            (CONS (x,t) env1,oth))
                        (\f args x.
                             unify2 (env1,CONS (V x,Fn f args) oth))
                        (Fn f fargs,Fn g gargs) [110]
                proof
                  let g be num;
                  let gargs be (term)list;
                  assume LOOPFREE env1 [111];
                  assume !env2 eqs2.
                             CALLORDER (env2,eqs2)
                             (env1,CONS (Fn f fargs,Fn g gargs) oth)
                             ==> unify1 (env2,eqs2) =
                                 unify2 (env2,eqs2) [112];
                  f = g /\ LENGTH fargs = LENGTH gargs
                  ==> unify1 (env1,APPEND (ZIP fargs gargs) oth) =
                      (if T
                       then unify2 (env1,APPEND (ZIP fargs gargs) oth)
                       else NONE) [113]
                  proof
                    assume f = g /\ LENGTH fargs = LENGTH gargs [114];
                    (?f' args1 args2 oth'.
                         LENGTH args1 = LENGTH args2 /\
                         CONS (Fn g fargs,Fn g gargs) oth =
                         CONS (Fn f' args1,Fn f' args2) oth' /\
                         APPEND (ZIP fargs gargs) oth =
                         APPEND (ZIP args1 args2) oth') \/
                    (?x t oth'.
                         CONS (Fn g fargs,Fn g gargs) oth =
                         CONS (V x,t) oth' /\
                         (MEM x (MAP FST env1) /\
                          APPEND (ZIP fargs gargs) oth =
                          CONS (ASSOC x env1,t) oth' \/
                          ~MEM x (MAP FST env1) /\
                          istriv env1 x t = TT /\
                          APPEND (ZIP fargs gargs) oth = oth')) \/
                    (?x f' args oth'.
                         CONS (Fn g fargs,Fn g gargs) oth =
                         CONS (Fn f' args,V x) oth' /\
                         APPEND (ZIP fargs gargs) oth =
                         CONS (V x,Fn f' args) oth') [115]
                      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),112,111,114;
                    CRIGHT (env1,APPEND (ZIP fargs gargs) oth)
                    (env1,CONS (Fn f fargs,Fn g gargs) oth) [116]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [CRIGHT]),112,111,114,115;
                    MEASURE MLEFT (env1,APPEND (ZIP fargs gargs) oth)
                    (env1,CONS (Fn f fargs,Fn g gargs) oth) \/
                    CRIGHT (env1,APPEND (ZIP fargs gargs) oth)
                    (env1,CONS (Fn f fargs,Fn g gargs) oth) [117]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),112,111,114,116;
                    CALLORDER (env1,APPEND (ZIP fargs gargs) oth)
                    (env1,CONS (Fn f fargs,Fn g gargs) oth) [118]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CALLORDER]),112,111,114,117;
                    unify1 (env1,APPEND (ZIP fargs gargs) oth) =
                    unify2 (env1,APPEND (ZIP fargs gargs) oth) [119]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),112,111,114,118;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),112,111,114,119;
                  ~(f = g /\ LENGTH fargs = LENGTH gargs)
                  ==> NONE =
                      (if F
                       then unify2 (env1,APPEND (ZIP fargs gargs) oth)
                       else NONE) [120]
                  proof
                    assume ~(f = g /\ LENGTH fargs = LENGTH gargs) [121];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),112,111,121;
                  (if f = g /\ LENGTH fargs = LENGTH gargs
                   then unify1 (env1,APPEND (ZIP fargs gargs) oth)
                   else NONE) =
                  (if f = g /\ LENGTH fargs = LENGTH gargs
                   then unify2 (env1,APPEND (ZIP fargs gargs) oth)
                   else NONE) [122]
                    by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),112,111,113,120;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [tpcases]),112,111,122;
                (?v. SND hpr = V v) \/ (?s l. SND hpr = Fn s l)
                ==> tpcases
                    (\f fargs g gargs.
                         if f = g /\ LENGTH fargs = LENGTH gargs
                         then unify1
                              (env1,APPEND (ZIP fargs gargs) oth)
                         else NONE)
                    (\x t.
                         if MEM x (MAP FST env1)
                         then unify1 (env1,CONS (ASSOC x env1,t) oth)
                         else if istriv env1 x t = Exception
                              then NONE
                              else if istriv env1 x t = TT
                                   then unify1 (env1,oth)
                                   else unify1 (CONS (x,t) env1,oth))
                    (\f args x. unify1 (env1,CONS (V x,Fn f args) oth))
                    (Fn f fargs,SND hpr) =
                    tpcases
                    (\f fargs g gargs.
                         if f = g /\ LENGTH fargs = LENGTH gargs
                         then unify2
                              (env1,APPEND (ZIP fargs gargs) oth)
                         else NONE)
                    (\x t.
                         if MEM x (MAP FST env1)
                         then unify2 (env1,CONS (ASSOC x env1,t) oth)
                         else if istriv env1 x t = Exception
                              then NONE
                              else if istriv env1 x t = TT
                                   then unify2 (env1,oth)
                                   else unify2 (CONS (x,t) env1,oth))
                    (\f args x. unify2 (env1,CONS (V x,Fn f args) oth))
                    (Fn f fargs,SND hpr) [123]
                  by MIZ3_HOL_BRANCHES [""; ""] 2 (DISCH_THEN
  (DISJ_CASES_THEN2 (X_CHOOSE_THEN (parse_term "x:num") SUBST_ALL_TAC)
     (X_CHOOSE_THEN (parse_term "g:num")
        (X_CHOOSE_THEN (parse_term "gargs:term list") SUBST_ALL_TAC)))),100,99,101,110;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (ISPEC (parse_term "SND(hpr:term#term)") term_CASES)),100,99,123;
              (?v. FST hpr = V v) \/ (?s l. FST hpr = Fn s l)
              ==> tpcases
                  (\f fargs g gargs.
                       if f = g /\ LENGTH fargs = LENGTH gargs
                       then unify1 (env1,APPEND (ZIP fargs gargs) oth)
                       else NONE)
                  (\x t.
                       if MEM x (MAP FST env1)
                       then unify1 (env1,CONS (ASSOC x env1,t) oth)
                       else if istriv env1 x t = Exception
                            then NONE
                            else if istriv env1 x t = TT
                                 then unify1 (env1,oth)
                                 else unify1 (CONS (x,t) env1,oth))
                  (\f args x. unify1 (env1,CONS (V x,Fn f args) oth))
                  (FST hpr,SND hpr) =
                  tpcases
                  (\f fargs g gargs.
                       if f = g /\ LENGTH fargs = LENGTH gargs
                       then unify2 (env1,APPEND (ZIP fargs gargs) oth)
                       else NONE)
                  (\x t.
                       if MEM x (MAP FST env1)
                       then unify2 (env1,CONS (ASSOC x env1,t) oth)
                       else if istriv env1 x t = Exception
                            then NONE
                            else if istriv env1 x t = TT
                                 then unify2 (env1,oth)
                                 else unify2 (CONS (x,t) env1,oth))
                  (\f args x. unify2 (env1,CONS (V x,Fn f args) oth))
                  (FST hpr,SND hpr) [124]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (DISCH_THEN
  (DISJ_CASES_THEN2 (X_CHOOSE_THEN (parse_term "x:num") SUBST_ALL_TAC)
     (X_CHOOSE_THEN (parse_term "f:num")
        (X_CHOOSE_THEN (parse_term "fargs:term list") SUBST_ALL_TAC)))),14,13,15,98;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (ISPEC (parse_term "FST(hpr:term#term)") term_CASES)),14,13,124;
            tpcases
            (\f fargs g gargs.
                 if f = g /\ LENGTH fargs = LENGTH gargs
                 then unify1 (env1,APPEND (ZIP fargs gargs) oth)
                 else NONE)
            (\x t.
                 if MEM x (MAP FST env1)
                 then unify1 (env1,CONS (ASSOC x env1,t) oth)
                 else if istriv env1 x t = Exception
                      then NONE
                      else if istriv env1 x t = TT
                           then unify1 (env1,oth)
                           else unify1 (CONS (x,t) env1,oth))
            (\f args x. unify1 (env1,CONS (V x,Fn f args) oth))
            hpr =
            tpcases
            (\f fargs g gargs.
                 if f = g /\ LENGTH fargs = LENGTH gargs
                 then unify2 (env1,APPEND (ZIP fargs gargs) oth)
                 else NONE)
            (\x t.
                 if MEM x (MAP FST env1)
                 then unify2 (env1,CONS (ASSOC x env1,t) oth)
                 else if istriv env1 x t = Exception
                      then NONE
                      else if istriv env1 x t = TT
                           then unify2 (env1,oth)
                           else unify2 (CONS (x,t) env1,oth))
            (\f args x. unify2 (env1,CONS (V x,Fn f args) oth))
            hpr [125]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBST_ALL_TAC (GSYM (ISPEC (parse_term "hpr:term#term") PAIR))),11,10,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL; HD; TL]),11,10,125;
          (?h t. eqs1 = CONS h t)
          ==> (if eqs1 = []
               then SOME env1
               else tpcases
                    (\f fargs g gargs.
                         if f = g /\ LENGTH fargs = LENGTH gargs
                         then unify1
                              (env1,APPEND (ZIP fargs gargs) (TL eqs1))
                         else NONE)
                    (\x t.
                         if MEM x (MAP FST env1)
                         then unify1
                              (env1,CONS (ASSOC x env1,t) (TL eqs1))
                         else if istriv env1 x t = Exception
                              then NONE
                              else if istriv env1 x t = TT
                                   then unify1 (env1,TL eqs1)
                                   else unify1
                                        (CONS (x,t) env1,TL eqs1))
                    (\f args x.
                         unify1 (env1,CONS (V x,Fn f args) (TL eqs1)))
                    (HD eqs1)) =
              (if eqs1 = []
               then SOME env1
               else tpcases
                    (\f fargs g gargs.
                         if f = g /\ LENGTH fargs = LENGTH gargs
                         then unify2
                              (env1,APPEND (ZIP fargs gargs) (TL eqs1))
                         else NONE)
                    (\x t.
                         if MEM x (MAP FST env1)
                         then unify2
                              (env1,CONS (ASSOC x env1,t) (TL eqs1))
                         else if istriv env1 x t = Exception
                              then NONE
                              else if istriv env1 x t = TT
                                   then unify2 (env1,TL eqs1)
                                   else unify2
                                        (CONS (x,t) env1,TL eqs1))
                    (\f args x.
                         unify2 (env1,CONS (V x,Fn f args) (TL eqs1)))
                    (HD eqs1)) [126]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "hpr:term#term")
     (X_CHOOSE_THEN (parse_term "oth:(term#term)list") SUBST_ALL_TAC))),5,7,9;
          eqs1 = [] \/ (?h t. eqs1 = CONS h t)
          ==> (if eqs1 = []
               then SOME env1
               else tpcases
                    (\f fargs g gargs.
                         if f = g /\ LENGTH fargs = LENGTH gargs
                         then unify1
                              (env1,APPEND (ZIP fargs gargs) (TL eqs1))
                         else NONE)
                    (\x t.
                         if MEM x (MAP FST env1)
                         then unify1
                              (env1,CONS (ASSOC x env1,t) (TL eqs1))
                         else if istriv env1 x t = Exception
                              then NONE
                              else if istriv env1 x t = TT
                                   then unify1 (env1,TL eqs1)
                                   else unify1
                                        (CONS (x,t) env1,TL eqs1))
                    (\f args x.
                         unify1 (env1,CONS (V x,Fn f args) (TL eqs1)))
                    (HD eqs1)) =
              (if eqs1 = []
               then SOME env1
               else tpcases
                    (\f fargs g gargs.
                         if f = g /\ LENGTH fargs = LENGTH gargs
                         then unify2
                              (env1,APPEND (ZIP fargs gargs) (TL eqs1))
                         else NONE)
                    (\x t.
                         if MEM x (MAP FST env1)
                         then unify2
                              (env1,CONS (ASSOC x env1,t) (TL eqs1))
                         else if istriv env1 x t = Exception
                              then NONE
                              else if istriv env1 x t = TT
                                   then unify2 (env1,TL eqs1)
                                   else unify2
                                        (CONS (x,t) env1,TL eqs1))
                    (\f args x.
                         unify2 (env1,CONS (V x,Fn f args) (TL eqs1)))
                    (HD eqs1)) [127]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC MP_TAC)),5,7,8,126;
          (if eqs1 = []
           then SOME env1
           else tpcases
                (\f fargs g gargs.
                     if f = g /\ LENGTH fargs = LENGTH gargs
                     then unify1
                          (env1,APPEND (ZIP fargs gargs) (TL eqs1))
                     else NONE)
                (\x t.
                     if MEM x (MAP FST env1)
                     then unify1 (env1,CONS (ASSOC x env1,t) (TL eqs1))
                     else if istriv env1 x t = Exception
                          then NONE
                          else if istriv env1 x t = TT
                               then unify1 (env1,TL eqs1)
                               else unify1 (CONS (x,t) env1,TL eqs1))
                (\f args x.
                     unify1 (env1,CONS (V x,Fn f args) (TL eqs1)))
                (HD eqs1)) =
          (if eqs1 = []
           then SOME env1
           else tpcases
                (\f fargs g gargs.
                     if f = g /\ LENGTH fargs = LENGTH gargs
                     then unify2
                          (env1,APPEND (ZIP fargs gargs) (TL eqs1))
                     else NONE)
                (\x t.
                     if MEM x (MAP FST env1)
                     then unify2 (env1,CONS (ASSOC x env1,t) (TL eqs1))
                     else if istriv env1 x t = Exception
                          then NONE
                          else if istriv env1 x t = TT
                               then unify2 (env1,TL eqs1)
                               else unify2 (CONS (x,t) env1,TL eqs1))
                (\f args x.
                     unify2 (env1,CONS (V x,Fn f args) (TL eqs1)))
                (HD eqs1)) [128]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (ISPEC (parse_term "eqs1:(term#term)list") list_CASES)),5,7,127;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,7,128;
        ~LOOPFREE env1
        ==> (if ~LOOPFREE env1
             then NONE
             else if eqs1 = []
                  then SOME env1
                  else tpcases
                       (\f fargs g gargs.
                            if f = g /\ LENGTH fargs = LENGTH gargs
                            then unify1
                                 (env1,
                                  APPEND (ZIP fargs gargs) (TL eqs1))
                            else NONE)
                       (\x t.
                            if MEM x (MAP FST env1)
                            then unify1
                                 (env1,CONS (ASSOC x env1,t) (TL eqs1))
                            else if istriv env1 x t = Exception
                                 then NONE
                                 else if istriv env1 x t = TT
                                      then unify1 (env1,TL eqs1)
                                      else unify1
                                           (CONS (x,t) env1,TL eqs1))
                       (\f args x.
                            unify1
                            (env1,CONS (V x,Fn f args) (TL eqs1)))
                       (HD eqs1)) =
            (if ~LOOPFREE env1
             then NONE
             else if eqs1 = []
                  then SOME env1
                  else tpcases
                       (\f fargs g gargs.
                            if f = g /\ LENGTH fargs = LENGTH gargs
                            then unify2
                                 (env1,
                                  APPEND (ZIP fargs gargs) (TL eqs1))
                            else NONE)
                       (\x t.
                            if MEM x (MAP FST env1)
                            then unify2
                                 (env1,CONS (ASSOC x env1,t) (TL eqs1))
                            else if istriv env1 x t = Exception
                                 then NONE
                                 else if istriv env1 x t = TT
                                      then unify2 (env1,TL eqs1)
                                      else unify2
                                           (CONS (x,t) env1,TL eqs1))
                       (\f args x.
                            unify2
                            (env1,CONS (V x,Fn f args) (TL eqs1)))
                       (HD eqs1)) [129]
        proof
          assume ~LOOPFREE env1 [130];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,130;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "LOOPFREE env1")),5,6,129;
      (!env2 eqs2.
           CALLORDER (env2,eqs2) (env1,eqs1)
           ==> unify1 (env2,eqs2) = unify2 (env2,eqs2))
      ==> (if ~LOOPFREE (FST (env1,eqs1))
           then NONE
           else if SND (env1,eqs1) = []
                then SOME (FST (env1,eqs1))
                else tpcases
                     (\f fargs g gargs.
                          if f = g /\ LENGTH fargs = LENGTH gargs
                          then unify1
                               (FST (env1,eqs1),
                                APPEND (ZIP fargs gargs)
                                (TL (SND (env1,eqs1))))
                          else NONE)
                     (\x t.
                          if MEM x (MAP FST (FST (env1,eqs1)))
                          then unify1
                               (FST (env1,eqs1),
                                CONS (ASSOC x (FST (env1,eqs1)),t)
                                (TL (SND (env1,eqs1))))
                          else if istriv (FST (env1,eqs1)) x t =
                                  Exception
                               then NONE
                               else if istriv (FST (env1,eqs1)) x t =
                                       TT
                                    then unify1
                                         (FST (env1,eqs1),
                                          TL (SND (env1,eqs1)))
                                    else unify1
                                         (CONS (x,t) (FST (env1,eqs1)),
                                          TL (SND (env1,eqs1))))
                     (\f args x.
                          unify1
                          (FST (env1,eqs1),
                           CONS (V x,Fn f args) (TL (SND (env1,eqs1)))))
                     (HD (SND (env1,eqs1)))) =
          (if ~LOOPFREE (FST (env1,eqs1))
           then NONE
           else if SND (env1,eqs1) = []
                then SOME (FST (env1,eqs1))
                else tpcases
                     (\f fargs g gargs.
                          if f = g /\ LENGTH fargs = LENGTH gargs
                          then unify2
                               (FST (env1,eqs1),
                                APPEND (ZIP fargs gargs)
                                (TL (SND (env1,eqs1))))
                          else NONE)
                     (\x t.
                          if MEM x (MAP FST (FST (env1,eqs1)))
                          then unify2
                               (FST (env1,eqs1),
                                CONS (ASSOC x (FST (env1,eqs1)),t)
                                (TL (SND (env1,eqs1))))
                          else if istriv (FST (env1,eqs1)) x t =
                                  Exception
                               then NONE
                               else if istriv (FST (env1,eqs1)) x t =
                                       TT
                                    then unify2
                                         (FST (env1,eqs1),
                                          TL (SND (env1,eqs1)))
                                    else unify2
                                         (CONS (x,t) (FST (env1,eqs1)),
                                          TL (SND (env1,eqs1))))
                     (\f args x.
                          unify2
                          (FST (env1,eqs1),
                           CONS (V x,Fn f args) (TL (SND (env1,eqs1)))))
                     (HD (SND (env1,eqs1)))) [131]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FST; SND]),4;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o)
     ((o) MP_TAC
        (GENL
           [parse_term "env2:(num#term)list";
           parse_term "eqs2:(term#term)list"]))
     (SPEC (parse_term "(env2,eqs2):(num#term)list#(term#term)list")))),131;
    !p1 p2.
    (!z. CALLORDER z (p1,p2) ==> unify1 z = unify2 z)
    ==> (if ~LOOPFREE (FST (p1,p2))
     then NONE
     else if SND (p1,p2) = []
        then SOME (FST (p1,p2))
        else tpcases
             (\f fargs g gargs.
                  if f = g /\ LENGTH fargs = LENGTH gargs
                  then unify1
                       (FST (p1,p2),
                        APPEND (ZIP fargs gargs) (TL (SND (p1,p2))))
                  else NONE)
             (\x t.
                  if MEM x (MAP FST (FST (p1,p2)))
                  then unify1
                       (FST (p1,p2),
                        CONS (ASSOC x (FST (p1,p2)),t)
                        (TL (SND (p1,p2))))
                  else if istriv (FST (p1,p2)) x t = Exception
                       then NONE
                       else if istriv (FST (p1,p2)) x t = TT
                            then unify1 (FST (p1,p2),TL (SND (p1,p2)))
                            else unify1
                                 (CONS (x,t) (FST (p1,p2)),
                                  TL (SND (p1,p2))))
             (\f args x.
                  unify1
                  (FST (p1,p2),CONS (V x,Fn f args) (TL (SND (p1,p2)))))
             (HD (SND (p1,p2)))) =
    (if ~LOOPFREE (FST (p1,p2))
     then NONE
     else if SND (p1,p2) = []
        then SOME (FST (p1,p2))
        else tpcases
             (\f fargs g gargs.
                  if f = g /\ LENGTH fargs = LENGTH gargs
                  then unify2
                       (FST (p1,p2),
                        APPEND (ZIP fargs gargs) (TL (SND (p1,p2))))
                  else NONE)
             (\x t.
                  if MEM x (MAP FST (FST (p1,p2)))
                  then unify2
                       (FST (p1,p2),
                        CONS (ASSOC x (FST (p1,p2)),t)
                        (TL (SND (p1,p2))))
                  else if istriv (FST (p1,p2)) x t = Exception
                       then NONE
                       else if istriv (FST (p1,p2)) x t = TT
                            then unify2 (FST (p1,p2),TL (SND (p1,p2)))
                            else unify2
                                 (CONS (x,t) (FST (p1,p2)),
                                  TL (SND (p1,p2))))
             (\f args x.
                  unify2
                  (FST (p1,p2),CONS (V x,Fn f args) (TL (SND (p1,p2)))))
             (HD (SND (p1,p2)))) [132]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "env1:(num#term)list"; parse_term "eqs1:(term#term)list"]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [FORALL_PAIR_THM]),132;
  !unify g pr.
      (!z. CALLORDER z pr ==> unify z = g z)
      ==> (if ~LOOPFREE (FST pr)
           then NONE
           else if SND pr = []
                then SOME (FST pr)
                else tpcases
                     (\f fargs g gargs.
                          if f = g /\ LENGTH fargs = LENGTH gargs
                          then unify
                               (FST pr,
                                APPEND (ZIP fargs gargs) (TL (SND pr)))
                          else NONE)
                     (\x t.
                          if MEM x (MAP FST (FST pr))
                          then unify
                               (FST pr,
                                CONS (ASSOC x (FST pr),t) (TL (SND pr)))
                          else if istriv (FST pr) x t = Exception
                               then NONE
                               else if istriv (FST pr) x t = TT
                                    then unify (FST pr,TL (SND pr))
                                    else unify
                                         (CONS (x,t) (FST pr),
                                          TL (SND pr)))
                     (\f args x.
                          unify
                          (FST pr,CONS (V x,Fn f args) (TL (SND pr))))
                     (HD (SND pr))) =
          (if ~LOOPFREE (FST pr)
           then NONE
           else if SND pr = []
                then SOME (FST pr)
                else tpcases
                     (\f fargs g' gargs.
                          if f = g' /\ LENGTH fargs = LENGTH gargs
                          then g
                               (FST pr,
                                APPEND (ZIP fargs gargs) (TL (SND pr)))
                          else NONE)
                     (\x t.
                          if MEM x (MAP FST (FST pr))
                          then g
                               (FST pr,
                                CONS (ASSOC x (FST pr),t) (TL (SND pr)))
                          else if istriv (FST pr) x t = Exception
                               then NONE
                               else if istriv (FST pr) x t = TT
                                    then g (FST pr,TL (SND pr))
                                    else g
                                         (CONS (x,t) (FST pr),
                                          TL (SND pr)))
                     (\f args x.
                          g (FST pr,CONS (V x,Fn f args) (TL (SND pr))))
                     (HD (SND pr))) [133]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "unify1:(num#term)list#(term#term)list->((num#term)list)option";
  parse_term "unify2:(num#term)list#(term#term)list->((num#term)list)option"]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (MATCH_MP WF_REC WF_CALLORDER)),133;
|miz}));;

let unify_raw = new_specification ["unify"] UNIFY_EXISTS_RAW;;

let unify = Miz3_inline.prove
 (`LOOPFREE(env)
   ==> (unify (env,CONS (Fn f fargs,Fn g gargs) oth) =
            if (f = g) /\ (LENGTH fargs = LENGTH gargs)
            then unify (env,APPEND (ZIP fargs gargs) oth)
            else NONE) /\
       (unify (env,CONS (V x,t) oth) =
            if MEM x (MAP FST env) then unify (env,CONS (ASSOC x env,t) oth)
            else if istriv env x t = Exception then NONE
            else if istriv env x t = TT then unify (env,oth)
            else unify (CONS (x,t) env,oth)) /\
       (unify (env,CONS (Fn f fargs,V x) oth) =
        unify (env,CONS (V x,Fn f fargs) oth))`,
  ("@binding:Logic/unif.ml:1168:4:unify:0", {miz|parameter g x f be num;
parameter gargs fargs be (term)list;
parameter t be term;
parameter env be (num#term)list;
parameter oth be (term#term)list;
LOOPFREE env
==> unify (env,CONS (Fn f fargs,Fn g gargs) oth) =
    (if f = g /\ LENGTH fargs = LENGTH gargs
     then unify (env,APPEND (ZIP fargs gargs) oth)
     else NONE) /\
    unify (env,CONS (V x,t) oth) =
    (if MEM x (MAP FST env)
     then unify (env,CONS (ASSOC x env,t) oth)
     else if istriv env x t = Exception
          then NONE
          else if istriv env x t = TT
               then unify (env,oth)
               else unify (CONS (x,t) env,oth)) /\
    unify (env,CONS (Fn f fargs,V x) oth) =
    unify (env,CONS (V x,Fn f fargs) oth)
proof
  assume LOOPFREE env [hyp];
  unify (env,CONS (Fn f fargs,Fn g gargs) oth) =
  (if f = g /\ LENGTH fargs = LENGTH gargs
   then unify (env,APPEND (ZIP fargs gargs) oth)
   else NONE) [branch] by (GEN_REWRITE_TAC LAND_CONV [unify_raw] THEN ASM_REWRITE_TAC [FST; SND; HD; TL; NOT_CONS_NIL; tpcases]), hyp;
  unify (env,CONS (V x,t) oth) =
  (if MEM x (MAP FST env)
   then unify (env,CONS (ASSOC x env,t) oth)
   else if istriv env x t = Exception
        then NONE
        else if istriv env x t = TT
             then unify (env,oth)
             else unify (CONS (x,t) env,oth)) [branch2] by (GEN_REWRITE_TAC LAND_CONV [unify_raw] THEN ASM_REWRITE_TAC [FST; SND; HD; TL; NOT_CONS_NIL; tpcases]), hyp;
  unify (env,CONS (Fn f fargs,V x) oth) =
  unify (env,CONS (V x,Fn f fargs) oth) [branch3] by (GEN_REWRITE_TAC LAND_CONV [unify_raw] THEN ASM_REWRITE_TAC [FST; SND; HD; TL; NOT_CONS_NIL; tpcases]), hyp;
qed by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that it does indeed work.                                            *)
(* ------------------------------------------------------------------------- *)

let unifies = new_definition
  `unifies i l <=> ALL (\(s,t). termsubst i s = termsubst i t) l`;;

let OPTION_DISTINCT = (Miz3_inline.theorem "@binding:Logic/unif.ml:1192:4:OPTION_DISTINCT:0" {miz|(!(a' :A). ~(NONE = SOME a')) [1] by ACCEPT_TAC (prove_constructors_distinct option_RECURSION);
|miz});;

let OPTION_INJ = (Miz3_inline.theorem "@binding:Logic/unif.ml:1194:4:OPTION_INJ:0" {miz|(!(a :A). !a'. (SOME a = SOME a') = a = a') [1] by ACCEPT_TAC (prove_constructors_injective option_RECURSION);
|miz});;

let TC_SUB1_IRREFL = Miz3_inline.prove
 (`!s t. TC SUB1 s t ==> ~(s = t)`,
  ("@binding:Logic/unif.ml:1196:4:TC_SUB1_IRREFL:0", {miz|forall s t. TC SUB1 s t ==> ~(s = t)
proof
  let s t be term;
  WF (\t. TC SUB1 t) [sufficient3] by (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV) THEN REWRITE_TAC [WF_TC; WF_SUB1]);
  ~TC SUB1 t t [sufficient2] by MATCH_MP_TAC WF_REFL, sufficient3;
  s = t ==> ~TC SUB1 s t [sufficient] by DISCH_THEN SUBST1_TAC, sufficient2;
qed by ONCE_REWRITE_TAC [TAUT `a ==> ~b <=> b ==> ~a`], sufficient;
|miz}));;

let UNIFY_OCCURS = Miz3_inline.prove
 (`!env i.
        ALL (\(x,t). i x = termsubst i t) env
        ==> !x y. RTC (OCC env) x y ==> RTC SUB1 (i y) (i x)`,
  ("@binding:Logic/unif.ml:1203:4:UNIFY_OCCURS:0", {miz|forall env i.
    ALL (\(x,t). i x = termsubst i t) env
    ==> (forall x y. RTC (OCC env) x y ==> RTC SUB1 (i y) (i x))
proof
  let env be (num#term)list;
  let i be num->term;
  assume ALL (\(x,t). i x = termsubst i t) env [hyp];
  (forall x y. OCC env x y ==> RTC SUB1 (i y) (i x)) /\
  (forall x y z.
       RTC SUB1 (i y) (i x) /\ RTC SUB1 (i z) (i y)
       ==> RTC SUB1 (i z) (i x)) [sufficient2]
  proof
    thus forall x y. OCC env x y ==> RTC SUB1 (i y) (i x)
    proof
      let x y be num;
      now [sufficient4]
        let t be term;
        assume MEM (x,t) env [hyp2];
        assume y IN FVT t [hyp3];
        thus RTC SUB1 (i y) (i x)
        proof
          i x = termsubst i t ==> RTC SUB1 (i y) (termsubst i t) [sufficient8]
          proof
            assume i x = termsubst i t [hyp4];
            now [sufficient14]
              let f be num;
              let args be (term)list;
              thus ALL (\t. forall y. y IN FVT t ==> RTC SUB1 (i y) (termsubst i t)) args
              ==> (forall y.
                       y IN LIST_UNION (MAP FVT args)
                       ==> RTC SUB1 (i y) (Fn f (MAP (termsubst i) args)))
              proof
                assume ALL (\t. forall y. y IN FVT t ==> RTC SUB1 (i y) (termsubst i t)) args [hyp5];
                now [sufficient15]
                  let z be num;
                  thus z IN LIST_UNION (MAP FVT args)
                  ==> RTC SUB1 (i z) (Fn f (MAP (termsubst i) args))
                  proof
                    now [sufficient19]
                      let s be term;
                      assume z IN FVT s [hyp6];
                      assume MEM s args [hyp7];
                      thus RTC SUB1 (i z) (Fn f (MAP (termsubst i) args))
                      proof
                        exists y. RTC SUB1 (i z) y /\ SUB1 y (Fn f (MAP (termsubst i) args)) [sufficient20]
                        proof
                          take termsubst i s;
                          thus RTC SUB1 (i z) (termsubst i s)
                          proof
                            ALL (\t. forall y. y IN FVT t ==> RTC SUB1 (i y) (termsubst i t)) args
                            ==> RTC SUB1 (i z) (termsubst i s) [sufficient23] by (REWRITE_TAC [GSYM ALL_MEM] THEN ASM_MESON_TAC []), hyp, hyp2, hyp4, hyp6, hyp7;
                          qed by MATCH_MP_TAC, sufficient23, hyp5;
                          thus SUB1 (termsubst i s) (Fn f (MAP (termsubst i) args))
                          proof
                            exists f' args'.
                                Fn f (MAP (termsubst i) args) = Fn f' args' /\
                                MEM (termsubst i s) args' [sufficient21]
                            proof
                              take f;
                              take MAP (termsubst i) args;
                              exists x. MEM x args /\ termsubst i s = termsubst i x [sufficient22] by ASM_MESON_TAC [], hyp, hyp2, hyp4, hyp5, hyp6, hyp7;
                            qed by REWRITE_TAC [MEM_MAP], sufficient22;
                          qed by REWRITE_TAC [SUB1], sufficient21;
                        end;
                      qed by MATCH_MP_TAC RTC_TRANS_L, sufficient20;
                    end;
                    (exists x. z IN FVT x /\ MEM x args)
                    ==> RTC SUB1 (i z) (Fn f (MAP (termsubst i) args)) [sufficient18] by DISCH_THEN (X_CHOOSE_THEN `s:term` STRIP_ASSUME_TAC), hyp, hyp2, hyp4, hyp5, sufficient19;
                    EX (\x. z IN FVT x) args
                    ==> RTC SUB1 (i z) (Fn f (MAP (termsubst i) args)) [sufficient17] by REWRITE_TAC [GSYM EX_MEM], sufficient18;
                    EX (\s. z IN s) (MAP FVT args)
                    ==> RTC SUB1 (i z) (Fn f (MAP (termsubst i) args)) [sufficient16] by REWRITE_TAC [EX_MAP; o_DEF], sufficient17;
                  qed by REWRITE_TAC [IN_LIST_UNION], sufficient16;
                end;
              qed by X_GEN_TAC `z:num`, hyp, hyp2, hyp4, hyp5, sufficient15;
            end;
            forall s l.
                ALL (\t. forall y. y IN FVT t ==> RTC SUB1 (i y) (termsubst i t)) l
                ==> (forall y.
                         y IN LIST_UNION (MAP FVT l)
                         ==> RTC SUB1 (i y) (Fn s (MAP (termsubst i) l))) [sufficient13] by MAP_EVERY X_GEN_TAC [`f:num`; `args:term list`], hyp, hyp2, hyp4, sufficient14;
            (forall v y. y IN FVT (V v) ==> RTC SUB1 (i y) (termsubst i (V v))) /\
            (forall s l.
                 ALL (\t. forall y. y IN FVT t ==> RTC SUB1 (i y) (termsubst i t))
                 l
                 ==> (forall y.
                          y IN FVT (Fn s l)
                          ==> RTC SUB1 (i y) (termsubst i (Fn s l)))) [sufficient12] by SIMP_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; termsubst; RTC_REFL], hyp, hyp2, hyp4, sufficient13;
            forall t y. y IN FVT t ==> RTC SUB1 (i y) (termsubst i t) [sufficient11] by MATCH_MP_TAC term_INDUCT, sufficient12;
            forall y. y IN FVT t ==> RTC SUB1 (i y) (termsubst i t) [sufficient10] by SPEC_TAC (`t:term`, `t:term`), hyp, hyp2, hyp4, sufficient11;
            y IN FVT t ==> RTC SUB1 (i y) (termsubst i t) [sufficient9] by SPEC_TAC (`y:num`, `y:num`), hyp, hyp2, hyp4, sufficient10;
          qed by MATCH_MP_TAC, sufficient9, hyp3;
          (MEM (x,t) env ==> i x = termsubst i t) ==> RTC SUB1 (i y) (i x) [sufficient7] by ASM_SIMP_TAC [], hyp, hyp2, hyp3, sufficient8;
          (MEM (x,t) env ==> (\(x,t). i x = termsubst i t) (x,t))
          ==> RTC SUB1 (i y) (i x) [sufficient6] by CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV), hyp, hyp2, hyp3, sufficient7;
          (forall x. MEM x env ==> (\(x,t). i x = termsubst i t) x)
          ==> RTC SUB1 (i y) (i x) [sufficient5] by DISCH_THEN ((o) MP_TAC (SPEC `(x:num,t:term)`)), hyp, hyp2, hyp3, sufficient6;
        qed by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM ALL_MEM])), hyp, hyp2, hyp3, sufficient5;
      end;
      (exists t. MEM (x,t) env /\ y IN FVT t) ==> RTC SUB1 (i y) (i x) [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `t:term` STRIP_ASSUME_TAC), hyp, sufficient4;
    qed by REWRITE_TAC [OCC], sufficient3;
    thus forall x y z.
        RTC SUB1 (i y) (i x) /\ RTC SUB1 (i z) (i y)
        ==> RTC SUB1 (i z) (i x) by MESON_TAC [RTC_TRANS], hyp;
  end;
  (forall x y. OCC env x y ==> RTC SUB1 (i y) (i x)) /\
  (forall x. RTC SUB1 (i x) (i x)) /\
  (forall x y z.
       RTC SUB1 (i y) (i x) /\ RTC SUB1 (i z) (i y)
       ==> RTC SUB1 (i z) (i x)) [sufficient] by REWRITE_TAC [RTC_REFL], sufficient2;
qed by MATCH_MP_TAC RTC_INDUCT, sufficient;
|miz}));;

let UNIFY_OCCURS_PROPER = Miz3_inline.prove
 (`!env i.
        ALL (\(x,t). i x = termsubst i t) env
        ==> !x y. RTC (OCC env) x y
                  ==> RTC (EQV env) x y \/ TC SUB1 (i y) (i x)`,
  ("@binding:Logic/unif.ml:1230:4:UNIFY_OCCURS_PROPER:0", {miz|!env i. (ALL (\(x,t). i x = termsubst i t) env
==> (forall x y.
         RTC (OCC env) x y ==> RTC (EQV env) x y \/ TC SUB1 (i y) (i x)))
proof
  let env be (num#term)list;
  let i be num->term;
  assume ALL (\(x,t). i x = termsubst i t) env [hyp];
  (forall x y. OCC env x y ==> RTC (EQV env) x y \/ TC SUB1 (i y) (i x)) /\
  (forall x y z.
       (RTC (EQV env) x y \/ TC SUB1 (i y) (i x)) /\
       (RTC (EQV env) y z \/ TC SUB1 (i z) (i y))
       ==> RTC (EQV env) x z \/ TC SUB1 (i z) (i x)) [sufficient2]
  proof
    thus forall x y. OCC env x y ==> RTC (EQV env) x y \/ TC SUB1 (i y) (i x)
    proof
      let x y be num;
      now [sufficient10]
        let t be term;
        thus MEM (x,t) env /\ y IN FVT t
        ==> RTC (EQV env) x y \/ TC SUB1 (i y) (i x)
        proof
          now [sufficient11]
            assume MEM (x,t) env [hyp10];
            thus y IN FVT t ==> RTC (EQV env) x y \/ TC SUB1 (i y) (i x)
            proof
              i x = termsubst i t
              ==> y IN FVT t
              ==> RTC (EQV env) x y \/ TC SUB1 (i y) (termsubst i t) [sufficient15]
              proof
                assume i x = termsubst i t [hyp11];
                forall t y. y IN FVT t ==> t = V y \/ TC SUB1 (i y) (termsubst i t) [first]
                proof
                  forall t y. y IN FVT t ==> RTC SUB1 (V y) t [first2]
                  proof
                    now [sufficient18]
                      let f be num;
                      let args be (term)list;
                      thus ALL (\t. forall y. y IN FVT t ==> RTC SUB1 (V y) t) args
                      ==> (forall y.
                               y IN LIST_UNION (MAP FVT args) ==> RTC SUB1 (V y) (Fn f args))
                      proof
                        assume ALL (\t. forall y. y IN FVT t ==> RTC SUB1 (V y) t) args [hyp12];
                        now [sufficient21]
                          let z be num;
                          thus EX (\x. z IN FVT x) args ==> RTC SUB1 (V z) (Fn f args)
                          proof
                            now [sufficient23]
                              let s be term;
                              assume z IN FVT s [hyp13];
                              assume MEM s args [hyp14];
                              thus RTC SUB1 (V z) (Fn f args)
                              proof
                                exists y. RTC SUB1 (V z) y /\ SUB1 y (Fn f args) [sufficient24]
                                proof
                                  take s;
                                  thus RTC SUB1 (V z) s
                                  proof
                                    ALL (\t. forall y. y IN FVT t ==> RTC SUB1 (V y) t) args
                                    ==> RTC SUB1 (V z) s [sufficient25] by (REWRITE_TAC [GSYM ALL_MEM] THEN ASM_MESON_TAC []), hyp, hyp10, hyp11, hyp13, hyp14;
                                  qed by MATCH_MP_TAC, sufficient25, hyp12;
                                  thus SUB1 s (Fn f args) by (REWRITE_TAC [SUB1] THEN ASM_MESON_TAC []), hyp, hyp10, hyp11, hyp12, hyp13, hyp14;
                                end;
                              qed by MATCH_MP_TAC RTC_TRANS_L, sufficient24;
                            end;
                            (exists x. z IN FVT x /\ MEM x args) ==> RTC SUB1 (V z) (Fn f args) [sufficient22] by DISCH_THEN (X_CHOOSE_THEN `s:term` STRIP_ASSUME_TAC), hyp, hyp10, hyp11, hyp12, sufficient23;
                          qed by REWRITE_TAC [GSYM EX_MEM], sufficient22;
                        end;
                        forall y. EX (\x. y IN FVT x) args ==> RTC SUB1 (V y) (Fn f args) [sufficient20] by X_GEN_TAC `z:num`, hyp, hyp10, hyp11, hyp12, sufficient21;
                        forall y. EX (\s. y IN s) (MAP FVT args) ==> RTC SUB1 (V y) (Fn f args) [sufficient19] by REWRITE_TAC [EX_MAP; o_DEF], sufficient20;
                      qed by REWRITE_TAC [IN_LIST_UNION], sufficient19;
                    end;
                    forall s l.
                        ALL (\t. forall y. y IN FVT t ==> RTC SUB1 (V y) t) l
                        ==> (forall y.
                                 y IN LIST_UNION (MAP FVT l) ==> RTC SUB1 (V y) (Fn s l)) [sufficient17] by MAP_EVERY X_GEN_TAC [`f:num`; `args:term list`], hyp, hyp10, hyp11, sufficient18;
                    (forall v y. y IN FVT (V v) ==> RTC SUB1 (V y) (V v)) /\
                    (forall s l.
                         ALL (\t. forall y. y IN FVT t ==> RTC SUB1 (V y) t) l
                         ==> (forall y. y IN FVT (Fn s l) ==> RTC SUB1 (V y) (Fn s l))) [sufficient16] by SIMP_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; RTC_REFL], hyp, hyp10, hyp11, sufficient17;
                  qed by MATCH_MP_TAC term_INDUCT, sufficient16;
                  (forall t y. y IN FVT t ==> RTC SUB1 (V y) t)
                  ==> (forall t y.
                           y IN FVT t ==> t = V y \/ TC SUB1 (i y) (termsubst i t)) [second]
                  proof
                    (forall x y. SUB1 x y ==> TC SUB1 (termsubst i x) (termsubst i y)) /\
                    (forall x y z.
                         TC SUB1 (termsubst i x) (termsubst i y) /\
                         TC SUB1 (termsubst i y) (termsubst i z)
                         ==> TC SUB1 (termsubst i x) (termsubst i z)) [sufficient28]
                    proof
                      thus forall x y. SUB1 x y ==> TC SUB1 (termsubst i x) (termsubst i y)
                      proof
                        now [sufficient29]
                          let s u be term;
                          thus SUB1 s u ==> TC SUB1 (termsubst i s) (termsubst i u)
                          proof
                            now [sufficient32]
                              let f be num;
                              let args be (term)list;
                              assume u = Fn f args [hyp15];
                              assume MEM s args [hyp16];
                              thus exists f args. termsubst i u = Fn f args /\ MEM (termsubst i s) args
                              proof
                                termsubst i u = Fn f (MAP (termsubst i) args) /\
                                MEM (termsubst i s) (MAP (termsubst i) args) [sufficient33] by (ASM_REWRITE_TAC [termsubst; MEM_MAP] THEN ASM_MESON_TAC []), hyp, hyp10, hyp11, hyp15, hyp16;
                              qed by MAP_EVERY EXISTS_TAC
                                [`f:num`; `MAP (termsubst i) args`], hyp, hyp10, hyp11, hyp15, hyp16, sufficient33;
                            end;
                            (exists f args. u = Fn f args /\ MEM s args)
                            ==> (exists f args.
                                     termsubst i u = Fn f args /\ MEM (termsubst i s) args) [sufficient31] by DISCH_THEN
                              (X_CHOOSE_THEN `f:num`
                                 (X_CHOOSE_THEN `args:term list` STRIP_ASSUME_TAC)), hyp, hyp10, hyp11, sufficient32;
                            SUB1 s u ==> SUB1 (termsubst i s) (termsubst i u) [sufficient30] by REWRITE_TAC [SUB1], sufficient31;
                          qed by DISCH_THEN (fun th -> then_ (MATCH_MP_TAC TC_INC) (MP_TAC th)), hyp, hyp10, hyp11, sufficient30;
                        end;
                      qed by MAP_EVERY X_GEN_TAC [`s:term`; `u:term`], hyp, hyp10, hyp11, sufficient29;
                      thus forall x y z.
                          TC SUB1 (termsubst i x) (termsubst i y) /\
                          TC SUB1 (termsubst i y) (termsubst i z)
                          ==> TC SUB1 (termsubst i x) (termsubst i z) by MESON_TAC [TC_TRANS], hyp, hyp10, hyp11;
                    end;
                    forall s t. TC SUB1 s t ==> TC SUB1 (termsubst i s) (termsubst i t) [sufficient27] by MATCH_MP_TAC TC_INDUCT, sufficient28;
                    (forall t y. y IN FVT t ==> TC SUB1 (V y) t \/ t = V y)
                    ==> (forall t y.
                             y IN FVT t ==> t = V y \/ TC SUB1 (i y) (termsubst i t)) [sufficient26] by SUBGOAL_THEN
                      `!s t. TC SUB1 s t ==> TC SUB1 (termsubst i s) (termsubst i t)`
                      (fun th -> MESON_TAC [th; termsubst]), hyp, hyp10, hyp11, sufficient27;
                  qed by REWRITE_TAC [RTC; RC_CASES], sufficient26;
                qed by SUBGOAL_THEN `!t y. y IN FVT t ==> RTC SUB1 (V y) t` MP_TAC, hyp, hyp10, hyp11, first2, second;
                (forall t y. y IN FVT t ==> t = V y \/ TC SUB1 (i y) (termsubst i t))
                ==> y IN FVT t
                ==> RTC (EQV env) x y \/ TC SUB1 (i y) (termsubst i t) [second2] by ASM_MESON_TAC [EQV; RTC_INC], hyp, hyp10, hyp11;
              qed by SUBGOAL_THEN
                `!t y. y IN FVT t ==> (t = V y) \/ TC SUB1 (i y) (termsubst i t)`
                MP_TAC, hyp, hyp10, hyp11, first, second2;
              (MEM (x,t) env ==> i x = termsubst i t)
              ==> y IN FVT t
              ==> RTC (EQV env) x y \/ TC SUB1 (i y) (i x) [sufficient14] by ASM_SIMP_TAC [], hyp, hyp10, sufficient15;
              (MEM (x,t) env ==> (\(x,t). i x = termsubst i t) (x,t))
              ==> y IN FVT t
              ==> RTC (EQV env) x y \/ TC SUB1 (i y) (i x) [sufficient13] by CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV), hyp, hyp10, sufficient14;
              (forall x. MEM x env ==> (\(x,t). i x = termsubst i t) x)
              ==> y IN FVT t
              ==> RTC (EQV env) x y \/ TC SUB1 (i y) (i x) [sufficient12] by DISCH_THEN ((o) MP_TAC (SPEC `(x:num,t:term)`)), hyp, hyp10, sufficient13;
            qed by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM ALL_MEM])), hyp, hyp10, sufficient12;
          end;
        qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, sufficient11;
      end;
      (exists t. MEM (x,t) env /\ y IN FVT t)
      ==> RTC (EQV env) x y \/ TC SUB1 (i y) (i x) [sufficient9] by DISCH_THEN (X_CHOOSE_THEN `t:term` MP_TAC), hyp, sufficient10;
    qed by REWRITE_TAC [OCC], sufficient9;
    thus forall x y z.
        (RTC (EQV env) x y \/ TC SUB1 (i y) (i x)) /\
        (RTC (EQV env) y z \/ TC SUB1 (i z) (i y))
        ==> RTC (EQV env) x z \/ TC SUB1 (i z) (i x)
    proof
      now [branch]
        let y z x be num;
        assume RTC (EQV env) x y [hyp2];
        assume RTC (EQV env) y z [hyp3];
        thus RTC (EQV env) x z \/ TC SUB1 (i z) (i x) by ASM_MESON_TAC [RTC_TRANS], hyp, hyp2, hyp3;
      end;
      now [branch2]
        let y z x be num;
        assume RTC (EQV env) x y [hyp4];
        assume TC SUB1 (i z) (i y) [hyp5];
        thus RTC (EQV env) x z \/ TC SUB1 (i z) (i x)
        proof
          exists y. TC SUB1 (i z) y /\ RTC SUB1 y (i x) [sufficient4]
          proof
            take i y;
            RTC SUB1 (i y) (i x) [sufficient5] by (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP UNIFY_OCCURS)) THEN ASM_MESON_TAC [EQV_IMP_OCC; RTC_MONO]), hyp, hyp4, hyp5;
          qed by ASM_REWRITE_TAC [], hyp, hyp4, hyp5, sufficient5;
          TC SUB1 (i z) (i x) [sufficient3] by ONCE_REWRITE_TAC [TC_TC_RTC_CASES], sufficient4;
        qed by DISJ2_TAC, hyp, hyp4, hyp5, sufficient3;
      end;
      now [branch3]
        let y z x be num;
        assume TC SUB1 (i y) (i x) [hyp6];
        assume RTC (EQV env) y z [hyp7];
        thus RTC (EQV env) x z \/ TC SUB1 (i z) (i x)
        proof
          exists y. RTC SUB1 (i z) y /\ TC SUB1 y (i x) [sufficient7]
          proof
            take i y;
            RTC SUB1 (i z) (i y) [sufficient8] by (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP UNIFY_OCCURS)) THEN ASM_MESON_TAC [EQV_IMP_OCC; RTC_MONO]), hyp, hyp6, hyp7;
          qed by ASM_REWRITE_TAC [], hyp, hyp6, hyp7, sufficient8;
          TC SUB1 (i z) (i x) [sufficient6] by ONCE_REWRITE_TAC [TC_RTC_TC_CASES], sufficient7;
        qed by DISJ2_TAC, hyp, hyp6, hyp7, sufficient6;
      end;
      now [branch4]
        let y z x be num;
        assume TC SUB1 (i y) (i x) [hyp8];
        assume TC SUB1 (i z) (i y) [hyp9];
        thus RTC (EQV env) x z \/ TC SUB1 (i z) (i x) by ASM_MESON_TAC [TC_TRANS], hyp, hyp8, hyp9;
      end;
    qed by REPEAT STRIP_TAC, hyp, branch, branch2, branch3, branch4;
  end;
  (forall x y. OCC env x y ==> RTC (EQV env) x y \/ TC SUB1 (i y) (i x)) /\
  (forall x. RTC (EQV env) x x \/ TC SUB1 (i x) (i x)) /\
  (forall x y z.
       (RTC (EQV env) x y \/ TC SUB1 (i y) (i x)) /\
       (RTC (EQV env) y z \/ TC SUB1 (i z) (i y))
       ==> RTC (EQV env) x z \/ TC SUB1 (i z) (i x)) [sufficient] by REWRITE_TAC [RTC_REFL], sufficient2;
qed by MATCH_MP_TAC RTC_INDUCT, sufficient;
|miz}));;

let GOODLOOP_UNIFIABLE = Miz3_inline.prove
 (`!env x t.
        LOOPFREE(env) /\ CONFLICTFREE(env) /\ (istriv env x t = TT)
   ==> !i. unifies i (CONS (V x,t) (MAP (\(x,t). V x,t) env)) =
           unifies i (MAP (\(x,t). V x,t) env)`,
  ("@binding:Logic/unif.ml:1285:4:GOODLOOP_UNIFIABLE:0", {miz|forall env x t.
    LOOPFREE env /\ CONFLICTFREE env /\ istriv env x t = TT
    ==> (forall i.
             unifies i (CONS (V x,t) (MAP (\(x,t). V x,t) env)) <=>
             unifies i (MAP (\(x,t). V x,t) env))
proof
  let env be (num#term)list;
  let x be num;
  let t be term;
  now [sufficient]
    assume LOOPFREE env [hyp];
    assume CONFLICTFREE env [hyp2];
    thus istriv env x t = TT
    ==> (forall i.
             unifies i (CONS (V x,t) (MAP (\(x,t). V x,t) env)) <=>
             unifies i (MAP (\(x,t). V x,t) env))
    proof
      now [sufficient3]
        assume exists y. t = V y /\ RTC (EQV env) y x [hyp3];
        thus forall i.
            unifies i (CONS (V x,t) (MAP (\(x,t). V x,t) env)) <=>
            unifies i (MAP (\(x,t). V x,t) env)
        proof
          let i be num->term;
          ALL (\(p1,p2). i p1 = termsubst i p2) env ==> i x = termsubst i t [sufficient9]
          proof
            assume ALL (\(p1,p2). i p1 = termsubst i p2) env [hyp4];
            (forall x y. EQV env x y ==> i x = i y) /\
            (forall x. i x = i x) /\
            (forall x y z. i x = i y /\ i y = i z ==> i x = i z) [sufficient16]
            proof
              thus forall x y. EQV env x y ==> i x = i y
              proof
                now [sufficient17]
                  let u v be num;
                  thus EQV env u v ==> i u = i v
                  proof
                    now [first]
                      let p1 be num;
                      let p2 be term;
                      let a1 be (num#term)list;
                      assume ALL (\(p1,p2). i p1 = termsubst i p2) a1
                      ==> MEM (u,V v) a1
                      ==> i u = i v [hyp5];
                      assume i p1 = termsubst i p2 [hyp6];
                      assume ALL (\(p1,p2). i p1 = termsubst i p2) a1 [hyp7];
                      assume u = p1 [hyp8];
                      assume V v = p2 [hyp9];
                      thus i u = i v by (ASM_SIMP_TAC [] THEN ASM_MESON_TAC [termsubst]), hyp, hyp2, hyp5, hyp6, hyp7, hyp8, hyp9;
                    end;
                    now [second]
                      let p1 be num;
                      let p2 be term;
                      let a1 be (num#term)list;
                      assume ALL (\(p1,p2). i p1 = termsubst i p2) a1
                      ==> MEM (u,V v) a1
                      ==> i u = i v [hyp10];
                      assume i p1 = termsubst i p2 [hyp11];
                      assume ALL (\(p1,p2). i p1 = termsubst i p2) a1 [hyp12];
                      assume MEM (u,V v) a1 [hyp13];
                      thus i u = i v by ASM_SIMP_TAC [], hyp, hyp2, hyp10, hyp11, hyp12, hyp13;
                    end;
                    forall p1 p2 a1.
                        (ALL (\(p1,p2). i p1 = termsubst i p2) a1
                         ==> MEM (u,V v) a1
                         ==> i u = i v)
                        ==> i p1 = termsubst i p2 /\
                            ALL (\(p1,p2). i p1 = termsubst i p2) a1
                        ==> u = p1 /\ V v = p2 \/ MEM (u,V v) a1
                        ==> i u = i v [sufficient25] by REPEAT STRIP_TAC, hyp, hyp2, first, second;
                    forall p1 p2 a1.
                        (ALL (\(p1,p2). i p1 = termsubst i p2) a1
                         ==> MEM (u,V v) a1
                         ==> i u = i v)
                        ==> i p1 = termsubst i p2 /\
                            ALL (\(p1,p2). i p1 = termsubst i p2) a1
                        ==> u,V v = p1,p2 \/ MEM (u,V v) a1
                        ==> i u = i v [sufficient24] by REWRITE_TAC [PAIR_EQ], sufficient25;
                    forall p1 p2 a1.
                        (ALL (\(p1,p2). i p1 = termsubst i p2) a1
                         ==> MEM (u,V v) a1
                         ==> i u = i v)
                        ==> (\(p1,p2). i p1 = termsubst i p2) (p1,p2) /\
                            ALL (\(p1,p2). i p1 = termsubst i p2) a1
                        ==> u,V v = p1,p2 \/ MEM (u,V v) a1
                        ==> i u = i v [sufficient23] by CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV), hyp, hyp2, sufficient24;
                    forall a0 a1.
                        (ALL (\(p1,p2). i p1 = termsubst i p2) a1
                         ==> MEM (u,V v) a1
                         ==> i u = i v)
                        ==> (\(p1,p2). i p1 = termsubst i p2) a0 /\
                            ALL (\(p1,p2). i p1 = termsubst i p2) a1
                        ==> u,V v = a0 \/ MEM (u,V v) a1
                        ==> i u = i v [sufficient22] by GEN_REWRITE_TAC I [FORALL_PAIR_THM], hyp, hyp2, sufficient23;
                    (ALL (\(p1,p2). i p1 = termsubst i p2) []
                     ==> MEM (u,V v) []
                     ==> i u = i v) /\
                    (forall a0 a1.
                         (ALL (\(p1,p2). i p1 = termsubst i p2) a1
                          ==> MEM (u,V v) a1
                          ==> i u = i v)
                         ==> ALL (\(p1,p2). i p1 = termsubst i p2) (CONS a0 a1)
                         ==> MEM (u,V v) (CONS a0 a1)
                         ==> i u = i v) [sufficient21] by REWRITE_TAC [ALL; MEM], sufficient22;
                    forall env.
                        ALL (\(p1,p2). i p1 = termsubst i p2) env
                        ==> MEM (u,V v) env
                        ==> i u = i v [sufficient20] by MATCH_MP_TAC list_INDUCT, sufficient21;
                    ALL (\(p1,p2). i p1 = termsubst i p2) env
                    ==> MEM (u,V v) env
                    ==> i u = i v [sufficient19] by SPEC_TAC
                      (`env:(num#term)list`, `env:(num#term)list`), hyp, hyp2, sufficient20;
                    MEM (u,V v) env ==> i u = i v [sufficient18] by MATCH_MP_TAC, sufficient19, hyp4;
                  qed by REWRITE_TAC [EQV], sufficient18;
                end;
              qed by MAP_EVERY X_GEN_TAC [`u:num`; `v:num`], hyp, hyp2, hyp4, sufficient17;
              thus (forall x. i x = i x) /\
              (forall x y z. i x = i y /\ i y = i z ==> i x = i z) by MESON_TAC [], hyp, hyp2, hyp4;
            end;
            forall x y. RTC (EQV env) x y ==> i x = i y [sufficient15] by MATCH_MP_TAC RTC_INDUCT, sufficient16;
            forall y x. RTC (EQV env) y x ==> t = V y ==> i x = termsubst i t [sufficient14] by SUBGOAL_THEN `!x y. RTC (EQV env) x y ==> (i x :term = i y)`
              (fun th -> MESON_TAC [th; termsubst]), hyp, hyp2, hyp4, sufficient15;
            forall y x. t = V y /\ RTC (EQV env) y x ==> i x = termsubst i t [sufficient13] by ONCE_REWRITE_TAC [IMP_CONJ_ALT], sufficient14;
            forall x y. t = V y /\ RTC (EQV env) y x ==> i x = termsubst i t [sufficient12] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient13;
            forall y. t = V y /\ RTC (EQV env) y x ==> i x = termsubst i t [sufficient11] by SPEC_TAC (`x:num`, `x:num`), hyp, hyp2, hyp4, sufficient12;
            (exists y. t = V y /\ RTC (EQV env) y x) ==> i x = termsubst i t [sufficient10] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient11;
          qed by MATCH_MP_TAC, sufficient10, hyp3;
          ALL (\(p1,p2). termsubst i (V p1) = termsubst i p2) env
          ==> termsubst i (V x) = termsubst i t [sufficient8] by REWRITE_TAC [termsubst], sufficient9;
          ALL
          (\(p1,p2).
               (\x. (\(s,t). termsubst i s = termsubst i t) ((\(x,t). V x,t) x))
               (p1,p2))
          env
          ==> termsubst i (V x) = termsubst i t [sufficient7] by REWRITE_TAC [], sufficient8;
          ALL (\x. (\(s,t). termsubst i s = termsubst i t) ((\(x,t). V x,t) x))
          env
          ==> termsubst i (V x) = termsubst i t [sufficient6] by GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [GSYM PAIRED_ETA_THM], hyp, hyp2, hyp3, sufficient7;
          ALL (\(s,t). termsubst i s = termsubst i t) (MAP (\(x,t). V x,t) env)
          ==> termsubst i (V x) = termsubst i t [sufficient5] by REWRITE_TAC [ALL_MAP; o_DEF], sufficient6;
          termsubst i (V x) = termsubst i t /\
          ALL (\(s,t). termsubst i s = termsubst i t) (MAP (\(x,t). V x,t) env) <=>
          ALL (\(s,t). termsubst i s = termsubst i t) (MAP (\(x,t). V x,t) env) [sufficient4] by ONCE_REWRITE_TAC [TAUT `(a /\ b <=> b) <=> (b ==> a)`], sufficient5;
        qed by REWRITE_TAC [unifies; ALL], sufficient4;
      end;
      (if exists y. t = V y /\ RTC (EQV env) y x
       then TT
       else if exists y. y IN FVT t /\ RTC (OCC env) y x
            then Exception
            else FF) =
      TT
      ==> (forall i.
               unifies i (CONS (V x,t) (MAP (\(x,t). V x,t) env)) <=>
               unifies i (MAP (\(x,t). V x,t) env)) [sufficient2] by REPEAT (then_ COND_CASES_TAC (REWRITE_TAC [retval_DISTINCT])), hyp, hyp2, sufficient3;
    qed by ASM_SIMP_TAC [ISTRIV_WORKS], hyp, hyp2, sufficient2;
  end;
qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient;
|miz}));;

let BADLOOP_UNUNIFIABLE = Miz3_inline.prove
 (`!env x t.
        LOOPFREE(env) /\ CONFLICTFREE(env) /\ (istriv env x t = Exception)
        ==> !i. ~(unifies i (CONS (V x,t) (MAP (\(x,t). V x,t) env)))`,
  ("@binding:Logic/unif.ml:1316:4:BADLOOP_UNUNIFIABLE:0", {miz|!env x t.
    LOOPFREE env /\ CONFLICTFREE env /\ istriv env x t = Exception
    ==> (!i. ~unifies i (CONS (V x,t) (MAP (\(x,t). V x,t) env))) [1]
proof
  !x t env.
      LOOPFREE env /\ CONFLICTFREE env /\ istriv env x t = Exception
      ==> (!i. ~unifies i (CONS (V x,t) (MAP (\(x,t). V x,t) env))) [2]
  proof
    let x be num;
    let t be term;
    let env be (num#term)list;
    CONFLICTFREE env
    ==> LOOPFREE env
    ==> istriv env x t = Exception
    ==> (!i. ~unifies i (CONS (V x,t) (MAP (\(x,t). V x,t) env))) [3]
    proof
      assume CONFLICTFREE env [4];
      assume LOOPFREE env [5];
      (?y. y IN FVT t /\ RTC (OCC env) y x)
      ==> ~(?y. t = V y /\ RTC (EQV env) y x)
      ==> (!i. ~unifies i (CONS (V x,t) (MAP (\(x,t). V x,t) env))) [6]
      proof
        assume ?y. y IN FVT t /\ RTC (OCC env) y x [7];
        assume ~(?y. t = V y /\ RTC (EQV env) y x) [8];
        !i. ~unifies i (CONS (V x,t) (MAP (\(x,t). V x,t) env)) [9]
        proof
          let i be num->term;
          ALL (\(p1,p2). i p1 = termsubst i p2) env
          ==> ~(i x = termsubst i t) [10]
          proof
            assume ALL (\(p1,p2). i p1 = termsubst i p2) env [11];
            !y.
                y IN FVT t /\ RTC (OCC env) y x
                ==> ~(i x = termsubst i t) [12]
            proof
              let y be num;
              RTC (EQV env) y x
              ==> ~(t = V y /\ RTC (EQV env) y x)
              ==> y IN FVT t /\ RTC (OCC env) y x
              ==> ~(i x = termsubst i t) [13]
              proof
                assume RTC (EQV env) y x [14];
                ~(t = V y)
                ==> y IN FVT t /\ RTC (OCC env) y x
                ==> ~(i x = termsubst i t) [15]
                proof
                  assume ~(t = V y) [16];
                  RTC (OCC env) y x
                  ==> y IN FVT t
                  ==> ~(i x = termsubst i t) [17]
                  proof
                    assume RTC (OCC env) y x [18];
                    assume y IN FVT t [19];
                    RTC SUB1 (i x) (i y) [20]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP UNIFY_OCCURS))),5,4,11,14,16,19,18,18;
                    !f args.
                        ALL (\t. !y. y IN FVT t ==> RTC SUB1 (V y) t)
                        args
                        ==> (!y.
                                 y IN LIST_UNION (MAP FVT args)
                                 ==> RTC SUB1 (V y) (Fn f args)) [21]
                    proof
                      let f be num;
                      let args be (term)list;
                      ALL (\t. !y. y IN FVT t ==> RTC SUB1 (V y) t)
                      args
                      ==> (!y.
                               y IN LIST_UNION (MAP FVT args)
                               ==> RTC SUB1 (V y) (Fn f args)) [22]
                      proof
                        assume ALL
                               (\t.
                                    !y. y IN FVT t ==> RTC SUB1 (V y) t)
                               args [23];
                        !z.
                            EX (\x. z IN FVT x) args
                            ==> RTC SUB1 (V z) (Fn f args) [24]
                        proof
                          let z be num;
                          !s.
                              MEM s args
                              ==> z IN FVT s
                              ==> RTC SUB1 (V z) (Fn f args) [25]
                          proof
                            let s be term;
                            assume MEM s args [26];
                            assume z IN FVT s [27];
                            (!x.
                                 MEM x args
                                 ==> (!y.
                                          y IN FVT x
                                          ==> RTC SUB1 (V y) x))
                            ==> RTC SUB1 (V z) s [28]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,11,14,16,19,18,27,26;
                            ALL
                            (\t. !y. y IN FVT t ==> RTC SUB1 (V y) t)
                            args
                            ==> RTC SUB1 (V z) s [29]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),5,4,11,14,16,19,18,27,26,28;
                            RTC SUB1 (V z) s [30]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "ALL (\\t. !y. y IN FVT t ==> RTC SUB1 (V y) t) args")),5,4,11,14,16,19,18,23,27,26,29;
                            ?f' args'.
                                Fn f args = Fn f' args' /\ MEM s args' [31]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,11,14,16,19,18,23,27,26;
                            SUB1 s (Fn f args) [32]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUB1]),5,4,11,14,16,19,18,23,27,26,31;
                            RTC SUB1 (V z) s /\ SUB1 s (Fn f args) [33]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,11,14,16,19,18,23,27,26,30,32;
                            ?y. RTC SUB1 (V z) y /\ SUB1 y (Fn f args) [34]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:term")),5,4,11,14,16,19,18,23,27,26,33;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_TRANS_L),5,4,11,14,16,19,18,23,27,26,34;
                          (?x. z IN FVT x /\ MEM x args)
                          ==> RTC SUB1 (V z) (Fn f args) [35]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:term") STRIP_ASSUME_TAC)),5,4,11,14,16,19,18,23,25;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EX_MEM]),5,4,11,14,16,19,18,23,35;
                        !y.
                            EX (\x. y IN FVT x) args
                            ==> RTC SUB1 (V y) (Fn f args) [36]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:num")),5,4,11,14,16,19,18,23,24;
                        !y.
                            EX (\s. y IN s) (MAP FVT args)
                            ==> RTC SUB1 (V y) (Fn f args) [37]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EX_MAP; o_DEF]),5,4,11,14,16,19,18,23,36;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_LIST_UNION]),5,4,11,14,16,19,18,23,37;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,11,14,16,19,18,22;
                    !s l.
                        ALL (\t. !y. y IN FVT t ==> RTC SUB1 (V y) t) l
                        ==> (!y.
                                 y IN LIST_UNION (MAP FVT l)
                                 ==> RTC SUB1 (V y) (Fn s l)) [38]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "f:num"; parse_term "args:term list"]),5,4,11,14,16,19,18,21;
                    (!v y. y IN FVT (V v) ==> RTC SUB1 (V y) (V v)) /\
                    (!s l.
                         ALL (\t. !y. y IN FVT t ==> RTC SUB1 (V y) t)
                         l
                         ==> (!y.
                                  y IN FVT (Fn s l)
                                  ==> RTC SUB1 (V y) (Fn s l))) [39]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; RTC_REFL]),5,4,11,14,16,19,18,38;
                    !t y. y IN FVT t ==> RTC SUB1 (V y) t [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC term_INDUCT),5,4,11,14,16,19,18,39;
                    !s u.
                        SUB1 s u
                        ==> TC SUB1 (termsubst i s) (termsubst i u) [41]
                    proof
                      let s u be term;
                      !f args.
                          MEM s args
                          ==> u = Fn f args
                          ==> (?f args.
                                   termsubst i u = Fn f args /\
                                   MEM (termsubst i s) args) [42]
                      proof
                        let f be num;
                        let args be (term)list;
                        assume MEM s args [43];
                        assume u = Fn f args [44];
                        ?x. MEM x args /\ termsubst i s = termsubst i x [45]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,11,14,16,19,18,44,43;
                        termsubst i u = Fn f (MAP (termsubst i) args) /\
                        MEM (termsubst i s) (MAP (termsubst i) args) [46]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [termsubst; MEM_MAP]),5,4,11,14,16,19,18,44,43,45;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "f:num"; parse_term "MAP (termsubst i) args"]),5,4,11,14,16,19,18,44,43,46;
                      (?f args. u = Fn f args /\ MEM s args)
                      ==> (?f args.
                               termsubst i u = Fn f args /\
                               MEM (termsubst i s) args) [47]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "f:num")
     (X_CHOOSE_THEN (parse_term "args:term list") STRIP_ASSUME_TAC))),5,4,11,14,16,19,18,42;
                      SUB1 s u ==> SUB1 (termsubst i s) (termsubst i u) [48]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUB1]),5,4,11,14,16,19,18,47;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (MATCH_MP_TAC TC_INC) (MP_TAC th))),5,4,11,14,16,19,18,48;
                    !x y.
                        SUB1 x y
                        ==> TC SUB1 (termsubst i x) (termsubst i y) [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "s:term"; parse_term "u:term"]),5,4,11,14,16,19,18,41;
                    !x y z.
                        TC SUB1 (termsubst i x) (termsubst i y) /\
                        TC SUB1 (termsubst i y) (termsubst i z)
                        ==> TC SUB1 (termsubst i x) (termsubst i z) [50]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC [TC_TRANS]),5,4,11,14,16,19,18;
                    (!x y.
                         SUB1 x y
                         ==> TC SUB1 (termsubst i x) (termsubst i y)) /\
                    (!x y z.
                         TC SUB1 (termsubst i x) (termsubst i y) /\
                         TC SUB1 (termsubst i y) (termsubst i z)
                         ==> TC SUB1 (termsubst i x) (termsubst i z)) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,11,14,16,19,18,49,50;
                    !s t.
                        TC SUB1 s t
                        ==> TC SUB1 (termsubst i s) (termsubst i t) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TC_INDUCT),5,4,11,14,16,19,18,51;
                    (!t y. y IN FVT t ==> TC SUB1 (V y) t \/ t = V y)
                    ==> (!t y.
                             y IN FVT t
                             ==> t = V y \/
                                 TC SUB1 (i y) (termsubst i t)) [53] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term "!s t. TC SUB1 s t ==> TC SUB1 (termsubst i s) (termsubst i t)")
  (fun th -> MESON_TAC [th; termsubst])),5,4,11,14,16,19,18,52;
                    (!t y. y IN FVT t ==> RTC SUB1 (V y) t)
                    ==> (!t y.
                             y IN FVT t
                             ==> t = V y \/
                                 TC SUB1 (i y) (termsubst i t)) [54]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RTC; RC_CASES]),5,4,11,14,16,19,18,53;
                    !t y.
                        y IN FVT t
                        ==> t = V y \/ TC SUB1 (i y) (termsubst i t) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!t y. y IN FVT t ==> RTC SUB1 (V y) t") MP_TAC),5,4,11,14,16,19,18,40,54;
                    TC SUB1 (i y) (termsubst i t) [56] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!t y. y IN FVT t ==> (t = V y) \\/ TC SUB1 (i y) (termsubst i t)")
  (fun th -> ASM_MESON_TAC [th])),5,4,11,14,16,19,18,55;
                    RTC SUB1 (i x) (i y) /\
                    TC SUB1 (i y) (termsubst i t) [57]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,11,14,16,19,18,20,56;
                    ?y. RTC SUB1 (i x) y /\ TC SUB1 y (termsubst i t) [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(i:num->term) y")),5,4,11,14,16,19,18,57;
                    TC SUB1 (i x) (termsubst i t) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TC_RTC_TC_CASES]),5,4,11,14,16,19,18,58;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TC_SUB1_IRREFL),5,4,11,14,16,19,18,59;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,11,14,16,17;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,11,14,15;
              ~RTC (EQV env) y x
              ==> ~(t = V y /\ RTC (EQV env) y x)
              ==> y IN FVT t /\ RTC (OCC env) y x
              ==> ~(i x = termsubst i t) [60]
              proof
                assume ~RTC (EQV env) y x [61];
                RTC (OCC env) y x
                ==> y IN FVT t
                ==> ~(i x = termsubst i t) [62]
                proof
                  assume RTC (OCC env) y x [63];
                  assume y IN FVT t [64];
                  (RTC (OCC env) y x
                   ==> RTC (EQV env) y x \/ TC SUB1 (i x) (i y))
                  ==> TC SUB1 (i x) (i y) [65]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,11,61,64,63;
                  (!p1 y.
                       RTC (OCC env) p1 y
                       ==> RTC (EQV env) p1 y \/ TC SUB1 (i y) (i p1))
                  ==> TC SUB1 (i x) (i y) [66]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "y:num"; parse_term "x:num"]))),5,4,11,61,64,63,65;
                  TC SUB1 (i x) (i y) [67]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP UNIFY_OCCURS_PROPER))),5,4,11,61,64,63,66;
                  !f args.
                      ALL (\t. !y. y IN FVT t ==> RTC SUB1 (V y) t)
                      args
                      ==> (!y.
                               y IN LIST_UNION (MAP FVT args)
                               ==> RTC SUB1 (V y) (Fn f args)) [68]
                  proof
                    let f be num;
                    let args be (term)list;
                    ALL (\t. !y. y IN FVT t ==> RTC SUB1 (V y) t) args
                    ==> (!y.
                             y IN LIST_UNION (MAP FVT args)
                             ==> RTC SUB1 (V y) (Fn f args)) [69]
                    proof
                      assume ALL
                             (\t. !y. y IN FVT t ==> RTC SUB1 (V y) t)
                             args [70];
                      !z.
                          EX (\x. z IN FVT x) args
                          ==> RTC SUB1 (V z) (Fn f args) [71]
                      proof
                        let z be num;
                        !s.
                            MEM s args
                            ==> z IN FVT s
                            ==> RTC SUB1 (V z) (Fn f args) [72]
                        proof
                          let s be term;
                          assume MEM s args [73];
                          assume z IN FVT s [74];
                          (!x.
                               MEM x args
                               ==> (!y.
                                        y IN FVT x ==> RTC SUB1 (V y) x))
                          ==> RTC SUB1 (V z) s [75]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,11,61,64,63,74,73;
                          ALL (\t. !y. y IN FVT t ==> RTC SUB1 (V y) t)
                          args
                          ==> RTC SUB1 (V z) s [76]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),5,4,11,61,64,63,74,73,75;
                          RTC SUB1 (V z) s [77]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "ALL (\\t. !y. y IN FVT t ==> RTC SUB1 (V y) t) args")),5,4,11,61,64,63,70,74,73,76;
                          ?f' args'.
                              Fn f args = Fn f' args' /\ MEM s args' [78]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,11,61,64,63,70,74,73;
                          SUB1 s (Fn f args) [79]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUB1]),5,4,11,61,64,63,70,74,73,78;
                          RTC SUB1 (V z) s /\ SUB1 s (Fn f args) [80]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,11,61,64,63,70,74,73,77,79;
                          ?y. RTC SUB1 (V z) y /\ SUB1 y (Fn f args) [81]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:term")),5,4,11,61,64,63,70,74,73,80;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_TRANS_L),5,4,11,61,64,63,70,74,73,81;
                        (?x. z IN FVT x /\ MEM x args)
                        ==> RTC SUB1 (V z) (Fn f args) [82]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:term") STRIP_ASSUME_TAC)),5,4,11,61,64,63,70,72;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EX_MEM]),5,4,11,61,64,63,70,82;
                      !y.
                          EX (\x. y IN FVT x) args
                          ==> RTC SUB1 (V y) (Fn f args) [83]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:num")),5,4,11,61,64,63,70,71;
                      !y.
                          EX (\s. y IN s) (MAP FVT args)
                          ==> RTC SUB1 (V y) (Fn f args) [84]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EX_MAP; o_DEF]),5,4,11,61,64,63,70,83;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_LIST_UNION]),5,4,11,61,64,63,70,84;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,11,61,64,63,69;
                  !s l.
                      ALL (\t. !y. y IN FVT t ==> RTC SUB1 (V y) t) l
                      ==> (!y.
                               y IN LIST_UNION (MAP FVT l)
                               ==> RTC SUB1 (V y) (Fn s l)) [85]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "f:num"; parse_term "args:term list"]),5,4,11,61,64,63,68;
                  (!v y. y IN FVT (V v) ==> RTC SUB1 (V y) (V v)) /\
                  (!s l.
                       ALL (\t. !y. y IN FVT t ==> RTC SUB1 (V y) t) l
                       ==> (!y.
                                y IN FVT (Fn s l)
                                ==> RTC SUB1 (V y) (Fn s l))) [86]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [FVT; IN_INSERT; NOT_IN_EMPTY; RTC_REFL]),5,4,11,61,64,63,85;
                  !t y. y IN FVT t ==> RTC SUB1 (V y) t [87]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC term_INDUCT),5,4,11,61,64,63,86;
                  !s u.
                      SUB1 s u
                      ==> RTC SUB1 (termsubst i s) (termsubst i u) [88]
                  proof
                    let s u be term;
                    !f args.
                        MEM s args
                        ==> u = Fn f args
                        ==> (?f args.
                                 termsubst i u = Fn f args /\
                                 MEM (termsubst i s) args) [89]
                    proof
                      let f be num;
                      let args be (term)list;
                      assume MEM s args [90];
                      assume u = Fn f args [91];
                      ?x. MEM x args /\ termsubst i s = termsubst i x [92]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,11,61,64,63,91,90;
                      termsubst i u = Fn f (MAP (termsubst i) args) /\
                      MEM (termsubst i s) (MAP (termsubst i) args) [93]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [termsubst; MEM_MAP]),5,4,11,61,64,63,91,90,92;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "f:num"; parse_term "MAP (termsubst i) args"]),5,4,11,61,64,63,91,90,93;
                    (?f args. u = Fn f args /\ MEM s args)
                    ==> (?f args.
                             termsubst i u = Fn f args /\
                             MEM (termsubst i s) args) [94]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "f:num")
     (X_CHOOSE_THEN (parse_term "args:term list") STRIP_ASSUME_TAC))),5,4,11,61,64,63,89;
                    SUB1 s u ==> SUB1 (termsubst i s) (termsubst i u) [95]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUB1]),5,4,11,61,64,63,94;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (MATCH_MP_TAC RTC_INC) (MP_TAC th))),5,4,11,61,64,63,95;
                  !s t.
                      SUB1 s t
                      ==> RTC SUB1 (termsubst i s) (termsubst i t) [96]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "s:term"; parse_term "u:term"]),5,4,11,61,64,63,88;
                  !s t z.
                      RTC SUB1 (termsubst i s) (termsubst i t) /\
                      RTC SUB1 (termsubst i t) (termsubst i z)
                      ==> RTC SUB1 (termsubst i s) (termsubst i z) [97]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC [RTC_TRANS]),5,4,11,61,64,63;
                  (!s t.
                       SUB1 s t
                       ==> RTC SUB1 (termsubst i s) (termsubst i t)) /\
                  (!s t z.
                       RTC SUB1 (termsubst i s) (termsubst i t) /\
                       RTC SUB1 (termsubst i t) (termsubst i z)
                       ==> RTC SUB1 (termsubst i s) (termsubst i z)) [98]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,11,61,64,63,96,97;
                  (!s t.
                       SUB1 s t
                       ==> RTC SUB1 (termsubst i s) (termsubst i t)) /\
                  (!s. RTC SUB1 (termsubst i s) (termsubst i s)) /\
                  (!s t z.
                       RTC SUB1 (termsubst i s) (termsubst i t) /\
                       RTC SUB1 (termsubst i t) (termsubst i z)
                       ==> RTC SUB1 (termsubst i s) (termsubst i z)) [99]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RTC_REFL]),5,4,11,61,64,63,98;
                  !s t.
                      RTC SUB1 s t
                      ==> RTC SUB1 (termsubst i s) (termsubst i t) [100]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RTC_INDUCT),5,4,11,61,64,63,99;
                  (!t y. y IN FVT t ==> RTC SUB1 (V y) t)
                  ==> RTC SUB1 (i y) (termsubst i t) [101] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!s t. RTC SUB1 s t ==> RTC SUB1 (termsubst i s) (termsubst i t)")
  (fun th -> ASM_MESON_TAC [th; termsubst])),5,4,11,61,64,63,100;
                  RTC SUB1 (i y) (termsubst i t) [102]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!t y. y IN FVT t ==> RTC SUB1 (V y) t") MP_TAC),5,4,11,61,64,63,87,101;
                  TC SUB1 (i x) (i y) /\ RTC SUB1 (i y) (termsubst i t) [103]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,11,61,64,63,67,102;
                  ?y. TC SUB1 (i x) y /\ RTC SUB1 y (termsubst i t) [104]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(i:num->term) y")),5,4,11,61,64,63,103;
                  TC SUB1 (i x) (termsubst i t) [105]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TC_TC_RTC_CASES]),5,4,11,61,64,63,104;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TC_SUB1_IRREFL),5,4,11,61,64,63,105;
                y IN FVT t /\ RTC (OCC env) y x
                ==> ~(i x = termsubst i t) [106]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,11,61,62;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,11,61,106;
              ~(t = V y /\ RTC (EQV env) y x)
              ==> y IN FVT t /\ RTC (OCC env) y x
              ==> ~(i x = termsubst i t) [107]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "RTC (EQV env) y x")),5,4,11,13,60;
              (!y. ~(t = V y /\ RTC (EQV env) y x))
              ==> y IN FVT t /\ RTC (OCC env) y x
              ==> ~(i x = termsubst i t) [108]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "y:num")))),5,4,11,107;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EXISTS_THM]))),5,4,8,11,108;
            (?y. y IN FVT t /\ RTC (OCC env) y x)
            ==> ~(i x = termsubst i t) [109]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,8,11,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "?y. y IN FVT t /\\ RTC (OCC env) y x")),5,4,8,7,11,109;
          ALL (\(p1,p2). termsubst i (V p1) = termsubst i p2) env
          ==> ~(termsubst i (V x) = termsubst i t) [110]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [termsubst]),5,4,8,7,10;
          ALL
          (\(p1,p2).
               (\x.
                    (\(s,t). termsubst i s = termsubst i t)
                    ((\(x,t). V x,t) x))
               (p1,p2))
          env
          ==> ~(termsubst i (V x) = termsubst i t) [111]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,8,7,110;
          ALL
          (\x.
               (\(s,t). termsubst i s = termsubst i t)
               ((\(x,t). V x,t) x))
          env
          ==> ~(termsubst i (V x) = termsubst i t) [112]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [GSYM PAIRED_ETA_THM]),5,4,8,7,111;
          ALL (\(s,t). termsubst i s = termsubst i t)
          (MAP (\(x,t). V x,t) env)
          ==> ~(termsubst i (V x) = termsubst i t) [113]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP; o_DEF]),5,4,8,7,112;
          ~(termsubst i (V x) = termsubst i t /\
            ALL (\(s,t). termsubst i s = termsubst i t)
            (MAP (\(x,t). V x,t) env)) [114]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> ~a) ==> ~(a /\\ b)"))),5,4,8,7,113;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [unifies; ALL]),5,4,8,7,114;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num->term")),5,4,8,7,9;
      (if ?y. t = V y /\ RTC (EQV env) y x
       then TT
       else if ?y. y IN FVT t /\ RTC (OCC env) y x
            then Exception
            else FF) =
      Exception
      ==> (!i. ~unifies i (CONS (V x,t) (MAP (\(x,t). V x,t) env))) [115]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC [retval_DISTINCT]))),5,4,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ISTRIV_WORKS]),5,4,115;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let UNIFY_WORKS_RAW = Miz3_inline.prove
 (`!pr. LOOPFREE(FST pr) /\ CONFLICTFREE(FST pr)
        ==> ((unify pr = NONE)
             ==> !i. ~(unifies i (APPEND (MAP (\(x,t). V x,t) (FST pr))
                                         (SND pr)))) /\
            !ans. (unify pr = SOME ans)
                  ==> LOOPFREE(ans) /\ CONFLICTFREE(ans) /\
                      !i. unifies i (APPEND (MAP (\(x,t). V x,t) (FST pr))
                                            (SND pr)) =
                          unifies i (MAP (\(x,t). V x,t) ans)`,
  ("@binding:Logic/unif.ml:1404:4:UNIFY_WORKS_RAW:0", {miz|!pr.
    LOOPFREE (FST pr) /\ CONFLICTFREE (FST pr)
    ==> (unify pr = NONE
         ==> (!i.
                  ~unifies i
                   (APPEND (MAP (\(x,t). V x,t) (FST pr)) (SND pr)))) /\
        (!ans.
             unify pr = SOME ans
             ==> LOOPFREE ans /\
                 CONFLICTFREE ans /\
                 (!i.
                      unifies i
                      (APPEND (MAP (\(x,t). V x,t) (FST pr)) (SND pr)) =
                      unifies i (MAP (\(x,t). V x,t) ans))) [1]
proof
  !env eqs.
      (!y.
           CALLORDER y (env,eqs)
           ==> LOOPFREE (FST y) /\ CONFLICTFREE (FST y)
           ==> (unify y = NONE
                ==> (!i.
                         ~unifies i
                          (APPEND (MAP (\(x,t). V x,t) (FST y))
                          (SND y)))) /\
               (!ans.
                    unify y = SOME ans
                    ==> LOOPFREE ans /\
                        CONFLICTFREE ans /\
                        (!i.
                             unifies i
                             (APPEND (MAP (\(x,t). V x,t) (FST y))
                             (SND y)) =
                             unifies i (MAP (\(x,t). V x,t) ans))))
      ==> LOOPFREE (FST (env,eqs)) /\ CONFLICTFREE (FST (env,eqs))
      ==> (unify (env,eqs) = NONE
           ==> (!i.
                    ~unifies i
                     (APPEND (MAP (\(x,t). V x,t) (FST (env,eqs)))
                     (SND (env,eqs))))) /\
          (!ans.
               unify (env,eqs) = SOME ans
               ==> LOOPFREE ans /\
                   CONFLICTFREE ans /\
                   (!i.
                        unifies i
                        (APPEND (MAP (\(x,t). V x,t) (FST (env,eqs)))
                        (SND (env,eqs))) =
                        unifies i (MAP (\(x,t). V x,t) ans))) [2]
  proof
    let env be (num#term)list;
    let eqs be (term#term)list;
    (!env' eqs'.
    CALLORDER (env',eqs') (env,eqs)
    ==> LOOPFREE env' /\ CONFLICTFREE env'
    ==> (unify (env',eqs') = NONE
    ==> (!i. ~unifies i (APPEND (MAP (\(x,t). V x,t) env') eqs'))) /\
    (!ans.
        unify (env',eqs') = SOME ans
        ==> LOOPFREE ans /\
            CONFLICTFREE ans /\
            (!i.
                 unifies i (APPEND (MAP (\(x,t). V x,t) env') eqs') =
                 unifies i (MAP (\(x,t). V x,t) ans))))
    ==> LOOPFREE env /\ CONFLICTFREE env
    ==> (unify (env,eqs) = NONE
    ==> (!i. ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
    (!ans.
    unify (env,eqs) = SOME ans
    ==> LOOPFREE ans /\
       CONFLICTFREE ans /\
       (!i.
            unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs) =
            unifies i (MAP (\(x,t). V x,t) ans))) [3]
    proof
      assume !env' eqs'.
                 CALLORDER (env',eqs') (env,eqs)
                 ==> LOOPFREE env' /\ CONFLICTFREE env'
                 ==> (unify (env',eqs') = NONE
                      ==> (!i.
                               ~unifies i
                                (APPEND (MAP (\(x,t). V x,t) env')
                                eqs'))) /\
                     (!ans.
                          unify (env',eqs') = SOME ans
                          ==> LOOPFREE ans /\
                              CONFLICTFREE ans /\
                              (!i.
                                   unifies i
                                   (APPEND (MAP (\(x,t). V x,t) env')
                                   eqs') =
                                   unifies i (MAP (\(x,t). V x,t) ans))) [4];
      CONFLICTFREE env
      ==> LOOPFREE env
      ==> (unify (env,eqs) = NONE
           ==> (!i. ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
          (!ans.
               unify (env,eqs) = SOME ans
               ==> LOOPFREE ans /\
                   CONFLICTFREE ans /\
                   (!i.
                        unifies i
                        (APPEND (MAP (\(x,t). V x,t) env) eqs) =
                        unifies i (MAP (\(x,t). V x,t) ans))) [5]
      proof
        assume CONFLICTFREE env [6];
        assume LOOPFREE env [7];
        CONFLICTFREE env
        ==> LOOPFREE env
        ==> (!env' eqs'.
                 CALLORDER (env',eqs') (env,([] :(term#term)list))
                 ==> LOOPFREE env' /\ CONFLICTFREE env'
                 ==> (unify (env',eqs') = NONE
                      ==> (!i.
                               ~unifies i
                                (APPEND (MAP (\(x,t). V x,t) env')
                                eqs'))) /\
                     (!ans.
                          unify (env',eqs') = SOME ans
                          ==> LOOPFREE ans /\
                              CONFLICTFREE ans /\
                              (!i.
                                   unifies i
                                   (APPEND (MAP (\(x,t). V x,t) env')
                                   eqs') =
                                   unifies i (MAP (\(x,t). V x,t) ans))))
        ==> ((if ([] :(term#term)list) = ([] :(term#term)list)
              then SOME env
              else tpcases
                   (\f fargs g gargs.
                        if f = g /\ LENGTH fargs = LENGTH gargs
                        then unify
                             (env,
                              APPEND (ZIP fargs gargs)
                              (TL ([] :(term#term)list)))
                        else NONE)
                   (\x t.
                        if MEM x (MAP FST env)
                        then unify
                             (env,
                              CONS (ASSOC x env,t)
                              (TL ([] :(term#term)list)))
                        else if istriv env x t = Exception
                             then NONE
                             else if istriv env x t = TT
                                  then unify
                                       (env,TL ([] :(term#term)list))
                                  else unify
                                       (CONS (x,t) env,
                                        TL ([] :(term#term)list)))
                   (\f args x.
                        unify
                        (env,
                         CONS (V x,Fn f args)
                         (TL ([] :(term#term)list))))
                   (HD ([] :(term#term)list))) =
             NONE
             ==> (!i.
                      ~unifies i
                       (APPEND (MAP (\(x,t). V x,t) env)
                       ([] :(term#term)list)))) /\
            (!ans.
                 (if ([] :(term#term)list) = ([] :(term#term)list)
                  then SOME env
                  else tpcases
                       (\f fargs g gargs.
                            if f = g /\ LENGTH fargs = LENGTH gargs
                            then unify
                                 (env,
                                  APPEND (ZIP fargs gargs)
                                  (TL ([] :(term#term)list)))
                            else NONE)
                       (\x t.
                            if MEM x (MAP FST env)
                            then unify
                                 (env,
                                  CONS (ASSOC x env,t)
                                  (TL ([] :(term#term)list)))
                            else if istriv env x t = Exception
                                 then NONE
                                 else if istriv env x t = TT
                                      then unify
                                           (env,
                                            TL ([] :(term#term)list))
                                      else unify
                                           (CONS (x,t) env,
                                            TL ([] :(term#term)list)))
                       (\f args x.
                            unify
                            (env,
                             CONS (V x,Fn f args)
                             (TL ([] :(term#term)list))))
                       (HD ([] :(term#term)list))) =
                 SOME ans
                 ==> LOOPFREE ans /\
                     CONFLICTFREE ans /\
                     (!i.
                          unifies i
                          (APPEND (MAP (\(x,t). V x,t) env)
                          ([] :(term#term)list)) =
                          unifies i (MAP (\(x,t). V x,t) ans))) [8]
        proof
          assume CONFLICTFREE env [9];
          assume LOOPFREE env [10];
          assume !env' eqs'.
                     CALLORDER (env',eqs') (env,[])
                     ==> LOOPFREE env' /\ CONFLICTFREE env'
                     ==> (unify (env',eqs') = NONE
                          ==> (!i.
                                   ~unifies i
                                    (APPEND (MAP (\(x,t). V x,t) env')
                                    eqs'))) /\
                         (!ans.
                              unify (env',eqs') = SOME ans
                              ==> LOOPFREE ans /\
                                  CONFLICTFREE ans /\
                                  (!i.
                                       unifies i
                                       (APPEND
                                        (MAP (\(x,t). V x,t) env')
                                       eqs') =
                                       unifies i
                                       (MAP (\(x,t). V x,t) ans))) [11];
          !ans.
              env = ans
              ==> LOOPFREE ans /\
                  CONFLICTFREE ans /\
                  (!i.
                       unifies i (MAP (\(x,t). V x,t) env) =
                       unifies i (MAP (\(x,t). V x,t) ans)) [12]
          proof
            let ans be (num#term)list;
            CONFLICTFREE ans
            ==> LOOPFREE ans
            ==> (!env' eqs'.
                     CALLORDER (env',eqs') (ans,[])
                     ==> LOOPFREE env' /\ CONFLICTFREE env'
                     ==> (unify (env',eqs') = NONE
                          ==> (!i.
                                   ~unifies i
                                    (APPEND (MAP (\(x,t). V x,t) env')
                                    eqs'))) /\
                         (!ans.
                              unify (env',eqs') = SOME ans
                              ==> LOOPFREE ans /\
                                  CONFLICTFREE ans /\
                                  (!i.
                                       unifies i
                                       (APPEND
                                        (MAP (\(x,t). V x,t) env')
                                       eqs') =
                                       unifies i
                                       (MAP (\(x,t). V x,t) ans))))
            ==> LOOPFREE ans /\
                CONFLICTFREE ans /\
                (!i.
                     unifies i (MAP (\(x,t). V x,t) ans) =
                     unifies i (MAP (\(x,t). V x,t) ans)) [13]
            proof
              assume CONFLICTFREE ans [14];
              assume LOOPFREE ans [15];
              assume !env' eqs'.
                         CALLORDER (env',eqs') (ans,[])
                         ==> LOOPFREE env' /\ CONFLICTFREE env'
                         ==> (unify (env',eqs') = NONE
                              ==> (!i.
                                       ~unifies i
                                        (APPEND
                                         (MAP (\(x,t). V x,t) env')
                                        eqs'))) /\
                             (!ans.
                                  unify (env',eqs') = SOME ans
                                  ==> LOOPFREE ans /\
                                      CONFLICTFREE ans /\
                                      (!i.
                                           unifies i
                                           (APPEND
                                            (MAP (\(x,t). V x,t) env')
                                           eqs') =
                                           unifies i
                                           (MAP (\(x,t). V x,t) ans))) [16];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),16,15,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),11,10,9,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [APPEND_NIL; OPTION_INJ; OPTION_DISTINCT]),11,10,9,12;
        !s t oth.
            CONFLICTFREE env
            ==> LOOPFREE env
            ==> (!env' eqs'.
                     CALLORDER (env',eqs') (env,CONS (s,t) oth)
                     ==> LOOPFREE env' /\ CONFLICTFREE env'
                     ==> (unify (env',eqs') = NONE
                          ==> (!i.
                                   ~unifies i
                                    (APPEND (MAP (\(x,t). V x,t) env')
                                    eqs'))) /\
                         (!ans.
                              unify (env',eqs') = SOME ans
                              ==> LOOPFREE ans /\
                                  CONFLICTFREE ans /\
                                  (!i.
                                       unifies i
                                       (APPEND
                                        (MAP (\(x,t). V x,t) env')
                                       eqs') =
                                       unifies i
                                       (MAP (\(x,t). V x,t) ans))))
            ==> ((if CONS (s,t) oth = []
                  then SOME env
                  else tpcases
                       (\f fargs g gargs.
                            if f = g /\ LENGTH fargs = LENGTH gargs
                            then unify
                                 (env,
                                  APPEND (ZIP fargs gargs)
                                  (TL (CONS (s,t) oth)))
                            else NONE)
                       (\x t'.
                            if MEM x (MAP FST env)
                            then unify
                                 (env,
                                  CONS (ASSOC x env,t')
                                  (TL (CONS (s,t) oth)))
                            else if istriv env x t' = Exception
                                 then NONE
                                 else if istriv env x t' = TT
                                      then unify
                                           (env,TL (CONS (s,t) oth))
                                      else unify
                                           (CONS (x,t') env,
                                            TL (CONS (s,t) oth)))
                       (\f args x.
                            unify
                            (env,
                             CONS (V x,Fn f args) (TL (CONS (s,t) oth))))
                       (HD (CONS (s,t) oth))) =
                 NONE
                 ==> (!i.
                          ~unifies i
                           (APPEND (MAP (\(x,t). V x,t) env)
                           (CONS (s,t) oth)))) /\
                (!ans.
                     (if CONS (s,t) oth = []
                      then SOME env
                      else tpcases
                           (\f fargs g gargs.
                                if f = g /\ LENGTH fargs = LENGTH gargs
                                then unify
                                     (env,
                                      APPEND (ZIP fargs gargs)
                                      (TL (CONS (s,t) oth)))
                                else NONE)
                           (\x t'.
                                if MEM x (MAP FST env)
                                then unify
                                     (env,
                                      CONS (ASSOC x env,t')
                                      (TL (CONS (s,t) oth)))
                                else if istriv env x t' = Exception
                                     then NONE
                                     else if istriv env x t' = TT
                                          then unify
                                               (env,
                                                TL (CONS (s,t) oth))
                                          else unify
                                               (CONS (x,t') env,
                                                TL (CONS (s,t) oth)))
                           (\f args x.
                                unify
                                (env,
                                 CONS (V x,Fn f args)
                                 (TL (CONS (s,t) oth))))
                           (HD (CONS (s,t) oth))) =
                     SOME ans
                     ==> LOOPFREE ans /\
                         CONFLICTFREE ans /\
                         (!i.
                              unifies i
                              (APPEND (MAP (\(x,t). V x,t) env)
                              (CONS (s,t) oth)) =
                              unifies i (MAP (\(x,t). V x,t) ans))) [17]
        proof
          let s t be term;
          let oth be (term#term)list;
          assume CONFLICTFREE env [18];
          assume LOOPFREE env [19];
          assume !env' eqs'.
                     CALLORDER (env',eqs') (env,CONS (s,t) oth)
                     ==> LOOPFREE env' /\ CONFLICTFREE env'
                     ==> (unify (env',eqs') = NONE
                          ==> (!i.
                                   ~unifies i
                                    (APPEND (MAP (\(x,t). V x,t) env')
                                    eqs'))) /\
                         (!ans.
                              unify (env',eqs') = SOME ans
                              ==> LOOPFREE ans /\
                                  CONFLICTFREE ans /\
                                  (!i.
                                       unifies i
                                       (APPEND
                                        (MAP (\(x,t). V x,t) env')
                                       eqs') =
                                       unifies i
                                       (MAP (\(x,t). V x,t) ans))) [20];
          !x.
              CONFLICTFREE env
              ==> LOOPFREE env
              ==> (!env' eqs'.
                       CALLORDER (env',eqs') (env,CONS (V x,t) oth)
                       ==> LOOPFREE env' /\ CONFLICTFREE env'
                       ==> (unify (env',eqs') = NONE
                            ==> (!i.
                                     ~unifies i
                                      (APPEND
                                       (MAP (\(x,t). V x,t) env')
                                      eqs'))) /\
                           (!ans.
                                unify (env',eqs') = SOME ans
                                ==> LOOPFREE ans /\
                                    CONFLICTFREE ans /\
                                    (!i.
                                         unifies i
                                         (APPEND
                                          (MAP (\(x,t). V x,t) env')
                                         eqs') =
                                         unifies i
                                         (MAP (\(x,t). V x,t) ans))))
              ==> (tpcases
                   (\f fargs g gargs.
                        if f = g /\ LENGTH fargs = LENGTH gargs
                        then unify (env,APPEND (ZIP fargs gargs) oth)
                        else NONE)
                   (\x t'.
                        if MEM x (MAP FST env)
                        then unify (env,CONS (ASSOC x env,t') oth)
                        else if istriv env x t' = Exception
                             then NONE
                             else if istriv env x t' = TT
                                  then unify (env,oth)
                                  else unify (CONS (x,t') env,oth))
                   (\f args x. unify (env,CONS (V x,Fn f args) oth))
                   (V x,t) =
                   NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (V x,t) oth)))) /\
                  (!ans.
                       tpcases
                       (\f fargs g gargs.
                            if f = g /\ LENGTH fargs = LENGTH gargs
                            then unify
                                 (env,APPEND (ZIP fargs gargs) oth)
                            else NONE)
                       (\x t'.
                            if MEM x (MAP FST env)
                            then unify (env,CONS (ASSOC x env,t') oth)
                            else if istriv env x t' = Exception
                                 then NONE
                                 else if istriv env x t' = TT
                                      then unify (env,oth)
                                      else unify (CONS (x,t') env,oth))
                       (\f args x.
                            unify (env,CONS (V x,Fn f args) oth))
                       (V x,t) =
                       SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (V x,t) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [21]
          proof
            let x be num;
            assume CONFLICTFREE env [22];
            assume LOOPFREE env [23];
            assume !env' eqs'.
                       CALLORDER (env',eqs') (env,CONS (V x,t) oth)
                       ==> LOOPFREE env' /\ CONFLICTFREE env'
                       ==> (unify (env',eqs') = NONE
                            ==> (!i.
                                     ~unifies i
                                      (APPEND
                                       (MAP (\(x,t). V x,t) env')
                                      eqs'))) /\
                           (!ans.
                                unify (env',eqs') = SOME ans
                                ==> LOOPFREE ans /\
                                    CONFLICTFREE ans /\
                                    (!i.
                                         unifies i
                                         (APPEND
                                          (MAP (\(x,t). V x,t) env')
                                         eqs') =
                                         unifies i
                                         (MAP (\(x,t). V x,t) ans))) [24];
            MEM x (MAP FST env)
            ==> ((if MEM x (MAP FST env)
                  then unify (env,CONS (ASSOC x env,t) oth)
                  else if istriv env x t = Exception
                       then NONE
                       else if istriv env x t = TT
                            then unify (env,oth)
                            else unify (CONS (x,t) env,oth)) =
                 NONE
                 ==> (!i.
                          ~unifies i
                           (APPEND (MAP (\(x,t). V x,t) env)
                           (CONS (V x,t) oth)))) /\
                (!ans.
                     (if MEM x (MAP FST env)
                      then unify (env,CONS (ASSOC x env,t) oth)
                      else if istriv env x t = Exception
                           then NONE
                           else if istriv env x t = TT
                                then unify (env,oth)
                                else unify (CONS (x,t) env,oth)) =
                     SOME ans
                     ==> LOOPFREE ans /\
                         CONFLICTFREE ans /\
                         (!i.
                              unifies i
                              (APPEND (MAP (\(x,t). V x,t) env)
                              (CONS (V x,t) oth)) =
                              unifies i (MAP (\(x,t). V x,t) ans))) [25]
            proof
              assume MEM x (MAP FST env) [26];
              ?x' t' oth'.
                  CONS (V x,t) oth = CONS (V x',t') oth' /\
                  (MEM x' (MAP FST env) /\
                   CONS (ASSOC x env,t) oth =
                   CONS (ASSOC x' env,t') oth' \/
                   ~MEM x' (MAP FST env) /\
                   istriv env x' t' = TT /\
                   CONS (ASSOC x env,t) oth = oth') [27]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),23,22,26;
              (?x' t' oth'.
                   CONS (V x,t) oth = CONS (V x',t') oth' /\
                   (MEM x' (MAP FST env) /\
                    CONS (ASSOC x env,t) oth =
                    CONS (ASSOC x' env,t') oth' \/
                    ~MEM x' (MAP FST env) /\
                    istriv env x' t' = TT /\
                    CONS (ASSOC x env,t) oth = oth')) \/
              (?x' f args oth'.
                   CONS (V x,t) oth = CONS (Fn f args,V x') oth' /\
                   CONS (ASSOC x env,t) oth =
                   CONS (V x',Fn f args) oth') [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ1_TAC),23,22,26,27;
              (?f args1 args2 oth'.
                   LENGTH args1 = LENGTH args2 /\
                   CONS (V x,t) oth = CONS (Fn f args1,Fn f args2) oth' /\
                   CONS (ASSOC x env,t) oth =
                   APPEND (ZIP args1 args2) oth') \/
              (?x' t' oth'.
                   CONS (V x,t) oth = CONS (V x',t') oth' /\
                   (MEM x' (MAP FST env) /\
                    CONS (ASSOC x env,t) oth =
                    CONS (ASSOC x' env,t') oth' \/
                    ~MEM x' (MAP FST env) /\
                    istriv env x' t' = TT /\
                    CONS (ASSOC x env,t) oth = oth')) \/
              (?x' f args oth'.
                   CONS (V x,t) oth = CONS (Fn f args,V x') oth' /\
                   CONS (ASSOC x env,t) oth =
                   CONS (V x',Fn f args) oth') [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),23,22,26,28;
              MEASURE MLEFT (env,CONS (ASSOC x env,t) oth)
              (env,CONS (V x,t) oth) \/
              (?f args1 args2 oth'.
                   LENGTH args1 = LENGTH args2 /\
                   CONS (V x,t) oth = CONS (Fn f args1,Fn f args2) oth' /\
                   CONS (ASSOC x env,t) oth =
                   APPEND (ZIP args1 args2) oth') \/
              (?x' t' oth'.
                   CONS (V x,t) oth = CONS (V x',t') oth' /\
                   (MEM x' (MAP FST env) /\
                    CONS (ASSOC x env,t) oth =
                    CONS (ASSOC x' env,t') oth' \/
                    ~MEM x' (MAP FST env) /\
                    istriv env x' t' = TT /\
                    CONS (ASSOC x env,t) oth = oth')) \/
              (?x' f args oth'.
                   CONS (V x,t) oth = CONS (Fn f args,V x') oth' /\
                   CONS (ASSOC x env,t) oth =
                   CONS (V x',Fn f args) oth') [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),23,22,26,29;
              CALLORDER (env,CONS (ASSOC x env,t) oth)
              (env,CONS (V x,t) oth) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [CALLORDER; CRIGHT]),23,22,26,30;
              !i.
                  unifies i
                  (APPEND (MAP (\(x,t). V x,t) env)
                  (CONS (ASSOC x env,t) oth)) =
                  unifies i
                  (APPEND (MAP (\(x,t). V x,t) env) (CONS (V x,t) oth)) [32]
              proof
                let i be num->term;
                !y s eev.
                    (MEM x (MAP FST eev)
                     ==> ALL
                         ((\(s,t). termsubst i s = termsubst i t) o
                          (\(x,t). V x,t))
                         eev
                     ==> (termsubst i (ASSOC x eev) = termsubst i t) =
                         termsubst i (V x) =
                         termsubst i t)
                    ==> x = FST (y,s) \/ MEM x (MAP FST eev)
                    ==> ((\(s,t). termsubst i s = termsubst i t) o
                         (\(x,t). V x,t))
                        (y,s) /\
                        ALL
                        ((\(s,t). termsubst i s = termsubst i t) o
                         (\(x,t). V x,t))
                        eev
                    ==> (termsubst i (ASSOC x (CONS (y,s) eev)) =
                         termsubst i t) =
                        termsubst i (V x) =
                        termsubst i t [33]
                proof
                  let y be num;
                  let s be term;
                  let eev be (num#term)list;
                  x = y
                  ==> (MEM x (MAP FST eev)
                       ==> ALL
                           (\x.
                                (\(s,t). termsubst i s = termsubst i t)
                                ((\(x,t). V x,t) x))
                           eev
                       ==> (termsubst i (ASSOC x eev) = termsubst i t) =
                           termsubst i (V x) =
                           termsubst i t)
                  ==> x = y \/ MEM x (MAP FST eev)
                  ==> termsubst i (V y) = termsubst i s /\
                      ALL
                      (\x.
                           (\(s,t). termsubst i s = termsubst i t)
                           ((\(x,t). V x,t) x))
                      eev
                  ==> (termsubst i (ASSOC x (CONS (y,s) eev)) =
                       termsubst i t) =
                      termsubst i (V x) =
                      termsubst i t [34]
                  proof
                    assume x = y [35];
                    (MEM y (MAP FST eev)
                     ==> ALL
                         (\x.
                              (\(s,t). termsubst i s = termsubst i t)
                              ((\(x,t). V x,t) x))
                         eev
                     ==> (termsubst i (ASSOC y eev) = termsubst i t) =
                         termsubst i (V y) =
                         termsubst i t)
                    ==> termsubst i (V y) = termsubst i s /\
                        ALL
                        (\x.
                             (\(s,t). termsubst i s = termsubst i t)
                             ((\(x,t). V x,t) x))
                        eev
                    ==> (termsubst i s = termsubst i t) =
                        termsubst i (V y) =
                        termsubst i t [36]
                      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),23,22,35;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [ASSOC]),23,22,35,36;
                  ~(x = y)
                  ==> (MEM x (MAP FST eev)
                       ==> ALL
                           (\x.
                                (\(s,t). termsubst i s = termsubst i t)
                                ((\(x,t). V x,t) x))
                           eev
                       ==> (termsubst i (ASSOC x eev) = termsubst i t) =
                           termsubst i (V x) =
                           termsubst i t)
                  ==> x = y \/ MEM x (MAP FST eev)
                  ==> termsubst i (V y) = termsubst i s /\
                      ALL
                      (\x.
                           (\(s,t). termsubst i s = termsubst i t)
                           ((\(x,t). V x,t) x))
                      eev
                  ==> (termsubst i (ASSOC x (CONS (y,s) eev)) =
                       termsubst i t) =
                      termsubst i (V x) =
                      termsubst i t [37]
                  proof
                    assume ~(x = y) [38];
                    (MEM x (MAP FST eev)
                     ==> ALL
                         (\x.
                              (\(s,t). termsubst i s = termsubst i t)
                              ((\(x,t). V x,t) x))
                         eev
                     ==> (termsubst i (ASSOC x eev) = termsubst i t) =
                         termsubst i (V x) =
                         termsubst i t)
                    ==> MEM x (MAP FST eev)
                    ==> termsubst i (V y) = termsubst i s /\
                        ALL
                        (\x.
                             (\(s,t). termsubst i s = termsubst i t)
                             ((\(x,t). V x,t) x))
                        eev
                    ==> (termsubst i (ASSOC x eev) = termsubst i t) =
                        termsubst i (V x) =
                        termsubst i t [39]
                      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),23,22,38;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [ASSOC]),23,22,38,39;
                  (MEM x (MAP FST eev)
                   ==> ALL
                       (\x.
                            (\(s,t). termsubst i s = termsubst i t)
                            ((\(x,t). V x,t) x))
                       eev
                   ==> (termsubst i (ASSOC x eev) = termsubst i t) =
                       termsubst i (V x) =
                       termsubst i t)
                  ==> x = y \/ MEM x (MAP FST eev)
                  ==> termsubst i (V y) = termsubst i s /\
                      ALL
                      (\x.
                           (\(s,t). termsubst i s = termsubst i t)
                           ((\(x,t). V x,t) x))
                      eev
                  ==> (termsubst i (ASSOC x (CONS (y,s) eev)) =
                       termsubst i t) =
                      termsubst i (V x) =
                      termsubst i t [40]
                    by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "x = y:num")),23,22,34,37;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FST; SND; o_DEF]),23,22,40;
                !p1 p2 a1.
                    (MEM x (MAP FST a1)
                     ==> ALL
                         ((\(s,t). termsubst i s = termsubst i t) o
                          (\(x,t). V x,t))
                         a1
                     ==> (termsubst i (ASSOC x a1) = termsubst i t) =
                         termsubst i (V x) =
                         termsubst i t)
                    ==> x = FST (p1,p2) \/ MEM x (MAP FST a1)
                    ==> ((\(s,t). termsubst i s = termsubst i t) o
                         (\(x,t). V x,t))
                        (p1,p2) /\
                        ALL
                        ((\(s,t). termsubst i s = termsubst i t) o
                         (\(x,t). V x,t))
                        a1
                    ==> (termsubst i (ASSOC x (CONS (p1,p2) a1)) =
                         termsubst i t) =
                        termsubst i (V x) =
                        termsubst i t [41]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "y:num"; parse_term "s:term"; parse_term "eev:(num#term)list"]),23,22,33;
                !a0 a1.
                    (MEM x (MAP FST a1)
                     ==> ALL
                         ((\(s,t). termsubst i s = termsubst i t) o
                          (\(x,t). V x,t))
                         a1
                     ==> (termsubst i (ASSOC x a1) = termsubst i t) =
                         termsubst i (V x) =
                         termsubst i t)
                    ==> x = FST a0 \/ MEM x (MAP FST a1)
                    ==> ((\(s,t). termsubst i s = termsubst i t) o
                         (\(x,t). V x,t))
                        a0 /\
                        ALL
                        ((\(s,t). termsubst i s = termsubst i t) o
                         (\(x,t). V x,t))
                        a1
                    ==> (termsubst i (ASSOC x (CONS a0 a1)) =
                         termsubst i t) =
                        termsubst i (V x) =
                        termsubst i t [42]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC I [FORALL_PAIR_THM]),23,22,41;
                (MEM x (MAP FST ([] :(num#term)list))
                 ==> ALL
                     ((\(s,t). termsubst i s = termsubst i t) o
                      (\(x,t). V x,t))
                     ([] :(num#term)list)
                 ==> (termsubst i (ASSOC x ([] :(num#term)list)) =
                      termsubst i t) =
                     termsubst i (V x) =
                     termsubst i t) /\
                (!a0 a1.
                     (MEM x (MAP FST a1)
                      ==> ALL
                          ((\(s,t). termsubst i s = termsubst i t) o
                           (\(x,t). V x,t))
                          a1
                      ==> (termsubst i (ASSOC x a1) = termsubst i t) =
                          termsubst i (V x) =
                          termsubst i t)
                     ==> MEM x (MAP FST (CONS a0 a1))
                     ==> ALL
                         ((\(s,t). termsubst i s = termsubst i t) o
                          (\(x,t). V x,t))
                         (CONS a0 a1)
                     ==> (termsubst i (ASSOC x (CONS a0 a1)) =
                          termsubst i t) =
                         termsubst i (V x) =
                         termsubst i t) [43]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MEM; ALL; MAP]),23,22,42;
                !env.
                    MEM x (MAP FST env)
                    ==> ALL
                        ((\(s,t). termsubst i s = termsubst i t) o
                         (\(x,t). V x,t))
                        env
                    ==> (termsubst i (ASSOC x env) = termsubst i t) =
                        termsubst i (V x) =
                        termsubst i t [44]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC list_INDUCT),23,22,43;
                MEM x (MAP FST env)
                ==> ALL
                    ((\(s,t). termsubst i s = termsubst i t) o
                     (\(x,t). V x,t))
                    env
                ==> (termsubst i (ASSOC x env) = termsubst i t) =
                    termsubst i (V x) =
                    termsubst i t [45]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC
  ((parse_term "env:(num#term)list"), (parse_term "env:(num#term)list"))),23,22,44;
                ALL
                ((\(s,t). termsubst i s = termsubst i t) o
                 (\(x,t). V x,t))
                env
                ==> (termsubst i (ASSOC x env) = termsubst i t) =
                    termsubst i (V x) =
                    termsubst i t [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "MEM x (MAP FST (env:(num#term)list))")),23,22,26,45;
                (ALL
                 ((\(s,t). termsubst i s = termsubst i t) o
                  (\(x,t). V x,t))
                 env /\
                 termsubst i (ASSOC x env) = termsubst i t /\
                 ALL (\(s,t). termsubst i s = termsubst i t) oth) =
                (ALL
                 ((\(s,t). termsubst i s = termsubst i t) o
                  (\(x,t). V x,t))
                 env /\
                 termsubst i (V x) = termsubst i t /\
                 ALL (\(s,t). termsubst i s = termsubst i t) oth) [47]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term "(a ==> (b <=> b')) ==> (a /\\ b /\\ c <=> a /\\ b' /\\ c)"))),23,22,26,46;
                (ALL (\(s,t). termsubst i s = termsubst i t)
                 (MAP (\(x,t). V x,t) env) /\
                 termsubst i (ASSOC x env) = termsubst i t /\
                 ALL (\(s,t). termsubst i s = termsubst i t) oth) =
                (ALL (\(s,t). termsubst i s = termsubst i t)
                 (MAP (\(x,t). V x,t) env) /\
                 termsubst i (V x) = termsubst i t /\
                 ALL (\(s,t). termsubst i s = termsubst i t) oth) [48]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),23,22,26,47;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [unifies; ALL; ALL_APPEND]),23,22,26,48;
              (unify (env,CONS (ASSOC x env,t) oth) = NONE
               ==> (!i.
                        ~unifies i
                         (APPEND (MAP (\(x,t). V x,t) env)
                         (CONS (ASSOC x env,t) oth)))) /\
              (!ans.
                   unify (env,CONS (ASSOC x env,t) oth) = SOME ans
                   ==> LOOPFREE ans /\
                       CONFLICTFREE ans /\
                       (!i.
                            unifies i
                            (APPEND (MAP (\(x,t). V x,t) env)
                            (CONS (ASSOC x env,t) oth)) =
                            unifies i (MAP (\(x,t). V x,t) ans)))
              ==> (unify (env,CONS (ASSOC x env,t) oth) = NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (V x,t) oth)))) /\
                  (!ans.
                       unify (env,CONS (ASSOC x env,t) oth) = SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (V x,t) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [49] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!i. unifies i\n              (APPEND (MAP (\\(x,t). V x,t) env) (CONS (ASSOC x env,t) oth)) =\n            unifies i\n              (APPEND (MAP (\\(x,t). V x,t) env) (CONS (V x,t) oth))")
  (fun th -> REWRITE_TAC [th])),23,22,26,32;
              (CALLORDER (env,CONS (ASSOC x env,t) oth)
               (env,CONS (V x,t) oth)
               ==> (unify (env,CONS (ASSOC x env,t) oth) = NONE
                    ==> (!i.
                             ~unifies i
                              (APPEND (MAP (\(x,t). V x,t) env)
                              (CONS (ASSOC x env,t) oth)))) /\
                   (!ans.
                        unify (env,CONS (ASSOC x env,t) oth) = SOME ans
                        ==> LOOPFREE ans /\
                            CONFLICTFREE ans /\
                            (!i.
                                 unifies i
                                 (APPEND (MAP (\(x,t). V x,t) env)
                                 (CONS (ASSOC x env,t) oth)) =
                                 unifies i (MAP (\(x,t). V x,t) ans))))
              ==> (unify (env,CONS (ASSOC x env,t) oth) = NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (V x,t) oth)))) /\
                  (!ans.
                       unify (env,CONS (ASSOC x env,t) oth) = SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (V x,t) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),23,22,26,31,49;
              (CALLORDER (env,CONS (ASSOC x env,t) oth)
               (env,CONS (V x,t) oth)
               ==> LOOPFREE env /\ CONFLICTFREE env
               ==> (unify (env,CONS (ASSOC x env,t) oth) = NONE
                    ==> (!i.
                             ~unifies i
                              (APPEND (MAP (\(x,t). V x,t) env)
                              (CONS (ASSOC x env,t) oth)))) /\
                   (!ans.
                        unify (env,CONS (ASSOC x env,t) oth) = SOME ans
                        ==> LOOPFREE ans /\
                            CONFLICTFREE ans /\
                            (!i.
                                 unifies i
                                 (APPEND (MAP (\(x,t). V x,t) env)
                                 (CONS (ASSOC x env,t) oth)) =
                                 unifies i (MAP (\(x,t). V x,t) ans))))
              ==> (unify (env,CONS (ASSOC x env,t) oth) = NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (V x,t) oth)))) /\
                  (!ans.
                       unify (env,CONS (ASSOC x env,t) oth) = SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (V x,t) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),23,22,26,50;
              (unify (env,CONS (ASSOC x env,t) oth) = NONE
               ==> (!i.
                        ~unifies i
                         (APPEND (MAP (\(x,t). V x,t) env)
                         (CONS (V x,t) oth)))) /\
              (!ans.
                   unify (env,CONS (ASSOC x env,t) oth) = SOME ans
                   ==> LOOPFREE ans /\
                       CONFLICTFREE ans /\
                       (!i.
                            unifies i
                            (APPEND (MAP (\(x,t). V x,t) env)
                            (CONS (V x,t) oth)) =
                            unifies i (MAP (\(x,t). V x,t) ans))) [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "env:(num#term)list";
        parse_term "CONS (ASSOC (x:num) env,t) (oth:(term#term)list)"]))),24,23,22,26,51;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),24,23,22,26,52;
            ~MEM x (MAP FST env)
            ==> ((if MEM x (MAP FST env)
                  then unify (env,CONS (ASSOC x env,t) oth)
                  else if istriv env x t = Exception
                       then NONE
                       else if istriv env x t = TT
                            then unify (env,oth)
                            else unify (CONS (x,t) env,oth)) =
                 NONE
                 ==> (!i.
                          ~unifies i
                           (APPEND (MAP (\(x,t). V x,t) env)
                           (CONS (V x,t) oth)))) /\
                (!ans.
                     (if MEM x (MAP FST env)
                      then unify (env,CONS (ASSOC x env,t) oth)
                      else if istriv env x t = Exception
                           then NONE
                           else if istriv env x t = TT
                                then unify (env,oth)
                                else unify (CONS (x,t) env,oth)) =
                     SOME ans
                     ==> LOOPFREE ans /\
                         CONFLICTFREE ans /\
                         (!i.
                              unifies i
                              (APPEND (MAP (\(x,t). V x,t) env)
                              (CONS (V x,t) oth)) =
                              unifies i (MAP (\(x,t). V x,t) ans))) [53]
            proof
              assume ~MEM x (MAP FST env) [54];
              istriv env x t = Exception
              ==> ((if istriv env x t = Exception
                    then NONE
                    else if istriv env x t = TT
                         then unify (env,oth)
                         else unify (CONS (x,t) env,oth)) =
                   NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (V x,t) oth)))) /\
                  (!ans.
                       (if istriv env x t = Exception
                        then NONE
                        else if istriv env x t = TT
                             then unify (env,oth)
                             else unify (CONS (x,t) env,oth)) =
                       SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (V x,t) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [55]
              proof
                assume istriv env x t = Exception [56];
                !i.
                    ~(termsubst i (V x) = termsubst i t /\
                      ALL (\(s,t). termsubst i s = termsubst i t)
                      (MAP (\(x,t). V x,t) env))
                    ==> ~(ALL (\(s,t). termsubst i s = termsubst i t)
                          (MAP (\(x,t). V x,t) env) /\
                          termsubst i (V x) = termsubst i t /\
                          ALL (\(s,t). termsubst i s = termsubst i t)
                          oth) [57]
                proof
                  let i be num->term;
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC TAUT),24,23,22,54,56;
                (!i.
                     ~(termsubst i (V x) = termsubst i t /\
                       ALL (\(s,t). termsubst i s = termsubst i t)
                       (MAP (\(x,t). V x,t) env)))
                ==> (!i.
                         ~(ALL (\(s,t). termsubst i s = termsubst i t)
                           (MAP (\(x,t). V x,t) env) /\
                           termsubst i (V x) = termsubst i t /\
                           ALL (\(s,t). termsubst i s = termsubst i t)
                           oth)) [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),24,23,22,54,56,57;
                (!i.
                     ~unifies i
                      (CONS (V x,t) (MAP (\(x,t). V x,t) env)))
                ==> (!i.
                         ~unifies i
                          (APPEND (MAP (\(x,t). V x,t) env)
                          (CONS (V x,t) oth))) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [unifies; ALL_APPEND; ALL]),24,23,22,54,56,58;
                (LOOPFREE env /\
                 CONFLICTFREE env /\
                 istriv env x t = Exception
                 ==> (!i.
                          ~unifies i
                           (CONS (V x,t) (MAP (\(x,t). V x,t) env))))
                ==> (!i.
                         ~unifies i
                          (APPEND (MAP (\(x,t). V x,t) env)
                          (CONS (V x,t) oth))) [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),24,23,22,54,56,59;
                !i.
                    ~unifies i
                     (APPEND (MAP (\(x,t). V x,t) env)
                     (CONS (V x,t) oth)) [61] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "env:(num#term)list";
     parse_term "x:num";
     parse_term "t:term"] BADLOOP_UNUNIFIABLE)),24,23,22,54,56,60;
                (!i.
                     ~unifies i
                      (APPEND (MAP (\(x,t). V x,t) env)
                      (CONS (V x,t) oth))) /\
                (!ans.
                     NONE = SOME ans
                     ==> LOOPFREE ans /\
                         CONFLICTFREE ans /\
                         (!i.
                              unifies i
                              (APPEND (MAP (\(x,t). V x,t) env)
                              (CONS (V x,t) oth)) =
                              unifies i (MAP (\(x,t). V x,t) ans))) [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [OPTION_DISTINCT]),24,23,22,54,56,61;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),24,23,22,54,56,62;
              ~(istriv env x t = Exception)
              ==> ((if istriv env x t = Exception
                    then NONE
                    else if istriv env x t = TT
                         then unify (env,oth)
                         else unify (CONS (x,t) env,oth)) =
                   NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (V x,t) oth)))) /\
                  (!ans.
                       (if istriv env x t = Exception
                        then NONE
                        else if istriv env x t = TT
                             then unify (env,oth)
                             else unify (CONS (x,t) env,oth)) =
                       SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (V x,t) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [63]
              proof
                assume ~(istriv env x t = Exception) [64];
                istriv env x t = TT
                ==> ((if istriv env x t = TT
                      then unify (env,oth)
                      else unify (CONS (x,t) env,oth)) =
                     NONE
                     ==> (!i.
                              ~unifies i
                               (APPEND (MAP (\(x,t). V x,t) env)
                               (CONS (V x,t) oth)))) /\
                    (!ans.
                         (if istriv env x t = TT
                          then unify (env,oth)
                          else unify (CONS (x,t) env,oth)) =
                         SOME ans
                         ==> LOOPFREE ans /\
                             CONFLICTFREE ans /\
                             (!i.
                                  unifies i
                                  (APPEND (MAP (\(x,t). V x,t) env)
                                  (CONS (V x,t) oth)) =
                                  unifies i (MAP (\(x,t). V x,t) ans))) [65]
                proof
                  assume istriv env x t = TT [66];
                  ?x' t' oth'.
                      CONS (V x,t) oth = CONS (V x',t') oth' /\
                      (MEM x' (MAP FST env) /\
                       oth = CONS (ASSOC x' env,t') oth' \/
                       ~MEM x' (MAP FST env) /\
                       istriv env x' t' = TT /\
                       oth = oth') [67]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),23,22,54,64,66;
                  (?x' t' oth'.
                       CONS (V x,t) oth = CONS (V x',t') oth' /\
                       (MEM x' (MAP FST env) /\
                        oth = CONS (ASSOC x' env,t') oth' \/
                        ~MEM x' (MAP FST env) /\
                        istriv env x' t' = TT /\
                        oth = oth')) \/
                  (?x' f args oth'.
                       CONS (V x,t) oth = CONS (Fn f args,V x') oth' /\
                       oth = CONS (V x',Fn f args) oth') [68]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ1_TAC),23,22,54,64,66,67;
                  (?f args1 args2 oth'.
                       LENGTH args1 = LENGTH args2 /\
                       CONS (V x,t) oth =
                       CONS (Fn f args1,Fn f args2) oth' /\
                       oth = APPEND (ZIP args1 args2) oth') \/
                  (?x' t' oth'.
                       CONS (V x,t) oth = CONS (V x',t') oth' /\
                       (MEM x' (MAP FST env) /\
                        oth = CONS (ASSOC x' env,t') oth' \/
                        ~MEM x' (MAP FST env) /\
                        istriv env x' t' = TT /\
                        oth = oth')) \/
                  (?x' f args oth'.
                       CONS (V x,t) oth = CONS (Fn f args,V x') oth' /\
                       oth = CONS (V x',Fn f args) oth') [69]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ2_TAC),23,22,54,64,66,68;
                  MEASURE MLEFT (env,oth) (env,CONS (V x,t) oth) \/
                  (?f args1 args2 oth'.
                       LENGTH args1 = LENGTH args2 /\
                       CONS (V x,t) oth =
                       CONS (Fn f args1,Fn f args2) oth' /\
                       oth = APPEND (ZIP args1 args2) oth') \/
                  (?x' t' oth'.
                       CONS (V x,t) oth = CONS (V x',t') oth' /\
                       (MEM x' (MAP FST env) /\
                        oth = CONS (ASSOC x' env,t') oth' \/
                        ~MEM x' (MAP FST env) /\
                        istriv env x' t' = TT /\
                        oth = oth')) \/
                  (?x' f args oth'.
                       CONS (V x,t) oth = CONS (Fn f args,V x') oth' /\
                       oth = CONS (V x',Fn f args) oth') [70]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ2_TAC),23,22,54,64,66,69;
                  CALLORDER (env,oth) (env,CONS (V x,t) oth) [71]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CALLORDER; CRIGHT]),23,22,54,64,66,70;
                  !i.
                      (termsubst i (V x) = termsubst i t /\
                       ALL (\(s,t). termsubst i s = termsubst i t)
                       (MAP (\(x,t). V x,t) env)) =
                      ALL (\(s,t). termsubst i s = termsubst i t)
                      (MAP (\(x,t). V x,t) env)
                      ==> (ALL (\(s,t). termsubst i s = termsubst i t)
                           (MAP (\(x,t). V x,t) env) /\
                           termsubst i (V x) = termsubst i t /\
                           ALL (\(s,t). termsubst i s = termsubst i t)
                           oth) =
                          (ALL (\(s,t). termsubst i s = termsubst i t)
                           (MAP (\(x,t). V x,t) env) /\
                           ALL (\(s,t). termsubst i s = termsubst i t)
                           oth) [72]
                  proof
                    let i be num->term;
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC TAUT),23,22,54,64,66;
                  (!i.
                       (termsubst i (V x) = termsubst i t /\
                        ALL (\(s,t). termsubst i s = termsubst i t)
                        (MAP (\(x,t). V x,t) env)) =
                       ALL (\(s,t). termsubst i s = termsubst i t)
                       (MAP (\(x,t). V x,t) env))
                  ==> (!i.
                           (ALL (\(s,t). termsubst i s = termsubst i t)
                            (MAP (\(x,t). V x,t) env) /\
                            termsubst i (V x) = termsubst i t /\
                            ALL (\(s,t). termsubst i s = termsubst i t)
                            oth) =
                           (ALL (\(s,t). termsubst i s = termsubst i t)
                            (MAP (\(x,t). V x,t) env) /\
                            ALL (\(s,t). termsubst i s = termsubst i t)
                            oth)) [73]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),23,22,54,64,66,72;
                  (!i.
                       unifies i
                       (CONS (V x,t) (MAP (\(x,t). V x,t) env)) =
                       unifies i (MAP (\(x,t). V x,t) env))
                  ==> (!i.
                           unifies i
                           (APPEND (MAP (\(x,t). V x,t) env)
                           (CONS (V x,t) oth)) =
                           unifies i
                           (APPEND (MAP (\(x,t). V x,t) env) oth)) [74]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [unifies; ALL_APPEND; ALL]),23,22,54,64,66,73;
                  (LOOPFREE env /\
                   CONFLICTFREE env /\
                   istriv env x t = TT
                   ==> (!i.
                            unifies i
                            (CONS (V x,t) (MAP (\(x,t). V x,t) env)) =
                            unifies i (MAP (\(x,t). V x,t) env)))
                  ==> (!i.
                           unifies i
                           (APPEND (MAP (\(x,t). V x,t) env)
                           (CONS (V x,t) oth)) =
                           unifies i
                           (APPEND (MAP (\(x,t). V x,t) env) oth)) [75]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),23,22,54,64,66,74;
                  !i.
                      unifies i
                      (APPEND (MAP (\(x,t). V x,t) env)
                      (CONS (V x,t) oth)) =
                      unifies i (APPEND (MAP (\(x,t). V x,t) env) oth) [76] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "env:(num#term)list";
     parse_term "x:num";
     parse_term "t:term"] GOODLOOP_UNIFIABLE)),23,22,54,64,66,75;
                  (unify (env,oth) = NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env) oth))) /\
                  (!ans.
                       unify (env,oth) = SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env) oth) =
                                unifies i (MAP (\(x,t). V x,t) ans)))
                  ==> (unify (env,oth) = NONE
                       ==> (!i.
                                ~unifies i
                                 (APPEND (MAP (\(x,t). V x,t) env)
                                 (CONS (V x,t) oth)))) /\
                      (!ans.
                           unify (env,oth) = SOME ans
                           ==> LOOPFREE ans /\
                               CONFLICTFREE ans /\
                               (!i.
                                    unifies i
                                    (APPEND (MAP (\(x,t). V x,t) env)
                                    (CONS (V x,t) oth)) =
                                    unifies i (MAP (\(x,t). V x,t) ans))) [77] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!i. unifies i\n              (APPEND (MAP (\\(x,t). V x,t) env) (CONS (V x,t) oth)) =\n            unifies i\n              (APPEND (MAP (\\(x,t). V x,t) env) oth)")
  (fun th -> REWRITE_TAC [th])),23,22,54,64,66,76;
                  (CALLORDER (env,oth) (env,CONS (V x,t) oth)
                   ==> (unify (env,oth) = NONE
                        ==> (!i.
                                 ~unifies i
                                  (APPEND (MAP (\(x,t). V x,t) env)
                                  oth))) /\
                       (!ans.
                            unify (env,oth) = SOME ans
                            ==> LOOPFREE ans /\
                                CONFLICTFREE ans /\
                                (!i.
                                     unifies i
                                     (APPEND (MAP (\(x,t). V x,t) env)
                                     oth) =
                                     unifies i
                                     (MAP (\(x,t). V x,t) ans))))
                  ==> (unify (env,oth) = NONE
                       ==> (!i.
                                ~unifies i
                                 (APPEND (MAP (\(x,t). V x,t) env)
                                 (CONS (V x,t) oth)))) /\
                      (!ans.
                           unify (env,oth) = SOME ans
                           ==> LOOPFREE ans /\
                               CONFLICTFREE ans /\
                               (!i.
                                    unifies i
                                    (APPEND (MAP (\(x,t). V x,t) env)
                                    (CONS (V x,t) oth)) =
                                    unifies i (MAP (\(x,t). V x,t) ans))) [78]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),23,22,54,64,66,71,77;
                  (CALLORDER (env,oth) (env,CONS (V x,t) oth)
                   ==> LOOPFREE env /\ CONFLICTFREE env
                   ==> (unify (env,oth) = NONE
                        ==> (!i.
                                 ~unifies i
                                  (APPEND (MAP (\(x,t). V x,t) env)
                                  oth))) /\
                       (!ans.
                            unify (env,oth) = SOME ans
                            ==> LOOPFREE ans /\
                                CONFLICTFREE ans /\
                                (!i.
                                     unifies i
                                     (APPEND (MAP (\(x,t). V x,t) env)
                                     oth) =
                                     unifies i
                                     (MAP (\(x,t). V x,t) ans))))
                  ==> (unify (env,oth) = NONE
                       ==> (!i.
                                ~unifies i
                                 (APPEND (MAP (\(x,t). V x,t) env)
                                 (CONS (V x,t) oth)))) /\
                      (!ans.
                           unify (env,oth) = SOME ans
                           ==> LOOPFREE ans /\
                               CONFLICTFREE ans /\
                               (!i.
                                    unifies i
                                    (APPEND (MAP (\(x,t). V x,t) env)
                                    (CONS (V x,t) oth)) =
                                    unifies i (MAP (\(x,t). V x,t) ans))) [79]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),23,22,54,64,66,78;
                  (unify (env,oth) = NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (V x,t) oth)))) /\
                  (!ans.
                       unify (env,oth) = SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (V x,t) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [80]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "env:(num#term)list"; parse_term "oth:(term#term)list"]))),24,23,22,54,64,66,79;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),24,23,22,54,64,66,80;
                ~(istriv env x t = TT)
                ==> ((if istriv env x t = TT
                      then unify (env,oth)
                      else unify (CONS (x,t) env,oth)) =
                     NONE
                     ==> (!i.
                              ~unifies i
                               (APPEND (MAP (\(x,t). V x,t) env)
                               (CONS (V x,t) oth)))) /\
                    (!ans.
                         (if istriv env x t = TT
                          then unify (env,oth)
                          else unify (CONS (x,t) env,oth)) =
                         SOME ans
                         ==> LOOPFREE ans /\
                             CONFLICTFREE ans /\
                             (!i.
                                  unifies i
                                  (APPEND (MAP (\(x,t). V x,t) env)
                                  (CONS (V x,t) oth)) =
                                  unifies i (MAP (\(x,t). V x,t) ans))) [81]
                proof
                  assume ~(istriv env x t = TT) [82];
                  {x} UNION LIST_UNION (MAP FVT (MAP (V o FST) env)) =
                  x INSERT LIST_UNION (MAP FVT (MAP (V o FST) env)) [83]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),23,22,54,64,82;
                  FVT
                  (Fn 0 (CONS ((V o FST) (x,t)) (MAP (V o FST) env))) =
                  x INSERT FVT (Fn 0 (MAP (V o FST) env)) [84]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVT; MAP; LIST_UNION; o_THM; FST]),23,22,54,64,82,83;
                  {x} UNION LIST_UNION (MAP FVT (MAP FST oth)) =
                  x INSERT LIST_UNION (MAP FVT (MAP FST oth)) [85]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),23,22,54,64,82;
                  FVT (Fn 0 (CONS (V x) (MAP FST oth))) =
                  x INSERT FVT (Fn 0 (MAP FST oth)) [86]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FVT; MAP; LIST_UNION; o_THM; FST]),23,22,54,64,82,85;
                  FVT (Fn 0 (CONS t (MAP SND env))) =
                  FVT t UNION FVT (Fn 0 (MAP SND env)) [87]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [FVT; MAP; LIST_UNION; o_THM; FST]),23,22,54,64,82;
                  FVT (Fn 0 (CONS t (MAP SND oth))) =
                  FVT t UNION FVT (Fn 0 (MAP SND oth)) [88]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [FVT; MAP; LIST_UNION; o_THM; FST]),23,22,54,64,82;
                  FVT (Fn 0 (MAP FST oth)) UNION
                  FVT (Fn 0 (MAP SND oth)) UNION
                  (FVT t UNION FVT (Fn 0 (MAP SND env))) UNION
                  x INSERT FVT (Fn 0 (MAP (V o FST) env)) =
                  x INSERT FVT (Fn 0 (MAP FST oth)) UNION
                  (FVT t UNION FVT (Fn 0 (MAP SND oth))) UNION
                  FVT (Fn 0 (MAP SND env)) UNION
                  FVT (Fn 0 (MAP (V o FST) env)) [89]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [EXTENSION; IN_UNION; DISJ_ACI; IN_INSERT]),23,22,54,64,82;
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   (FVT t UNION FVT (Fn 0 (MAP SND env))) UNION
                   x INSERT FVT (Fn 0 (MAP (V o FST) env))) =
                  CARD
                  (x INSERT FVT (Fn 0 (MAP FST oth)) UNION
                   (FVT t UNION FVT (Fn 0 (MAP SND oth))) UNION
                   FVT (Fn 0 (MAP SND env)) UNION
                   FVT (Fn 0 (MAP (V o FST) env))) [90]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),23,22,54,64,82,89;
                  x IN FVT (Fn 0 (MAP (V o FST) env))
                  ==> CARD (FVT (Fn 0 (MAP (V o FST) env))) =
                      CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1 [91]
                  proof
                    assume x IN FVT (Fn 0 (MAP (V o FST) env)) [92];
                    x IN
                    LIST_UNION
                    (MAP FVT (MAP (V o FST) ([] :(num#term)list)))
                    ==> MEM x (MAP FST ([] :(num#term)list)) [93]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [LIST_UNION; MEM; MAP; NOT_IN_EMPTY]),23,22,64,82;
                    !h t'.
                        (x IN
                         LIST_UNION
                         (MAP FVT
                         ((MAP :(num#term->term)->(num#term)list->(term)list)
                          (V o FST)
                         t'))
                         ==> MEM x (MAP FST t'))
                        ==> x IN
                            LIST_UNION
                            (MAP FVT
                            ((MAP :(num#term->term)->(num#term)list->(term)list)
                             (V o FST)
                            (CONS h t')))
                        ==> MEM x (MAP FST (CONS h t')) [94]
                    proof
                      let h be num#term;
                      let t' be (num#term)list;
                      assume x IN
                             LIST_UNION (MAP FVT (MAP (V o FST) t'))
                             ==> MEM x (MAP FST t') [95];
                      x = FST h ==> x = FST h \/ MEM x (MAP FST t') [96]
                      proof
                        assume x = FST h [97];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),23,22,64,82,95,97;
                      x IN LIST_UNION (MAP FVT (MAP (V o FST) t'))
                      ==> x = FST h \/ MEM x (MAP FST t') [98]
                      proof
                        assume x IN
                               LIST_UNION (MAP FVT (MAP (V o FST) t')) [99];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),23,22,64,82,95,99;
                      x = FST h \/
                      x IN LIST_UNION (MAP FVT (MAP (V o FST) t'))
                      ==> x = FST h \/ MEM x (MAP FST t') [100]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (STRIP_TAC),23,22,64,82,95,96,98;
                      x IN
                      FVT ((V o FST) h) UNION
                      LIST_UNION (MAP FVT (MAP (V o FST) t'))
                      ==> x = FST h \/ MEM x (MAP FST t') [101]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; FVT; IN_UNION; IN_INSERT; NOT_IN_EMPTY]),23,22,64,82,95,100;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIST_UNION; MEM; MAP; NOT_IN_EMPTY]),23,22,64,82,95,101;
                    !env.
                        x IN
                        LIST_UNION
                        (MAP FVT
                        ((MAP :(num#term->term)->(num#term)list->(term)list)
                         (V o FST)
                        env))
                        ==> MEM x (MAP FST env) [102]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),23,22,64,82,93,94;
                    !env.
                        x IN
                        FVT
                        (Fn 0
                        ((MAP :(num#term->term)->(num#term)list->(term)list)
                         (V o FST)
                        env))
                        ==> MEM x (MAP FST env) [103]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FVT]),23,22,64,82,102;
                    x IN FVT (Fn 0 (MAP (V o FST) env))
                    ==> MEM x (MAP FST env) [104]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "env:(num#term)list"), (parse_term "env:(num#term)list"))),23,22,64,82,103;
                    ~MEM x (MAP FST env)
                    ==> x IN FVT (Fn 0 (MAP (V o FST) env))
                    ==> CARD (FVT (Fn 0 (MAP (V o FST) env))) =
                        CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1 [105]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> a) ==> ~a ==> b ==> c"))),23,22,64,82,104;
                    x IN FVT (Fn 0 (MAP (V o FST) env))
                    ==> CARD (FVT (Fn 0 (MAP (V o FST) env))) =
                        CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1 [106]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~MEM x (MAP FST (env:(num#term)list))")),23,22,54,64,82,105;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "x IN FVT (Fn 0 (MAP (V o FST) (env:(num#term)list)))")),23,22,54,64,82,92,106;
                  ~(x IN FVT (Fn 0 (MAP (V o FST) env)))
                  ==> CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1 =
                      CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1 [107]
                  proof
                    assume ~(x IN FVT (Fn 0 (MAP (V o FST) env))) [108];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC []),23,22,54,64,82,108;
                  (if x IN FVT (Fn 0 (MAP (V o FST) env))
                   then CARD (FVT (Fn 0 (MAP (V o FST) env)))
                   else CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1) =
                  CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1 [109]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),23,22,54,64,82,91,107;
                  CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env))) =
                  CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1 [110]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [CARD_CLAUSES; FVT_FINITE; ADD1]),23,22,54,64,82,109;
                  !x'.
                      x' = x
                      ==> x' IN FVT (Fn 0 (MAP FST oth)) \/
                          x' IN FVT (Fn 0 (MAP SND oth)) \/
                          (x' IN FVT t \/
                           x' IN FVT (Fn 0 (MAP SND env))) \/
                          x' = x \/
                          x' IN FVT (Fn 0 (MAP (V o FST) env)) [111]
                  proof
                    let x' be num;
                    assume x' = x [112];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),23,22,54,64,82,112;
                  !x'.
                      x' IN FVT (Fn 0 (MAP (V o FST) env))
                      ==> x' IN FVT (Fn 0 (MAP FST oth)) \/
                          x' IN FVT (Fn 0 (MAP SND oth)) \/
                          (x' IN FVT t \/
                           x' IN FVT (Fn 0 (MAP SND env))) \/
                          x' = x \/
                          x' IN FVT (Fn 0 (MAP (V o FST) env)) [113]
                  proof
                    let x' be num;
                    assume x' IN FVT (Fn 0 (MAP (V o FST) env)) [114];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),23,22,54,64,82,114;
                  !x'.
                      x' = x \/ x' IN FVT (Fn 0 (MAP (V o FST) env))
                      ==> x' IN FVT (Fn 0 (MAP FST oth)) \/
                          x' IN FVT (Fn 0 (MAP SND oth)) \/
                          (x' IN FVT t \/
                           x' IN FVT (Fn 0 (MAP SND env))) \/
                          x' = x \/
                          x' IN FVT (Fn 0 (MAP (V o FST) env)) [115]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),23,22,54,64,82,111,113;
                  x INSERT FVT (Fn 0 (MAP (V o FST) env)) SUBSET
                  FVT (Fn 0 (MAP FST oth)) UNION
                  FVT (Fn 0 (MAP SND oth)) UNION
                  (FVT t UNION FVT (Fn 0 (MAP SND env))) UNION
                  x INSERT FVT (Fn 0 (MAP (V o FST) env)) [116]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNION; IN_INSERT]),23,22,54,64,82,115;
                  x INSERT FVT (Fn 0 (MAP (V o FST) env)) SUBSET
                  FVT (Fn 0 (MAP FST oth)) UNION
                  FVT (Fn 0 (MAP SND oth)) UNION
                  (FVT t UNION FVT (Fn 0 (MAP SND env))) UNION
                  x INSERT FVT (Fn 0 (MAP (V o FST) env)) /\
                  FINITE
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   (FVT t UNION FVT (Fn 0 (MAP SND env))) UNION
                   x INSERT FVT (Fn 0 (MAP (V o FST) env))) [117]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_UNION; FVT_FINITE; FINITE_INSERT]),23,22,54,64,82,116;
                  CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env))) <=
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   (FVT t UNION FVT (Fn 0 (MAP SND env))) UNION
                   x INSERT FVT (Fn 0 (MAP (V o FST) env))) [118]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),23,22,54,64,82,117;
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   (FVT t UNION FVT (Fn 0 (MAP SND env))) UNION
                   x INSERT FVT (Fn 0 (MAP (V o FST) env))) =
                  CARD
                  (x INSERT FVT (Fn 0 (MAP FST oth)) UNION
                   (FVT t UNION FVT (Fn 0 (MAP SND oth))) UNION
                   FVT (Fn 0 (MAP SND env)) UNION
                   FVT (Fn 0 (MAP (V o FST) env))) /\
                  CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env))) =
                  CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1 /\
                  CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env))) <=
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   (FVT t UNION FVT (Fn 0 (MAP SND env))) UNION
                   x INSERT FVT (Fn 0 (MAP (V o FST) env))) [119]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),23,22,54,64,82,90,110,118;
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   (FVT t UNION FVT (Fn 0 (MAP SND env))) UNION
                   x INSERT FVT (Fn 0 (MAP (V o FST) env))) =
                  CARD
                  (x INSERT FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (CONS t (MAP SND oth))) UNION
                   FVT (Fn 0 (MAP SND env)) UNION
                   FVT (Fn 0 (MAP (V o FST) env))) /\
                  CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env))) =
                  CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1 /\
                  CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env))) <=
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   (FVT t UNION FVT (Fn 0 (MAP SND env))) UNION
                   x INSERT FVT (Fn 0 (MAP (V o FST) env))) [120] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FVT(Fn 0 (CONS t (MAP SND oth))) =\n        FVT(t) UNION FVT(Fn 0 (MAP SND (oth:(term#term)list)))")
  SUBST1_TAC),23,22,54,64,82,88,119;
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   FVT (Fn 0 (CONS t (MAP SND env))) UNION
                   x INSERT FVT (Fn 0 (MAP (V o FST) env))) =
                  CARD
                  (x INSERT FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (CONS t (MAP SND oth))) UNION
                   FVT (Fn 0 (MAP SND env)) UNION
                   FVT (Fn 0 (MAP (V o FST) env))) /\
                  CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env))) =
                  CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1 /\
                  CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env))) <=
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   FVT (Fn 0 (CONS t (MAP SND env))) UNION
                   x INSERT FVT (Fn 0 (MAP (V o FST) env))) [121] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FVT(Fn 0 (CONS t (MAP SND env))) =\n        FVT(t) UNION FVT(Fn 0 (MAP SND (env:(num#term)list)))")
  SUBST1_TAC),23,22,54,64,82,87,120;
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   FVT (Fn 0 (CONS t (MAP SND env))) UNION
                   x INSERT FVT (Fn 0 (MAP (V o FST) env))) =
                  CARD
                  (FVT (Fn 0 (CONS (V x) (MAP FST oth))) UNION
                   FVT (Fn 0 (CONS t (MAP SND oth))) UNION
                   FVT (Fn 0 (MAP SND env)) UNION
                   FVT (Fn 0 (MAP (V o FST) env))) /\
                  CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env))) =
                  CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1 /\
                  CARD (x INSERT FVT (Fn 0 (MAP (V o FST) env))) <=
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   FVT (Fn 0 (CONS t (MAP SND env))) UNION
                   x INSERT FVT (Fn 0 (MAP (V o FST) env))) [122] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FVT(Fn 0 (CONS (V x) (MAP FST (oth:(term#term)list)))) =\n        x INSERT FVT(Fn 0 (MAP FST oth))")
  SUBST1_TAC),23,22,54,64,82,86,121;
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   FVT (Fn 0 (CONS t (MAP SND env))) UNION
                   FVT
                   (Fn 0 (CONS ((V o FST) (x,t)) (MAP (V o FST) env)))) =
                  CARD
                  (FVT (Fn 0 (CONS (V x) (MAP FST oth))) UNION
                   FVT (Fn 0 (CONS t (MAP SND oth))) UNION
                   FVT (Fn 0 (MAP SND env)) UNION
                   FVT (Fn 0 (MAP (V o FST) env))) /\
                  CARD
                  (FVT
                  (Fn 0 (CONS ((V o FST) (x,t)) (MAP (V o FST) env)))) =
                  CARD (FVT (Fn 0 (MAP (V o FST) env))) + 1 /\
                  CARD
                  (FVT
                  (Fn 0 (CONS ((V o FST) (x,t)) (MAP (V o FST) env)))) <=
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   FVT (Fn 0 (CONS t (MAP SND env))) UNION
                   FVT
                   (Fn 0 (CONS ((V o FST) (x,t)) (MAP (V o FST) env)))) [123] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FVT(Fn 0 (CONS ((V o FST) (x,t:term)) (MAP (V o FST) env))) =\n        x INSERT FVT(Fn 0 (MAP (V o FST) (env:(num#term)list)))")
  SUBST1_TAC),23,22,54,64,82,84,122;
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   FVT (Fn 0 (CONS t (MAP SND env))) UNION
                   FVT
                   (Fn 0 (CONS ((V o FST) (x,t)) (MAP (V o FST) env)))) -
                  CARD
                  (FVT
                  (Fn 0 (CONS ((V o FST) (x,t)) (MAP (V o FST) env)))) <
                  CARD
                  (FVT (Fn 0 (CONS (V x) (MAP FST oth))) UNION
                   FVT (Fn 0 (CONS t (MAP SND oth))) UNION
                   FVT (Fn 0 (MAP SND env)) UNION
                   FVT (Fn 0 (MAP (V o FST) env))) -
                  CARD (FVT (Fn 0 (MAP (V o FST) env))) [124]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term "(a' = a) /\\ (b' = b + 1) /\\ b' <= a' ==> a' - b' < a - b"))),23,22,54,64,82,123;
                  CARD
                  (FVT (Fn 0 (MAP FST oth)) UNION
                   FVT (Fn 0 (MAP SND oth)) UNION
                   FVT (Fn 0 (MAP SND (CONS (x,t) env))) UNION
                   FVT (Fn 0 (MAP (V o FST) (CONS (x,t) env)))) -
                  CARD (FVT (Fn 0 (MAP (V o FST) (CONS (x,t) env)))) <
                  CARD
                  (FVT (Fn 0 (MAP FST (CONS (V x,t) oth))) UNION
                   FVT (Fn 0 (MAP SND (CONS (V x,t) oth))) UNION
                   FVT (Fn 0 (MAP SND env)) UNION
                   FVT (Fn 0 (MAP (V o FST) env))) -
                  CARD (FVT (Fn 0 (MAP (V o FST) env))) [125]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MAP; FST; SND; LENGTH]),23,22,54,64,82,124;
                  MEASURE MLEFT (CONS (x,t) env,oth)
                  (env,CONS (V x,t) oth) [126]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEASURE; MLEFT]),23,22,54,64,82,125;
                  MEASURE MLEFT (CONS (x,t) env,oth)
                  (env,CONS (V x,t) oth) \/
                  CRIGHT (CONS (x,t) env,oth) (env,CONS (V x,t) oth) [127]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ1_TAC),23,22,54,64,82,126;
                  CALLORDER (CONS (x,t) env,oth) (env,CONS (V x,t) oth) [128]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [CALLORDER]),23,22,54,64,82,127;
                  (?y. t = V y /\ RTC (EQV env) y x)
                  ==> istriv env x t = TT
                  ==> LOOPFREE (CONS (x,t) env) /\
                      CONFLICTFREE (CONS (x,t) env) [129]
                  proof
                    assume ?y. t = V y /\ RTC (EQV env) y x [130];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),23,22,54,64,82,130;
                  ~(?y. t = V y /\ RTC (EQV env) y x)
                  ==> istriv env x t =
                      (if ?y. y IN FVT t /\ RTC (OCC env) y x
                       then Exception
                       else FF)
                  ==> LOOPFREE (CONS (x,t) env) /\
                      CONFLICTFREE (CONS (x,t) env) [131]
                  proof
                    assume ~(?y. t = V y /\ RTC (EQV env) y x) [132];
                    (?y. y IN FVT t /\ RTC (OCC env) y x)
                    ==> istriv env x t = Exception
                    ==> LOOPFREE (CONS (x,t) env) /\
                        CONFLICTFREE (CONS (x,t) env) [133]
                    proof
                      assume ?y. y IN FVT t /\ RTC (OCC env) y x [134];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),23,22,54,64,82,132,134;
                    ~(?y. y IN FVT t /\ RTC (OCC env) y x)
                    ==> istriv env x t = FF
                    ==> LOOPFREE (CONS (x,t) env) /\
                        CONFLICTFREE (CONS (x,t) env) [135]
                    proof
                      assume ~(?y. y IN FVT t /\ RTC (OCC env) y x) [136];
                      istriv env x t = FF
                      ==> LOOPFREE (CONS (x,t) env) /\
                          CONFLICTFREE (CONS (x,t) env) [137]
                      proof
                        assume istriv env x t = FF [138];
                        !y.
                            LENGTH (FILTER (\(y',s). y' = y) env) <= 1
                            ==> LENGTH
                                (if x = y
                                 then CONS (x,t)
                                      (FILTER (\(y',s). y' = y) env)
                                 else FILTER (\(y',s). y' = y) env) <=
                                1 [139]
                        proof
                          let y be num;
                          x = y
                          ==> LENGTH (FILTER (\(y',s). y' = y) env) <=
                              1
                          ==> LENGTH
                              (if x = y
                               then CONS (x,t)
                                    (FILTER (\(y',s). y' = y) env)
                               else FILTER (\(y',s). y' = y) env) <=
                              1 [140]
                          proof
                            assume x = y [141];
                            ~MEM x (MAP FST ([] :(num#term)list))
                            ==> FILTER (\(y',s). y' = x)
                                ([] :(num#term)list) =
                                ([] :(num#term)list) [142]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEM; MAP; FILTER; NOT_CONS_NIL]),23,64,82,132,136,138;
                            !h t'.
                                (~MEM x (MAP FST t')
                                 ==> FILTER (\(y',s). y' = x) t' =
                                     ([] :(num#term)list))
                                ==> ~MEM x (MAP FST (CONS h t'))
                                ==> FILTER (\(y',s). y' = x)
                                    (CONS h t') =
                                    ([] :(num#term)list) [143]
                            proof
                              let h be num#term;
                              let t' be (num#term)list;
                              assume (~MEM x (MAP FST t')
                                     ==> FILTER (\(y',s). y' = x) t' =
                                         []) [144];
                              (FST h = x
                              ==> ~(x = FST h \/ MEM x (MAP FST t'))
                              ==> CONS h (FILTER (\(y',s). y' = x) t') =
                                  []) [145]
                              proof
                                assume FST h = x [146];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),23,64,82,132,136,138,144,146;
                              (~(FST h = x)
                              ==> ~(x = FST h \/ MEM x (MAP FST t'))
                              ==> FILTER (\(y',s). y' = x) t' = []) [147]
                              proof
                                assume ~(FST h = x) [148];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),23,64,82,132,136,138,144,148;
                              (~(x = FST h \/ MEM x (MAP FST t'))
                              ==> (if FST h = x
                                   then CONS h
                                        (FILTER (\(y',s). y' = x) t')
                                   else FILTER (\(y',s). y' = x) t') =
                                  []) [149]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),23,64,82,132,136,138,144,145,147;
                              (~(x = FST (FST h,SND h) \/
                                MEM x (MAP FST t'))
                              ==> (if FST h = x
                                   then CONS (FST h,SND h)
                                        (FILTER (\(y',s). y' = x) t')
                                   else FILTER (\(y',s). y' = x) t') =
                                  []) [150]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FST; SND]),23,64,82,132,136,138,144,149;
                              (~(x = FST (FST h,SND h) \/
                                MEM x (MAP FST t'))
                              ==> (if (\(y',s). y' = x) (FST h,SND h)
                                   then CONS (FST h,SND h)
                                        (FILTER (\(y',s). y' = x) t')
                                   else FILTER (\(y',s). y' = x) t') =
                                  []) [151]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV)),23,64,82,132,136,138,144,150;
                              (~(x = FST h \/ MEM x (MAP FST t'))
                              ==> (if (\(y',s). y' = x) h
                                   then CONS h
                                        (FILTER (\(y',s). y' = x) t')
                                   else FILTER (\(y',s). y' = x) t') =
                                  []) [152]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (ISPEC (parse_term "h:num#term") PAIR))),23,64,82,132,136,138,144,151;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MEM; MAP; FILTER; NOT_CONS_NIL]),23,64,82,132,136,138,144,152;
                            !env.
                                ~MEM x (MAP FST env)
                                ==> FILTER (\(y',s). y' = x) env =
                                    ([] :(num#term)list) [153]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),23,64,82,132,136,138,142,143;
                            (~MEM x (MAP FST env)
                            ==> FILTER (\(y',s). y' = x) env = []) [154]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "env:(num#term)list"), (parse_term "env:(num#term)list"))),23,64,82,132,136,138,153;
                            (FILTER (\(y',s). y' = x) env = []) [155]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(MEM x (MAP FST (env:(num#term)list)))")),23,54,64,82,132,136,138,154;
                            LENGTH (FILTER (\(y',s). y' = x) env) = 0 [156]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LENGTH_EQ_NIL]),23,54,64,82,132,136,138,155;
                            LENGTH (FILTER (\(y',s). y' = y) env) = 0 [157]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "x:num = y") ((o) SUBST_ALL_TAC SYM)),23,54,64,82,132,136,138,141,156;
                            LENGTH (FILTER (\(y',s). y' = y) env) <= 1
                            ==> SUC
                                (LENGTH (FILTER (\(y',s). y' = y) env)) <=
                                1 [158]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "(x = 0) ==> y <= z ==> SUC x <= 1"))),23,54,64,82,132,136,138,141,157;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH]),23,54,64,82,132,136,138,141,158;
                          ~(x = y)
                          ==> LENGTH (FILTER (\(y',s). y' = y) env) <=
                              1
                          ==> LENGTH
                              (if x = y
                               then CONS (x,t)
                                    (FILTER (\(y',s). y' = y) env)
                               else FILTER (\(y',s). y' = y) env) <=
                              1 [159]
                          proof
                            assume ~(x = y) [160];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LENGTH]),23,54,64,82,132,136,138,160;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:num = y")),23,54,64,82,132,136,138,140,159;
                        !x'.
                            LENGTH (FILTER (\(y,s). y = x') env) <= 1
                            ==> LENGTH
                                (if x = x'
                                 then CONS (x,t)
                                      (FILTER (\(y,s). y = x') env)
                                 else FILTER (\(y,s). y = x') env) <=
                                1 [161]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),23,54,64,82,132,136,138,139;
                        (!x. LENGTH (FILTER (\(y,s). y = x) env) <= 1)
                        ==> (!x'.
                                 LENGTH
                                 (if x = x'
                                  then CONS (x,t)
                                       (FILTER (\(y,s). y = x') env)
                                  else FILTER (\(y,s). y = x') env) <=
                                 1) [162]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),23,54,64,82,132,136,138,161;
                        CONFLICTFREE env
                        ==> CONFLICTFREE (CONS (x,t) env) [163]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONFLICTFREE; LENGTH; FILTER]),23,54,64,82,132,136,138,162;
                        CONFLICTFREE (CONS (x,t) env) [164]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "CONFLICTFREE env")),23,22,54,64,82,132,136,138,163;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LOOPFREE_PRESERVE_EQ]),23,22,54,64,82,132,136,138,164;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),23,22,54,64,82,132,136,137;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),23,22,54,64,82,132,133,135;
                  istriv env x t =
                  (if ?y. t = V y /\ RTC (EQV env) y x
                   then TT
                   else if ?y. y IN FVT t /\ RTC (OCC env) y x
                        then Exception
                        else FF)
                  ==> LOOPFREE (CONS (x,t) env) /\
                      CONFLICTFREE (CONS (x,t) env) [165]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),23,22,54,64,82,129,131;
                  (LOOPFREE env /\ CONFLICTFREE env
                   ==> istriv env x t =
                       (if ?y. t = V y /\ RTC (EQV env) y x
                        then TT
                        else if ?y. y IN FVT t /\ RTC (OCC env) y x
                             then Exception
                             else FF))
                  ==> LOOPFREE (CONS (x,t) env) /\
                      CONFLICTFREE (CONS (x,t) env) [166]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),23,22,54,64,82,165;
                  LOOPFREE (CONS (x,t) env) /\
                  CONFLICTFREE (CONS (x,t) env) [167] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "env:(num#term)list";
     parse_term "x:num";
     parse_term "t:term"] ISTRIV_WORKS)),23,22,54,64,82,166;
                  !i.
                      ((termsubst i (V x) = termsubst i t /\
                        ALL (\(s,t). termsubst i s = termsubst i t)
                        (MAP (\(x,t). V x,t) env)) /\
                       ALL (\(s,t). termsubst i s = termsubst i t) oth) =
                      (ALL (\(s,t). termsubst i s = termsubst i t)
                       (MAP (\(x,t). V x,t) env) /\
                       termsubst i (V x) = termsubst i t /\
                       ALL (\(s,t). termsubst i s = termsubst i t) oth) [168]
                  proof
                    let i be num->term;
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC TAUT),23,22,54,64,82;
                  !i.
                      unifies i
                      (APPEND (MAP (\(x,t). V x,t) (CONS (x,t) env))
                      oth) =
                      unifies i
                      (APPEND (MAP (\(x,t). V x,t) env)
                      (CONS (V x,t) oth)) [169]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [unifies; ALL_APPEND; ALL; MAP]),23,22,54,64,82,168;
                  (unify (CONS (x,t) env,oth) = NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND
                              (MAP (\(x,t). V x,t) (CONS (x,t) env))
                             oth))) /\
                  (!ans.
                       unify (CONS (x,t) env,oth) = SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND
                                 (MAP (\(x,t). V x,t) (CONS (x,t) env))
                                oth) =
                                unifies i (MAP (\(x,t). V x,t) ans)))
                  ==> (unify (CONS (x,t) env,oth) = NONE
                       ==> (!i.
                                ~unifies i
                                 (APPEND (MAP (\(x,t). V x,t) env)
                                 (CONS (V x,t) oth)))) /\
                      (!ans.
                           unify (CONS (x,t) env,oth) = SOME ans
                           ==> LOOPFREE ans /\
                               CONFLICTFREE ans /\
                               (!i.
                                    unifies i
                                    (APPEND (MAP (\(x,t). V x,t) env)
                                    (CONS (V x,t) oth)) =
                                    unifies i (MAP (\(x,t). V x,t) ans))) [170] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!i. unifies i (APPEND (MAP (\\(x,t). V x,t) (CONS (x,t) env)) oth) =\n          unifies i (APPEND (MAP (\\(x,t). V x,t) env) (CONS (V x,t) oth))")
  (fun th -> REWRITE_TAC [th])),23,22,54,64,82,169;
                  (LOOPFREE (CONS (x,t) env) /\
                   CONFLICTFREE (CONS (x,t) env)
                   ==> (unify (CONS (x,t) env,oth) = NONE
                        ==> (!i.
                                 ~unifies i
                                  (APPEND
                                   (MAP (\(x,t). V x,t)
                                   (CONS (x,t) env))
                                  oth))) /\
                       (!ans.
                            unify (CONS (x,t) env,oth) = SOME ans
                            ==> LOOPFREE ans /\
                                CONFLICTFREE ans /\
                                (!i.
                                     unifies i
                                     (APPEND
                                      (MAP (\(x,t). V x,t)
                                      (CONS (x,t) env))
                                     oth) =
                                     unifies i
                                     (MAP (\(x,t). V x,t) ans))))
                  ==> (unify (CONS (x,t) env,oth) = NONE
                       ==> (!i.
                                ~unifies i
                                 (APPEND (MAP (\(x,t). V x,t) env)
                                 (CONS (V x,t) oth)))) /\
                      (!ans.
                           unify (CONS (x,t) env,oth) = SOME ans
                           ==> LOOPFREE ans /\
                               CONFLICTFREE ans /\
                               (!i.
                                    unifies i
                                    (APPEND (MAP (\(x,t). V x,t) env)
                                    (CONS (V x,t) oth)) =
                                    unifies i (MAP (\(x,t). V x,t) ans))) [171]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),23,22,54,64,82,167,170;
                  (CALLORDER (CONS (x,t) env,oth)
                   (env,CONS (V x,t) oth)
                   ==> LOOPFREE (CONS (x,t) env) /\
                       CONFLICTFREE (CONS (x,t) env)
                   ==> (unify (CONS (x,t) env,oth) = NONE
                        ==> (!i.
                                 ~unifies i
                                  (APPEND
                                   (MAP (\(x,t). V x,t)
                                   (CONS (x,t) env))
                                  oth))) /\
                       (!ans.
                            unify (CONS (x,t) env,oth) = SOME ans
                            ==> LOOPFREE ans /\
                                CONFLICTFREE ans /\
                                (!i.
                                     unifies i
                                     (APPEND
                                      (MAP (\(x,t). V x,t)
                                      (CONS (x,t) env))
                                     oth) =
                                     unifies i
                                     (MAP (\(x,t). V x,t) ans))))
                  ==> (unify (CONS (x,t) env,oth) = NONE
                       ==> (!i.
                                ~unifies i
                                 (APPEND (MAP (\(x,t). V x,t) env)
                                 (CONS (V x,t) oth)))) /\
                      (!ans.
                           unify (CONS (x,t) env,oth) = SOME ans
                           ==> LOOPFREE ans /\
                               CONFLICTFREE ans /\
                               (!i.
                                    unifies i
                                    (APPEND (MAP (\(x,t). V x,t) env)
                                    (CONS (V x,t) oth)) =
                                    unifies i (MAP (\(x,t). V x,t) ans))) [172]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),23,22,54,64,82,128,171;
                  (unify (CONS (x,t) env,oth) = NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (V x,t) oth)))) /\
                  (!ans.
                       unify (CONS (x,t) env,oth) = SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (V x,t) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [173] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "CONS (x:num,t:term) env";
        parse_term "oth:(term#term)list"]))),24,23,22,54,64,82,172;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),24,23,22,54,64,82,173;
                ((if istriv env x t = TT
                  then unify (env,oth)
                  else unify (CONS (x,t) env,oth)) =
                 NONE
                 ==> (!i.
                          ~unifies i
                           (APPEND (MAP (\(x,t). V x,t) env)
                           (CONS (V x,t) oth)))) /\
                (!ans.
                     (if istriv env x t = TT
                      then unify (env,oth)
                      else unify (CONS (x,t) env,oth)) =
                     SOME ans
                     ==> LOOPFREE ans /\
                         CONFLICTFREE ans /\
                         (!i.
                              unifies i
                              (APPEND (MAP (\(x,t). V x,t) env)
                              (CONS (V x,t) oth)) =
                              unifies i (MAP (\(x,t). V x,t) ans))) [174]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "istriv env x t = TT")),24,23,22,54,64,65,81;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),24,23,22,54,64,174;
              ((if istriv env x t = Exception
                then NONE
                else if istriv env x t = TT
                     then unify (env,oth)
                     else unify (CONS (x,t) env,oth)) =
               NONE
               ==> (!i.
                        ~unifies i
                         (APPEND (MAP (\(x,t). V x,t) env)
                         (CONS (V x,t) oth)))) /\
              (!ans.
                   (if istriv env x t = Exception
                    then NONE
                    else if istriv env x t = TT
                         then unify (env,oth)
                         else unify (CONS (x,t) env,oth)) =
                   SOME ans
                   ==> LOOPFREE ans /\
                       CONFLICTFREE ans /\
                       (!i.
                            unifies i
                            (APPEND (MAP (\(x,t). V x,t) env)
                            (CONS (V x,t) oth)) =
                            unifies i (MAP (\(x,t). V x,t) ans))) [175]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "istriv env x t = Exception")),24,23,22,54,55,63;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),24,23,22,54,175;
            ((if MEM x (MAP FST env)
              then unify (env,CONS (ASSOC x env,t) oth)
              else if istriv env x t = Exception
                   then NONE
                   else if istriv env x t = TT
                        then unify (env,oth)
                        else unify (CONS (x,t) env,oth)) =
             NONE
             ==> (!i.
                      ~unifies i
                       (APPEND (MAP (\(x,t). V x,t) env)
                       (CONS (V x,t) oth)))) /\
            (!ans.
                 (if MEM x (MAP FST env)
                  then unify (env,CONS (ASSOC x env,t) oth)
                  else if istriv env x t = Exception
                       then NONE
                       else if istriv env x t = TT
                            then unify (env,oth)
                            else unify (CONS (x,t) env,oth)) =
                 SOME ans
                 ==> LOOPFREE ans /\
                     CONFLICTFREE ans /\
                     (!i.
                          unifies i
                          (APPEND (MAP (\(x,t). V x,t) env)
                          (CONS (V x,t) oth)) =
                          unifies i (MAP (\(x,t). V x,t) ans))) [176]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "MEM x (MAP FST (env:(num#term)list))")),24,23,22,25,53;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [tpcases]),24,23,22,176;
          !f fargs.
              CONFLICTFREE env
              ==> LOOPFREE env
              ==> (!env' eqs'.
                       CALLORDER (env',eqs')
                       (env,CONS (Fn f fargs,t) oth)
                       ==> LOOPFREE env' /\ CONFLICTFREE env'
                       ==> (unify (env',eqs') = NONE
                            ==> (!i.
                                     ~unifies i
                                      (APPEND
                                       (MAP (\(x,t). V x,t) env')
                                      eqs'))) /\
                           (!ans.
                                unify (env',eqs') = SOME ans
                                ==> LOOPFREE ans /\
                                    CONFLICTFREE ans /\
                                    (!i.
                                         unifies i
                                         (APPEND
                                          (MAP (\(x,t). V x,t) env')
                                         eqs') =
                                         unifies i
                                         (MAP (\(x,t). V x,t) ans))))
              ==> (tpcases
                   (\f fargs g gargs.
                        if f = g /\ LENGTH fargs = LENGTH gargs
                        then unify (env,APPEND (ZIP fargs gargs) oth)
                        else NONE)
                   (\x t'.
                        if MEM x (MAP FST env)
                        then unify (env,CONS (ASSOC x env,t') oth)
                        else if istriv env x t' = Exception
                             then NONE
                             else if istriv env x t' = TT
                                  then unify (env,oth)
                                  else unify (CONS (x,t') env,oth))
                   (\f args x. unify (env,CONS (V x,Fn f args) oth))
                   (Fn f fargs,t) =
                   NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (Fn f fargs,t) oth)))) /\
                  (!ans.
                       tpcases
                       (\f fargs g gargs.
                            if f = g /\ LENGTH fargs = LENGTH gargs
                            then unify
                                 (env,APPEND (ZIP fargs gargs) oth)
                            else NONE)
                       (\x t'.
                            if MEM x (MAP FST env)
                            then unify (env,CONS (ASSOC x env,t') oth)
                            else if istriv env x t' = Exception
                                 then NONE
                                 else if istriv env x t' = TT
                                      then unify (env,oth)
                                      else unify (CONS (x,t') env,oth))
                       (\f args x.
                            unify (env,CONS (V x,Fn f args) oth))
                       (Fn f fargs,t) =
                       SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (Fn f fargs,t) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [177]
          proof
            let f be num;
            let fargs be (term)list;
            assume CONFLICTFREE env [178];
            assume LOOPFREE env [179];
            assume !env' eqs'.
                       CALLORDER (env',eqs')
                       (env,CONS (Fn f fargs,t) oth)
                       ==> LOOPFREE env' /\ CONFLICTFREE env'
                       ==> (unify (env',eqs') = NONE
                            ==> (!i.
                                     ~unifies i
                                      (APPEND
                                       (MAP (\(x,t). V x,t) env')
                                      eqs'))) /\
                           (!ans.
                                unify (env',eqs') = SOME ans
                                ==> LOOPFREE ans /\
                                    CONFLICTFREE ans /\
                                    (!i.
                                         unifies i
                                         (APPEND
                                          (MAP (\(x,t). V x,t) env')
                                         eqs') =
                                         unifies i
                                         (MAP (\(x,t). V x,t) ans))) [180];
            !x.
                CONFLICTFREE env
                ==> LOOPFREE env
                ==> (!env' eqs'.
                         CALLORDER (env',eqs')
                         (env,CONS (Fn f fargs,V x) oth)
                         ==> LOOPFREE env' /\ CONFLICTFREE env'
                         ==> (unify (env',eqs') = NONE
                              ==> (!i.
                                       ~unifies i
                                        (APPEND
                                         (MAP (\(x,t). V x,t) env')
                                        eqs'))) /\
                             (!ans.
                                  unify (env',eqs') = SOME ans
                                  ==> LOOPFREE ans /\
                                      CONFLICTFREE ans /\
                                      (!i.
                                           unifies i
                                           (APPEND
                                            (MAP (\(x,t). V x,t) env')
                                           eqs') =
                                           unifies i
                                           (MAP (\(x,t). V x,t) ans))))
                ==> (tpcases
                     (\f fargs g gargs.
                          if f = g /\ LENGTH fargs = LENGTH gargs
                          then unify (env,APPEND (ZIP fargs gargs) oth)
                          else NONE)
                     (\x t'.
                          if MEM x (MAP FST env)
                          then unify (env,CONS (ASSOC x env,t') oth)
                          else if istriv env x t' = Exception
                               then NONE
                               else if istriv env x t' = TT
                                    then unify (env,oth)
                                    else unify (CONS (x,t') env,oth))
                     (\f args x. unify (env,CONS (V x,Fn f args) oth))
                     (Fn f fargs,V x) =
                     NONE
                     ==> (!i.
                              ~unifies i
                               (APPEND (MAP (\(x,t). V x,t) env)
                               (CONS (Fn f fargs,V x) oth)))) /\
                    (!ans.
                         tpcases
                         (\f fargs g gargs.
                              if f = g /\ LENGTH fargs = LENGTH gargs
                              then unify
                                   (env,APPEND (ZIP fargs gargs) oth)
                              else NONE)
                         (\x t'.
                              if MEM x (MAP FST env)
                              then unify
                                   (env,CONS (ASSOC x env,t') oth)
                              else if istriv env x t' = Exception
                                   then NONE
                                   else if istriv env x t' = TT
                                        then unify (env,oth)
                                        else unify
                                             (CONS (x,t') env,oth))
                         (\f args x.
                              unify (env,CONS (V x,Fn f args) oth))
                         (Fn f fargs,V x) =
                         SOME ans
                         ==> LOOPFREE ans /\
                             CONFLICTFREE ans /\
                             (!i.
                                  unifies i
                                  (APPEND (MAP (\(x,t). V x,t) env)
                                  (CONS (Fn f fargs,V x) oth)) =
                                  unifies i (MAP (\(x,t). V x,t) ans))) [181]
            proof
              let x be num;
              assume CONFLICTFREE env [182];
              assume LOOPFREE env [183];
              assume !env' eqs'.
                         CALLORDER (env',eqs')
                         (env,CONS (Fn f fargs,V x) oth)
                         ==> LOOPFREE env' /\ CONFLICTFREE env'
                         ==> (unify (env',eqs') = NONE
                              ==> (!i.
                                       ~unifies i
                                        (APPEND
                                         (MAP (\(x,t). V x,t) env')
                                        eqs'))) /\
                             (!ans.
                                  unify (env',eqs') = SOME ans
                                  ==> LOOPFREE ans /\
                                      CONFLICTFREE ans /\
                                      (!i.
                                           unifies i
                                           (APPEND
                                            (MAP (\(x,t). V x,t) env')
                                           eqs') =
                                           unifies i
                                           (MAP (\(x,t). V x,t) ans))) [184];
              ?x' f' args oth'.
                  CONS (Fn f fargs,V x) oth =
                  CONS (Fn f' args,V x') oth' /\
                  CONS (V x,Fn f fargs) oth =
                  CONS (V x',Fn f' args) oth' [185]
                by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),183,182;
              MEASURE MLEFT (env,CONS (V x,Fn f fargs) oth)
              (env,CONS (Fn f fargs,V x) oth) \/
              (?f' args1 args2 oth'.
                   LENGTH args1 = LENGTH args2 /\
                   CONS (Fn f fargs,V x) oth =
                   CONS (Fn f' args1,Fn f' args2) oth' /\
                   CONS (V x,Fn f fargs) oth =
                   APPEND (ZIP args1 args2) oth') \/
              (?x' t oth'.
                   CONS (Fn f fargs,V x) oth = CONS (V x',t) oth' /\
                   (MEM x' (MAP FST env) /\
                    CONS (V x,Fn f fargs) oth =
                    CONS (ASSOC x' env,t) oth' \/
                    ~MEM x' (MAP FST env) /\
                    istriv env x' t = TT /\
                    CONS (V x,Fn f fargs) oth = oth')) \/
              (?x' f' args oth'.
                   CONS (Fn f fargs,V x) oth =
                   CONS (Fn f' args,V x') oth' /\
                   CONS (V x,Fn f fargs) oth =
                   CONS (V x',Fn f' args) oth') [186]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT DISJ2_TAC),183,182,185;
              CALLORDER (env,CONS (V x,Fn f fargs) oth)
              (env,CONS (Fn f fargs,V x) oth) [187]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [CALLORDER; CRIGHT]),183,182,186;
              (unify (env,CONS (V x,Fn f fargs) oth) = NONE
               ==> (!i.
                        ~(ALL (\(s,t). termsubst i s = termsubst i t)
                          (MAP (\(x,t). V x,t) env) /\
                          termsubst i (V x) = termsubst i (Fn f fargs) /\
                          ALL (\(s,t). termsubst i s = termsubst i t)
                          oth))) /\
              (!ans.
                   unify (env,CONS (V x,Fn f fargs) oth) = SOME ans
                   ==> LOOPFREE ans /\
                       CONFLICTFREE ans /\
                       (!i.
                            (ALL
                             (\(s,t). termsubst i s = termsubst i t)
                             (MAP (\(x,t). V x,t) env) /\
                             termsubst i (V x) =
                             termsubst i (Fn f fargs) /\
                             ALL
                             (\(s,t). termsubst i s = termsubst i t)
                             oth) =
                            ALL (\(s,t). termsubst i s = termsubst i t)
                            (MAP (\(x,t). V x,t) ans)))
              ==> (unify (env,CONS (V x,Fn f fargs) oth) = NONE
                   ==> (!i.
                            ~(ALL
                              (\(s,t). termsubst i s = termsubst i t)
                              (MAP (\(x,t). V x,t) env) /\
                              termsubst i (Fn f fargs) =
                              termsubst i (V x) /\
                              ALL
                              (\(s,t). termsubst i s = termsubst i t)
                              oth))) /\
                  (!ans.
                       unify (env,CONS (V x,Fn f fargs) oth) = SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                (ALL
                                 (\(s,t).
                                      termsubst i s = termsubst i t)
                                 (MAP (\(x,t). V x,t) env) /\
                                 termsubst i (Fn f fargs) =
                                 termsubst i (V x) /\
                                 ALL
                                 (\(s,t).
                                      termsubst i s = termsubst i t)
                                 oth) =
                                ALL
                                (\(s,t). termsubst i s = termsubst i t)
                                (MAP (\(x,t). V x,t) ans))) [188]
                by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EQ_SYM_EQ]),183,182;
              (unify (env,CONS (V x,Fn f fargs) oth) = NONE
               ==> (!i.
                        ~unifies i
                         (APPEND (MAP (\(x,t). V x,t) env)
                         (CONS (V x,Fn f fargs) oth)))) /\
              (!ans.
                   unify (env,CONS (V x,Fn f fargs) oth) = SOME ans
                   ==> LOOPFREE ans /\
                       CONFLICTFREE ans /\
                       (!i.
                            unifies i
                            (APPEND (MAP (\(x,t). V x,t) env)
                            (CONS (V x,Fn f fargs) oth)) =
                            unifies i (MAP (\(x,t). V x,t) ans)))
              ==> (unify (env,CONS (V x,Fn f fargs) oth) = NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (Fn f fargs,V x) oth)))) /\
                  (!ans.
                       unify (env,CONS (V x,Fn f fargs) oth) = SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (Fn f fargs,V x) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [189]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [unifies; ALL_APPEND; ALL]),183,182,188;
              (CALLORDER (env,CONS (V x,Fn f fargs) oth)
               (env,CONS (Fn f fargs,V x) oth)
               ==> (unify (env,CONS (V x,Fn f fargs) oth) = NONE
                    ==> (!i.
                             ~unifies i
                              (APPEND (MAP (\(x,t). V x,t) env)
                              (CONS (V x,Fn f fargs) oth)))) /\
                   (!ans.
                        unify (env,CONS (V x,Fn f fargs) oth) =
                        SOME ans
                        ==> LOOPFREE ans /\
                            CONFLICTFREE ans /\
                            (!i.
                                 unifies i
                                 (APPEND (MAP (\(x,t). V x,t) env)
                                 (CONS (V x,Fn f fargs) oth)) =
                                 unifies i (MAP (\(x,t). V x,t) ans))))
              ==> (unify (env,CONS (V x,Fn f fargs) oth) = NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (Fn f fargs,V x) oth)))) /\
                  (!ans.
                       unify (env,CONS (V x,Fn f fargs) oth) = SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (Fn f fargs,V x) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [190]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),183,182,187,189;
              (CALLORDER (env,CONS (V x,Fn f fargs) oth)
               (env,CONS (Fn f fargs,V x) oth)
               ==> LOOPFREE env /\ CONFLICTFREE env
               ==> (unify (env,CONS (V x,Fn f fargs) oth) = NONE
                    ==> (!i.
                             ~unifies i
                              (APPEND (MAP (\(x,t). V x,t) env)
                              (CONS (V x,Fn f fargs) oth)))) /\
                   (!ans.
                        unify (env,CONS (V x,Fn f fargs) oth) =
                        SOME ans
                        ==> LOOPFREE ans /\
                            CONFLICTFREE ans /\
                            (!i.
                                 unifies i
                                 (APPEND (MAP (\(x,t). V x,t) env)
                                 (CONS (V x,Fn f fargs) oth)) =
                                 unifies i (MAP (\(x,t). V x,t) ans))))
              ==> (unify (env,CONS (V x,Fn f fargs) oth) = NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (Fn f fargs,V x) oth)))) /\
                  (!ans.
                       unify (env,CONS (V x,Fn f fargs) oth) = SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (Fn f fargs,V x) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [191]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),183,182,190;
              (unify (env,CONS (V x,Fn f fargs) oth) = NONE
               ==> (!i.
                        ~unifies i
                         (APPEND (MAP (\(x,t). V x,t) env)
                         (CONS (Fn f fargs,V x) oth)))) /\
              (!ans.
                   unify (env,CONS (V x,Fn f fargs) oth) = SOME ans
                   ==> LOOPFREE ans /\
                       CONFLICTFREE ans /\
                       (!i.
                            unifies i
                            (APPEND (MAP (\(x,t). V x,t) env)
                            (CONS (Fn f fargs,V x) oth)) =
                            unifies i (MAP (\(x,t). V x,t) ans))) [192] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "env:(num#term)list";
        parse_term "CONS (V x,Fn f fargs) oth"]))),184,183,182,191;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [tpcases]),184,183,182,192;
            !g gargs.
                CONFLICTFREE env
                ==> LOOPFREE env
                ==> (!env' eqs'.
                         CALLORDER (env',eqs')
                         (env,CONS (Fn f fargs,Fn g gargs) oth)
                         ==> LOOPFREE env' /\ CONFLICTFREE env'
                         ==> (unify (env',eqs') = NONE
                              ==> (!i.
                                       ~unifies i
                                        (APPEND
                                         (MAP (\(x,t). V x,t) env')
                                        eqs'))) /\
                             (!ans.
                                  unify (env',eqs') = SOME ans
                                  ==> LOOPFREE ans /\
                                      CONFLICTFREE ans /\
                                      (!i.
                                           unifies i
                                           (APPEND
                                            (MAP (\(x,t). V x,t) env')
                                           eqs') =
                                           unifies i
                                           (MAP (\(x,t). V x,t) ans))))
                ==> (tpcases
                     (\f fargs g gargs.
                          if f = g /\ LENGTH fargs = LENGTH gargs
                          then unify (env,APPEND (ZIP fargs gargs) oth)
                          else NONE)
                     (\x t'.
                          if MEM x (MAP FST env)
                          then unify (env,CONS (ASSOC x env,t') oth)
                          else if istriv env x t' = Exception
                               then NONE
                               else if istriv env x t' = TT
                                    then unify (env,oth)
                                    else unify (CONS (x,t') env,oth))
                     (\f args x. unify (env,CONS (V x,Fn f args) oth))
                     (Fn f fargs,Fn g gargs) =
                     NONE
                     ==> (!i.
                              ~unifies i
                               (APPEND (MAP (\(x,t). V x,t) env)
                               (CONS (Fn f fargs,Fn g gargs) oth)))) /\
                    (!ans.
                         tpcases
                         (\f fargs g gargs.
                              if f = g /\ LENGTH fargs = LENGTH gargs
                              then unify
                                   (env,APPEND (ZIP fargs gargs) oth)
                              else NONE)
                         (\x t'.
                              if MEM x (MAP FST env)
                              then unify
                                   (env,CONS (ASSOC x env,t') oth)
                              else if istriv env x t' = Exception
                                   then NONE
                                   else if istriv env x t' = TT
                                        then unify (env,oth)
                                        else unify
                                             (CONS (x,t') env,oth))
                         (\f args x.
                              unify (env,CONS (V x,Fn f args) oth))
                         (Fn f fargs,Fn g gargs) =
                         SOME ans
                         ==> LOOPFREE ans /\
                             CONFLICTFREE ans /\
                             (!i.
                                  unifies i
                                  (APPEND (MAP (\(x,t). V x,t) env)
                                  (CONS (Fn f fargs,Fn g gargs) oth)) =
                                  unifies i (MAP (\(x,t). V x,t) ans))) [193]
            proof
              let g be num;
              let gargs be (term)list;
              assume CONFLICTFREE env [194];
              assume LOOPFREE env [195];
              assume !env' eqs'.
                         CALLORDER (env',eqs')
                         (env,CONS (Fn f fargs,Fn g gargs) oth)
                         ==> LOOPFREE env' /\ CONFLICTFREE env'
                         ==> (unify (env',eqs') = NONE
                              ==> (!i.
                                       ~unifies i
                                        (APPEND
                                         (MAP (\(x,t). V x,t) env')
                                        eqs'))) /\
                             (!ans.
                                  unify (env',eqs') = SOME ans
                                  ==> LOOPFREE ans /\
                                      CONFLICTFREE ans /\
                                      (!i.
                                           unifies i
                                           (APPEND
                                            (MAP (\(x,t). V x,t) env')
                                           eqs') =
                                           unifies i
                                           (MAP (\(x,t). V x,t) ans))) [196];
              f = g /\ LENGTH fargs = LENGTH gargs
              ==> (unify (env,APPEND (ZIP fargs gargs) oth) = NONE
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (Fn f fargs,Fn g gargs) oth)))) /\
                  (!ans.
                       unify (env,APPEND (ZIP fargs gargs) oth) =
                       SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (Fn f fargs,Fn g gargs) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [197]
              proof
                assume f = g /\ LENGTH fargs = LENGTH gargs [198];
                ?f args1 args2 oth'.
                    LENGTH args1 = LENGTH args2 /\
                    CONS (Fn g fargs,Fn g gargs) oth =
                    CONS (Fn f args1,Fn f args2) oth' /\
                    APPEND (ZIP fargs gargs) oth =
                    APPEND (ZIP args1 args2) oth' [199]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),195,194,198;
                (?f args1 args2 oth'.
                     LENGTH args1 = LENGTH args2 /\
                     CONS (Fn g fargs,Fn g gargs) oth =
                     CONS (Fn f args1,Fn f args2) oth' /\
                     APPEND (ZIP fargs gargs) oth =
                     APPEND (ZIP args1 args2) oth') \/
                (?x t oth'.
                     CONS (Fn g fargs,Fn g gargs) oth =
                     CONS (V x,t) oth' /\
                     (MEM x (MAP FST env) /\
                      APPEND (ZIP fargs gargs) oth =
                      CONS (ASSOC x env,t) oth' \/
                      ~MEM x (MAP FST env) /\
                      istriv env x t = TT /\
                      APPEND (ZIP fargs gargs) oth = oth')) \/
                (?x f args oth'.
                     CONS (Fn g fargs,Fn g gargs) oth =
                     CONS (Fn f args,V x) oth' /\
                     APPEND (ZIP fargs gargs) oth =
                     CONS (V x,Fn f args) oth') [200]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ1_TAC),195,194,198,199;
                MEASURE MLEFT (env,APPEND (ZIP fargs gargs) oth)
                (env,CONS (Fn g fargs,Fn g gargs) oth) \/
                (?f args1 args2 oth'.
                     LENGTH args1 = LENGTH args2 /\
                     CONS (Fn g fargs,Fn g gargs) oth =
                     CONS (Fn f args1,Fn f args2) oth' /\
                     APPEND (ZIP fargs gargs) oth =
                     APPEND (ZIP args1 args2) oth') \/
                (?x t oth'.
                     CONS (Fn g fargs,Fn g gargs) oth =
                     CONS (V x,t) oth' /\
                     (MEM x (MAP FST env) /\
                      APPEND (ZIP fargs gargs) oth =
                      CONS (ASSOC x env,t) oth' \/
                      ~MEM x (MAP FST env) /\
                      istriv env x t = TT /\
                      APPEND (ZIP fargs gargs) oth = oth')) \/
                (?x f args oth'.
                     CONS (Fn g fargs,Fn g gargs) oth =
                     CONS (Fn f args,V x) oth' /\
                     APPEND (ZIP fargs gargs) oth =
                     CONS (V x,Fn f args) oth') [201]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),195,194,198,200;
                CALLORDER (env,APPEND (ZIP fargs gargs) oth)
                (env,CONS (Fn g fargs,Fn g gargs) oth) [202]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [CALLORDER; CRIGHT]),195,194,198,201;
                !i.
                    unifies i
                    (APPEND (MAP (\(x,t). V x,t) env)
                    (APPEND (ZIP fargs gargs) oth)) =
                    unifies i
                    (APPEND (MAP (\(x,t). V x,t) env)
                    (CONS (Fn g fargs,Fn g gargs) oth)) [203]
                proof
                  let i be num->term;
                  LENGTH ([] :(term)list) = LENGTH ([] :(term)list)
                  ==> ALL (\(s,t). termsubst i s = termsubst i t)
                      (ZIP ([] :(term)list) ([] :(term)list)) =
                      MAP (termsubst i) ([] :(term)list) =
                      MAP (termsubst i) ([] :(term)list) [204]
                    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LENGTH; ALL; MAP; NOT_SUC; ZIP]),195,194,198;
                  !h t.
                      (LENGTH ([] :(term)list) = LENGTH t
                       ==> ALL (\(s,t). termsubst i s = termsubst i t)
                           (ZIP ([] :(term)list) t) =
                           MAP (termsubst i) ([] :(term)list) =
                           MAP (termsubst i) t)
                      ==> LENGTH ([] :(term)list) = LENGTH (CONS h t)
                      ==> ALL (\(s,t). termsubst i s = termsubst i t)
                          (ZIP ([] :(term)list) (CONS h t)) =
                          MAP (termsubst i) ([] :(term)list) =
                          MAP (termsubst i) (CONS h t) [205]
                  proof
                    let h be term;
                    let t be (term)list;
                    assume LENGTH ([] :(term)list) =
                           LENGTH (t :(term)list)
                           ==> ALL
                               (\(s,t). termsubst i s = termsubst i t)
                               (ZIP ([] :(term)list) (t :(term)list)) =
                               MAP (termsubst i) ([] :(term)list) =
                               MAP (termsubst i) (t :(term)list) [206];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LENGTH; ALL; MAP; NOT_SUC; ZIP]),195,194,198,206;
                  !gargs.
                      LENGTH ([] :(term)list) = LENGTH gargs
                      ==> ALL (\(s,t). termsubst i s = termsubst i t)
                          (ZIP ([] :(term)list) gargs) =
                          MAP (termsubst i) ([] :(term)list) =
                          MAP (termsubst i) gargs [207]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),195,194,198,204,205;
                  !h t.
                      (!gargs.
                           LENGTH t = LENGTH gargs
                           ==> ALL
                               (\(s,t). termsubst i s = termsubst i t)
                               (ZIP t gargs) =
                               MAP (termsubst i) t =
                               MAP (termsubst i) gargs)
                      ==> (!gargs.
                               LENGTH (CONS h t) = LENGTH gargs
                               ==> ALL
                                   (\(s,t).
                                        termsubst i s = termsubst i t)
                                   (ZIP (CONS h t) gargs) =
                                   MAP (termsubst i) (CONS h t) =
                                   MAP (termsubst i) gargs) [208]
                  proof
                    let h be term;
                    let t be (term)list;
                    assume !gargs.
                               LENGTH (t :(term)list) = LENGTH gargs
                               ==> ALL
                                   (\(s,t).
                                        termsubst i s = termsubst i t)
                                   (ZIP (t :(term)list) gargs) =
                                   MAP (termsubst i) (t :(term)list) =
                                   MAP (termsubst i) gargs [209];
                    LENGTH (CONS h (t :(term)list)) =
                    LENGTH ([] :(term)list)
                    ==> ALL (\(s,t). termsubst i s = termsubst i t)
                        (ZIP (CONS h (t :(term)list)) ([] :(term)list)) =
                        MAP (termsubst i) (CONS h (t :(term)list)) =
                        MAP (termsubst i) ([] :(term)list) [210]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LENGTH; ALL; MAP; NOT_SUC; ZIP]),195,194,198,209;
                    !h' t'.
                        (LENGTH (CONS h (t :(term)list)) = LENGTH t'
                         ==> ALL
                             (\(s,t). termsubst i s = termsubst i t)
                             (ZIP (CONS h (t :(term)list)) t') =
                             MAP (termsubst i) (CONS h (t :(term)list)) =
                             MAP (termsubst i) t')
                        ==> LENGTH (CONS h (t :(term)list)) =
                            LENGTH (CONS h' t')
                        ==> ALL (\(s,t). termsubst i s = termsubst i t)
                            (ZIP (CONS h (t :(term)list)) (CONS h' t')) =
                            MAP (termsubst i) (CONS h (t :(term)list)) =
                            MAP (termsubst i) (CONS h' t') [211]
                    proof
                      let h' be term;
                      let t' be (term)list;
                      assume LENGTH (CONS h (t :(term)list)) =
                             LENGTH t'
                             ==> ALL
                                 (\(s,t).
                                      termsubst i s = termsubst i t)
                                 (ZIP (CONS h (t :(term)list)) t') =
                                 MAP (termsubst i)
                                 (CONS h (t :(term)list)) =
                                 MAP (termsubst i) t' [212];
                      SUC (LENGTH (t :(term)list)) = SUC (LENGTH t')
                      ==> (termsubst i h = termsubst i h' /\
                           ALL (\(s,t). termsubst i s = termsubst i t)
                           (ZIP (t :(term)list) t')) =
                          CONS (termsubst i h)
                          (MAP (termsubst i) (t :(term)list)) =
                          CONS (termsubst i h') (MAP (termsubst i) t') [213]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUC_INJ; CONS_11]),195,194,198,209,212;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH; ALL; MAP; NOT_SUC; ZIP]),195,194,198,209,212,213;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),195,194,198,209,210,211;
                  !fargs gargs.
                      LENGTH fargs = LENGTH gargs
                      ==> ALL (\(s,t). termsubst i s = termsubst i t)
                          (ZIP fargs gargs) =
                          MAP (termsubst i) fargs =
                          MAP (termsubst i) gargs [214]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),195,194,198,207,208;
                  !gargs.
                      LENGTH fargs = LENGTH gargs
                      ==> ALL (\(s,t). termsubst i s = termsubst i t)
                          (ZIP fargs gargs) =
                          MAP (termsubst i) fargs =
                          MAP (termsubst i) gargs [215]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "fargs:term list"), (parse_term "fargs:term list"))),195,194,198,214;
                  LENGTH fargs = LENGTH gargs
                  ==> ALL (\(s,t). termsubst i s = termsubst i t)
                      (ZIP fargs gargs) =
                      MAP (termsubst i) fargs =
                      MAP (termsubst i) gargs [216]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "gargs:term list"), (parse_term "gargs:term list"))),195,194,198,215;
                  ALL (\(s,t). termsubst i s = termsubst i t)
                  (ZIP fargs gargs) =
                  MAP (termsubst i) fargs =
                  MAP (termsubst i) gargs [217]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC CONJUNCT2)),195,194,198,216;
                  ALL (\(s,t). termsubst i s = termsubst i t)
                  (ZIP fargs gargs) =
                  termsubst i (Fn g fargs) =
                  termsubst i (Fn g gargs) [218]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [termsubst; term_INJ]),195,194,198,217;
                  (/\)
                  (ALL (\(s,t). termsubst i s = termsubst i t)
                  (ZIP fargs gargs)) =
                  (/\)
                  (termsubst i (Fn g fargs) = termsubst i (Fn g gargs)) [219]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),195,194,198,218;
                  (ALL (\(s,t). termsubst i s = termsubst i t)
                   (ZIP fargs gargs) /\
                   ALL (\(s,t). termsubst i s = termsubst i t) oth) =
                  (termsubst i (Fn g fargs) = termsubst i (Fn g gargs) /\
                   ALL (\(s,t). termsubst i s = termsubst i t) oth) [220]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),195,194,198,219;
                  (ALL (\(s,t). termsubst i s = termsubst i t)
                   (MAP (\(x,t). V x,t) env) /\
                   ALL (\(s,t). termsubst i s = termsubst i t)
                   (ZIP fargs gargs) /\
                   ALL (\(s,t). termsubst i s = termsubst i t) oth) =
                  (ALL (\(s,t). termsubst i s = termsubst i t)
                   (MAP (\(x,t). V x,t) env) /\
                   termsubst i (Fn g fargs) = termsubst i (Fn g gargs) /\
                   ALL (\(s,t). termsubst i s = termsubst i t) oth) [221]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),195,194,198,220;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [unifies; ALL; ALL_APPEND]),195,194,198,221;
                (unify (env,APPEND (ZIP fargs gargs) oth) = NONE
                 ==> (!i.
                          ~unifies i
                           (APPEND (MAP (\(x,t). V x,t) env)
                           (APPEND (ZIP fargs gargs) oth)))) /\
                (!ans.
                     unify (env,APPEND (ZIP fargs gargs) oth) =
                     SOME ans
                     ==> LOOPFREE ans /\
                         CONFLICTFREE ans /\
                         (!i.
                              unifies i
                              (APPEND (MAP (\(x,t). V x,t) env)
                              (APPEND (ZIP fargs gargs) oth)) =
                              unifies i (MAP (\(x,t). V x,t) ans)))
                ==> (unify (env,APPEND (ZIP fargs gargs) oth) = NONE
                     ==> (!i.
                              ~unifies i
                               (APPEND (MAP (\(x,t). V x,t) env)
                               (CONS (Fn g fargs,Fn g gargs) oth)))) /\
                    (!ans.
                         unify (env,APPEND (ZIP fargs gargs) oth) =
                         SOME ans
                         ==> LOOPFREE ans /\
                             CONFLICTFREE ans /\
                             (!i.
                                  unifies i
                                  (APPEND (MAP (\(x,t). V x,t) env)
                                  (CONS (Fn g fargs,Fn g gargs) oth)) =
                                  unifies i (MAP (\(x,t). V x,t) ans))) [222] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!i. unifies i (APPEND (MAP (\\(x,t). V x,t) env)\n                            (APPEND (ZIP fargs gargs) oth)) =\n          unifies i (APPEND (MAP (\\(x,t). V x,t) env)\n                            (CONS (Fn g fargs,Fn g gargs) oth))")
  (fun th -> REWRITE_TAC [th])),195,194,198,203;
                (CALLORDER (env,APPEND (ZIP fargs gargs) oth)
                 (env,CONS (Fn g fargs,Fn g gargs) oth)
                 ==> (unify (env,APPEND (ZIP fargs gargs) oth) = NONE
                      ==> (!i.
                               ~unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (APPEND (ZIP fargs gargs) oth)))) /\
                     (!ans.
                          unify (env,APPEND (ZIP fargs gargs) oth) =
                          SOME ans
                          ==> LOOPFREE ans /\
                              CONFLICTFREE ans /\
                              (!i.
                                   unifies i
                                   (APPEND (MAP (\(x,t). V x,t) env)
                                   (APPEND (ZIP fargs gargs) oth)) =
                                   unifies i (MAP (\(x,t). V x,t) ans))))
                ==> (unify (env,APPEND (ZIP fargs gargs) oth) = NONE
                     ==> (!i.
                              ~unifies i
                               (APPEND (MAP (\(x,t). V x,t) env)
                               (CONS (Fn g fargs,Fn g gargs) oth)))) /\
                    (!ans.
                         unify (env,APPEND (ZIP fargs gargs) oth) =
                         SOME ans
                         ==> LOOPFREE ans /\
                             CONFLICTFREE ans /\
                             (!i.
                                  unifies i
                                  (APPEND (MAP (\(x,t). V x,t) env)
                                  (CONS (Fn g fargs,Fn g gargs) oth)) =
                                  unifies i (MAP (\(x,t). V x,t) ans))) [223]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),195,194,198,202,222;
                (CALLORDER (env,APPEND (ZIP fargs gargs) oth)
                 (env,CONS (Fn f fargs,Fn g gargs) oth)
                 ==> LOOPFREE env /\ CONFLICTFREE env
                 ==> (unify (env,APPEND (ZIP fargs gargs) oth) = NONE
                      ==> (!i.
                               ~unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (APPEND (ZIP fargs gargs) oth)))) /\
                     (!ans.
                          unify (env,APPEND (ZIP fargs gargs) oth) =
                          SOME ans
                          ==> LOOPFREE ans /\
                              CONFLICTFREE ans /\
                              (!i.
                                   unifies i
                                   (APPEND (MAP (\(x,t). V x,t) env)
                                   (APPEND (ZIP fargs gargs) oth)) =
                                   unifies i (MAP (\(x,t). V x,t) ans))))
                ==> (unify (env,APPEND (ZIP fargs gargs) oth) = NONE
                     ==> (!i.
                              ~unifies i
                               (APPEND (MAP (\(x,t). V x,t) env)
                               (CONS (Fn g fargs,Fn g gargs) oth)))) /\
                    (!ans.
                         unify (env,APPEND (ZIP fargs gargs) oth) =
                         SOME ans
                         ==> LOOPFREE ans /\
                             CONFLICTFREE ans /\
                             (!i.
                                  unifies i
                                  (APPEND (MAP (\(x,t). V x,t) env)
                                  (CONS (Fn g fargs,Fn g gargs) oth)) =
                                  unifies i (MAP (\(x,t). V x,t) ans))) [224]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),195,194,198,223;
                (unify (env,APPEND (ZIP fargs gargs) oth) = NONE
                 ==> (!i.
                          ~unifies i
                           (APPEND (MAP (\(x,t). V x,t) env)
                           (CONS (Fn g fargs,Fn g gargs) oth)))) /\
                (!ans.
                     unify (env,APPEND (ZIP fargs gargs) oth) =
                     SOME ans
                     ==> LOOPFREE ans /\
                         CONFLICTFREE ans /\
                         (!i.
                              unifies i
                              (APPEND (MAP (\(x,t). V x,t) env)
                              (CONS (Fn g fargs,Fn g gargs) oth)) =
                              unifies i (MAP (\(x,t). V x,t) ans))) [225]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "env:(num#term)list";
        parse_term "APPEND (ZIP fargs gargs) (oth:(term#term)list)"]))),196,195,194,198,224;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [OPTION_DISTINCT]),196,195,194,198,225;
              ~(f = g /\ LENGTH fargs = LENGTH gargs)
              ==> ((NONE :((num#term)list)option) =
                   (NONE :((num#term)list)option)
                   ==> (!i.
                            ~unifies i
                             (APPEND (MAP (\(x,t). V x,t) env)
                             (CONS (Fn f fargs,Fn g gargs) oth)))) /\
                  (!ans.
                       (NONE :((num#term)list)option) = SOME ans
                       ==> LOOPFREE ans /\
                           CONFLICTFREE ans /\
                           (!i.
                                unifies i
                                (APPEND (MAP (\(x,t). V x,t) env)
                                (CONS (Fn f fargs,Fn g gargs) oth)) =
                                unifies i (MAP (\(x,t). V x,t) ans))) [226]
              proof
                assume ~(f = g /\ LENGTH fargs = LENGTH gargs) [227];
                !i.
                    ~(ALL (\(s,t). termsubst i s = termsubst i t)
                      (MAP (\(x,t). V x,t) env) /\
                      (f = g /\
                       MAP (termsubst i) fargs =
                       MAP (termsubst i) gargs) /\
                      ALL (\(s,t). termsubst i s = termsubst i t) oth) [228]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LENGTH_MAP]),196,195,194,227;
                !i.
                    ~(ALL (\(s,t). termsubst i s = termsubst i t)
                      (MAP (\(x,t). V x,t) env) /\
                      termsubst i (Fn f fargs) =
                      termsubst i (Fn g gargs) /\
                      ALL (\(s,t). termsubst i s = termsubst i t) oth) [229]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [termsubst; term_INJ]),196,195,194,227,228;
                !i.
                    ~unifies i
                     (APPEND (MAP (\(x,t). V x,t) env)
                     (CONS (Fn f fargs,Fn g gargs) oth)) [230]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [unifies; ALL; ALL_APPEND]),196,195,194,227,229;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [OPTION_DISTINCT]),196,195,194,227,230;
              ((if f = g /\ LENGTH fargs = LENGTH gargs
                then unify (env,APPEND (ZIP fargs gargs) oth)
                else NONE) =
               NONE
               ==> (!i.
                        ~unifies i
                         (APPEND (MAP (\(x,t). V x,t) env)
                         (CONS (Fn f fargs,Fn g gargs) oth)))) /\
              (!ans.
                   (if f = g /\ LENGTH fargs = LENGTH gargs
                    then unify (env,APPEND (ZIP fargs gargs) oth)
                    else NONE) =
                   SOME ans
                   ==> LOOPFREE ans /\
                       CONFLICTFREE ans /\
                       (!i.
                            unifies i
                            (APPEND (MAP (\(x,t). V x,t) env)
                            (CONS (Fn f fargs,Fn g gargs) oth)) =
                            unifies i (MAP (\(x,t). V x,t) ans))) [231]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),196,195,194,197,226;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [tpcases]),196,195,194,231;
            (?v. t = V v) \/ (?s l. t = Fn s l)
            ==> (tpcases
                 (\f fargs g gargs.
                      if f = g /\ LENGTH fargs = LENGTH gargs
                      then unify (env,APPEND (ZIP fargs gargs) oth)
                      else NONE)
                 (\x t'.
                      if MEM x (MAP FST env)
                      then unify (env,CONS (ASSOC x env,t') oth)
                      else if istriv env x t' = Exception
                           then NONE
                           else if istriv env x t' = TT
                                then unify (env,oth)
                                else unify (CONS (x,t') env,oth))
                 (\f args x. unify (env,CONS (V x,Fn f args) oth))
                 (Fn f fargs,t) =
                 NONE
                 ==> (!i.
                          ~unifies i
                           (APPEND (MAP (\(x,t). V x,t) env)
                           (CONS (Fn f fargs,t) oth)))) /\
                (!ans.
                     tpcases
                     (\f fargs g gargs.
                          if f = g /\ LENGTH fargs = LENGTH gargs
                          then unify (env,APPEND (ZIP fargs gargs) oth)
                          else NONE)
                     (\x t'.
                          if MEM x (MAP FST env)
                          then unify (env,CONS (ASSOC x env,t') oth)
                          else if istriv env x t' = Exception
                               then NONE
                               else if istriv env x t' = TT
                                    then unify (env,oth)
                                    else unify (CONS (x,t') env,oth))
                     (\f args x. unify (env,CONS (V x,Fn f args) oth))
                     (Fn f fargs,t) =
                     SOME ans
                     ==> LOOPFREE ans /\
                         CONFLICTFREE ans /\
                         (!i.
                              unifies i
                              (APPEND (MAP (\(x,t). V x,t) env)
                              (CONS (Fn f fargs,t) oth)) =
                              unifies i (MAP (\(x,t). V x,t) ans))) [232]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN
  (DISJ_CASES_THEN2 (X_CHOOSE_THEN (parse_term "x:num") SUBST_ALL_TAC)
     (X_CHOOSE_THEN (parse_term "g:num")
        (X_CHOOSE_THEN (parse_term "gargs:term list") SUBST_ALL_TAC)))),180,179,178,181,193;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "t:term") term_CASES)),180,179,178,232;
          (?v. s = V v) \/ (?s' l. s = Fn s' l)
          ==> (tpcases
               (\f fargs g gargs.
                    if f = g /\ LENGTH fargs = LENGTH gargs
                    then unify (env,APPEND (ZIP fargs gargs) oth)
                    else NONE)
               (\x t'.
                    if MEM x (MAP FST env)
                    then unify (env,CONS (ASSOC x env,t') oth)
                    else if istriv env x t' = Exception
                         then NONE
                         else if istriv env x t' = TT
                              then unify (env,oth)
                              else unify (CONS (x,t') env,oth))
               (\f args x. unify (env,CONS (V x,Fn f args) oth))
               (s,t) =
               NONE
               ==> (!i.
                        ~unifies i
                         (APPEND (MAP (\(x,t). V x,t) env)
                         (CONS (s,t) oth)))) /\
              (!ans.
                   tpcases
                   (\f fargs g gargs.
                        if f = g /\ LENGTH fargs = LENGTH gargs
                        then unify (env,APPEND (ZIP fargs gargs) oth)
                        else NONE)
                   (\x t'.
                        if MEM x (MAP FST env)
                        then unify (env,CONS (ASSOC x env,t') oth)
                        else if istriv env x t' = Exception
                             then NONE
                             else if istriv env x t' = TT
                                  then unify (env,oth)
                                  else unify (CONS (x,t') env,oth))
                   (\f args x. unify (env,CONS (V x,Fn f args) oth))
                   (s,t) =
                   SOME ans
                   ==> LOOPFREE ans /\
                       CONFLICTFREE ans /\
                       (!i.
                            unifies i
                            (APPEND (MAP (\(x,t). V x,t) env)
                            (CONS (s,t) oth)) =
                            unifies i (MAP (\(x,t). V x,t) ans))) [233]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN
  (DISJ_CASES_THEN2 (X_CHOOSE_THEN (parse_term "x:num") SUBST_ALL_TAC)
     (X_CHOOSE_THEN (parse_term "f:num")
        (X_CHOOSE_THEN (parse_term "fargs:term list") SUBST_ALL_TAC)))),20,19,18,21,177;
          (tpcases
           (\f fargs g gargs.
                if f = g /\ LENGTH fargs = LENGTH gargs
                then unify (env,APPEND (ZIP fargs gargs) oth)
                else NONE)
           (\x t'.
                if MEM x (MAP FST env)
                then unify (env,CONS (ASSOC x env,t') oth)
                else if istriv env x t' = Exception
                     then NONE
                     else if istriv env x t' = TT
                          then unify (env,oth)
                          else unify (CONS (x,t') env,oth))
           (\f args x. unify (env,CONS (V x,Fn f args) oth))
           (s,t) =
           NONE
           ==> (!i.
                    ~unifies i
                     (APPEND (MAP (\(x,t). V x,t) env)
                     (CONS (s,t) oth)))) /\
          (!ans.
               tpcases
               (\f fargs g gargs.
                    if f = g /\ LENGTH fargs = LENGTH gargs
                    then unify (env,APPEND (ZIP fargs gargs) oth)
                    else NONE)
               (\x t'.
                    if MEM x (MAP FST env)
                    then unify (env,CONS (ASSOC x env,t') oth)
                    else if istriv env x t' = Exception
                         then NONE
                         else if istriv env x t' = TT
                              then unify (env,oth)
                              else unify (CONS (x,t') env,oth))
               (\f args x. unify (env,CONS (V x,Fn f args) oth))
               (s,t) =
               SOME ans
               ==> LOOPFREE ans /\
                   CONFLICTFREE ans /\
                   (!i.
                        unifies i
                        (APPEND (MAP (\(x,t). V x,t) env)
                        (CONS (s,t) oth)) =
                        unifies i (MAP (\(x,t). V x,t) ans))) [234]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "s:term") term_CASES)),20,19,18,233;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL; HD; TL]),20,19,18,234;
        (?p1 p2 t. eqs = CONS (p1,p2) t)
        ==> ((if eqs = []
              then SOME env
              else tpcases
                   (\f fargs g gargs.
                        if f = g /\ LENGTH fargs = LENGTH gargs
                        then unify
                             (env,APPEND (ZIP fargs gargs) (TL eqs))
                        else NONE)
                   (\x t.
                        if MEM x (MAP FST env)
                        then unify (env,CONS (ASSOC x env,t) (TL eqs))
                        else if istriv env x t = Exception
                             then NONE
                             else if istriv env x t = TT
                                  then unify (env,TL eqs)
                                  else unify (CONS (x,t) env,TL eqs))
                   (\f args x.
                        unify (env,CONS (V x,Fn f args) (TL eqs)))
                   (HD eqs)) =
             NONE
             ==> (!i.
                      ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
            (!ans.
                 (if eqs = []
                  then SOME env
                  else tpcases
                       (\f fargs g gargs.
                            if f = g /\ LENGTH fargs = LENGTH gargs
                            then unify
                                 (env,
                                  APPEND (ZIP fargs gargs) (TL eqs))
                            else NONE)
                       (\x t.
                            if MEM x (MAP FST env)
                            then unify
                                 (env,CONS (ASSOC x env,t) (TL eqs))
                            else if istriv env x t = Exception
                                 then NONE
                                 else if istriv env x t = TT
                                      then unify (env,TL eqs)
                                      else unify
                                           (CONS (x,t) env,TL eqs))
                       (\f args x.
                            unify (env,CONS (V x,Fn f args) (TL eqs)))
                       (HD eqs)) =
                 SOME ans
                 ==> LOOPFREE ans /\
                     CONFLICTFREE ans /\
                     (!i.
                          unifies i
                          (APPEND (MAP (\(x,t). V x,t) env) eqs) =
                          unifies i (MAP (\(x,t). V x,t) ans))) [235]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "s:term")
     (X_CHOOSE_THEN (parse_term "t:term")
        (X_CHOOSE_THEN (parse_term "oth:(term#term)list") SUBST_ALL_TAC)))),4,7,6,17;
        (?h t. eqs = CONS h t)
        ==> ((if eqs = []
              then SOME env
              else tpcases
                   (\f fargs g gargs.
                        if f = g /\ LENGTH fargs = LENGTH gargs
                        then unify
                             (env,APPEND (ZIP fargs gargs) (TL eqs))
                        else NONE)
                   (\x t.
                        if MEM x (MAP FST env)
                        then unify (env,CONS (ASSOC x env,t) (TL eqs))
                        else if istriv env x t = Exception
                             then NONE
                             else if istriv env x t = TT
                                  then unify (env,TL eqs)
                                  else unify (CONS (x,t) env,TL eqs))
                   (\f args x.
                        unify (env,CONS (V x,Fn f args) (TL eqs)))
                   (HD eqs)) =
             NONE
             ==> (!i.
                      ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
            (!ans.
                 (if eqs = []
                  then SOME env
                  else tpcases
                       (\f fargs g gargs.
                            if f = g /\ LENGTH fargs = LENGTH gargs
                            then unify
                                 (env,
                                  APPEND (ZIP fargs gargs) (TL eqs))
                            else NONE)
                       (\x t.
                            if MEM x (MAP FST env)
                            then unify
                                 (env,CONS (ASSOC x env,t) (TL eqs))
                            else if istriv env x t = Exception
                                 then NONE
                                 else if istriv env x t = TT
                                      then unify (env,TL eqs)
                                      else unify
                                           (CONS (x,t) env,TL eqs))
                       (\f args x.
                            unify (env,CONS (V x,Fn f args) (TL eqs)))
                       (HD eqs)) =
                 SOME ans
                 ==> LOOPFREE ans /\
                     CONFLICTFREE ans /\
                     (!i.
                          unifies i
                          (APPEND (MAP (\(x,t). V x,t) env) eqs) =
                          unifies i (MAP (\(x,t). V x,t) ans))) [236]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [EXISTS_PAIR_THM]),4,7,6,235;
        eqs = [] \/ (?h t. eqs = CONS h t)
        ==> ((if eqs = []
              then SOME env
              else tpcases
                   (\f fargs g gargs.
                        if f = g /\ LENGTH fargs = LENGTH gargs
                        then unify
                             (env,APPEND (ZIP fargs gargs) (TL eqs))
                        else NONE)
                   (\x t.
                        if MEM x (MAP FST env)
                        then unify (env,CONS (ASSOC x env,t) (TL eqs))
                        else if istriv env x t = Exception
                             then NONE
                             else if istriv env x t = TT
                                  then unify (env,TL eqs)
                                  else unify (CONS (x,t) env,TL eqs))
                   (\f args x.
                        unify (env,CONS (V x,Fn f args) (TL eqs)))
                   (HD eqs)) =
             NONE
             ==> (!i.
                      ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
            (!ans.
                 (if eqs = []
                  then SOME env
                  else tpcases
                       (\f fargs g gargs.
                            if f = g /\ LENGTH fargs = LENGTH gargs
                            then unify
                                 (env,
                                  APPEND (ZIP fargs gargs) (TL eqs))
                            else NONE)
                       (\x t.
                            if MEM x (MAP FST env)
                            then unify
                                 (env,CONS (ASSOC x env,t) (TL eqs))
                            else if istriv env x t = Exception
                                 then NONE
                                 else if istriv env x t = TT
                                      then unify (env,TL eqs)
                                      else unify
                                           (CONS (x,t) env,TL eqs))
                       (\f args x.
                            unify (env,CONS (V x,Fn f args) (TL eqs)))
                       (HD eqs)) =
                 SOME ans
                 ==> LOOPFREE ans /\
                     CONFLICTFREE ans /\
                     (!i.
                          unifies i
                          (APPEND (MAP (\(x,t). V x,t) env) eqs) =
                          unifies i (MAP (\(x,t). V x,t) ans))) [237]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC)),4,7,6,8,236;
        ((if eqs = []
          then SOME env
          else tpcases
               (\f fargs g gargs.
                    if f = g /\ LENGTH fargs = LENGTH gargs
                    then unify (env,APPEND (ZIP fargs gargs) (TL eqs))
                    else NONE)
               (\x t.
                    if MEM x (MAP FST env)
                    then unify (env,CONS (ASSOC x env,t) (TL eqs))
                    else if istriv env x t = Exception
                         then NONE
                         else if istriv env x t = TT
                              then unify (env,TL eqs)
                              else unify (CONS (x,t) env,TL eqs))
               (\f args x. unify (env,CONS (V x,Fn f args) (TL eqs)))
               (HD eqs)) =
         NONE
         ==> (!i. ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
        (!ans.
             (if eqs = []
              then SOME env
              else tpcases
                   (\f fargs g gargs.
                        if f = g /\ LENGTH fargs = LENGTH gargs
                        then unify
                             (env,APPEND (ZIP fargs gargs) (TL eqs))
                        else NONE)
                   (\x t.
                        if MEM x (MAP FST env)
                        then unify (env,CONS (ASSOC x env,t) (TL eqs))
                        else if istriv env x t = Exception
                             then NONE
                             else if istriv env x t = TT
                                  then unify (env,TL eqs)
                                  else unify (CONS (x,t) env,TL eqs))
                   (\f args x.
                        unify (env,CONS (V x,Fn f args) (TL eqs)))
                   (HD eqs)) =
             SOME ans
             ==> LOOPFREE ans /\
                 CONFLICTFREE ans /\
                 (!i.
                      unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs) =
                      unifies i (MAP (\(x,t). V x,t) ans))) [238]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "eqs:(term#term)list") list_CASES)),4,7,6,237;
        ((if ~LOOPFREE (FST (env,eqs))
          then NONE
          else if SND (env,eqs) = []
               then SOME (FST (env,eqs))
               else tpcases
                    (\f fargs g gargs.
                         if f = g /\ LENGTH fargs = LENGTH gargs
                         then unify
                              (FST (env,eqs),
                               APPEND (ZIP fargs gargs)
                               (TL (SND (env,eqs))))
                         else NONE)
                    (\x t.
                         if MEM x (MAP FST (FST (env,eqs)))
                         then unify
                              (FST (env,eqs),
                               CONS (ASSOC x (FST (env,eqs)),t)
                               (TL (SND (env,eqs))))
                         else if istriv (FST (env,eqs)) x t = Exception
                              then NONE
                              else if istriv (FST (env,eqs)) x t = TT
                                   then unify
                                        (FST (env,eqs),
                                         TL (SND (env,eqs)))
                                   else unify
                                        (CONS (x,t) (FST (env,eqs)),
                                         TL (SND (env,eqs))))
                    (\f args x.
                         unify
                         (FST (env,eqs),
                          CONS (V x,Fn f args) (TL (SND (env,eqs)))))
                    (HD (SND (env,eqs)))) =
         NONE
         ==> (!i. ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
        (!ans.
             (if ~LOOPFREE (FST (env,eqs))
              then NONE
              else if SND (env,eqs) = []
                   then SOME (FST (env,eqs))
                   else tpcases
                        (\f fargs g gargs.
                             if f = g /\ LENGTH fargs = LENGTH gargs
                             then unify
                                  (FST (env,eqs),
                                   APPEND (ZIP fargs gargs)
                                   (TL (SND (env,eqs))))
                             else NONE)
                        (\x t.
                             if MEM x (MAP FST (FST (env,eqs)))
                             then unify
                                  (FST (env,eqs),
                                   CONS (ASSOC x (FST (env,eqs)),t)
                                   (TL (SND (env,eqs))))
                             else if istriv (FST (env,eqs)) x t =
                                     Exception
                                  then NONE
                                  else if istriv (FST (env,eqs)) x t =
                                          TT
                                       then unify
                                            (FST (env,eqs),
                                             TL (SND (env,eqs)))
                                       else unify
                                            (CONS (x,t) (FST (env,eqs)),
                                             TL (SND (env,eqs))))
                        (\f args x.
                             unify
                             (FST (env,eqs),
                              CONS (V x,Fn f args) (TL (SND (env,eqs)))))
                        (HD (SND (env,eqs)))) =
             SOME ans
             ==> LOOPFREE ans /\
                 CONFLICTFREE ans /\
                 (!i.
                      unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs) =
                      unifies i (MAP (\(x,t). V x,t) ans))) [239]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [FST; SND]),4,7,6,238;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [unify_raw]),4,7,6,239;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),4,5;
    (!env' eqs'.
    CALLORDER (env',eqs') (env,eqs)
    ==> LOOPFREE (FST (env',eqs')) /\ CONFLICTFREE (FST (env',eqs'))
    ==> (unify (env',eqs') = NONE
    ==> (!i.
             ~unifies i
              (APPEND (MAP (\(x,t). V x,t) (FST (env',eqs')))
              (SND (env',eqs'))))) /\
    (!ans.
        unify (env',eqs') = SOME ans
        ==> LOOPFREE ans /\
            CONFLICTFREE ans /\
            (!i.
                 unifies i
                 (APPEND (MAP (\(x,t). V x,t) (FST (env',eqs')))
                 (SND (env',eqs'))) =
                 unifies i (MAP (\(x,t). V x,t) ans))))
    ==> LOOPFREE (FST (env,eqs)) /\ CONFLICTFREE (FST (env,eqs))
    ==> (unify (env,eqs) = NONE
    ==> (!i.
        ~unifies i
         (APPEND (MAP (\(x,t). V x,t) (FST (env,eqs))) (SND (env,eqs))))) /\
    (!ans.
    unify (env,eqs) = SOME ans
    ==> LOOPFREE ans /\
       CONFLICTFREE ans /\
       (!i.
            unifies i
            (APPEND (MAP (\(x,t). V x,t) (FST (env,eqs)))
            (SND (env,eqs))) =
            unifies i (MAP (\(x,t). V x,t) ans))) [240]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FST; SND]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o)
     ((o) MP_TAC
        (GENL
           [parse_term "env':(num#term)list";
           parse_term "eqs':(term#term)list"]))
     (SPEC (parse_term "env':(num#term)list,eqs':(term#term)list")))),240;
  !p1 p2.
      (!y.
           CALLORDER y (p1,p2)
           ==> LOOPFREE (FST y) /\ CONFLICTFREE (FST y)
           ==> (unify y = NONE
                ==> (!i.
                         ~unifies i
                          (APPEND (MAP (\(x,t). V x,t) (FST y))
                          (SND y)))) /\
               (!ans.
                    unify y = SOME ans
                    ==> LOOPFREE ans /\
                        CONFLICTFREE ans /\
                        (!i.
                             unifies i
                             (APPEND (MAP (\(x,t). V x,t) (FST y))
                             (SND y)) =
                             unifies i (MAP (\(x,t). V x,t) ans))))
      ==> LOOPFREE (FST (p1,p2)) /\ CONFLICTFREE (FST (p1,p2))
      ==> (unify (p1,p2) = NONE
           ==> (!i.
                    ~unifies i
                     (APPEND (MAP (\(x,t). V x,t) (FST (p1,p2)))
                     (SND (p1,p2))))) /\
          (!ans.
               unify (p1,p2) = SOME ans
               ==> LOOPFREE ans /\
                   CONFLICTFREE ans /\
                   (!i.
                        unifies i
                        (APPEND (MAP (\(x,t). V x,t) (FST (p1,p2)))
                        (SND (p1,p2))) =
                        unifies i (MAP (\(x,t). V x,t) ans))) [241] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "env:(num#term)list"; parse_term "eqs:(term#term)list"]),2;
  !pr.
      (!y.
           CALLORDER y pr
           ==> LOOPFREE (FST y) /\ CONFLICTFREE (FST y)
           ==> (unify y = NONE
                ==> (!i.
                         ~unifies i
                          (APPEND (MAP (\(x,t). V x,t) (FST y))
                          (SND y)))) /\
               (!ans.
                    unify y = SOME ans
                    ==> LOOPFREE ans /\
                        CONFLICTFREE ans /\
                        (!i.
                             unifies i
                             (APPEND (MAP (\(x,t). V x,t) (FST y))
                             (SND y)) =
                             unifies i (MAP (\(x,t). V x,t) ans))))
      ==> LOOPFREE (FST pr) /\ CONFLICTFREE (FST pr)
      ==> (unify pr = NONE
           ==> (!i.
                    ~unifies i
                     (APPEND (MAP (\(x,t). V x,t) (FST pr)) (SND pr)))) /\
          (!ans.
               unify pr = SOME ans
               ==> LOOPFREE ans /\
                   CONFLICTFREE ans /\
                   (!i.
                        unifies i
                        (APPEND (MAP (\(x,t). V x,t) (FST pr))
                        (SND pr)) =
                        unifies i (MAP (\(x,t). V x,t) ans))) [242]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [FORALL_PAIR_THM]),241;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REWRITE_RULE [WF_IND] WF_CALLORDER)),242;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Constructively show that unifiers exist via "solve".                      *)
(* ------------------------------------------------------------------------- *)

let THE = new_recursive_definition option_RECURSION
  `THE(SOME x) = x`;;

let unifier = new_definition
  `unifier env =
     let sol = SOLVE [] env in ITLIST valmod sol V`;;

let ITLIST_VALMOD_LEMMA = Miz3_inline.prove
 (`!env x. CONFLICTFREE(env)
           ==> !t. (ITLIST valmod env V x = t) <=>
                   MEM (x,t) env \/ (t = V x) /\ ~(MEM x (MAP FST env))`,
  ("@binding:Logic/unif.ml:1626:4:ITLIST_VALMOD_LEMMA:0", {miz|!env x.
    CONFLICTFREE env
    ==> (!t.
             (ITLIST valmod env V x = t) =
             (MEM (x,t) env \/ t = V x /\ ~MEM x (MAP FST env))) [1]
proof
  !x env.
      CONFLICTFREE env
      ==> (!t.
               (ITLIST valmod env V x = t) =
               (MEM (x,t) env \/ t = V x /\ ~MEM x (MAP FST env))) [2]
  proof
    let x be num;
    let env be (num#term)list;
    0 <= 1 ==> (!t. (V x = t) = t = V x) [3] by MESON_TAC [];
    LENGTH (FILTER (\(y,s). y = x) ([] :(num#term)list)) <= 1
    ==> (!t.
    (ITLIST valmod ([] :(num#term)list) V x = t) =
    (MEM (x,t) ([] :(num#term)list) \/
    t = V x /\ ~MEM x (MAP FST ([] :(num#term)list)))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FILTER; LENGTH; ITLIST; MAP; MEM]),3;
    !h t.
    (LENGTH (FILTER (\(y,s). y = x) t) <= 1
    ==> (!t'.
        (ITLIST valmod t V x = t') =
        (MEM (x,t') t \/ t' = V x /\ ~MEM x (MAP FST t))))
    ==> LENGTH (FILTER (\(y,s). y = x) (CONS h t)) <= 1
    ==> (!t'.
       (ITLIST valmod (CONS h t) V x = t') =
       (MEM (x,t') (CONS h t) \/
        t' = V x /\ ~MEM x (MAP FST (CONS h t)))) [5]
    proof
      let h be num#term;
      let t be (num#term)list;
      assume LENGTH (FILTER (\(y,s). y = x) t) <= 1
             ==> (!t'.
                      (ITLIST valmod t V x = t') =
                      (MEM (x,t') t \/ t' = V x /\ ~MEM x (MAP FST t))) [6];
      !z s.
          LENGTH
          (if (\(y,s). y = x) (z,s)
           then CONS (z,s) (FILTER (\(y,s). y = x) t)
           else FILTER (\(y,s). y = x) t) <=
          1
          ==> (!t'.
                   (valmod (z,s) (ITLIST valmod t V) x = t') =
                   ((x,t' = z,s \/ MEM (x,t') t) \/
                    t' = V x /\ ~(x = FST (z,s) \/ MEM x (MAP FST t)))) [7]
      proof
        let z be num;
        let s be term;
        z = x
        ==> LENGTH
            (if z = x
             then CONS (z,s) (FILTER (\(y,s). y = x) t)
             else FILTER (\(y,s). y = x) t) <=
            1
        ==> (!t'.
                 (valmod (z,s) (ITLIST valmod t V) x = t') =
                 ((x,t' = z,s \/ MEM (x,t') t) \/
                  t' = V x /\ ~(x = FST (z,s) \/ MEM x (MAP FST t)))) [8]
        proof
          assume z = x [9];
          !t'.
              FILTER (\(y,s). y = x) t = []
              ==> (s = t') = (t' = s \/ MEM (x,t') t) [10]
          proof
            let t' be term;
            MEM (x,t') (FILTER (\(y,s). y = x) t) = MEM (x,t') []
            ==> ~MEM (x,t') t [11]
              by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MEM; MEM_FILTER]),6,9;
            FILTER (\(y,s). y = x) t = [] ==> ~MEM (x,t') t [12]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "MEM (x:num,t':term)")))),6,9,11;
            (s = t') = t' = s [13]
              by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EQ_SYM_EQ]),6,9;
            (FILTER (\(y,s). y = x) t = [] ==> ~MEM (x,t') t) /\
            (s = t') = t' = s [14]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),6,9,12,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> ~c) /\\ (b <=> b') ==> a ==> (b <=> b' \\/ c)"))),6,9,14;
          !t'.
              FILTER (\(y,s). y = x) t = []
              ==> (s = t') = (t' = s \/ MEM (x,t') t) [15]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),6,9,10;
          FILTER (\(y,s). y = x) t = []
          ==> (!t'. (s = t') = (t' = s \/ MEM (x,t') t)) [16]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RIGHT_IMP_FORALL_THM]),6,9,15;
          SUC (LENGTH (FILTER (\(y,s). y = x) t)) <= 1
          ==> (!t'. (s = t') = (t' = s \/ MEM (x,t') t)) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC n <= 1 <=> (n = 0)"); LENGTH_EQ_NIL]),6,9,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PAIR_EQ; LENGTH; valmod]),6,9,17;
        ~(z = x)
        ==> LENGTH
            (if z = x
             then CONS (z,s) (FILTER (\(y,s). y = x) t)
             else FILTER (\(y,s). y = x) t) <=
            1
        ==> (!t'.
                 (valmod (z,s) (ITLIST valmod t V) x = t') =
                 ((x,t' = z,s \/ MEM (x,t') t) \/
                  t' = V x /\ ~(x = FST (z,s) \/ MEM x (MAP FST t)))) [18]
        proof
          assume ~(z = x) [19];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PAIR_EQ; LENGTH; valmod]),6,19;
        LENGTH
        (if z = x
         then CONS (z,s) (FILTER (\(y,s). y = x) t)
         else FILTER (\(y,s). y = x) t) <=
        1
        ==> (!t'.
                 (valmod (z,s) (ITLIST valmod t V) x = t') =
                 ((x,t' = z,s \/ MEM (x,t') t) \/
                  t' = V x /\ ~(x = FST (z,s) \/ MEM x (MAP FST t)))) [20]
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "z = x:num")),6,8,18;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV)),6,20;
      !p1 p2.
          LENGTH
          (if (\(y,s). y = x) (p1,p2)
           then CONS (p1,p2) (FILTER (\(y,s). y = x) t)
           else FILTER (\(y,s). y = x) t) <=
          1
          ==> (!t'.
                   (valmod (p1,p2) (ITLIST valmod t V) x = t') =
                   ((x,t' = p1,p2 \/ MEM (x,t') t) \/
                    t' = V x /\ ~(x = FST (p1,p2) \/ MEM x (MAP FST t)))) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "z:num"; parse_term "s:term"]),6,7;
      !h.
          LENGTH
          (if (\(y,s). y = x) h
           then CONS h (FILTER (\(y,s). y = x) t)
           else FILTER (\(y,s). y = x) t) <=
          1
          ==> (!t'.
                   (valmod h (ITLIST valmod t V) x = t') =
                   ((x,t' = h \/ MEM (x,t') t) \/
                    t' = V x /\ ~(x = FST h \/ MEM x (MAP FST t)))) [22]
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [FORALL_PAIR_THM]),6,21;
      LENGTH
      (if (\(y,s). y = x) h
       then CONS h (FILTER (\(y,s). y = x) t)
       else FILTER (\(y,s). y = x) t) <=
      1
      ==> (!t'.
               (valmod h (ITLIST valmod t V) x = t') =
               ((x,t' = h \/ MEM (x,t') t) \/
                t' = V x /\ ~(x = FST h \/ MEM x (MAP FST t)))) [23]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "h:num#term"), (parse_term "h:num#term"))),6,22;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FILTER; LENGTH; ITLIST; MAP; MEM]),6,23;
    !env.
    LENGTH (FILTER (\(y,s). y = x) env) <= 1
    ==> (!t.
       (ITLIST valmod env V x = t) =
       (MEM (x,t) env \/ t = V x /\ ~MEM x (MAP FST env))) [24]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
    LENGTH (FILTER (\(y,s). y = x) env) <= 1
    ==> (!t.
    (ITLIST valmod env V x = t) =
    (MEM (x,t) env \/ t = V x /\ ~MEM x (MAP FST env))) [25]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC
  ((parse_term "env:(num#term)list"), (parse_term "env:(num#term)list"))),24;
    (!x. LENGTH (FILTER (\(y,s). y = x) env) <= 1)
    ==> (!t.
    (ITLIST valmod env V x = t) =
    (MEM (x,t) env \/ t = V x /\ ~MEM x (MAP FST env))) [26]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x:num")))),25;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONFLICTFREE]),26;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let UNIFIER_WORKS = Miz3_inline.prove
 (`!env. LOOPFREE(env) /\ CONFLICTFREE(env)
         ==> unifies (unifier env) (MAP (\(x,t). V x,t) env)`,
  ("@binding:Logic/unif.ml:1650:4:UNIFIER_WORKS:0", {miz|forall env.
    LOOPFREE env /\ CONFLICTFREE env
    ==> unifies (unifier env) (MAP (\(x,t). V x,t) env)
proof
  let env be (num#term)list;
  assume LOOPFREE env /\ CONFLICTFREE env [hyp];
  now [sufficient2]
    let sol be (num#term)list;
    assume SOLVE [] env = sol [hyp2];
    thus unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) env)
    proof
      CONFLICTFREE sol /\
      (forall i.
           (forall x t. MEM (x,t) env ==> i x = termsubst i t) <=>
           (forall x t. MEM (x,t) sol ==> i x = termsubst i t)) /\
      (forall x y s t. MEM (x,t) sol /\ MEM (y,s) sol ==> ~(x IN FVT s))
      ==> unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) env) [sufficient4]
      proof
        set i = ITLIST valmod sol V [definition];
        ITLIST valmod sol V = i [fold] by SYM, definition;
        now [sufficient5]
          assume CONFLICTFREE sol [hyp3];
          thus (forall i.
               (forall x t. MEM (x,t) env ==> i x = termsubst i t) <=>
               (forall x t. MEM (x,t) sol ==> i x = termsubst i t)) /\
          (forall x y s t. MEM (x,t) sol /\ MEM (y,s) sol ==> ~(x IN FVT s))
          ==> unifies i (MAP (\(x,t). V x,t) env)
          proof
            now [sufficient6]
              assume (forall x t. MEM (x,t) env ==> i x = termsubst i t) <=>
              (forall x t. MEM (x,t) sol ==> i x = termsubst i t) [hyp4];
              thus (forall x y s t. MEM (x,t) sol /\ MEM (y,s) sol ==> ~(x IN FVT s))
              ==> unifies i (MAP (\(x,t). V x,t) env)
              proof
                assume forall x y s t. MEM (x,t) sol /\ MEM (y,s) sol ==> ~(x IN FVT s) [hyp5];
                now [sufficient14]
                  let x be num;
                  let t be term;
                  thus MEM (x,t) sol ==> i x = termsubst i t
                  proof
                    assume MEM (x,t) sol [hyp6];
                    now [sufficient20]
                      let z be num;
                      thus z IN FVT t ==> i z = V z
                      proof
                        assume z IN FVT t [hyp7];
                        ~(exists x. MEM x sol /\ z = FST x) [sufficient24] by (ONCE_REWRITE_TAC [EXISTS_PAIR_THM] THEN ASM_MESON_TAC [FST]), hyp, hyp2, fold, hyp3, hyp4, hyp5, hyp6, hyp7;
                        ~MEM z (MAP FST sol) [sufficient23] by REWRITE_TAC [MEM_MAP], sufficient24;
                        MEM (z,V z) sol \/ ~MEM z (MAP FST sol) [sufficient22] by DISJ2_TAC, hyp, hyp2, fold, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient23;
                        ITLIST valmod sol V z = V z [sufficient21] by ASM_SIMP_TAC [ITLIST_VALMOD_LEMMA], hyp, hyp2, fold, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient22;
                      qed by EXPAND_TAC "i", hyp, hyp2, fold, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient21;
                    end;
                    forall x. x IN FVT t ==> i x = V x [sufficient19] by X_GEN_TAC `z:num`, hyp, hyp2, fold, hyp3, hyp4, hyp5, hyp6, sufficient20;
                    termsubst i t = termsubst V t [sufficient18] by MATCH_MP_TAC TERMSUBST_VALUATION, sufficient19;
                    termsubst i t = t [sufficient17] by GEN_REWRITE_TAC RAND_CONV [GSYM TERMSUBST_TRIV], hyp, hyp2, fold, hyp3, hyp4, hyp5, hyp6, sufficient18;
                    MEM (x,termsubst i t) sol \/
                    termsubst i t = V x /\ ~MEM x (MAP FST sol) [sufficient16] by SUBGOAL_THEN `termsubst i t = t`
                      (fun th -> ASM_REWRITE_TAC [th]), hyp, hyp2, fold, hyp3, hyp4, hyp5, hyp6, sufficient17;
                    ITLIST valmod sol V x = termsubst (ITLIST valmod sol V) t [sufficient15] by ASM_SIMP_TAC [ITLIST_VALMOD_LEMMA], hyp, hyp2, fold, hyp3, hyp4, hyp5, hyp6, sufficient16;
                  qed by EXPAND_TAC "i", hyp, hyp2, fold, hyp3, hyp4, hyp5, hyp6, sufficient15;
                end;
                forall p1 p2. MEM (p1,p2) sol ==> i p1 = termsubst i p2 [sufficient13] by MAP_EVERY X_GEN_TAC [`x:num`; `t:term`], hyp, hyp2, fold, hyp3, hyp4, hyp5, sufficient14;
                forall p1 p2. MEM (p1,p2) env ==> i p1 = termsubst i p2 [sufficient12] by ASM_REWRITE_TAC [], hyp, hyp2, fold, hyp3, hyp4, hyp5, sufficient13;
                forall p1 p2.
                    MEM (p1,p2) env ==> (\(p1,p2). i p1 = termsubst i p2) (p1,p2) [sufficient11] by CONV_TAC (REDEPTH_CONV GEN_BETA_CONV), hyp, hyp2, fold, hyp3, hyp4, hyp5, sufficient12;
                forall x. MEM x env ==> (\(p1,p2). i p1 = termsubst i p2) x [sufficient10] by GEN_REWRITE_TAC I [FORALL_PAIR_THM], hyp, hyp2, fold, hyp3, hyp4, hyp5, sufficient11;
                ALL (\(p1,p2). termsubst i (V p1) = termsubst i p2) env [sufficient9] by REWRITE_TAC [termsubst; GSYM ALL_MEM], sufficient10;
                ALL
                (\(p1,p2).
                     (\x. (\(s,t). termsubst i s = termsubst i t) ((\(x,t). V x,t) x))
                     (p1,p2))
                env [sufficient8] by REWRITE_TAC [], sufficient9;
                ALL (\x. (\(s,t). termsubst i s = termsubst i t) ((\(x,t). V x,t) x))
                env [sufficient7] by GEN_REWRITE_TAC LAND_CONV [GSYM PAIRED_ETA_THM], hyp, hyp2, fold, hyp3, hyp4, hyp5, sufficient8;
              qed by REWRITE_TAC [unifies; ALL_MAP; o_DEF], sufficient7;
            end;
          qed by DISCH_THEN
            (CONJUNCTS_THEN2 ((o) ASSUME_TAC (SPEC `i:num->term`)) MP_TAC), hyp, hyp2, fold, hyp3, sufficient6;
        end;
        CONFLICTFREE sol /\
        (forall i.
             (forall x t. MEM (x,t) env ==> i x = termsubst i t) <=>
             (forall x t. MEM (x,t) sol ==> i x = termsubst i t)) /\
        (forall x y s t. MEM (x,t) sol /\ MEM (y,s) sol ==> ~(x IN FVT s))
        ==> unifies i (MAP (\(x,t). V x,t) env) [result] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, hyp2, fold, sufficient5;
      qed by SUBS, definition, result;
      (LOOPFREE env /\ CONFLICTFREE env
       ==> CONFLICTFREE (SOLVE [] env) /\
           (forall i.
                (forall x t. MEM (x,t) env ==> i x = termsubst i t) <=>
                (forall x t.
                     MEM (x,t) (SOLVE [] env) ==> i x = termsubst i t)) /\
           (forall x y s t.
                MEM (x,t) (SOLVE [] env) /\ MEM (y,s) (SOLVE [] env)
                ==> ~(x IN FVT s)))
      ==> unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) env) [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
    qed by MP_TAC (SPEC `env:(num#term)list` SOLVE_WORKS), hyp, hyp2, sufficient3;
  end;
  unifies (let sol = SOLVE [] env in ITLIST valmod sol V)
  (MAP (\(x,t). V x,t) env) [sufficient] by LET_TAC, hyp, sufficient2;
qed by REWRITE_TAC [unifier], sufficient;
|miz}));;

let UNIFIER_MGU = Miz3_inline.prove
 (`!env. LOOPFREE(env) /\ CONFLICTFREE(env)
         ==> !i. unifies i (MAP (\(x,t). V x,t) env)
                 ==> (termsubst i =
                      termsubst i o
                      termsubst (ITLIST valmod env V))`,
  ("@binding:Logic/unif.ml:1674:4:UNIFIER_MGU:0", {miz|!env.
    LOOPFREE env /\ CONFLICTFREE env
    ==> (!i.
             unifies i (MAP (\(x,t). V x,t) env)
             ==> termsubst i =
                 termsubst i o termsubst (ITLIST valmod env V)) [1]
proof
  !i env.
      unifies i (MAP (\(x,t). V x,t) env)
      ==> CONFLICTFREE env
      ==> LOOPFREE env
      ==> termsubst i = termsubst i o termsubst (ITLIST valmod env V) [2]
  proof
    let i be num->term;
    let env be (num#term)list;
    assume unifies i (MAP (\(x,t). V x,t) env) [3];
    assume CONFLICTFREE env [4];
    assume LOOPFREE env [5];
    !s. termsubst i s = termsubst i (termsubst (ITLIST valmod env V) s) [6]
    proof
      let s be term;
      !y. y IN FVT s ==> i y = (termsubst i o ITLIST valmod env V) y [7]
      proof
        let y be num;
        ALL (\(p1,p2). i p1 = termsubst i p2) []
        ==> i y = termsubst i (ITLIST valmod [] V y) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ITLIST; TERMSUBST_TRIV; termsubst]),5,4;
        !h t.
            (ALL (\(p1,p2). i p1 = termsubst i p2) t
             ==> i y = termsubst i (ITLIST valmod t V y))
            ==> ALL (\(p1,p2). i p1 = termsubst i p2) (CONS h t)
            ==> i y = termsubst i (ITLIST valmod (CONS h t) V y) [9]
        proof
          let h be num#term;
          let t be (num#term)list;
          assume ALL (\(p1,p2). i p1 = termsubst i p2) t
                 ==> i y = termsubst i (ITLIST valmod t V y) [10];
          !z s.
              ALL (\(p1,p2). i p1 = termsubst i p2) (CONS (z,s) t)
              ==> i y =
                  termsubst i (valmod (z,s) (ITLIST valmod t V) y) [11]
          proof
            let z be num;
            let s be term;
            y = z
            ==> i z = termsubst i s /\
                ALL (\(p1,p2). i p1 = termsubst i p2) t
            ==> i y = termsubst i s [12]
            proof
              assume y = z [13];
              ALL (\(p1,p2). i p1 = termsubst i p2) t
              ==> termsubst i (ITLIST valmod t V y) = i y [14]
              proof
                assume ALL (\(p1,p2). i p1 = termsubst i p2) t [15];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),5,4,10,15;
              i y = termsubst i s /\
              ALL (\(p1,p2). i p1 = termsubst i p2) t
              ==> termsubst i (ITLIST valmod t V y) = termsubst i s [16]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) SUBST_ALL_TAC SYM) ASSUME_TAC)),5,4,10,14;
              i z = termsubst i s /\
              ALL (\(p1,p2). i p1 = termsubst i p2) t
              ==> termsubst i (ITLIST valmod t V z) = termsubst i s [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "y = z:num") ((o) SUBST_ALL_TAC SYM)),5,4,10,13,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC []),5,4,10,13,17;
            ~(y = z)
            ==> i z = termsubst i s /\
                ALL (\(p1,p2). i p1 = termsubst i p2) t
            ==> i y = termsubst i (ITLIST valmod t V y) [18]
            proof
              assume ~(y = z) [19];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),5,4,10,19;
            i z = termsubst i s /\
            ALL (\(p1,p2). i p1 = termsubst i p2) t
            ==> i y =
                termsubst i (if y = z then s else ITLIST valmod t V y) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),5,4,10,12,18;
            i z = termsubst i s /\
            ALL (\(p1,p2). i p1 = termsubst i p2) t
            ==> i y = termsubst i (valmod (z,s) (ITLIST valmod t V) y) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valmod]),5,4,10,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [unifies; ALL; MAP]),5,4,10,21;
          !p1 p2.
              ALL (\(p1,p2). i p1 = termsubst i p2) (CONS (p1,p2) t)
              ==> i y =
                  termsubst i (valmod (p1,p2) (ITLIST valmod t V) y) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "z:num"; parse_term "s:term"]),5,4,10,11;
          !h.
              ALL (\(p1,p2). i p1 = termsubst i p2) (CONS h t)
              ==> i y = termsubst i (valmod h (ITLIST valmod t V) y) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [FORALL_PAIR_THM]),5,4,10,22;
          ALL (\(p1,p2). i p1 = termsubst i p2) (CONS h t)
          ==> i y = termsubst i (valmod h (ITLIST valmod t V) y) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "h:num#term"), (parse_term "h:num#term"))),5,4,10,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ITLIST; TERMSUBST_TRIV; termsubst]),5,4,10,24;
        !env.
            ALL (\(p1,p2). i p1 = termsubst i p2) env
            ==> i y = termsubst i (ITLIST valmod env V y) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),5,4,8,9;
        !env.
            ALL (\(p1,p2). termsubst i (V p1) = termsubst i p2) env
            ==> i y = termsubst i (ITLIST valmod env V y) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [termsubst]),5,4,25;
        ALL (\(p1,p2). termsubst i (V p1) = termsubst i p2) env
        ==> i y = termsubst i (ITLIST valmod env V y) [27]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC
  ((parse_term "env:(num#term)list"), (parse_term "env:(num#term)list"))),5,4,26;
        ALL
        (\(p1,p2).
             (\x.
                  (\(s,t). termsubst i s = termsubst i t)
                  ((\(x,t). V x,t) x))
             (p1,p2))
        env
        ==> i y = termsubst i (ITLIST valmod env V y) [28]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [])),5,4,27;
        ALL
        (\x.
             (\(s,t). termsubst i s = termsubst i t)
             ((\(x,t). V x,t) x))
        env
        ==> i y = termsubst i (ITLIST valmod env V y) [29]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC (funpow 2 LAND_CONV) [GSYM PAIRED_ETA_THM]),5,4,28;
        unifies i (MAP (\(x,t). V x,t) env)
        ==> i y = termsubst i (ITLIST valmod env V y) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [unifies; ALL_MAP; o_DEF]),5,4,29;
        i y = termsubst i (ITLIST valmod env V y) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "unifies i (MAP (\\(x,t). V x,t) env)")),5,4,3,30;
        i y = (termsubst i o ITLIST valmod env V) y [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [o_THM]),5,4,3,31;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,32;
      !x. x IN FVT s ==> i x = (termsubst i o ITLIST valmod env V) x [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),5,4,3,7;
      termsubst i s = termsubst (termsubst i o ITLIST valmod env V) s [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_VALUATION),5,4,3,33;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_TERMSUBST]),5,4,3,34;
    !x. termsubst i x = termsubst i (termsubst (ITLIST valmod env V) x) [35]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "s:term")),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),5,4,3,35;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence we can strengthen the main theorem.                                 *)
(* ------------------------------------------------------------------------- *)

let UNIFY_WORKS = Miz3_inline.prove
 (`!env eqs.
     LOOPFREE(env) /\ CONFLICTFREE(env)
     ==> ((unify (env,eqs) = NONE)
          ==> !i. ~(unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
         ((unify (env,eqs) = SOME ans)
          ==> LOOPFREE(ans) /\ CONFLICTFREE(ans) /\
              unifies (unifier ans) (APPEND (MAP (\(x,t). V x,t) env) eqs) /\
              !i. unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs)
                  ==> (termsubst i = termsubst i o termsubst (unifier ans)))`,
  ("@binding:Logic/unif.ml:1706:4:UNIFY_WORKS:0", {miz|parameter ans be (num#term)list;
!env eqs. (LOOPFREE env /\ CONFLICTFREE env
==> (unify (env,eqs) = NONE
     ==> (forall i. ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
    (unify (env,eqs) = SOME ans
     ==> LOOPFREE ans /\
         CONFLICTFREE ans /\
         unifies (unifier ans) (APPEND (MAP (\(x,t). V x,t) env) eqs) /\
         (forall i.
              unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs)
              ==> termsubst i = termsubst i o termsubst (unifier ans))))
proof
  let env be (num#term)list;
  let eqs be (term#term)list;
  assume LOOPFREE env /\ CONFLICTFREE env [hyp];
  LOOPFREE env [part] by MESON_TAC, hyp;
  CONFLICTFREE env [part2] by MESON_TAC, hyp;
  (unify (env,eqs) = NONE
   ==> (forall i. ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
  (forall ans.
       unify (env,eqs) = SOME ans
       ==> LOOPFREE ans /\
           CONFLICTFREE ans /\
           (forall i.
                unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs) <=>
                unifies i (MAP (\(x,t). V x,t) ans)))
  ==> (unify (env,eqs) = NONE
       ==> (forall i. ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
      (unify (env,eqs) = SOME ans
       ==> LOOPFREE ans /\
           CONFLICTFREE ans /\
           unifies (unifier ans) (APPEND (MAP (\(x,t). V x,t) env) eqs) /\
           (forall i.
                unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs)
                ==> termsubst i = termsubst i o termsubst (unifier ans))) [sufficient2]
  proof
    assume (unify (env,eqs) = NONE
     ==> (forall i. ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
    (forall ans.
         unify (env,eqs) = SOME ans
         ==> LOOPFREE ans /\
             CONFLICTFREE ans /\
             (forall i.
                  unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs) <=>
                  unifies i (MAP (\(x,t). V x,t) ans))) [hyp2];
    unify (env,eqs) = NONE
    ==> (forall i. ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs)) [part3] by MESON_TAC, hyp2;
    forall ans.
        unify (env,eqs) = SOME ans
        ==> LOOPFREE ans /\
            CONFLICTFREE ans /\
            (forall i.
                 unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs) <=>
                 unifies i (MAP (\(x,t). V x,t) ans)) [part4] by MESON_TAC, hyp2;
    unify (env,eqs) = SOME ans
    ==> LOOPFREE ans /\
        CONFLICTFREE ans /\
        unifies (unifier ans) (APPEND (MAP (\(x,t). V x,t) env) eqs) /\
        (forall i.
             unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs)
             ==> termsubst i = termsubst i o termsubst (unifier ans)) [sufficient3]
    proof
      assume unify (env,eqs) = SOME ans [hyp3];
      unify (env,eqs) = SOME ans
      ==> LOOPFREE ans /\
          CONFLICTFREE ans /\
          (forall i.
               unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs) <=>
               unifies i (MAP (\(x,t). V x,t) ans)) [fact] by SPEC `ans:(num#term)list`, part4;
      LOOPFREE ans /\
      CONFLICTFREE ans /\
      (forall i.
           unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs) <=>
           unifies i (MAP (\(x,t). V x,t) ans))
      ==> LOOPFREE ans /\
          CONFLICTFREE ans /\
          unifies (unifier ans) (APPEND (MAP (\(x,t). V x,t) env) eqs) /\
          (forall i.
               unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs)
               ==> termsubst i = termsubst i o termsubst (unifier ans)) [sufficient5]
      proof
        assume LOOPFREE ans /\
        CONFLICTFREE ans /\
        (forall i.
             unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs) <=>
             unifies i (MAP (\(x,t). V x,t) ans)) [hyp4];
        LOOPFREE ans [part5] by MESON_TAC, hyp4;
        CONFLICTFREE ans [part6] by MESON_TAC, hyp4;
        forall i.
            unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs) <=>
            unifies i (MAP (\(x,t). V x,t) ans) [part7] by MESON_TAC, hyp4;
        now [sufficient8]
          let sol be (num#term)list;
          assume SOLVE [] ans = sol [hyp5];
          thus unifies (let sol = sol in ITLIST valmod sol V)
          (MAP (\(x,t). V x,t) ans) /\
          (forall i.
               unifies i (MAP (\(x,t). V x,t) ans)
               ==> termsubst i = termsubst i o termsubst (ITLIST valmod sol V))
          proof
            CONFLICTFREE sol /\
            (forall i.
                 (forall x t. MEM (x,t) ans ==> i x = termsubst i t) <=>
                 (forall x t. MEM (x,t) sol ==> i x = termsubst i t)) /\
            (forall x y s t. MEM (x,t) sol /\ MEM (y,s) sol ==> ~(x IN FVT s))
            ==> unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) ans) /\
                (forall i.
                     unifies i (MAP (\(x,t). V x,t) ans)
                     ==> termsubst i =
                         termsubst i o termsubst (ITLIST valmod sol V)) [sufficient11]
            proof
              assume CONFLICTFREE sol /\
              (forall i.
                   (forall x t. MEM (x,t) ans ==> i x = termsubst i t) <=>
                   (forall x t. MEM (x,t) sol ==> i x = termsubst i t)) /\
              (forall x y s t. MEM (x,t) sol /\ MEM (y,s) sol ==> ~(x IN FVT s)) [hyp6];
              CONFLICTFREE sol [part8] by MESON_TAC, hyp6;
              forall i.
                  (forall x t. MEM (x,t) ans ==> i x = termsubst i t) <=>
                  (forall x t. MEM (x,t) sol ==> i x = termsubst i t) [part9] by MESON_TAC, hyp6;
              forall x y s t. MEM (x,t) sol /\ MEM (y,s) sol ==> ~(x IN FVT s) [part10] by MESON_TAC, hyp6;
              LOOPFREE sol [fact2]
              proof
                forall z. ~TC (OCC sol) z z [sufficient20]
                proof
                  let z be num;
                  ~(exists y.
                        OCC sol z y /\
                        (y = z \/ (exists y'. OCC sol y y' /\ RTC (OCC sol) y' z))) [sufficient22] by (REWRITE_TAC [OCC] THEN ASM_MESON_TAC []), part, part2, part3, hyp3, part5, part6, part7, hyp5, part8, part9, part10;
                  ~(exists y. OCC sol z y /\ RTC (OCC sol) y z) [sufficient21] by ONCE_REWRITE_TAC [RTC_CASES_R], sufficient22;
                qed by ONCE_REWRITE_TAC [TC_RTC_CASES_R], sufficient21;
              qed by REWRITE_TAC [LOOPFREE], sufficient20;
              forall i.
                  unifies i (MAP (\(x,t). V x,t) ans) <=>
                  unifies i (MAP (\(x,t). V x,t) sol) [first]
              proof
                let i be num->term;
                (forall p1 p2.
                     MEM (p1,p2) ans
                     ==> (\(s,t). termsubst i s = termsubst i t)
                         ((\(x,t). V x,t) (p1,p2))) <=>
                (forall p1 p2.
                     MEM (p1,p2) sol
                     ==> (\(s,t). termsubst i s = termsubst i t)
                         ((\(x,t). V x,t) (p1,p2))) [sufficient17] by (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC [termsubst]), part, part2, part3, hyp3, part5, part6, part7, hyp5, part8, part9, part10, fact2;
                (forall x.
                     MEM x ans
                     ==> (\(s,t). termsubst i s = termsubst i t) ((\(x,t). V x,t) x)) <=>
                (forall x.
                     MEM x sol
                     ==> (\(s,t). termsubst i s = termsubst i t) ((\(x,t). V x,t) x)) [sufficient16] by ONCE_REWRITE_TAC [FORALL_PAIR_THM], sufficient17;
                ALL (\x. (\(s,t). termsubst i s = termsubst i t) ((\(x,t). V x,t) x))
                ans <=>
                ALL (\x. (\(s,t). termsubst i s = termsubst i t) ((\(x,t). V x,t) x))
                sol [sufficient15] by REWRITE_TAC [GSYM ALL_MEM], sufficient16;
              qed by REWRITE_TAC [unifies; ALL_MAP; o_DEF], sufficient15;
              (forall i.
                   unifies i (MAP (\(x,t). V x,t) sol)
                   ==> termsubst i = termsubst i o termsubst (ITLIST valmod sol V))
              ==> unifies (unifier ans) (MAP (\(x,t). V x,t) sol)
              ==> unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) sol) /\
                  (forall i.
                       unifies i (MAP (\(x,t). V x,t) sol)
                       ==> termsubst i =
                           termsubst i o termsubst (ITLIST valmod sol V)) [second]
              proof
                (forall i.
                     unifies i (MAP (\(x,t). V x,t) sol)
                     ==> termsubst i = termsubst i o termsubst (ITLIST valmod sol V))
                ==> unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) sol)
                ==> unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) sol) /\
                    (forall i.
                         unifies i (MAP (\(x,t). V x,t) sol)
                         ==> termsubst i =
                             termsubst i o termsubst (ITLIST valmod sol V)) [sufficient19]
                proof
                  assume forall i.
                      unifies i (MAP (\(x,t). V x,t) sol)
                      ==> termsubst i = termsubst i o termsubst (ITLIST valmod sol V) [hyp7];
                qed by ASM_REWRITE_TAC [], part, part2, part3, hyp3, part5, part6, part7, hyp5, part8, part9, part10, fact2, hyp7;
                (forall i.
                     unifies i (MAP (\(x,t). V x,t) sol)
                     ==> termsubst i = termsubst i o termsubst (ITLIST valmod sol V))
                ==> unifies (let sol = sol in ITLIST valmod sol V)
                    (MAP (\(x,t). V x,t) sol)
                ==> unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) sol) /\
                    (forall i.
                         unifies i (MAP (\(x,t). V x,t) sol)
                         ==> termsubst i =
                             termsubst i o termsubst (ITLIST valmod sol V)) [sufficient18] by CONV_TAC (TOP_DEPTH_CONV let_CONV), part, part2, part3, hyp3, part5, part6, part7, hyp5, part8, part9, part10, fact2, sufficient19;
              qed by ASM_REWRITE_TAC [unifier], part, part2, part3, hyp3, part5, part6, part7, hyp5, part8, part9, part10, fact2, sufficient18;
              (forall i.
                   unifies i (MAP (\(x,t). V x,t) sol)
                   ==> termsubst i = termsubst i o termsubst (ITLIST valmod sol V))
              ==> unifies (unifier ans) (MAP (\(x,t). V x,t) ans)
              ==> unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) ans) /\
                  (forall i.
                       unifies i (MAP (\(x,t). V x,t) ans)
                       ==> termsubst i =
                           termsubst i o termsubst (ITLIST valmod sol V)) [sufficient14] by SUBGOAL_THEN
                `!i. unifies i (MAP (\(x,t). V x,t) ans) =
                                  unifies i (MAP (\(x,t). V x,t) sol)`
                (fun th -> SIMP_TAC [th]), part, part2, part3, hyp3, part5, part6, part7, hyp5, part8, part9, part10, fact2, first, second;
              (LOOPFREE sol /\ CONFLICTFREE sol
               ==> (forall i.
                        unifies i (MAP (\(x,t). V x,t) sol)
                        ==> termsubst i =
                            termsubst i o termsubst (ITLIST valmod sol V)))
              ==> (LOOPFREE ans /\ CONFLICTFREE ans
                   ==> unifies (unifier ans) (MAP (\(x,t). V x,t) ans))
              ==> unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) ans) /\
                  (forall i.
                       unifies i (MAP (\(x,t). V x,t) ans)
                       ==> termsubst i =
                           termsubst i o termsubst (ITLIST valmod sol V)) [sufficient13] by ASM_REWRITE_TAC [], part, part2, part3, hyp3, part5, part6, part7, hyp5, part8, part9, part10, fact2, sufficient14;
              (LOOPFREE ans /\ CONFLICTFREE ans
               ==> unifies (unifier ans) (MAP (\(x,t). V x,t) ans))
              ==> unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) ans) /\
                  (forall i.
                       unifies i (MAP (\(x,t). V x,t) ans)
                       ==> termsubst i =
                           termsubst i o termsubst (ITLIST valmod sol V)) [sufficient12] by MP_TAC (SPEC `sol:(num#term)list` UNIFIER_MGU), part, part2, part3, hyp3, part5, part6, part7, hyp5, part8, part9, part10, sufficient13;
            qed by MP_TAC (SPEC `ans:(num#term)list` UNIFIER_WORKS), part, part2, part3, hyp3, part5, part6, part7, hyp5, part8, part9, part10, sufficient12;
            (LOOPFREE ans /\ CONFLICTFREE ans
             ==> CONFLICTFREE (SOLVE [] ans) /\
                 (forall i.
                      (forall x t. MEM (x,t) ans ==> i x = termsubst i t) <=>
                      (forall x t.
                           MEM (x,t) (SOLVE [] ans) ==> i x = termsubst i t)) /\
                 (forall x y s t.
                      MEM (x,t) (SOLVE [] ans) /\ MEM (y,s) (SOLVE [] ans)
                      ==> ~(x IN FVT s)))
            ==> unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) ans) /\
                (forall i.
                     unifies i (MAP (\(x,t). V x,t) ans)
                     ==> termsubst i =
                         termsubst i o termsubst (ITLIST valmod sol V)) [sufficient10] by ASM_REWRITE_TAC [], part, part2, part3, hyp3, part5, part6, part7, hyp5, sufficient11;
            unifies (ITLIST valmod sol V) (MAP (\(x,t). V x,t) ans) /\
            (forall i.
                 unifies i (MAP (\(x,t). V x,t) ans)
                 ==> termsubst i = termsubst i o termsubst (ITLIST valmod sol V)) [sufficient9] by MP_TAC (SPEC `ans:(num#term)list` SOLVE_WORKS), part, part2, part3, hyp3, part5, part6, part7, hyp5, sufficient10;
          qed by CONV_TAC (TOP_DEPTH_CONV let_CONV), part, part2, part3, hyp3, part5, part6, part7, hyp5, sufficient9;
        end;
        unifies (let sol = SOLVE [] ans in ITLIST valmod sol V)
        (MAP (\(x,t). V x,t) ans) /\
        (forall i.
             unifies i (MAP (\(x,t). V x,t) ans)
             ==> termsubst i =
                 termsubst i o
                 termsubst (let sol = SOLVE [] ans in ITLIST valmod sol V)) [sufficient7] by LET_TAC, part, part2, part3, hyp3, part5, part6, part7, sufficient8;
        unifies (unifier ans) (MAP (\(x,t). V x,t) ans) /\
        (forall i.
             unifies i (MAP (\(x,t). V x,t) ans)
             ==> termsubst i = termsubst i o termsubst (unifier ans)) [sufficient6] by REWRITE_TAC [unifier], sufficient7;
      qed by ASM_REWRITE_TAC [], part, part2, part3, hyp3, part5, part6, part7, sufficient6;
      (unify (env,eqs) = SOME ans
       ==> LOOPFREE ans /\
           CONFLICTFREE ans /\
           (forall i.
                unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs) <=>
                unifies i (MAP (\(x,t). V x,t) ans)))
      ==> LOOPFREE ans /\
          CONFLICTFREE ans /\
          unifies (unifier ans) (APPEND (MAP (\(x,t). V x,t) env) eqs) /\
          (forall i.
               unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs)
               ==> termsubst i = termsubst i o termsubst (unifier ans)) [sufficient4] by ASM_REWRITE_TAC [], part, part2, part3, hyp3, sufficient5;
    qed by MATCH_MP_TAC, sufficient4, fact;
  qed by ASM_REWRITE_TAC [], part, part2, part3, part4, sufficient3;
  (LOOPFREE (FST (env,eqs)) /\ CONFLICTFREE (FST (env,eqs))
   ==> (unify (env,eqs) = NONE
        ==> (forall i.
                 ~unifies i
                  (APPEND (MAP (\(x,t). V x,t) (FST (env,eqs)))
                  (SND (env,eqs))))) /\
       (forall ans.
            unify (env,eqs) = SOME ans
            ==> LOOPFREE ans /\
                CONFLICTFREE ans /\
                (forall i.
                     unifies i
                     (APPEND (MAP (\(x,t). V x,t) (FST (env,eqs)))
                     (SND (env,eqs))) <=>
                     unifies i (MAP (\(x,t). V x,t) ans))))
  ==> (unify (env,eqs) = NONE
       ==> (forall i. ~unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs))) /\
      (unify (env,eqs) = SOME ans
       ==> LOOPFREE ans /\
           CONFLICTFREE ans /\
           unifies (unifier ans) (APPEND (MAP (\(x,t). V x,t) env) eqs) /\
           (forall i.
                unifies i (APPEND (MAP (\(x,t). V x,t) env) eqs)
                ==> termsubst i = termsubst i o termsubst (unifier ans))) [sufficient] by ASM_REWRITE_TAC [FST; SND], part, part2, sufficient2;
qed by MP_TAC
  (SPEC `env:(num#term)list,eqs:(term#term)list` UNIFY_WORKS_RAW), part, part2, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Special case where there is no initial environment.                       *)
(* ------------------------------------------------------------------------- *)

let UNIFY_WORKS_SIMPLE = Miz3_inline.prove
 (`!eqs. ((unify ([],eqs) = NONE) ==> !i. ~(unifies i eqs)) /\
         ((unify ([],eqs) = SOME ans)
          ==> LOOPFREE(ans) /\ CONFLICTFREE(ans) /\
              unifies (unifier ans) eqs /\
              !i. unifies i eqs
                  ==> (termsubst i = termsubst i o termsubst (unifier ans)))`,
  ("@binding:Logic/unif.ml:1748:4:UNIFY_WORKS_SIMPLE:0", {miz|parameter ans be (num#term)list;
!eqs. ((unify ([],eqs) = NONE ==> (forall i. ~unifies i eqs)) /\
(unify ([],eqs) = SOME ans
 ==> LOOPFREE ans /\
     CONFLICTFREE ans /\
     unifies (unifier ans) eqs /\
     (forall i.
          unifies i eqs
          ==> termsubst i = termsubst i o termsubst (unifier ans))))
proof
  let eqs be (term#term)list;
  forall z. ~TC (OCC []) z z [sufficient4] by (ONCE_REWRITE_TAC [TC_CASES_L] THEN REWRITE_TAC [OCC; MEM]);
  (LOOPFREE [] /\ CONFLICTFREE []) [sufficient3] by REWRITE_TAC [LOOPFREE; CONFLICTFREE; LENGTH; FILTER; ARITH], sufficient4;
  (forall eqs.
       LOOPFREE [] /\ CONFLICTFREE []
       ==> (unify ([],eqs) = NONE ==> (forall i. ~unifies i eqs)) /\
           (unify ([],eqs) = SOME ans
            ==> LOOPFREE ans /\
                CONFLICTFREE ans /\
                unifies (unifier ans) eqs /\
                (forall i.
                     unifies i eqs
                     ==> termsubst i =
                         termsubst i o termsubst (unifier ans))))
  ==> (unify ([],eqs) = NONE ==> (forall i. ~unifies i eqs)) /\
      (unify ([],eqs) = SOME ans
       ==> LOOPFREE ans /\
           CONFLICTFREE ans /\
           unifies (unifier ans) eqs /\
           (forall i.
                unifies i eqs
                ==> termsubst i = termsubst i o termsubst (unifier ans))) [sufficient2] by DISCH_THEN MATCH_MP_TAC, sufficient3;
  (forall eqs.
       LOOPFREE [] /\ CONFLICTFREE []
       ==> (unify ([],eqs) = NONE
            ==> (forall i.
                     ~unifies i (APPEND (MAP (\(x,t). V x,t) []) eqs))) /\
           (unify ([],eqs) = SOME ans
            ==> LOOPFREE ans /\
                CONFLICTFREE ans /\
                unifies (unifier ans)
                (APPEND (MAP (\(x,t). V x,t) []) eqs) /\
                (forall i.
                     unifies i (APPEND (MAP (\(x,t). V x,t) []) eqs)
                     ==> termsubst i =
                         termsubst i o termsubst (unifier ans))))
  ==> (unify ([],eqs) = NONE ==> (forall i. ~unifies i eqs)) /\
      (unify ([],eqs) = SOME ans
       ==> LOOPFREE ans /\
           CONFLICTFREE ans /\
           unifies (unifier ans) eqs /\
           (forall i.
                unifies i eqs
                ==> termsubst i = termsubst i o termsubst (unifier ans))) [sufficient] by REWRITE_TAC [MAP; APPEND], sufficient2;
qed by MP_TAC (SPEC `[]:(num#term)list` UNIFY_WORKS), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Slight variant: MGU of a set (not list of pairs) of formulas (not terms)  *)
(* ------------------------------------------------------------------------- *)

let Unifies_DEF = new_definition
  `Unifies i s <=> !p q. p IN s /\ q IN s ==> (formsubst i p = formsubst i q)`;;

let UNIFIES = Miz3_inline.prove
 (`Unifies i s <=> ?q. !p. p IN s ==> (formsubst i p = q)`,
  ("@binding:Logic/unif.ml:1767:4:UNIFIES:0", {miz|parameter s be form->bool;
parameter i be num->term;
Unifies i s <=> (exists q. forall p. p IN s ==> formsubst i p = q) by MESON_TAC [Unifies_DEF];
|miz}));;

let UNIFIER_FORMPAIR_TERMLIST = Miz3_inline.prove
 (`!p q. qfree(p) /\ qfree(q)
         ==> ?l. !i. (formsubst i p = formsubst i q) <=> unifies i l`,
  ("@binding:Logic/unif.ml:1771:4:UNIFIER_FORMPAIR_TERMLIST:0", {miz|!p q.
    qfree p /\ qfree q
    ==> (?l. !i. (formsubst i p = formsubst i q) = unifies i l) [1]
proof
  (!i. unifies i []) [2] by REWRITE_TAC [unifies; ALL];
  ?l. !i. unifies i l [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "[]:(term#term)list")),2;
  (?l. !i. unifies i l) /\
  (!a0 a1.
       ?l.
           !i.
               (formsubst i False = formsubst i (Atom a0 a1)) =
               unifies i l) /\
  (!a0 a1.
       (qfree a0
        ==> (?l.
                 !i. (formsubst i False = formsubst i a0) = unifies i l)) /\
       (qfree a1
        ==> (?l.
                 !i. (formsubst i False = formsubst i a1) = unifies i l))
       ==> qfree a0 /\ qfree a1
       ==> (?l.
                !i.
                    (formsubst i False = formsubst i (a0 --> a1)) =
                    unifies i l)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"?l. !i. ~(unifies i l)\"),\n      (then_\n         (then_\n            (then_ (EXISTS_TAC (parse_term \"[Fn 0 [], Fn 1 []]\"))\n               (REWRITE_TAC [ALL; unifies]))\n            (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV)))\n         (REWRITE_TAC [termsubst; term_INJ; ARITH]))) in\nREWRITE_TAC [formsubst; form_DISTINCT; lemma]"),3;
  (qfree False
   ==> (?l. !i. (formsubst i False = formsubst i False) = unifies i l)) /\
  (!a0 a1.
       qfree (Atom a0 a1)
       ==> (?l.
                !i.
                    (formsubst i False = formsubst i (Atom a0 a1)) =
                    unifies i l)) /\
  (!a0 a1.
       (qfree a0
        ==> (?l.
                 !i. (formsubst i False = formsubst i a0) = unifies i l)) /\
       (qfree a1
        ==> (?l.
                 !i. (formsubst i False = formsubst i a1) = unifies i l))
       ==> qfree (a0 --> a1)
       ==> (?l.
                !i.
                    (formsubst i False = formsubst i (a0 --> a1)) =
                    unifies i l)) /\
  (!a0 a1.
       (qfree a1
        ==> (?l.
                 !i. (formsubst i False = formsubst i a1) = unifies i l))
       ==> qfree (!! a0 a1)
       ==> (?l.
                !i.
                    (formsubst i False = formsubst i (!! a0 a1)) =
                    unifies i l)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [qfree]),4;
  !q.
      qfree q
      ==> (?l. !i. (formsubst i False = formsubst i q) = unifies i l) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),5;
  !f fargs q.
      qfree q
      ==> (?l.
               !i.
                   (formsubst i (Atom f fargs) = formsubst i q) =
                   unifies i l) [7]
  proof
    let f be num;
    let fargs be (term)list;
    !g gargs.
    ?l.
    !i.
      (Atom f (MAP (termsubst i) fargs) =
       Atom g (MAP (termsubst i) gargs)) =
      unifies i l [8]
    proof
      let g be num;
      let gargs be (term)list;
      f = g
      ==> (?l.
               !i.
                   (f = g /\
                    MAP (termsubst i) fargs = MAP (termsubst i) gargs) =
                   unifies i l) [9]
      proof
        assume f = g [10];
        LENGTH fargs = LENGTH gargs
        ==> (?l.
                 !i.
                     (MAP (termsubst i) fargs =
                      MAP (termsubst i) gargs) =
                     unifies i l) [11]
        proof
          assume LENGTH fargs = LENGTH gargs [12];
          !i.
              (MAP (termsubst i) fargs = MAP (termsubst i) gargs) =
              ALL (\(s,t). termsubst i s = termsubst i t)
              (ZIP fargs gargs) [13]
          proof
            let i be num->term;
            LENGTH ([] :(term)list) = LENGTH ([] :(term)list)
            ==> (MAP (termsubst i) ([] :(term)list) =
                 MAP (termsubst i) ([] :(term)list)) =
                ALL (\(s,t). termsubst i s = termsubst i t)
                (ZIP ([] :(term)list) ([] :(term)list)) [14]
              by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LENGTH; NOT_SUC; MAP; ZIP; ALL; SUC_INJ]),10;
            !h t.
                (LENGTH ([] :(term)list) = LENGTH t
                 ==> (MAP (termsubst i) ([] :(term)list) =
                      MAP (termsubst i) t) =
                     ALL (\(s,t). termsubst i s = termsubst i t)
                     (ZIP ([] :(term)list) t))
                ==> LENGTH ([] :(term)list) = LENGTH (CONS h t)
                ==> (MAP (termsubst i) ([] :(term)list) =
                     MAP (termsubst i) (CONS h t)) =
                    ALL (\(s,t). termsubst i s = termsubst i t)
                    (ZIP ([] :(term)list) (CONS h t)) [15]
            proof
              let h be term;
              let t be (term)list;
              assume LENGTH ([] :(term)list) = LENGTH t
                     ==> (MAP (termsubst i) ([] :(term)list) =
                          MAP (termsubst i) t) =
                         ALL (\(s,t). termsubst i s = termsubst i t)
                         (ZIP ([] :(term)list) t) [16];
            qed
              by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LENGTH; NOT_SUC; MAP; ZIP; ALL; SUC_INJ]),10,16;
            !gargs.
                LENGTH ([] :(term)list) = LENGTH gargs
                ==> (MAP (termsubst i) ([] :(term)list) =
                     MAP (termsubst i) gargs) =
                    ALL (\(s,t). termsubst i s = termsubst i t)
                    (ZIP ([] :(term)list) gargs) [17]
              by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),10,14,15;
            !h t.
                (!gargs.
                     LENGTH t = LENGTH gargs
                     ==> (MAP (termsubst i) t =
                          MAP (termsubst i) gargs) =
                         ALL (\(s,t). termsubst i s = termsubst i t)
                         (ZIP t gargs))
                ==> (!gargs.
                         LENGTH (CONS h t) = LENGTH gargs
                         ==> (MAP (termsubst i) (CONS h t) =
                              MAP (termsubst i) gargs) =
                             ALL
                             (\(s,t). termsubst i s = termsubst i t)
                             (ZIP (CONS h t) gargs)) [18]
            proof
              let h be term;
              let t be (term)list;
              assume !gargs.
                         LENGTH t = LENGTH gargs
                         ==> (MAP (termsubst i) t =
                              MAP (termsubst i) gargs) =
                             ALL
                             (\(s,t). termsubst i s = termsubst i t)
                             (ZIP t gargs) [19];
              LENGTH (CONS h t) = LENGTH ([] :(term)list)
              ==> (MAP (termsubst i) (CONS h t) =
                   MAP (termsubst i) ([] :(term)list)) =
                  ALL (\(s,t). termsubst i s = termsubst i t)
                  (ZIP (CONS h t) ([] :(term)list)) [20]
                by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LENGTH; NOT_SUC; MAP; ZIP; ALL; SUC_INJ]),10,19;
              !h' t'.
                  (LENGTH (CONS h t) = LENGTH t'
                   ==> (MAP (termsubst i) (CONS h t) =
                        MAP (termsubst i) t') =
                       ALL (\(s,t). termsubst i s = termsubst i t)
                       (ZIP (CONS h t) t'))
                  ==> LENGTH (CONS h t) = LENGTH (CONS h' t')
                  ==> (MAP (termsubst i) (CONS h t) =
                       MAP (termsubst i) (CONS h' t')) =
                      ALL (\(s,t). termsubst i s = termsubst i t)
                      (ZIP (CONS h t) (CONS h' t')) [21]
              proof
                let h' be term;
                let t' be (term)list;
                assume LENGTH (CONS h t) = LENGTH t'
                       ==> (MAP (termsubst i) (CONS h t) =
                            MAP (termsubst i) t') =
                           ALL (\(s,t). termsubst i s = termsubst i t)
                           (ZIP (CONS h t) t') [22];
                LENGTH t = LENGTH t'
                ==> (CONS (termsubst i h) (MAP (termsubst i) t) =
                     CONS (termsubst i h') (MAP (termsubst i) t')) =
                    (termsubst i h = termsubst i h' /\
                     ALL (\(s,t). termsubst i s = termsubst i t)
                     (ZIP t t')) [23]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [CONS_11]),10,19,22;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH; NOT_SUC; MAP; ZIP; ALL; SUC_INJ]),10,19,22,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),10,19,20,21;
            !fargs gargs.
                LENGTH fargs = LENGTH gargs
                ==> (MAP (termsubst i) fargs = MAP (termsubst i) gargs) =
                    ALL (\(s,t). termsubst i s = termsubst i t)
                    (ZIP fargs gargs) [24]
              by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),10,17,18;
            !gargs.
                LENGTH fargs = LENGTH gargs
                ==> (MAP (termsubst i) fargs = MAP (termsubst i) gargs) =
                    ALL (\(s,t). termsubst i s = termsubst i t)
                    (ZIP fargs gargs) [25]
              by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "fargs:term list"), (parse_term "fargs:term list"))),10,24;
            LENGTH fargs = LENGTH gargs
            ==> (MAP (termsubst i) fargs = MAP (termsubst i) gargs) =
                ALL (\(s,t). termsubst i s = termsubst i t)
                (ZIP fargs gargs) [26]
              by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "gargs:term list"), (parse_term "gargs:term list"))),10,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "LENGTH(fargs:term list) = LENGTH(gargs:term list)")),10,12,26;
          !i.
              (MAP (termsubst i) fargs = MAP (termsubst i) gargs) =
              unifies i (ZIP fargs gargs) [27]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [unifies]),10,12,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "ZIP (fargs:term list) (gargs:term list)")),10,12,27;
        ~(LENGTH fargs = LENGTH gargs)
        ==> (?l.
                 !i.
                     (MAP (termsubst i) fargs =
                      MAP (termsubst i) gargs) =
                     unifies i l) [28]
        proof
          assume ~(LENGTH fargs = LENGTH gargs) [29];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (exec_tactic "let lemma =\n  prove\n    ((parse_term \"?l. !i. ~(unifies i l)\"),\n      (then_\n         (then_\n            (then_ (EXISTS_TAC (parse_term \"[Fn 0 [], Fn 1 []]\"))\n               (REWRITE_TAC [ALL; unifies]))\n            (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV)))\n         (REWRITE_TAC [termsubst; term_INJ; ARITH]))) in\nASM_MESON_TAC [LENGTH_MAP; lemma]"),10,29;
        ?l.
            !i.
                (MAP (termsubst i) fargs = MAP (termsubst i) gargs) =
                unifies i l [30]
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC
  (parse_term "LENGTH(fargs:term list) = LENGTH(gargs:term list)")),10,11,28;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"?l. !i. ~(unifies i l)\"),\n      (then_\n         (then_\n            (then_ (EXISTS_TAC (parse_term \"[Fn 0 [], Fn 1 []]\"))\n               (REWRITE_TAC [ALL; unifies]))\n            (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV)))\n         (REWRITE_TAC [termsubst; term_INJ; ARITH]))) in\nASM_REWRITE_TAC [lemma]"),10,30;
      ~(f = g)
      ==> (?l.
               !i.
                   (f = g /\
                    MAP (termsubst i) fargs = MAP (termsubst i) gargs) =
                   unifies i l) [31]
      proof
        assume ~(f = g) [32];
      qed
        by MIZ3_HOL_CONTEXT [""] (exec_tactic "let lemma =\n  prove\n    ((parse_term \"?l. !i. ~(unifies i l)\"),\n      (then_\n         (then_\n            (then_ (EXISTS_TAC (parse_term \"[Fn 0 [], Fn 1 []]\"))\n               (REWRITE_TAC [ALL; unifies]))\n            (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV)))\n         (REWRITE_TAC [termsubst; term_INJ; ARITH]))) in\nASM_REWRITE_TAC [lemma]"),32;
      ?l.
          !i.
              (f = g /\
               MAP (termsubst i) fargs = MAP (termsubst i) gargs) =
              unifies i l [33]
        by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "f:num = g")),9,31;
    qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [form_INJ]),33;
    !a0 a1.
    ?l.
    !i.
      (Atom f (MAP (termsubst i) fargs) =
       Atom a0 (MAP (termsubst i) a1)) =
      unifies i l [34]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "g:num"; parse_term "gargs:term list"]),8;
    (?l. !i. (formsubst i (Atom f fargs) = formsubst i False) = unifies i l) /\
    (!a0 a1.
    ?l.
    !i.
       (formsubst i (Atom f fargs) = formsubst i (Atom a0 a1)) =
       unifies i l) /\
    (!a0 a1.
    (qfree a0
    ==> (?l.
         !i.
             (formsubst i (Atom f fargs) = formsubst i a0) =
             unifies i l)) /\
    (qfree a1
    ==> (?l.
         !i.
             (formsubst i (Atom f fargs) = formsubst i a1) =
             unifies i l))
    ==> qfree a0 /\ qfree a1
    ==> (?l.
        !i.
            (formsubst i (Atom f fargs) = formsubst i (a0 --> a1)) =
            unifies i l)) [35]
      by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"?l. !i. ~(unifies i l)\"),\n      (then_\n         (then_\n            (then_ (EXISTS_TAC (parse_term \"[Fn 0 [], Fn 1 []]\"))\n               (REWRITE_TAC [ALL; unifies]))\n            (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV)))\n         (REWRITE_TAC [termsubst; term_INJ; ARITH]))) in\nREWRITE_TAC [formsubst; form_DISTINCT; lemma]"),34;
    (qfree False
    ==> (?l. !i. (formsubst i (Atom f fargs) = formsubst i False) = unifies i l)) /\
    (!a0 a1.
    qfree (Atom a0 a1)
    ==> (?l.
        !i.
            (formsubst i (Atom f fargs) = formsubst i (Atom a0 a1)) =
            unifies i l)) /\
    (!a0 a1.
    (qfree a0
    ==> (?l.
         !i.
             (formsubst i (Atom f fargs) = formsubst i a0) =
             unifies i l)) /\
    (qfree a1
    ==> (?l.
         !i.
             (formsubst i (Atom f fargs) = formsubst i a1) =
             unifies i l))
    ==> qfree (a0 --> a1)
    ==> (?l.
        !i.
            (formsubst i (Atom f fargs) = formsubst i (a0 --> a1)) =
            unifies i l)) /\
    (!a0 a1.
    (qfree a1
    ==> (?l.
         !i.
             (formsubst i (Atom f fargs) = formsubst i a1) =
             unifies i l))
    ==> qfree (!! a0 a1)
    ==> (?l.
        !i.
            (formsubst i (Atom f fargs) = formsubst i (!! a0 a1)) =
            unifies i l)) [36]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [qfree]),35;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),36;
  !a0 a1 q.
      qfree q
      ==> (?l.
               !i.
                   (formsubst i (Atom a0 a1) = formsubst i q) =
                   unifies i l) [37]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "f:num"; parse_term "fargs:term list"]),7;
  !p q.
      (qfree p
       ==> (!q.
                qfree q
                ==> (?l.
                         !i.
                             (formsubst i p = formsubst i q) =
                             unifies i l))) /\
      (qfree q
       ==> (!q'.
                qfree q'
                ==> (?l.
                         !i.
                             (formsubst i q = formsubst i q') =
                             unifies i l)))
      ==> qfree p /\ qfree q
      ==> (!q'.
               qfree q'
               ==> (?l.
                        !i.
                            (formsubst i (p --> q) = formsubst i q') =
                            unifies i l)) [38]
  proof
    let p q be form;
    qfree q
    ==> qfree p
    ==> (qfree p
    ==> (!q.
        qfree q
        ==> (?l. !i. (formsubst i p = formsubst i q) = unifies i l))) /\
    (qfree q
    ==> (!q'.
        qfree q'
        ==> (?l. !i. (formsubst i q = formsubst i q') = unifies i l)))
    ==> (!q'.
    qfree q'
    ==> (?l. !i. (formsubst i (p --> q) = formsubst i q') = unifies i l)) [39]
    proof
      assume qfree q [40];
      assume qfree p [41];
      (!q'.
           qfree q'
           ==> (?l. !i. (formsubst i q = formsubst i q') = unifies i l))
      ==> (!q.
               qfree q
               ==> (?l.
                        !i.
                            (formsubst i p = formsubst i q) =
                            unifies i l))
      ==> (!q'.
               qfree q'
               ==> (?l.
                        !i.
                            (formsubst i (p --> q) = formsubst i q') =
                            unifies i l)) [42]
      proof
        assume !q'.
                   qfree q'
                   ==> (?l.
                            !i.
                                (formsubst i q = formsubst i q') =
                                unifies i l) [43];
        assume !q.
                   qfree q
                   ==> (?l.
                            !i.
                                (formsubst i p = formsubst i q) =
                                unifies i l) [44];
        !r s.
            (qfree r
             ==> (?l.
                      !i.
                          (formsubst i p --> formsubst i q =
                           formsubst i r) =
                          unifies i l)) /\
            (qfree s
             ==> (?l.
                      !i.
                          (formsubst i p --> formsubst i q =
                           formsubst i s) =
                          unifies i l))
            ==> qfree r /\ qfree s
            ==> (?l.
                     !i.
                         (formsubst i p --> formsubst i q =
                          formsubst i r --> formsubst i s) =
                         unifies i l) [45]
        proof
          let r s be form;
          qfree s
          ==> qfree r
          ==> (qfree r
               ==> (?l.
                        !i.
                            (formsubst i p --> formsubst i q =
                             formsubst i r) =
                            unifies i l)) /\
              (qfree s
               ==> (?l.
                        !i.
                            (formsubst i p --> formsubst i q =
                             formsubst i s) =
                            unifies i l))
          ==> (?l.
                   !i.
                       (formsubst i p --> formsubst i q =
                        formsubst i r --> formsubst i s) =
                       unifies i l) [46]
          proof
            assume qfree s [47];
            assume qfree r [48];
            !l' l.
                (!i.
                     (formsubst i p --> formsubst i q = formsubst i s) =
                     unifies i l')
                ==> (!i.
                         (formsubst i p --> formsubst i q =
                          formsubst i r) =
                         unifies i l)
                ==> (?l.
                         !i.
                             (formsubst i p --> formsubst i q =
                              formsubst i r --> formsubst i s) =
                             unifies i l) [49]
            proof
              let l' l be (term#term)list;
              assume !i.
                         (formsubst i p --> formsubst i q =
                          formsubst i s) =
                         unifies i l' [50];
              assume !i.
                         (formsubst i p --> formsubst i q =
                          formsubst i r) =
                         unifies i l [51];
              !l1.
                  ?l.
                      !i.
                          (unifies i l1 /\
                           formsubst i q = formsubst i s) =
                          unifies i l [52]
              proof
                let l1 be (term#term)list;
                !l2.
                    ?l.
                        !i.
                            (unifies i l1 /\ unifies i l2) =
                            unifies i l [53]
                proof
                  let l2 be (term#term)list;
                  !i.
                      (unifies i l1 /\ unifies i l2) =
                      unifies i (APPEND l1 l2) [54]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [unifies; ALL_APPEND]),41,40,48,47,51,50;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "APPEND (l1:(term#term)list) l2")),41,40,48,47,51,50,54;
                (?l. !i. (formsubst i q = formsubst i s) = unifies i l)
                ==> (?l.
                         !i.
                             (unifies i l1 /\
                              formsubst i q = formsubst i s) =
                             unifies i l) [55] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "l2:(term#term)list")
     (fun th -> REWRITE_TAC [th]))),41,40,48,47,51,50,53;
                (qfree s
                 ==> (?l.
                          !i.
                              (formsubst i q = formsubst i s) =
                              unifies i l))
                ==> (?l.
                         !i.
                             (unifies i l1 /\
                              formsubst i q = formsubst i s) =
                             unifies i l) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),41,40,48,47,51,50,55;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "s:form")))),41,40,43,48,47,51,50,56;
              (?l. !i. (formsubst i p = formsubst i r) = unifies i l)
              ==> (?l.
                       !i.
                           (formsubst i p = formsubst i r /\
                            formsubst i q = formsubst i s) =
                           unifies i l) [57] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "l1:(term#term)list")
     (fun th -> REWRITE_TAC [th]))),41,40,43,48,47,51,50,52;
              (qfree r
               ==> (?l.
                        !i.
                            (formsubst i p = formsubst i r) =
                            unifies i l))
              ==> (?l.
                       !i.
                           (formsubst i p = formsubst i r /\
                            formsubst i q = formsubst i s) =
                           unifies i l) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),41,40,43,48,47,51,50,57;
              (!q.
                   qfree q
                   ==> (?l.
                            !i.
                                (formsubst i p = formsubst i q) =
                                unifies i l))
              ==> (?l.
                       !i.
                           (formsubst i p = formsubst i r /\
                            formsubst i q = formsubst i s) =
                           unifies i l) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "r:form")))),41,40,43,48,47,51,50,58;
              ?l.
                  !i.
                      (formsubst i p = formsubst i r /\
                       formsubst i q = formsubst i s) =
                      unifies i l [60]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!q. qfree q\n          ==> (?l. !i. (formsubst i p = formsubst i q) <=> unifies i l)")),41,40,44,43,48,47,51,50,59;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [form_INJ]),41,40,44,43,48,47,51,50,60;
            (?l.
                 !i.
                     (formsubst i p --> formsubst i q = formsubst i r) =
                     unifies i l) /\
            (?l.
                 !i.
                     (formsubst i p --> formsubst i q = formsubst i s) =
                     unifies i l)
            ==> (?l.
                     !i.
                         (formsubst i p --> formsubst i q =
                          formsubst i r --> formsubst i s) =
                         unifies i l) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),41,40,44,43,48,47,49;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),41,40,44,43,48,47,61;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),41,40,44,43,46;
        !a0 a1.
            (qfree a0
             ==> (?l.
                      !i.
                          (formsubst i p --> formsubst i q =
                           formsubst i a0) =
                          unifies i l)) /\
            (qfree a1
             ==> (?l.
                      !i.
                          (formsubst i p --> formsubst i q =
                           formsubst i a1) =
                          unifies i l))
            ==> qfree a0 /\ qfree a1
            ==> (?l.
                     !i.
                         (formsubst i p --> formsubst i q =
                          formsubst i a0 --> formsubst i a1) =
                         unifies i l) [62]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "r:form"; parse_term "s:form"]),41,40,44,43,45;
        (?l.
             !i.
                 (formsubst i (p --> q) = formsubst i False) =
                 unifies i l) /\
        (!a0 a1.
             ?l.
                 !i.
                     (formsubst i (p --> q) = formsubst i (Atom a0 a1)) =
                     unifies i l) /\
        (!a0 a1.
             (qfree a0
              ==> (?l.
                       !i.
                           (formsubst i (p --> q) = formsubst i a0) =
                           unifies i l)) /\
             (qfree a1
              ==> (?l.
                       !i.
                           (formsubst i (p --> q) = formsubst i a1) =
                           unifies i l))
             ==> qfree a0 /\ qfree a1
             ==> (?l.
                      !i.
                          (formsubst i (p --> q) =
                           formsubst i (a0 --> a1)) =
                          unifies i l)) [63]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"?l. !i. ~(unifies i l)\"),\n      (then_\n         (then_\n            (then_ (EXISTS_TAC (parse_term \"[Fn 0 [], Fn 1 []]\"))\n               (REWRITE_TAC [ALL; unifies]))\n            (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV)))\n         (REWRITE_TAC [termsubst; term_INJ; ARITH]))) in\nREWRITE_TAC [formsubst; form_DISTINCT; lemma]"),41,40,44,43,62;
        (qfree False
         ==> (?l.
                  !i.
                      (formsubst i (p --> q) = formsubst i False) =
                      unifies i l)) /\
        (!a0 a1.
             qfree (Atom a0 a1)
             ==> (?l.
                      !i.
                          (formsubst i (p --> q) =
                           formsubst i (Atom a0 a1)) =
                          unifies i l)) /\
        (!a0 a1.
             (qfree a0
              ==> (?l.
                       !i.
                           (formsubst i (p --> q) = formsubst i a0) =
                           unifies i l)) /\
             (qfree a1
              ==> (?l.
                       !i.
                           (formsubst i (p --> q) = formsubst i a1) =
                           unifies i l))
             ==> qfree (a0 --> a1)
             ==> (?l.
                      !i.
                          (formsubst i (p --> q) =
                           formsubst i (a0 --> a1)) =
                          unifies i l)) /\
        (!a0 a1.
             (qfree a1
              ==> (?l.
                       !i.
                           (formsubst i (p --> q) = formsubst i a1) =
                           unifies i l))
             ==> qfree (!! a0 a1)
             ==> (?l.
                      !i.
                          (formsubst i (p --> q) =
                           formsubst i (!! a0 a1)) =
                          unifies i l)) [64]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [qfree]),41,40,44,43,63;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC form_INDUCTION),41,40,44,43,64;
      (!q.
           qfree q
           ==> (?l. !i. (formsubst i p = formsubst i q) = unifies i l)) /\
      (!q'.
           qfree q'
           ==> (?l. !i. (formsubst i q = formsubst i q') = unifies i l))
      ==> (!q'.
               qfree q'
               ==> (?l.
                        !i.
                            (formsubst i (p --> q) = formsubst i q') =
                            unifies i l)) [65]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),41,40,42;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),41,40,65;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),39;
  !a0 a1.
      (qfree a0
       ==> (!q.
                qfree q
                ==> (?l.
                         !i.
                             (formsubst i a0 = formsubst i q) =
                             unifies i l))) /\
      (qfree a1
       ==> (!q.
                qfree q
                ==> (?l.
                         !i.
                             (formsubst i a1 = formsubst i q) =
                             unifies i l)))
      ==> qfree a0 /\ qfree a1
      ==> (!q.
               qfree q
               ==> (?l.
                        !i.
                            (formsubst i (a0 --> a1) = formsubst i q) =
                            unifies i l)) [66]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:form"; parse_term "q:form"]),38;
  (!q.
       qfree q
       ==> (?l. !i. (formsubst i False = formsubst i q) = unifies i l)) /\
  (!a0 a1 q.
       qfree q
       ==> (?l.
                !i.
                    (formsubst i (Atom a0 a1) = formsubst i q) =
                    unifies i l)) /\
  (!a0 a1.
       (qfree a0
        ==> (!q.
                 qfree q
                 ==> (?l.
                          !i.
                              (formsubst i a0 = formsubst i q) =
                              unifies i l))) /\
       (qfree a1
        ==> (!q.
                 qfree q
                 ==> (?l.
                          !i.
                              (formsubst i a1 = formsubst i q) =
                              unifies i l)))
       ==> qfree a0 /\ qfree a1
       ==> (!q.
                qfree q
                ==> (?l.
                         !i.
                             (formsubst i (a0 --> a1) = formsubst i q) =
                             unifies i l))) [67]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),6,37,66;
  (qfree False
   ==> (!q.
            qfree q
            ==> (?l.
                     !i.
                         (formsubst i False = formsubst i q) =
                         unifies i l))) /\
  (!a0 a1.
       qfree (Atom a0 a1)
       ==> (!q.
                qfree q
                ==> (?l.
                         !i.
                             (formsubst i (Atom a0 a1) = formsubst i q) =
                             unifies i l))) /\
  (!a0 a1.
       (qfree a0
        ==> (!q.
                 qfree q
                 ==> (?l.
                          !i.
                              (formsubst i a0 = formsubst i q) =
                              unifies i l))) /\
       (qfree a1
        ==> (!q.
                 qfree q
                 ==> (?l.
                          !i.
                              (formsubst i a1 = formsubst i q) =
                              unifies i l)))
       ==> qfree (a0 --> a1)
       ==> (!q.
                qfree q
                ==> (?l.
                         !i.
                             (formsubst i (a0 --> a1) = formsubst i q) =
                             unifies i l))) /\
  (!a0 a1.
       (qfree a1
        ==> (!q.
                 qfree q
                 ==> (?l.
                          !i.
                              (formsubst i a1 = formsubst i q) =
                              unifies i l)))
       ==> qfree (!! a0 a1)
       ==> (!q.
                qfree q
                ==> (?l.
                         !i.
                             (formsubst i (!! a0 a1) = formsubst i q) =
                             unifies i l))) [68]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [qfree]),67;
  !p.
      qfree p
      ==> (!q.
               qfree q
               ==> (?l.
                        !i.
                            (formsubst i p = formsubst i q) =
                            unifies i l)) [69]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),68;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),69;
|miz}));;

let UNIFIER_SUBTERMS = Miz3_inline.prove
 (`!A. FINITE A /\ (!p. p IN A ==> qfree p)
       ==> ?l. !i. Unifies i A = unifies i l`,
  ("@binding:Logic/unif.ml:1818:4:UNIFIER_SUBTERMS:0", {miz|forall A.
    FINITE A /\ (forall p. p IN A ==> qfree p)
    ==> (exists l. forall i. Unifies i A <=> unifies i l)
proof
  let A be form->bool;
  assume FINITE A /\ (forall p. p IN A ==> qfree p) [hyp];
  set B = {x,y | x IN A /\ y IN A} [definition];
  {x,y | x IN A /\ y IN A} = B [fold] by SYM, definition;
  forall i.
      Unifies i A <=>
      (forall p q. p,q IN B ==> formsubst i p = formsubst i q) [first]
  proof
    forall i.
        Unifies i A <=>
        (forall p q.
             p,q IN {x,y | x IN A /\ y IN A}
             ==> formsubst i p = formsubst i q) [sufficient] by (REWRITE_TAC [IN_ELIM_THM; Unifies_DEF; PAIR_EQ] THEN MESON_TAC []), hyp, fold;
  qed by EXPAND_TAC "B", hyp, fold, sufficient;
  exists l.
      forall i.
          (forall p q. p,q IN B ==> formsubst i p = formsubst i q) <=>
          unifies i l [second]
  proof
    forall p q. p,q IN B ==> qfree p /\ qfree q [first2]
    proof
      forall p q. p,q IN {x,y | x IN A /\ y IN A} ==> qfree p /\ qfree q [sufficient2] by (REWRITE_TAC [IN_ELIM_THM; PAIR_EQ] THEN ASM_MESON_TAC []), hyp, fold;
    qed by EXPAND_TAC "B", hyp, fold, sufficient2;
    (forall p q. p,q IN B ==> qfree p /\ qfree q)
    ==> (exists l.
             forall i.
                 (forall p q. p,q IN B ==> formsubst i p = formsubst i q) <=>
                 unifies i l) [second2]
    proof
      FINITE B [first3]
      proof
        FINITE A /\ FINITE A [sufficient4] by ASM_REWRITE_TAC [], hyp;
        FINITE {x,y | x IN A /\ y IN A} [sufficient3] by MATCH_MP_TAC FINITE_PRODUCT, sufficient4;
      qed by EXPAND_TAC "B", hyp, fold, sufficient3;
      FINITE B
      ==> (forall p q. p,q IN B ==> qfree p /\ qfree q)
      ==> (exists l.
               forall i.
                   (forall p q. p,q IN B ==> formsubst i p = formsubst i q) <=>
                   unifies i l) [second3]
      proof
        ((forall p q. p,q IN {} ==> qfree p /\ qfree q)
         ==> (exists l.
                  forall i.
                      (forall p q. p,q IN {} ==> formsubst i p = formsubst i q) <=>
                      unifies i l)) /\
        (forall x s.
             ((forall p q. p,q IN s ==> qfree p /\ qfree q)
              ==> (exists l.
                       forall i.
                           (forall p q.
                                p,q IN s ==> formsubst i p = formsubst i q) <=>
                           unifies i l))
             ==> (forall p q. p,q IN x INSERT s ==> qfree p /\ qfree q)
             ==> (exists l.
                      forall i.
                          (forall p q.
                               p,q IN x INSERT s
                               ==> formsubst i p = formsubst i q) <=>
                          unifies i l)) [sufficient7]
        proof
          thus (forall p q. p,q IN {} ==> qfree p /\ qfree q)
          ==> (exists l.
                   forall i.
                       (forall p q. p,q IN {} ==> formsubst i p = formsubst i q) <=>
                       unifies i l)
          proof
            assume forall p q. p,q IN {} ==> qfree p /\ qfree q [hyp5];
            take ([] :(term#term)list);
          qed by REWRITE_TAC [NOT_IN_EMPTY; ALL; unifies];
          thus forall x s.
              ((forall p q. p,q IN s ==> qfree p /\ qfree q)
               ==> (exists l.
                        forall i.
                            (forall p q.
                                 p,q IN s ==> formsubst i p = formsubst i q) <=>
                            unifies i l))
              ==> (forall p q. p,q IN x INSERT s ==> qfree p /\ qfree q)
              ==> (exists l.
                       forall i.
                           (forall p q.
                                p,q IN x INSERT s
                                ==> formsubst i p = formsubst i q) <=>
                           unifies i l)
          proof
            now [sufficient9]
              let p q be form;
              let B be form#form->bool;
              thus ((forall p q. p,q IN B ==> qfree p /\ qfree q)
               ==> (exists l.
                        forall i.
                            (forall p q. p,q IN B ==> formsubst i p = formsubst i q) <=>
                            unifies i l))
              ==> (forall p' q'. p',q' IN (p,q) INSERT B ==> qfree p' /\ qfree q')
              ==> (exists l.
                       forall i.
                           (forall p' q'.
                                p',q' IN (p,q) INSERT B
                                ==> formsubst i p' = formsubst i q') <=>
                           unifies i l)
              proof
                now [sufficient13]
                  assume qfree p [hyp2];
                  assume qfree q [hyp3];
                  assume forall p' q'. p',q' IN B ==> qfree p' /\ qfree q' [hyp4];
                  thus ((forall p q. p,q IN B ==> qfree p /\ qfree q)
                   ==> (exists l.
                            forall i.
                                (forall p q. p,q IN B ==> formsubst i p = formsubst i q) <=>
                                unifies i l))
                  ==> (exists l.
                           forall i.
                               formsubst i p = formsubst i q /\
                               (forall p' q'.
                                    p',q' IN B ==> formsubst i p' = formsubst i q') <=>
                               unifies i l)
                  proof
                    (exists l.
                         forall i.
                             (forall p q. p,q IN B ==> formsubst i p = formsubst i q) <=>
                             unifies i l)
                    ==> (exists l.
                             forall i.
                                 formsubst i p = formsubst i q /\
                                 (forall p' q'.
                                      p',q' IN B ==> formsubst i p' = formsubst i q') <=>
                                 unifies i l) [sufficient14]
                    proof
                      assume exists l.
                          forall i.
                              (forall p q. p,q IN B ==> formsubst i p = formsubst i q) <=>
                              unifies i l [given];
                      consider l such that forall i.
                          (forall p q. p,q IN B ==> formsubst i p = formsubst i q) <=>
                          unifies i l [given_fact] by MESON_TAC, given;
                      (exists l. forall i. formsubst i p = formsubst i q <=> unifies i l)
                      ==> (exists l'.
                               forall i.
                                   formsubst i p = formsubst i q /\ unifies i l <=>
                                   unifies i l') [sufficient16]
                      proof
                        assume exists l. forall i. formsubst i p = formsubst i q <=> unifies i l [given2];
                        consider m such that forall i. formsubst i p = formsubst i q <=> unifies i m [given_fact2] by MESON_TAC, given2;
                        take APPEND l m;
                        forall i.
                            formsubst i p = formsubst i q /\
                            ALL (\(s,t). termsubst i s = termsubst i t) l <=>
                            ALL (\(s,t). termsubst i s = termsubst i t) l /\
                            ALL (\(s,t). termsubst i s = termsubst i t) m [sufficient17] by (ASM_REWRITE_TAC [GSYM unifies] THEN REWRITE_TAC [CONJ_ACI]), hyp2, hyp3, hyp4, given_fact, given_fact2;
                      qed by REWRITE_TAC [unifies; ALL_APPEND], sufficient17;
                      (qfree p /\ qfree q
                       ==> (exists l.
                                forall i. formsubst i p = formsubst i q <=> unifies i l))
                      ==> (exists l.
                               forall i.
                                   formsubst i p = formsubst i q /\
                                   (forall p' q'.
                                        p',q' IN B ==> formsubst i p' = formsubst i q') <=>
                                   unifies i l) [sufficient15] by ASM_REWRITE_TAC [], hyp2, hyp3, hyp4, given_fact, sufficient16;
                    qed by MP_TAC
                      (SPECL [`p:form`; `q:form`] UNIFIER_FORMPAIR_TERMLIST), hyp2, hyp3, hyp4, given_fact, sufficient15;
                  qed by ASM_REWRITE_TAC [], hyp2, hyp3, hyp4, sufficient14;
                end;
                ((forall p q. p,q IN B ==> qfree p /\ qfree q)
                 ==> (exists l.
                          forall i.
                              (forall p q. p,q IN B ==> formsubst i p = formsubst i q) <=>
                              unifies i l))
                ==> (qfree p /\ qfree q) /\
                    (forall p' q'. p',q' IN B ==> qfree p' /\ qfree q')
                ==> (exists l.
                         forall i.
                             formsubst i p = formsubst i q /\
                             (forall p' q'.
                                  p',q' IN B ==> formsubst i p' = formsubst i q') <=>
                             unifies i l) [sufficient12] by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient13;
                ((forall p q. p,q IN B ==> qfree p /\ qfree q)
                 ==> (exists l.
                          forall i.
                              (forall p q. p,q IN B ==> formsubst i p = formsubst i q) <=>
                              unifies i l))
                ==> (forall p' q'.
                         (p' = p /\ q' = q ==> qfree p' /\ qfree q') /\
                         (p',q' IN B ==> qfree p' /\ qfree q'))
                ==> (exists l.
                         forall i.
                             (forall p' q'.
                                  (p' = p /\ q' = q
                                   ==> formsubst i p' = formsubst i q') /\
                                  (p',q' IN B ==> formsubst i p' = formsubst i q')) <=>
                             unifies i l) [sufficient11] by SIMP_TAC
                  [FORALL_AND_THM;
                  LEFT_FORALL_IMP_THM;
                  EXISTS_REFL;
                  LEFT_EXISTS_AND_THM;
                  RIGHT_EXISTS_AND_THM], sufficient12;
                ((forall p q. p,q IN B ==> qfree p /\ qfree q)
                 ==> (exists l.
                          forall i.
                              (forall p q. p,q IN B ==> formsubst i p = formsubst i q) <=>
                              unifies i l))
                ==> (forall p' q'.
                         p' = p /\ q' = q \/ p',q' IN B ==> qfree p' /\ qfree q')
                ==> (exists l.
                         forall i.
                             (forall p' q'.
                                  p' = p /\ q' = q \/ p',q' IN B
                                  ==> formsubst i p' = formsubst i q') <=>
                             unifies i l) [sufficient10] by REWRITE_TAC [TAUT `a \/ b ==> c <=> (a ==> c) /\ (b ==> c)`], sufficient11;
              qed by REWRITE_TAC [IN_INSERT; PAIR_EQ], sufficient10;
            end;
            forall p1 p2 s.
                ((forall p q. p,q IN s ==> qfree p /\ qfree q)
                 ==> (exists l.
                          forall i.
                              (forall p q.
                                   p,q IN s ==> formsubst i p = formsubst i q) <=>
                              unifies i l))
                ==> (forall p q. p,q IN (p1,p2) INSERT s ==> qfree p /\ qfree q)
                ==> (exists l.
                         forall i.
                             (forall p q.
                                  p,q IN (p1,p2) INSERT s
                                  ==> formsubst i p = formsubst i q) <=>
                             unifies i l) [sufficient8] by MAP_EVERY X_GEN_TAC
              [`p:form`;
              `q:form`;
              `B:(form#form)->bool`], sufficient9;
          qed by GEN_REWRITE_TAC I [FORALL_PAIR_THM], sufficient8;
        end;
        forall B.
            FINITE B
            ==> (forall p q. p,q IN B ==> qfree p /\ qfree q)
            ==> (exists l.
                     forall i.
                         (forall p q.
                              p,q IN B ==> formsubst i p = formsubst i q) <=>
                         unifies i l) [sufficient6] by MATCH_MP_TAC FINITE_INDUCT, sufficient7;
        forall B.
            FINITE B
            ==> (forall p q. p,q IN B ==> qfree p /\ qfree q)
            ==> (exists l.
                     forall i.
                         (forall p q.
                              p,q IN B ==> formsubst i p = formsubst i q) <=>
                         unifies i l) [sufficient5] by POP_ASSUM_LIST (K ALL_TAC), hyp, fold, sufficient6;
      qed by SPEC_TAC
        (`B:(form#form)->bool`, `B:(form#form)->bool`), hyp, fold, sufficient5;
    qed by SUBGOAL_THEN `FINITE(B:(form#form)->bool)` MP_TAC, hyp, fold, first3, second3;
  qed by SUBGOAL_THEN `!p q. (p,q) IN B ==> qfree p /\ qfree q` MP_TAC, hyp, fold, first2, second2;
qed by SUBGOAL_THEN
  `!i. Unifies i A =
                    !p q. (p,q) IN B ==> (formsubst i p = formsubst i q)`
  (fun th -> REWRITE_TAC [th]), hyp, fold, first, second;
|miz}));;

let MGU_EXISTS = Miz3_inline.prove
 (`FINITE s /\ (!p. p IN s ==> qfree p)
   ==> ((?i. Unifies i s) <=>
        (?i. Unifies i s /\
             !j. Unifies j s
                 ==> !p. qfree p
                         ==> (formsubst j p = formsubst j (formsubst i p))))`,
  ("@binding:Logic/unif.ml:1856:4:MGU_EXISTS:0", {miz|parameter s be form->bool;
FINITE s /\ (forall p. p IN s ==> qfree p)
==> ((exists i. Unifies i s) <=>
     (exists i.
          Unifies i s /\
          (forall j.
               Unifies j s
               ==> (forall p.
                        qfree p
                        ==> formsubst j p = formsubst j (formsubst i p)))))
proof
  now [sufficient]
    let l be (term#term)list;
    thus (exists i. unifies i l) <=>
    (exists i.
         unifies i l /\
         (forall j.
              unifies j l
              ==> (forall p.
                       qfree p
                       ==> formsubst j p = formsubst j (formsubst i p))))
    proof
      (exists i. unifies i l)
      ==> (exists i.
               unifies i l /\
               (forall j.
                    unifies j l
                    ==> (forall p.
                             qfree p
                             ==> formsubst j p = formsubst j (formsubst i p)))) [forward]
      proof
        assume exists i. unifies i l [given];
        consider i such that unifies i l [given_fact] by MESON_TAC, given;
        take unifier (THE (unify ([],l)));
        ((forall i. ~unifies i l)
         ==> unifies (unifier (THE NONE)) l /\
             (forall j.
                  unifies j l
                  ==> (forall p.
                           qfree p
                           ==> formsubst j p =
                               formsubst j (formsubst (unifier (THE NONE)) p)))) /\
        (forall a.
             (forall ans.
                  a = ans
                  ==> LOOPFREE ans /\
                      CONFLICTFREE ans /\
                      unifies (unifier ans) l /\
                      (forall i.
                           unifies i l
                           ==> termsubst i =
                               termsubst i o termsubst (unifier ans)))
             ==> unifies (unifier (THE (SOME a))) l /\
                 (forall j.
                      unifies j l
                      ==> (forall p.
                               qfree p
                               ==> formsubst j p =
                                   formsubst j
                                   (formsubst (unifier (THE (SOME a))) p)))) [sufficient5]
        proof
          thus (forall i. ~unifies i l)
          ==> unifies (unifier (THE NONE)) l /\
              (forall j.
                   unifies j l
                   ==> (forall p.
                            qfree p
                            ==> formsubst j p =
                                formsubst j (formsubst (unifier (THE NONE)) p))) by ASM_MESON_TAC [], given_fact;
          thus forall a.
              (forall ans.
                   a = ans
                   ==> LOOPFREE ans /\
                       CONFLICTFREE ans /\
                       unifies (unifier ans) l /\
                       (forall i.
                            unifies i l
                            ==> termsubst i =
                                termsubst i o termsubst (unifier ans)))
              ==> unifies (unifier (THE (SOME a))) l /\
                  (forall j.
                       unifies j l
                       ==> (forall p.
                                qfree p
                                ==> formsubst j p =
                                    formsubst j
                                    (formsubst (unifier (THE (SOME a))) p)))
          proof
            now [sufficient6]
              let u be (num#term)list;
              thus (forall ans.
                   u = ans
                   ==> LOOPFREE ans /\
                       CONFLICTFREE ans /\
                       unifies (unifier ans) l /\
                       (forall i.
                            unifies i l
                            ==> termsubst i = termsubst i o termsubst (unifier ans)))
              ==> unifies (unifier (THE (SOME u))) l /\
                  (forall j.
                       unifies j l
                       ==> (forall p.
                                qfree p
                                ==> formsubst j p =
                                    formsubst j
                                    (formsubst (unifier (THE (SOME u))) p)))
              proof
                now [sufficient9]
                  assume LOOPFREE u [hyp];
                  assume CONFLICTFREE u [hyp2];
                  assume unifies (unifier u) l [hyp3];
                  thus (forall i.
                       unifies i l ==> termsubst i = termsubst i o termsubst (unifier u))
                  ==> unifies (unifier u) l /\
                      (forall j.
                           unifies j l
                           ==> (forall p.
                                    qfree p
                                    ==> formsubst j p =
                                        formsubst j (formsubst (unifier u) p)))
                  proof
                    now [sufficient12]
                      let j be num->term;
                      thus (unifies j l ==> termsubst j = termsubst j o termsubst (unifier u))
                      ==> unifies j l
                      ==> (forall p.
                               qfree p
                               ==> formsubst j p = formsubst j (formsubst (unifier u) p))
                      proof
                        now [sufficient16]
                          assume forall x. termsubst j (termsubst (unifier u) x) = termsubst j x [hyp4];
                          thus forall p.
                              qfree p ==> formsubst j p = formsubst j (formsubst (unifier u) p)
                          proof
                            forall a0 a1.
                                Atom a0 (MAP (termsubst j) a1) =
                                Atom a0 (MAP (termsubst j o termsubst (unifier u)) a1) [sufficient20]
                            proof
                              let a0 be num;
                              let a1 be (term)list;
                              ALL (\x. termsubst j x = (termsubst j o termsubst (unifier u)) x) a1 [sufficient22] by ASM_REWRITE_TAC [o_THM; ALL_T], hyp4;
                              MAP (termsubst j) a1 = MAP (termsubst j o termsubst (unifier u)) a1 [sufficient21] by MATCH_MP_TAC MAP_EQ, sufficient22;
                            qed by AP_TERM_TAC, sufficient21;
                            forall a0 a1.
                                Atom a0 (MAP (termsubst j) a1) =
                                Atom a0 (MAP (termsubst j) (MAP (termsubst (unifier u)) a1)) [sufficient19] by REWRITE_TAC [GSYM MAP_o], sufficient20;
                            (forall a0 a1.
                                 Atom a0 (MAP (termsubst j) a1) =
                                 Atom a0 (MAP (termsubst j) (MAP (termsubst (unifier u)) a1))) /\
                            (forall a0 a1.
                                 (qfree a0
                                  ==> formsubst j a0 = formsubst j (formsubst (unifier u) a0)) /\
                                 (qfree a1
                                  ==> formsubst j a1 = formsubst j (formsubst (unifier u) a1))
                                 ==> qfree a0 /\ qfree a1
                                 ==> formsubst j a0 --> formsubst j a1 =
                                     formsubst j (formsubst (unifier u) a0) -->
                                     formsubst j (formsubst (unifier u) a1)) [sufficient18] by SIMP_TAC [], given_fact, hyp, hyp2, hyp3, hyp4, sufficient19;
                            (qfree False
                             ==> formsubst j False = formsubst j (formsubst (unifier u) False)) /\
                            (forall a0 a1.
                                 qfree (Atom a0 a1)
                                 ==> formsubst j (Atom a0 a1) =
                                     formsubst j (formsubst (unifier u) (Atom a0 a1))) /\
                            (forall a0 a1.
                                 (qfree a0
                                  ==> formsubst j a0 = formsubst j (formsubst (unifier u) a0)) /\
                                 (qfree a1
                                  ==> formsubst j a1 = formsubst j (formsubst (unifier u) a1))
                                 ==> qfree (a0 --> a1)
                                 ==> formsubst j (a0 --> a1) =
                                     formsubst j (formsubst (unifier u) (a0 --> a1))) /\
                            (forall a0 a1.
                                 (qfree a1
                                  ==> formsubst j a1 = formsubst j (formsubst (unifier u) a1))
                                 ==> qfree (!! a0 a1)
                                 ==> formsubst j (!! a0 a1) =
                                     formsubst j (formsubst (unifier u) (!! a0 a1))) [sufficient17] by REWRITE_TAC [formsubst; qfree], sufficient18;
                          qed by MATCH_MP_TAC form_INDUCTION, sufficient17;
                        end;
                        (forall x. termsubst j x = termsubst j (termsubst (unifier u) x))
                        ==> (forall p.
                                 qfree p
                                 ==> formsubst j p = formsubst j (formsubst (unifier u) p)) [sufficient15] by DISCH_THEN ((o) ASSUME_TAC GSYM), given_fact, hyp, hyp2, hyp3, sufficient16;
                        termsubst j = termsubst j o termsubst (unifier u)
                        ==> (forall p.
                                 qfree p
                                 ==> formsubst j p = formsubst j (formsubst (unifier u) p)) [sufficient14] by REWRITE_TAC [FUN_EQ_THM; o_THM], sufficient15;
                        (unifies j l ==> unifies j l) /\
                        (termsubst j = termsubst j o termsubst (unifier u)
                         ==> (forall p.
                                  qfree p
                                  ==> formsubst j p = formsubst j (formsubst (unifier u) p))) [sufficient13] by REWRITE_TAC [], sufficient14;
                      qed by MATCH_MP_TAC MONO_IMP, sufficient13;
                    end;
                    forall i.
                        (unifies i l ==> termsubst i = termsubst i o termsubst (unifier u))
                        ==> unifies i l
                        ==> (forall p.
                                 qfree p
                                 ==> formsubst i p = formsubst i (formsubst (unifier u) p)) [sufficient11] by X_GEN_TAC `j:num->term`, given_fact, hyp, hyp2, hyp3, sufficient12;
                    (forall i.
                         unifies i l ==> termsubst i = termsubst i o termsubst (unifier u))
                    ==> (forall j.
                             unifies j l
                             ==> (forall p.
                                      qfree p
                                      ==> formsubst j p =
                                          formsubst j (formsubst (unifier u) p))) [sufficient10] by MATCH_MP_TAC MONO_FORALL, sufficient11;
                  qed by ASM_REWRITE_TAC [], given_fact, hyp, hyp2, hyp3, sufficient10;
                end;
                LOOPFREE u /\
                CONFLICTFREE u /\
                unifies (unifier u) l /\
                (forall i.
                     unifies i l ==> termsubst i = termsubst i o termsubst (unifier u))
                ==> unifies (unifier u) l /\
                    (forall j.
                         unifies j l
                         ==> (forall p.
                                  qfree p
                                  ==> formsubst j p =
                                      formsubst j (formsubst (unifier u) p))) [sufficient8] by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), given_fact, sufficient9;
                (u = u
                 ==> LOOPFREE u /\
                     CONFLICTFREE u /\
                     unifies (unifier u) l /\
                     (forall i.
                          unifies i l
                          ==> termsubst i = termsubst i o termsubst (unifier u)))
                ==> unifies (unifier (THE (SOME u))) l /\
                    (forall j.
                         unifies j l
                         ==> (forall p.
                                  qfree p
                                  ==> formsubst j p =
                                      formsubst j
                                      (formsubst (unifier (THE (SOME u))) p))) [sufficient7] by REWRITE_TAC [THE], sufficient8;
              qed by DISCH_THEN ((o) MP_TAC (SPEC `u:(num#term)list`)), given_fact, sufficient7;
            end;
          qed by X_GEN_TAC `u:(num#term)list`, given_fact, sufficient6;
        end;
        ((forall ans.
              ((NONE :((num#term)list)option) = (NONE :((num#term)list)option)
               ==> (forall i. ~unifies i l)) /\
              ((NONE :((num#term)list)option) = SOME ans
               ==> LOOPFREE ans /\
                   CONFLICTFREE ans /\
                   unifies (unifier ans) l /\
                   (forall i.
                        unifies i l
                        ==> termsubst i = termsubst i o termsubst (unifier ans))))
         ==> unifies (unifier (THE (NONE :((num#term)list)option))) l /\
             (forall j.
                  unifies j l
                  ==> (forall p.
                           qfree p
                           ==> formsubst j p =
                               formsubst j
                               (formsubst
                                (unifier (THE (NONE :((num#term)list)option)))
                               p)))) /\
        (forall a.
             (forall ans.
                  (SOME a = (NONE :((num#term)list)option)
                   ==> (forall i. ~unifies i l)) /\
                  (SOME a = SOME ans
                   ==> LOOPFREE ans /\
                       CONFLICTFREE ans /\
                       unifies (unifier ans) l /\
                       (forall i.
                            unifies i l
                            ==> termsubst i =
                                termsubst i o termsubst (unifier ans))))
             ==> unifies (unifier (THE (SOME a))) l /\
                 (forall j.
                      unifies j l
                      ==> (forall p.
                               qfree p
                               ==> formsubst j p =
                                   formsubst j
                                   (formsubst (unifier (THE (SOME a))) p)))) [sufficient4] by REWRITE_TAC
          [prove_constructors_distinct option_RECURSION;
          prove_constructors_injective option_RECURSION], sufficient5;
        forall u.
            (forall ans.
                 (u = NONE ==> (forall i. ~unifies i l)) /\
                 (u = SOME ans
                  ==> LOOPFREE ans /\
                      CONFLICTFREE ans /\
                      unifies (unifier ans) l /\
                      (forall i.
                           unifies i l
                           ==> termsubst i =
                               termsubst i o termsubst (unifier ans))))
            ==> unifies (unifier (THE u)) l /\
                (forall j.
                     unifies j l
                     ==> (forall p.
                              qfree p
                              ==> formsubst j p =
                                  formsubst j (formsubst (unifier (THE u)) p))) [sufficient3] by MATCH_MP_TAC option_INDUCT, sufficient4;
        (forall ans.
             (unify ([],l) = NONE ==> (forall i. ~unifies i l)) /\
             (unify ([],l) = SOME ans
              ==> LOOPFREE ans /\
                  CONFLICTFREE ans /\
                  unifies (unifier ans) l /\
                  (forall i.
                       unifies i l
                       ==> termsubst i = termsubst i o termsubst (unifier ans))))
        ==> unifies (unifier (THE (unify ([],l)))) l /\
            (forall j.
                 unifies j l
                 ==> (forall p.
                          qfree p
                          ==> formsubst j p =
                              formsubst j
                              (formsubst (unifier (THE (unify ([],l)))) p))) [sufficient2] by SPEC_TAC
          (`unify ([],l)`, `u:((num#term)list)option`), given_fact, sufficient3;
      qed by MP_TAC
        (GEN `ans:(num#term)list`
           (SPEC `l:(term#term)list` UNIFY_WORKS_SIMPLE)), given_fact, sufficient2;
      (exists i.
           unifies i l /\
           (forall j.
                unifies j l
                ==> (forall p.
                         qfree p
                         ==> formsubst j p = formsubst j (formsubst i p))))
      ==> (exists i. unifies i l) [backward]
      proof
        now [sufficient23]
          let i be num->term;
          assume unifies i l [hyp5];
          assume forall j.
              unifies j l
              ==> (forall p.
                       qfree p ==> formsubst j p = formsubst j (formsubst i p)) [hyp6];
          thus exists i. unifies i l by ASM_MESON_TAC [], hyp5, hyp6;
        end;
      qed by DISCH_THEN (X_CHOOSE_THEN `i:num->term` STRIP_ASSUME_TAC), sufficient23;
    qed by EQ_TAC, forward, backward;
  end;
qed by DISCH_THEN
  ((o)
     (X_CHOOSE_THEN `l:(term#term)list`
        (fun th -> REWRITE_TAC [th])) (MATCH_MP UNIFIER_SUBTERMS)), sufficient;
|miz}));;

let mgu = new_definition
  `mgu s = @i. Unifies i s /\
               !j. Unifies j s
                   ==> !p. qfree p
                           ==> (formsubst j p =
                                formsubst j (formsubst i p))`;;

let MGU = Miz3_inline.prove
 (`!s. FINITE s /\ (!p. p IN s ==> qfree p) /\ (?i. Unifies i s)
       ==> Unifies (mgu s) s /\
           !i. Unifies i s
               ==> !p. qfree p
                       ==> (formsubst i p =
                            formsubst i (formsubst (mgu s) p))`,
  ("@binding:Logic/unif.ml:1895:4:MGU:0", {miz|!s.
    FINITE s /\ (!p. p IN s ==> qfree p) /\ (?i. Unifies i s)
    ==> Unifies (mgu s) s /\
        (!i.
             Unifies i s
             ==> (!p.
                      qfree p
                      ==> formsubst i p =
                          formsubst i (formsubst (mgu s) p))) [1]
proof
  let s be form->bool;
  !i.
      Unifies i s
      ==> (!p. p IN s ==> qfree p)
      ==> FINITE s
      ==> Unifies (mgu s) s /\
          (!i.
               Unifies i s
               ==> (!p.
                        qfree p
                        ==> formsubst i p =
                            formsubst i (formsubst (mgu s) p))) [2]
  proof
    let i be num->term;
    assume Unifies i s [3];
    assume !p. p IN s ==> qfree p [4];
    assume FINITE s [5];
    ?i. Unifies i s [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),5,4,3;
    ?i.
    Unifies i s /\
    (!j.
    Unifies j s
    ==> (!p. qfree p ==> formsubst j p = formsubst j (formsubst i p))) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [GSYM MGU_EXISTS]),5,4,3,6;
    Unifies
    (@i.
    Unifies i s /\
    (!j.
    Unifies j s
    ==> (!p. qfree p ==> formsubst j p = formsubst j (formsubst i p))))
    s /\
    (!i.
    Unifies i s
    ==> (!p.
        qfree p
        ==> formsubst i p =
            formsubst i
            (formsubst
             (@i.
                  Unifies i s /\
                  (!j.
                       Unifies j s
                       ==> (!p.
                                qfree p
                                ==> formsubst j p =
                                    formsubst j (formsubst i p))))
            p))) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SELECT_CONV),5,4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [mgu]),5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General notion of an MGU.                                                 *)
(* ------------------------------------------------------------------------- *)

let FORMSUBST_TERMSUBST_LEMMA = Miz3_inline.prove
 (`(!p. qfree(p) ==> (formsubst i p = formsubst j (formsubst k p))) <=>
   (termsubst i = termsubst j o termsubst k)`,
  ("@binding:Logic/unif.ml:1910:4:FORMSUBST_TERMSUBST_LEMMA:0", {miz|parameter i j k be num->term;
(!p. qfree p ==> formsubst i p = formsubst j (formsubst k p)) =
termsubst i =
termsubst j o termsubst k [1]
proof
  (!p. qfree p ==> formsubst i p = formsubst j (formsubst k p))
  ==> (!x. termsubst i x = termsubst j (termsubst k x)) [2]
  proof
    assume !p. qfree p ==> formsubst i p = formsubst j (formsubst k p) [3];
    !t. termsubst i t = termsubst j (termsubst k t) [4]
    proof
      let t be term;
      !p.
          (qfree (Atom p [t])
           ==> formsubst i (Atom p [t]) =
               formsubst j (formsubst k (Atom p [t])))
          ==> termsubst i t = termsubst j (termsubst k t) [5]
      proof
        let p be num;
      qed from REWRITE_TAC [qfree; formsubst; MAP; form_INJ; CONS_11];
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "Atom p [t]")))),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "t:term")),3,4;
  (!x. termsubst i x = termsubst j (termsubst k x))
  ==> (!p. qfree p ==> formsubst i p = formsubst j (formsubst k p)) [6]
  proof
    assume !x. termsubst i x = termsubst j (termsubst k x) [7];
    !a1. MAP (termsubst i) a1 = MAP (termsubst j o termsubst k) a1 [8]
    proof
      let a1 be (term)list;
      ALL (\x. termsubst i x = (termsubst j o termsubst k) x) a1 [9]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [o_THM; ALL_T]),7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MAP_EQ),7,9;
    !a0 a1.
    Atom a0 (MAP (termsubst i) a1) =
    Atom a0 (MAP (termsubst j) (MAP (termsubst k) a1)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [form_INJ; GSYM MAP_o]),7,8;
    formsubst i False = formsubst j (formsubst k False) /\
    (!a0 a1. formsubst i (Atom a0 a1) = formsubst j (formsubst k (Atom a0 a1))) /\
    (!a0 a1.
    (qfree a0 ==> formsubst i a0 = formsubst j (formsubst k a0)) /\
    (qfree a1 ==> formsubst i a1 = formsubst j (formsubst k a1))
    ==> qfree a0 /\ qfree a1
    ==> formsubst i (a0 --> a1) = formsubst j (formsubst k (a0 --> a1))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [formsubst]),7,10;
    (qfree False ==> formsubst i False = formsubst j (formsubst k False)) /\
    (!a0 a1.
    qfree (Atom a0 a1)
    ==> formsubst i (Atom a0 a1) = formsubst j (formsubst k (Atom a0 a1))) /\
    (!a0 a1.
    (qfree a0 ==> formsubst i a0 = formsubst j (formsubst k a0)) /\
    (qfree a1 ==> formsubst i a1 = formsubst j (formsubst k a1))
    ==> qfree (a0 --> a1)
    ==> formsubst i (a0 --> a1) = formsubst j (formsubst k (a0 --> a1))) /\
    (!a0 a1.
    (qfree a1 ==> formsubst i a1 = formsubst j (formsubst k a1))
    ==> qfree (!! a0 a1)
    ==> formsubst i (!! a0 a1) = formsubst j (formsubst k (!! a0 a1))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [qfree]),7,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC form_INDUCTION),7,12;
  (!p. qfree p ==> formsubst i p = formsubst j (formsubst k p)) =
  (!x. termsubst i x = termsubst j (termsubst k x)) [13]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),13;
|miz}));;

let ismgu = new_definition
  `ismgu s i <=> Unifies i s /\
                 !j. Unifies j s
                     ==> ?k. (termsubst j = termsubst k o termsubst i)`;;

let ISMGU = Miz3_inline.prove
 (`ismgu s i <=> Unifies i s /\
                 !j. Unifies j s
                     ==> ?k. !p. qfree(p)
                                 ==> (formsubst j p =
                                      formsubst k (formsubst i p))`,
  ("@binding:Logic/unif.ml:1925:4:ISMGU:0", {miz|parameter s be form->bool;
parameter i be num->term;
ismgu s i <=>
Unifies i s /\
(forall j.
     Unifies j s
     ==> (exists k.
              forall p.
                  qfree p
                  ==> formsubst j p = formsubst k (formsubst i p))) by REWRITE_TAC [ismgu; FORMSUBST_TERMSUBST_LEMMA];
|miz}));;

let ISMGU_MGU = Miz3_inline.prove
 (`!s. FINITE(s) /\ (!p. p IN s ==> qfree p) /\ (?i. Unifies i s)
       ==> ismgu s (mgu s)`,
  ("@binding:Logic/unif.ml:1933:4:ISMGU_MGU:0", {miz|!s. (FINITE s /\ (forall p. p IN s ==> qfree p) /\ (exists i. Unifies i s)
==> ismgu s (mgu s))
proof
  let s be form->bool;
  now [sufficient]
    assume Unifies (mgu s) s [hyp];
    assume forall i.
        Unifies i s
        ==> (forall p.
                 qfree p
                 ==> formsubst i p = formsubst i (formsubst (mgu s) p)) [hyp2];
    thus ismgu s (mgu s) by (ASM_REWRITE_TAC [ISMGU] THEN ASM_MESON_TAC []), hyp, hyp2;
  end;
qed by DISCH_THEN ((o) STRIP_ASSUME_TAC (MATCH_MP MGU)), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Renaming. Note that we assume a bijection; the usual definition demands   *)
(* only the existence of a left inverse, but then you need to be explicit    *)
(* about the fact that the support is finite, hence the right inverse exists *)
(* anyway.                                                                   *)
(* ------------------------------------------------------------------------- *)

let renaming = new_definition
  `renaming i <=> ?j. (termsubst j o termsubst i = I) /\
                      (termsubst i o termsubst j = I)`;;

let RENAMING = Miz3_inline.prove
 (`renaming i ==> (!x. ?y. i(x) = V y) /\
                  (!x x'. (i(x') = i(x)) ==> (x' = x))`,
  ("@binding:Logic/unif.ml:1950:4:RENAMING:0", {miz|parameter i be num->term;
renaming i
==> (forall x. exists y. i x = V y) /\
    (forall x x'. i x' = i x ==> x' = x)
proof
  now [sufficient2]
    let j be num->term;
    assume forall x. termsubst j (termsubst i x) = x [hyp];
    thus (forall x. exists y. i x = V y) /\ (forall x x'. i x' = i x ==> x' = x)
    proof
      thus forall x. exists y. i x = V y
      proof
        let x be num;
        termsubst j (termsubst i (V x)) = V x [fact] by SPEC `V x`, hyp;
        termsubst j (termsubst i (V x)) = V x ==> (exists y. i x = V y) [sufficient5] by (REWRITE_TAC [termsubst] THEN MESON_TAC [term_CASES; termsubst; term_DISTINCT]);
      qed by MATCH_MP_TAC, sufficient5, fact;
      thus forall x x'. i x' = i x ==> x' = x
      proof
        now [sufficient3]
          let x2 x1 be num;
          thus i x2 = i x1 ==> x2 = x1
          proof
            termsubst j (termsubst i (V x2)) = V x2
            ==> termsubst j (termsubst i (V x1)) = V x1
            ==> i x2 = i x1
            ==> x2 = x1 [sufficient4] by (REWRITE_TAC [termsubst] THEN MESON_TAC [term_INJ]);
          qed by FIRST_X_ASSUM
            (fun th ->
               then_ (MP_TAC (SPEC `V x1` th))
                 (MP_TAC (SPEC `V x2` th))), hyp, sufficient4;
        end;
      qed by MAP_EVERY X_GEN_TAC [`x1:num`; `x2:num`], hyp, sufficient3;
    end;
  end;
  (exists j.
       (forall x. termsubst j (termsubst i x) = x) /\
       (forall x. termsubst i (termsubst j x) = x))
  ==> (forall x. exists y. i x = V y) /\
      (forall x x'. i x' = i x ==> x' = x) [sufficient] by DISCH_THEN
    (X_CHOOSE_THEN `j:num->term` ((o) ASSUME_TAC CONJUNCT1)), sufficient2;
qed by REWRITE_TAC [renaming; FUN_EQ_THM; o_THM; I_DEF], sufficient;
|miz}));;

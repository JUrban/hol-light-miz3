(* ========================================================================= *)
(* Properties of the lexicographic path order.                               *)
(* ========================================================================= *)

let ITLIST_ADD_1_POS = Miz3_inline.prove
 (`!l. 0 < ITLIST (+) l 1`,
  ("@binding:Logic/lpo.ml:5:4:ITLIST_ADD_1_POS:0", {miz|!l. 0 < ITLIST (+) l 1 [1]
proof
  0 < ITLIST (+) [] 1 [2] by REWRITE_TAC [ITLIST; ARITH];
  !h t. 0 < ITLIST (+) t 1 ==> 0 < ITLIST (+) (CONS h t) 1 [3]
  proof
    let h be num;
    let t be (num)list;
    assume 0 < ITLIST (+) t 1 [4];
    0 < ITLIST (+) t 1 ==> 0 < h + ITLIST (+) t 1 [5] from ARITH_TAC;
    0 < h + ITLIST (+) t 1 [6]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ITLIST; ARITH]),4,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let FVT_FUN_EMPTY = Miz3_inline.prove
 (`!f a args. MEM a args /\ (FVT(Fn f args) = {}) ==> (FVT a = {})`,
  ("@binding:Logic/lpo.ml:10:4:FVT_FUN_EMPTY:0", {miz|!(f:num) (a:term) (args:(term)list).
    (MEM:term->(term)list->bool) (a:term) (args:(term)list) /\
    (FVT:term->num->bool)
    ((Fn:num->(term)list->term) (f:num) (args:(term)list)) =
    {}
    ==> (FVT:term->num->bool) (a:term) = {} [1]
proof
  !(a:term) (args:(term)list).
      (MEM:term->(term)list->bool) (a:term) (args:(term)list) /\
      (!(x:num).
           ~(?(x':num->bool).
                 (x:num) IN (x':num->bool) /\
                 (?(x:term).
                      (MEM:term->(term)list->bool) (x:term)
                      (args:(term)list) /\
                      (!(x'':num).
                           ((x'':num) IN (x':num->bool)) =
                           ((x'':num) IN
                            (FVT:term->num->bool) (x:term))))))
      ==> (!(x:num). ~((x:num) IN (FVT:term->num->bool) (a:term))) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [FVT; EXTENSION; NOT_IN_EMPTY; IN_LIST_UNION; MEM_MAP; GSYM EX_MEM; o_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Notion of an *element* being nonwellfounded: can start a dchain.          *)
(* ------------------------------------------------------------------------- *)

let NONWF = new_definition
  `NONWF(R) a <=> ?s:num->A. (s 0 = a) /\ (!n. R (s(SUC n)) (s n))`;;

let WF_NONWF = Miz3_inline.prove
 (`WF(R) <=> !a. ~(NONWF(R) a)`,
  ("@binding:Logic/lpo.ml:22:4:WF_NONWF:0", {miz|parameter R be ?249996->?249996->bool;
(WF:(?249996->?249996->bool)->bool) (R:?249996->?249996->bool) =
(!(a:?249996).
     ~(NONWF:(?249996->?249996->bool)->?249996->bool)
      (R:?249996->?249996->bool)
      (a:?249996)) [1]
proof
  ~(?(s:num->?249996).
        !(n:num).
            (R:?249996->?249996->bool)
            ((s:num->?249996) ((SUC:num->num) (n:num)))
            ((s:num->?249996) (n:num))) =
  (!(a:?249996).
       ~(?(s:num->?249996).
             (s:num->?249996) 0 = (a:?249996) /\
             (!(n:num).
                  (R:?249996->?249996->bool)
                  ((s:num->?249996) ((SUC:num->num) (n:num)))
                  ((s:num->?249996) (n:num))))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_DCHAIN; NONWF]),2;
|miz}));;

let NONWF_SUCCESSOR = Miz3_inline.prove
 (`!R a:A b. NONWF(R) b /\ R b a ==> NONWF(R) a`,
  ("@binding:Logic/lpo.ml:26:4:NONWF_SUCCESSOR:0", {miz|(!(R :A->A->bool). !a b. NONWF R b /\ R b a ==> NONWF R a) [1]
proof
  !b a (R :A->A->bool).
      NONWF (R :A->A->bool) b /\ (R :A->A->bool) b a
      ==> NONWF (R :A->A->bool) a [2]
  proof
    let b a be A;
    let R be A->A->bool;
    R b a
    ==> (?s. s 0 = b /\ (!n. R (s (SUC n)) (s n)))
    ==> (?s. s 0 = a /\ (!n. R (s (SUC n)) (s n))) [3]
    proof
      assume R b a [4];
      !s.
          (!n. R (s (SUC n)) (s n))
          ==> s 0 = b
          ==> (?s. s 0 = a /\ (!n. R (s (SUC n)) (s n))) [5]
      proof
        let s be num->A;
        assume !n. R (s (SUC n)) (s n) [6];
        assume s 0 = b [7];
        !n. R (s (SUC n - 1)) (if n = 0 then a else s (n - 1)) [8]
        proof
          let n be num;
          n = 0 ==> R (s (SUC n - 1)) a [9]
          proof
            assume n = 0 [10];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH]),4,7,6,10;
          ~(n = 0) ==> R (s (SUC n - 1)) (s (n - 1)) [11]
          proof
            assume ~(n = 0) [12];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "~(n = 0) ==> (SUC n - 1 = SUC(n - 1))")]),4,7,6,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,7,6,9,11;
        (\n. if n = 0 then a else s (n - 1)) 0 = a /\
        (!n.
             R ((\n. if n = 0 then a else s (n - 1)) (SUC n))
             ((\n. if n = 0 then a else s (n - 1)) n)) [13]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_SUC])),4,7,6,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. if n = 0 then a:A else s(n - 1)")),4,7,6,13;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:num->A") STRIP_ASSUME_TAC)),4,5;
    (?s. s 0 = b /\ (!n. R (s (SUC n)) (s n))) /\ R b a
    ==> (?s. s 0 = a /\ (!n. R (s (SUC n)) (s n))) [14]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NONWF]),14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let WF_NONWF = Miz3_inline.prove
 (`WF(\x:A y. R x y /\ ~(NONWF(R) y))`,
  ("@binding:Logic/lpo.ml:36:4:WF_NONWF:0", {miz|parameter R be A->A->bool;
WF (\x y. R x y /\ ~NONWF R y)
proof
  now [sufficient2]
    let s be num->A;
    thus (forall n.
         R (s (SUC n)) (s n) /\
         ~(exists s'. s' 0 = s n /\ (forall n. R (s' (SUC n)) (s' n))))
    ==> false
    proof
      now [sufficient4]
        assume forall n. R (s (SUC n)) (s n) [hyp];
        thus (forall n.
             ~(exists s'. s' 0 = s n /\ (forall n. R (s' (SUC n)) (s' n))))
        ==> false
        proof
          exists s'. s' 0 = s 0 /\ (forall n. R (s' (SUC n)) (s' n)) [sufficient6]
          proof
            take s;
          qed by ASM_REWRITE_TAC [], hyp;
          ~(exists s'. s' 0 = s 0 /\ (forall n. R (s' (SUC n)) (s' n))) ==> false [sufficient5] by REWRITE_TAC [], sufficient6;
        qed by DISCH_THEN ((o) MP_TAC (SPEC `0`)), hyp, sufficient5;
      end;
      ~((forall n. R (s (SUC n)) (s n)) /\
        (forall n.
             ~(exists s'. s' 0 = s n /\ (forall n. R (s' (SUC n)) (s' n))))) [sufficient3] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient4;
    qed by REWRITE_TAC [FORALL_AND_THM], sufficient3;
  end;
  ~(exists s.
        forall n.
            R (s (SUC n)) (s n) /\
            ~(exists s'. s' 0 = s n /\ (forall n. R (s' (SUC n)) (s' n)))) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `s:num->A` MP_TAC), sufficient2;
qed by REWRITE_TAC [WF_DCHAIN; NONWF], sufficient;
|miz}));;

let NONWF_INDUCT = Miz3_inline.prove
 (`(!a. ~(NONWF(R) a) /\ (!b. R b a ==> P(b)) ==> P(a))
   ==> !x. ~(NONWF(R) x) ==> P(x)`,
  ("@binding:Logic/lpo.ml:45:4:NONWF_INDUCT:0", {miz|parameter R be ?250116->?250116->bool;
parameter P be ?250116->bool;
(forall a. ~NONWF R a /\ (forall b. R b a ==> P b) ==> P a)
==> (forall x. ~NONWF R x ==> P x)
proof
  assume forall a. ~NONWF R a /\ (forall b. R b a ==> P b) ==> P a [hyp];
  forall x.
      (forall y. (\x y. R x y /\ ~NONWF R y) y x ==> ~NONWF R y ==> P y)
      ==> ~NONWF R x
      ==> P x [sufficient] by (REWRITE_TAC [] THEN ASM_MESON_TAC [NONWF_SUCCESSOR]), hyp;
qed by MATCH_MP_TAC (MATCH_MP (fst (EQ_IMP_RULE WF_IND)) WF_NONWF), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General result on "minimal" infinite descending chains.                   *)
(* ------------------------------------------------------------------------- *)

let WF_MINIMAL_STEP = Miz3_inline.prove
 (`!m:A->num a.
        NONWF(R) a
        ==> ?b. NONWF(R) b /\ R b a /\
                (!c. NONWF(R) c /\ R c a ==> m(b) <= m(c))`,
  ("@binding:Logic/lpo.ml:56:4:WF_MINIMAL_STEP:0", {miz|parameter R be A->A->bool;
!m a. (NONWF R a
==> (exists b.
         NONWF R b /\
         R b a /\
         (forall c. NONWF R c /\ R c a ==> m b <= m c)))
proof
  let m be A->num;
  let a be A;
  assume NONWF R a [hyp];
  ((exists n.
        (exists c. NONWF R c /\ R c a /\ m c = n) /\
        (forall m'.
             m' < n ==> ~(exists c. NONWF R c /\ R c a /\ m c = m')))
   ==> (exists b.
            NONWF R b /\
            R b a /\
            (forall c. NONWF R c /\ R c a ==> m b <= m c))) /\
  (exists n c. NONWF R c /\ R c a /\ m c = n) [sufficient3]
  proof
    thus (exists n.
         (exists c. NONWF R c /\ R c a /\ m c = n) /\
         (forall m'.
              m' < n ==> ~(exists c. NONWF R c /\ R c a /\ m c = m')))
    ==> (exists b.
             NONWF R b /\
             R b a /\
             (forall c. NONWF R c /\ R c a ==> m b <= m c)) by MESON_TAC [NOT_LT], hyp;
    thus exists n c. NONWF R c /\ R c a /\ m c = n
    proof
      now [sufficient6]
        let s be num->A;
        assume s 0 = a [hyp2];
        assume forall n. R (s (SUC n)) (s n) [hyp3];
        thus exists n c.
            (exists s. s 0 = c /\ (forall n. R (s (SUC n)) (s n))) /\
            R c a /\
            m c = n
        proof
          exists s'.
              (s' 0 = s 1 /\ (forall n. R (s' (SUC n)) (s' n))) /\ R (s 1) a [sufficient8]
          proof
            take \n. s (SUC n);
          qed by (ASM_REWRITE_TAC [ARITH] THEN ASM_MESON_TAC [num_CONV `1`]), hyp2, hyp3;
          (exists s'. s' 0 = s 1 /\ (forall n. R (s' (SUC n)) (s' n))) /\
          R (s 1) a /\
          m (s 1) = m (s 1) [sufficient7] by ASM_REWRITE_TAC [LEFT_AND_EXISTS_THM], hyp2, hyp3, sufficient8;
        qed by MAP_EVERY EXISTS_TAC
          [`(m:A->num) (s 1)`; `(s:num->A) 1`], hyp2, hyp3, sufficient7;
      end;
      (exists s. s 0 = a /\ (forall n. R (s (SUC n)) (s n)))
      ==> (exists n c.
               (exists s. s 0 = c /\ (forall n. R (s (SUC n)) (s n))) /\
               R c a /\
               m c = n) [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `s:num->A` STRIP_ASSUME_TAC), sufficient6;
      NONWF R a ==> (exists n c. NONWF R c /\ R c a /\ m c = n) [sufficient4] by REWRITE_TAC [NONWF], sufficient5;
    qed by MATCH_MP_TAC, sufficient4, hyp;
  end;
  ((exists n.
        (\n. exists c. NONWF R c /\ R c a /\ m c = n) n /\
        (forall m'.
             m' < n ==> ~(\n. exists c. NONWF R c /\ R c a /\ m c = n) m'))
   ==> (exists b.
            NONWF R b /\
            R b a /\
            (forall c. NONWF R c /\ R c a ==> m b <= m c))) /\
  (exists n. (\n. exists c. NONWF R c /\ R c a /\ m c = n) n) [sufficient2] by REWRITE_TAC [], sufficient3;
  ((exists n. (\n. exists c. NONWF R c /\ R c a /\ m c = n) n) <=>
   (exists n.
        (\n. exists c. NONWF R c /\ R c a /\ m c = n) n /\
        (forall m'.
             m' < n ==> ~(\n. exists c. NONWF R c /\ R c a /\ m c = n) m')))
  ==> (exists b.
           NONWF R b /\
           R b a /\
           (forall c. NONWF R c /\ R c a ==> m b <= m c)) [sufficient] by MATCH_MP_TAC (TAUT `(b ==> c) /\ a ==> (a <=> b) ==> c`), sufficient2;
qed by MP_TAC
  (SPEC `\n. ?c. NONWF(R) c /\ R c a /\ ((m:A->num)(c) = n)`
     num_WOP), hyp, sufficient;
|miz}));;

let WF_MINIMAL_DCHAIN = Miz3_inline.prove
 (`!m:A->num.
     WF(R) <=> ~(?t. (!n. R (t(SUC n)) (t n)) /\
                     (!s. NONWF(R) s ==> m(t 0) <= m(s)) /\
                     (!n s. NONWF(R) s /\ R s (t n) ==> m(t(SUC n)) <= m(s)))`,
  ("@binding:Logic/lpo.ml:71:4:WF_MINIMAL_DCHAIN:0", {miz|parameter R be A->A->bool;
!m.
    WF R =
    ~(?t.
          (!n. R (t (SUC n)) (t n)) /\
          (!s. NONWF R s ==> m (t 0) <= m s) /\
          (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s)) [1]
proof
  let m be A->num;
  (?s. !n. R (s (SUC n)) (s n))
  ==> (?t.
           (!n. R (t (SUC n)) (t n)) /\
           (!s. NONWF R s ==> m (t 0) <= m s) /\
           (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s)) [2]
  proof
    assume ?s. !n. R (s (SUC n)) (s n) [3];
    ?n s. (?s'. s' 0 = s /\ (!n. R (s' (SUC n)) (s' n))) /\ m s = n [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),3;
    ?n. (\n. ?s. NONWF R s /\ m s = n) n [5]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NONWF])),3,4;
    !n_0.
    (\n. ?s. NONWF R s /\ m s = n) n_0 /\
    (!m'. m' < n_0 ==> ~(\n. ?s. NONWF R s /\ m s = n) m')
    ==> (?t.
       (!n. R (t (SUC n)) (t n)) /\
       (!s. NONWF R s ==> m (t 0) <= m s) /\
       (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s)) [6]
    proof
      let n_0 be num;
      !a.
          (!m'. m' < n_0 ==> ~(?s. NONWF R s /\ m s = m'))
          ==> m a = n_0
          ==> NONWF R a
          ==> (?t.
                   (!n. R (t (SUC n)) (t n)) /\
                   (!s. NONWF R s ==> m (t 0) <= m s) /\
                   (!n s.
                        NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s)) [7]
      proof
        let a be A;
        assume !m'. m' < n_0 ==> ~(?s. NONWF R s /\ m s = m') [8];
        assume m a = n_0 [9];
        assume NONWF R a [10];
        !s. NONWF R s ==> m a <= m s [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [NOT_LT]),3,10,9,8;
        (!s. NONWF R s ==> m a <= m s)
        ==> (?t.
                 (!n. R (t (SUC n)) (t n)) /\
                 (!s. NONWF R s ==> m (t 0) <= m s) /\
                 (!n s.
                      NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s)) [12]
        proof
          assume !s. NONWF R s ==> m a <= m s [13];
          !t.
              t 0 = a /\
              (!n.
                   t (SUC n) =
                   (\b n.
                        @c.
                            NONWF R c /\
                            R c b /\
                            (!d. NONWF R d /\ R d b ==> m c <= m d))
                   (t n)
                   n)
              ==> (!n. R (t (SUC n)) (t n)) /\
                  (!s. NONWF R s ==> m (t 0) <= m s) /\
                  (!n s.
                       NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s) [14]
          proof
            let t be num->A;
            (!n.
                 t (SUC n) =
                 (@c.
                      NONWF R c /\
                      R c (t n) /\
                      (!d. NONWF R d /\ R d (t n) ==> m c <= m d)))
            ==> t 0 = a
            ==> (!n. R (t (SUC n)) (t n)) /\
                (!s. NONWF R s ==> m (t 0) <= m s) /\
                (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s) [15]
            proof
              assume !n.
                         t (SUC n) =
                         (@c.
                              NONWF R c /\
                              R c (t n) /\
                              (!d.
                                   NONWF R d /\ R d (t n)
                                   ==> m c <= m d)) [16];
              assume t 0 = a [17];
              !s. NONWF R s ==> m (t 0) <= m s [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,10,9,8,13,17,16;
              NONWF R (t 0) [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,10,9,8,13,17,16;
              ?c.
                  NONWF R c /\
                  R c (t 0) /\
                  (!d. NONWF R d /\ R d (t 0) ==> m c <= m d) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WF_MINIMAL_STEP),3,10,9,8,13,17,16,19;
              NONWF R
              (@c.
                   NONWF R c /\
                   R c (t 0) /\
                   (!d. NONWF R d /\ R d (t 0) ==> m c <= m d)) /\
              R
              (@c.
                   NONWF R c /\
                   R c (t 0) /\
                   (!d. NONWF R d /\ R d (t 0) ==> m c <= m d))
              (t 0) /\
              (!s.
                   NONWF R s /\ R s (t 0)
                   ==> m
                       (@c.
                            NONWF R c /\
                            R c (t 0) /\
                            (!d. NONWF R d /\ R d (t 0) ==> m c <= m d)) <=
                       m s) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),3,10,9,8,13,17,16,20;
              NONWF R (t (SUC 0)) /\
              R (t (SUC 0)) (t 0) /\
              (!s. NONWF R s /\ R s (t 0) ==> m (t (SUC 0)) <= m s) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (SPEC (parse_term "0")))),3,10,9,8,13,17,16,21;
              !n.
                  NONWF R (t (SUC n)) /\
                  R (t (SUC n)) (t n) /\
                  (!s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s)
                  ==> NONWF R (t (SUC (SUC n))) /\
                      R (t (SUC (SUC n))) (t (SUC n)) /\
                      (!s.
                           NONWF R s /\ R s (t (SUC n))
                           ==> m (t (SUC (SUC n))) <= m s) [23]
              proof
                let n be num;
                assume NONWF R (t (SUC n)) /\
                       R (t (SUC n)) (t n) /\
                       (!s.
                            NONWF R s /\ R s (t n)
                            ==> m (t (SUC n)) <= m s) [24];
                NONWF R (t (SUC n)) [25]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,10,9,8,13,17,16,24;
                ?c.
                    NONWF R c /\
                    R c (t (SUC n)) /\
                    (!d. NONWF R d /\ R d (t (SUC n)) ==> m c <= m d) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WF_MINIMAL_STEP),3,10,9,8,13,17,16,24,25;
                NONWF R
                (@c.
                     NONWF R c /\
                     R c (t (SUC n)) /\
                     (!d. NONWF R d /\ R d (t (SUC n)) ==> m c <= m d)) /\
                R
                (@c.
                     NONWF R c /\
                     R c (t (SUC n)) /\
                     (!d. NONWF R d /\ R d (t (SUC n)) ==> m c <= m d))
                (t (SUC n)) /\
                (!s.
                     NONWF R s /\ R s (t (SUC n))
                     ==> m
                         (@c.
                              NONWF R c /\
                              R c (t (SUC n)) /\
                              (!d.
                                   NONWF R d /\ R d (t (SUC n))
                                   ==> m c <= m d)) <=
                         m s) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),3,10,9,8,13,17,16,24,26;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (SPEC (parse_term "SUC n")))),3,10,9,8,13,17,16,24,27;
              !n.
                  NONWF R (t (SUC n)) /\
                  R (t (SUC n)) (t n) /\
                  (!s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),3,10,9,8,13,17,16,22,23;
              (!n. NONWF R (t (SUC n))) /\
              (!n. R (t (SUC n)) (t n)) /\
              (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [AND_FORALL_THM]),3,10,9,8,13,17,16,28;
              (!s. NONWF R s ==> m (t 0) <= m s) /\
              (!n. NONWF R (t (SUC n))) /\
              (!n. R (t (SUC n)) (t n)) /\
              (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,10,9,8,13,17,16,18,29;
              ?d.
                  (!s. NONWF R s ==> m (t 0) <= m s) /\
                  d /\
                  (!n. R (t (SUC n)) (t n)) /\
                  (!n s.
                       NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(!n. NONWF R (t(SUC n):A))")),3,10,9,8,13,17,16,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "!d. b /\\ d /\\ a /\\ c ==> a /\\ b /\\ c"))),3,10,9,8,13,17,16,31;
            t 0 = a /\
            (!n.
                 t (SUC n) =
                 (@c.
                      NONWF R c /\
                      R c (t n) /\
                      (!d. NONWF R d /\ R d (t n) ==> m c <= m d)))
            ==> (!n. R (t (SUC n)) (t n)) /\
                (!s. NONWF R s ==> m (t 0) <= m s) /\
                (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),3,10,9,8,13,15;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),3,10,9,8,13,32;
          !fn.
              fn 0 = a /\
              (!n.
                   fn (SUC n) =
                   (\b n.
                        @c.
                            NONWF R c /\
                            R c b /\
                            (!d. NONWF R d /\ R d b ==> m c <= m d))
                   (fn n)
                   n)
              ==> (!n. R (fn (SUC n)) (fn n)) /\
                  (!s. NONWF R s ==> m (fn 0) <= m s) /\
                  (!n s.
                       NONWF R s /\ R s (fn n)
                       ==> m (fn (SUC n)) <= m s) [33]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:num->A"))),3,10,9,8,13,14;
          (?fn.
               fn 0 = a /\
               (!n.
                    fn (SUC n) =
                    (\b n.
                         @c.
                             NONWF R c /\
                             R c b /\
                             (!d. NONWF R d /\ R d b ==> m c <= m d))
                    (fn n)
                    n))
          ==> (?t.
                   (!n. R (t (SUC n)) (t n)) /\
                   (!s. NONWF R s ==> m (t 0) <= m s) /\
                   (!n s.
                        NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s)) [34]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS)),3,10,9,8,13,33;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "a:A";
     parse_term
       "\\b (n:num). @c. NONWF(R) c /\\ R c b /\\\n                            !d. NONWF(R) d /\\ R d b ==> (m:A->num)(c) <= m(d)"]
     num_RECURSION)),3,10,9,8,13,34;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!s. NONWF R s ==> (m:A->num)(a) <= m(s)")
  ASSUME_TAC),3,10,9,8,11,12;
      (?s. NONWF R s /\ m s = n_0) /\
      (!m'. m' < n_0 ==> ~(?s. NONWF R s /\ m s = m'))
      ==> (?t.
               (!n. R (t (SUC n)) (t n)) /\
               (!s. NONWF R s ==> m (t 0) <= m s) /\
               (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s)) [35] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "a:A") STRIP_ASSUME_TAC)
     ASSUME_TAC)),3,7;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),3,35;
    (?n.
    (\n. ?s. NONWF R s /\ m s = n) n /\
    (!m'. m' < n ==> ~(\n. ?s. NONWF R s /\ m s = n) m'))
    ==> (?t.
    (!n. R (t (SUC n)) (t n)) /\
    (!s. NONWF R s ==> m (t 0) <= m s) /\
    (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s)) [36]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n_0:num") MP_TAC))),3,6;
    (?n. (\n. ?s. NONWF R s /\ m s = n) n) /\
    ((?n.
    (\n. ?s. NONWF R s /\ m s = n) n /\
    (!m'. m' < n ==> ~(\n. ?s. NONWF R s /\ m s = n) m'))
    ==> (?t.
    (!n. R (t (SUC n)) (t n)) /\
    (!s. NONWF R s ==> m (t 0) <= m s) /\
    (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s))) [37]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC)),3,5,36;
    (?n. (\n. ?s. NONWF R s /\ m s = n) n) =
    (?n.
    (\n. ?s. NONWF R s /\ m s = n) n /\
    (!m'. m' < n ==> ~(\n. ?s. NONWF R s /\ m s = n) m'))
    ==> (?t.
    (!n. R (t (SUC n)) (t n)) /\
    (!s. NONWF R s ==> m (t 0) <= m s) /\
    (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s)) [38]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (b ==> c) ==> (a <=> b) ==> c")))),3,37;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPEC (parse_term "\\n. ?s. NONWF(R) s /\\ ((m:A->num)(s) = n)") num_WOP)),3,38;
  (?t.
       (!n. R (t (SUC n)) (t n)) /\
       (!s. NONWF R s ==> m (t 0) <= m s) /\
       (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s))
  ==> (?s. !n. R (s (SUC n)) (s n)) [39] from MESON_TAC [];
  (?s. !n. R (s (SUC n)) (s n)) =
  (?t.
       (!n. R (t (SUC n)) (t n)) /\
       (!s. NONWF R s ==> m (t 0) <= m s) /\
       (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s)) [40]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,39;
  ~(?s. !n. R (s (SUC n)) (s n)) =
  ~(?t.
        (!n. R (t (SUC n)) (t n)) /\
        (!s. NONWF R s ==> m (t 0) <= m s) /\
        (!n s. NONWF R s /\ R s (t n) ==> m (t (SUC n)) <= m s)) [41]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),40;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_DCHAIN]),41;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Simple subsequence lemma finitely partitioning an infinite sequence.      *)
(* ------------------------------------------------------------------------- *)

let SEQUENCE_SUBSEQUENCE = Miz3_inline.prove
 (`!P (x:num->A).
        (!n. ?m. n < m /\ P(x m)) ==> ?f. subseq f /\ !n. P(x(f n))`,
  ("@binding:Logic/lpo.ml:105:4:SEQUENCE_SUBSEQUENCE:0", {miz|(!(P :A->bool).
 !x. (!n. ?m. n < m /\ P (x m)) ==> (?f. subseq f /\ (!n. P (x (f n))))) [1]
proof
  let P be A->bool;
  let x be num->A;
  !st.
      (!n. P (x (st n)))
      ==> (!n. n < st n)
      ==> (?f. subseq f /\ (!n. P (x (f n)))) [2]
  proof
    let st be num->num;
    assume !n. P (x (st n)) [3];
    assume !n. n < st n [4];
    !s.
    s 0 = st 0 /\ (!n. s (SUC n) = (\m p. st m) (s n) n)
    ==> subseq s /\ (!n. P (x (s n))) [5]
    proof
      let s be num->num;
      (!n. s (SUC n) = st (s n))
      ==> s 0 = st 0
      ==> subseq s /\ (!n. P (x (s n))) [6]
      proof
        assume !n. s (SUC n) = st (s n) [7];
        assume s 0 = st 0 [8];
        !n. s n < s (SUC n) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,3,8,7;
        subseq s [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSEQ_SUC]),4,3,8,7,9;
        P (x (s 0)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,3,8,7;
        !n. P (x (s n)) ==> P (x (s (SUC n))) [12]
        proof
          let n be num;
          assume P (x (s n)) [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,8,7,13;
        !n. P (x (s n)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (INDUCT_TAC),4,3,8,7,11,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,3,8,7,10,14;
      s 0 = st 0 /\ (!n. s (SUC n) = st (s n))
      ==> subseq s /\ (!n. P (x (s n))) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [])),4,3,15;
    !fn.
    fn 0 = st 0 /\ (!n. fn (SUC n) = (\m p. st m) (fn n) n)
    ==> subseq fn /\ (!n. P (x (fn n))) [16]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "s:num->num"))),4,3,5;
    (?fn. fn 0 = st 0 /\ (!n. fn (SUC n) = (\m p. st m) (fn n) n))
    ==> (?f. subseq f /\ (!n. P (x (f n)))) [17]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS)),4,3,16;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL [parse_term "st(0):num"; parse_term "\\m:num p:num. st(m):num"]
     num_RECURSION)),4,3,17;
  (?m. (!n. n < m n) /\ (!n. P (x (m n))))
  ==> (?f. subseq f /\ (!n. P (x (f n)))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "st:num->num") STRIP_ASSUME_TAC)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SKOLEM_THM; FORALL_AND_THM]),18;
|miz}));;

let SEQUENCE_PARTITION_LEMMA = Miz3_inline.prove
 (`!x:num->A s. FINITE(s) /\ (!n. x(n) IN s)
                ==> ?a f. subseq f /\ (!n. x(f n) = a)`,
  ("@binding:Logic/lpo.ml:116:4:SEQUENCE_PARTITION_LEMMA:0", {miz|!(x:num->A) s. (FINITE s /\ (forall n. x n IN s)
==> (exists a f. subseq f /\ (forall n. x (f n) = a)))
proof
  let x be num->A;
  let s be A->bool;
  assume FINITE s /\ (forall n. x n IN s) [hyp];
  exists a. forall n. exists m. n < m /\ x m = a [first]
  proof
    ((exists n. forall m. ~(n < m))
     ==> (exists a. forall n. exists m. n < m /\ x m = a)) /\
    (forall x' s.
         ((exists n. forall m. n < m ==> x m IN s)
          ==> (exists a. forall n. exists m. n < m /\ x m = a))
         ==> (exists n. forall m. n < m ==> x m IN x' INSERT s)
         ==> (exists a. forall n. exists m. n < m /\ x m = a)) [sufficient4]
    proof
      thus (exists n. forall m. ~(n < m))
      ==> (exists a. forall n. exists m. n < m /\ x m = a) by MESON_TAC [LT];
      thus forall x' s.
          ((exists n. forall m. n < m ==> x m IN s)
           ==> (exists a. forall n. exists m. n < m /\ x m = a))
          ==> (exists n. forall m. n < m ==> x m IN x' INSERT s)
          ==> (exists a. forall n. exists m. n < m /\ x m = a)
      proof
        now [sufficient5]
          let b be A;
          let s be A->bool;
          thus ((exists n. forall m. n < m ==> x m IN s)
           ==> (exists a. forall n. exists m. n < m /\ x m = a))
          ==> (exists n. forall m. n < m ==> x m IN b INSERT s)
          ==> (exists a. forall n. exists m. n < m /\ x m = a)
          proof
            (forall n. exists m. n < m /\ ~(x m IN s)) /\
            (exists n. forall m. n < m ==> x m = b \/ x m IN s)
            ==> (exists a. forall n. exists m. n < m /\ x m = a) [sufficient7] by ASM_MESON_TAC [ARITH_RULE `(m + n < p:num ==> m < p /\ n < p)`];
            ~(exists n. forall m. n < m ==> x m IN s) /\
            (exists n. forall m. n < m ==> x m IN b INSERT s)
            ==> (exists a. forall n. exists m. n < m /\ x m = a) [sufficient6] by REWRITE_TAC [IN_INSERT; NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP], sufficient7;
          qed by MATCH_MP_TAC
            (TAUT `(~a /\ c ==> b) ==> (a ==> b) ==> (c ==> b)`), sufficient6;
        end;
      qed by MAP_EVERY X_GEN_TAC [`b:A`; `s:A->bool`], sufficient5;
    end;
    ((exists n. forall m. n < m ==> x m IN {})
     ==> (exists a. forall n. exists m. n < m /\ x m = a)) /\
    (forall x' s.
         ((exists n. forall m. n < m ==> x m IN s)
          ==> (exists a. forall n. exists m. n < m /\ x m = a))
         ==> (exists n. forall m. n < m ==> x m IN x' INSERT s)
         ==> (exists a. forall n. exists m. n < m /\ x m = a)) [sufficient3] by REWRITE_TAC [NOT_IN_EMPTY], sufficient4;
    forall s.
        FINITE s
        ==> (exists n. forall m. n < m ==> x m IN s)
        ==> (exists a. forall n. exists m. n < m /\ x m = a) [sufficient2] by MATCH_MP_TAC FINITE_INDUCT, sufficient3;
    forall s.
        FINITE s
        ==> (exists n. forall m. n < m ==> x m IN s)
        ==> (exists a. forall n. exists m. n < m /\ x m = a) [sufficient] by POP_ASSUM_LIST (K ALL_TAC), hyp, sufficient2;
  qed by SUBGOAL_THEN
    `!s. FINITE s
            ==> (?n:num. !m. n < m ==> (x(m) IN s))
                ==> ?a:A. !n. ?m. n < m /\ (x m = a)`
    (fun th -> ASM_MESON_TAC [th]), hyp, sufficient;
  (exists a. forall n. exists m. n < m /\ x m = a)
  ==> (exists a f. subseq f /\ (forall n. x (f n) = a)) [second]
  proof
    forall a.
        (forall n. exists m. n < m /\ x m = a)
        ==> (exists f. subseq f /\ (forall n. x (f n) = a)) [sufficient8]
    proof
      let a be A;
      assume forall n. exists m. n < m /\ x m = a [hyp2];
    qed by (MP_TAC (ISPEC `\x:A. x = a` SEQUENCE_SUBSEQUENCE) THEN ASM_SIMP_TAC []), hyp, hyp2;
  qed by MATCH_MP_TAC MONO_EXISTS, sufficient8;
qed by SUBGOAL_THEN `?a:A. !n. ?m:num. n < m /\ (x m = a)` MP_TAC, hyp, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Term size (used as auxiliary notion).                                     *)
(* ------------------------------------------------------------------------- *)

let termsize_EXISTS = Miz3_inline.prove
 (`?termsize.
     (!x. termsize(V x) = 1) /\
     (!f args. termsize(Fn f args) = ITLIST (+) (MAP termsize args) 1)`,
  ("@binding:Logic/lpo.ml:140:4:termsize_EXISTS:0", {miz|?termsize.
    (!x. termsize (V x) = 1) /\
    (!f args. termsize (Fn f args) = ITLIST (+) (MAP termsize args) 1) [1]
proof
  !fn1.
      (?fn0.
           (!a. fn1 (V a) = 1) /\
           (!a0 a1. fn1 (Fn a0 a1) = ITLIST (+) (fn0 a1) 1) /\
           fn0 [] = [] /\
           (!a0 a1. fn0 (CONS a0 a1) = CONS (fn1 a0) (fn0 a1)))
      ==> (!x. fn1 (V x) = 1) /\
          (!f args. fn1 (Fn f args) = ITLIST (+) (MAP fn1 args) 1) [2]
  proof
    let fn1 be term->num;
    !fn0.
    (!a0 a1. fn0 (CONS a0 a1) = CONS (fn1 a0) (fn0 a1))
    ==> fn0 [] = []
    ==> (!a0 a1. fn1 (Fn a0 a1) = ITLIST (+) (fn0 a1) 1)
    ==> (!a. fn1 (V a) = 1)
    ==> (!x. fn1 (V x) = 1) /\
    (!f args. fn1 (Fn f args) = ITLIST (+) (MAP fn1 args) 1) [3]
    proof
      let fn0 be (term)list->(num)list;
      assume !a0 a1. fn0 (CONS a0 a1) = CONS (fn1 a0) (fn0 a1) [4];
      assume (fn0 [] = []) [5];
      assume !a0 a1. fn1 (Fn a0 a1) = ITLIST (+) (fn0 a1) 1 [6];
      assume !a. fn1 (V a) = 1 [7];
      ITLIST (+) (fn0 []) 1 = ITLIST (+) (MAP fn1 []) 1 [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [ITLIST; MAP]),7,6,5,4;
      !h t.
          ITLIST (+) (fn0 t) 1 = ITLIST (+) (MAP fn1 t) 1
          ==> ITLIST (+) (fn0 (CONS h t)) 1 =
              ITLIST (+) (MAP fn1 (CONS h t)) 1 [9]
      proof
        let h be term;
        let t be (term)list;
        assume ITLIST (+) (fn0 t) 1 = ITLIST (+) (MAP fn1 t) 1 [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ITLIST; MAP]),7,6,5,4,10;
      !args. ITLIST (+) (fn0 args) 1 = ITLIST (+) (MAP fn1 args) 1 [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),7,6,5,4,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  (?fn1 fn0.
       (!a. fn1 (V a) = 1) /\
       (!a0 a1. fn1 (Fn a0 a1) = ITLIST (+) (fn0 a1) 1) /\
       fn0 [] = [] /\
       (!a0 a1. fn0 (CONS a0 a1) = CONS (fn1 a0) (fn0 a1)))
  ==> (?termsize.
           (!x. termsize (V x) = 1) /\
           (!f args.
                termsize (Fn f args) = ITLIST (+) (MAP termsize args) 1)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),2;
  (?fn0 fn1.
       (!a. fn1 (V a) = 1) /\
       (!a0 a1. fn1 (Fn a0 a1) = ITLIST (+) (fn0 a1) 1) /\
       fn0 [] = [] /\
       (!a0 a1. fn0 (CONS a0 a1) = CONS (fn1 a0) (fn0 a1)))
  ==> (?termsize.
           (!x. termsize (V x) = 1) /\
           (!f args.
                termsize (Fn f args) = ITLIST (+) (MAP termsize args) 1)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),12;
  (?fn0 fn1.
       (!a. fn1 (V a) = (\x. 1) a) /\
       (!a0 a1.
            fn1 (Fn a0 a1) =
            (\f args ns. ITLIST (+) ns 1) a0 a1 (fn0 a1)) /\
       fn0 [] = [] /\
       (!a0 a1.
            fn0 (CONS a0 a1) =
            (\t ts n ns. CONS n ns) a0 a1 (fn1 a0) (fn0 a1)))
  ==> (?termsize.
           (!x. termsize (V x) = 1) /\
           (!f args.
                termsize (Fn f args) = ITLIST (+) (MAP termsize args) 1)) [14]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),13;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPECL
     [parse_term "\\x:num. 1";
     parse_term "\\(f:num) (args:term list) (ns:num list). ITLIST (+) ns 1";
     parse_term "[]:num list";
     parse_term "\\(t:term) (ts:term list) (n:num) (ns:num list). CONS n ns"]
     term_raw_RECURSION)),14;
|miz}));;

let termsize = new_specification ["termsize"] termsize_EXISTS;;

(* ------------------------------------------------------------------------- *)
(* Lexical extension of a relation, forcing equivalent list lengths.         *)
(* ------------------------------------------------------------------------- *)

let LEX_DEF = new_recursive_definition list_RECURSION
  `(LEX(<<) [] l <=> F) /\
   (LEX(<<) (CONS h t) l <=>
        if l = [] then F
        else if h << HD l then LENGTH t = LENGTH(TL l)
        else (h = HD l) /\ LEX(<<) t (TL l))`;;

let LEX = Miz3_inline.prove
 (`(LEX(<<) [] l <=> F) /\
   (LEX(<<) (CONS h1 t1) [] <=> F) /\
   (LEX(<<) (CONS h1 t1) (CONS h2 t2) <=>
        if h1 << h2 then LENGTH t1 = LENGTH t2
        else (h1 = h2) /\ LEX(<<) t1 t2)`,
  ("@binding:Logic/lpo.ml:167:4:LEX:0", {miz|parameter l t1 t2 be (?252424)list;
parameter h1 h2 be ?252424;
parameter << be ?252424->?252424->bool;
(LEX (<<) [] l <=> false) /\
(LEX (<<) (CONS h1 t1) [] <=> false) /\
(LEX (<<) (CONS h1 t1) (CONS h2 t2) <=>
 (if h1 << h2 then LENGTH t1 = LENGTH t2 else h1 = h2 /\ LEX (<<) t1 t2)) by REWRITE_TAC [LEX_DEF; NOT_CONS_NIL; HD; TL];
|miz}));;

let LEX_LENGTH = Miz3_inline.prove
 (`!l1 l2 R. LEX(R) l1 l2 ==> (LENGTH l1 = LENGTH l2)`,
  ("@binding:Logic/lpo.ml:175:4:LEX_LENGTH:0", {miz|!l1 l2 (R :?250786->?250786->bool).
    LEX (R :?250786->?250786->bool) l1 l2 ==> LENGTH l1 = LENGTH l2 [1]
proof
  !l2 R.
      LEX R ([] :(?250786)list) l2
      ==> LENGTH ([] :(?250786)list) = LENGTH l2 [2]
    by REWRITE_TAC [LEX];
  !h t.
      (!l2 (R :?250786->?250786->bool).
           LEX (R :?250786->?250786->bool) t l2
           ==> LENGTH t = LENGTH l2)
      ==> (!l2 (R :?250786->?250786->bool).
               LEX (R :?250786->?250786->bool) (CONS h t) l2
               ==> LENGTH (CONS h t) = LENGTH l2) [3]
  proof
    let h be ?250786;
    let t be (?250786)list;
    assume !l2 R. LEX R t l2 ==> LENGTH t = LENGTH l2 [4];
    !R.
    LEX R (CONS h t) ([] :(?250786)list)
    ==> LENGTH (CONS h t) = LENGTH ([] :(?250786)list) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX]),4;
    !h' t'.
    (!R. LEX R (CONS h t) t' ==> LENGTH (CONS h t) = LENGTH t')
    ==> (!R.
       LEX R (CONS h t) (CONS h' t')
       ==> LENGTH (CONS h t) = LENGTH (CONS h' t')) [6]
    proof
      let h' be ?250786;
      let t' be (?250786)list;
      assume !R. LEX R (CONS h t) t' ==> LENGTH (CONS h t) = LENGTH t' [7];
      !R.
          (if R h h'
           then LENGTH t = LENGTH t'
           else h = h' /\ LEX R t t')
          ==> LENGTH (CONS h t) = LENGTH (CONS h' t') [8]
      proof
        let R be ?250786->?250786->bool;
        R h h'
        ==> LENGTH t = LENGTH t'
        ==> LENGTH (CONS h t) = LENGTH (CONS h' t') [9]
        proof
          assume R h h' [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [LENGTH]),4,7,10;
        ~R h h'
        ==> h = h' /\ LEX R t t'
        ==> LENGTH (CONS h t) = LENGTH (CONS h' t') [11]
        proof
          assume ~R h h' [12];
          h = h' /\ LEX R t t' ==> SUC (LENGTH t) = SUC (LENGTH t') [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,7,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [LENGTH]),4,7,12,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,7,9,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEX]),4,7,8;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MONO_LEX = Miz3_inline.prove
 (`(!x:A y:A. R x y ==> S x y) ==> LEX R x y ==> LEX S x y`,
  ("@binding:Logic/lpo.ml:182:4:MONO_LEX:0", {miz|parameter R S be A->A->bool;
parameter x y be (A)list;
(!x y. R x y ==> S x y) ==> LEX R x y ==> LEX S x y [1]
proof
  assume !x y. R x y ==> S x y [2];
  !y. LEX R [] y ==> LEX S [] y [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX]),2;
  !h t.
      (!y. LEX R t y ==> LEX S t y)
      ==> (!y. LEX R (CONS h t) y ==> LEX S (CONS h t) y) [4]
  proof
    let h be A;
    let t be (A)list;
    assume !y. LEX R t y ==> LEX S t y [5];
    (LEX R (CONS h t) [] ==> LEX S (CONS h t) []) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LEX]),2,5;
    !h' t'.
    (LEX R (CONS h t) t' ==> LEX S (CONS h t) t')
    ==> LEX R (CONS h t) (CONS h' t')
    ==> LEX S (CONS h t) (CONS h' t') [7]
    proof
      let h' be A;
      let t' be (A)list;
      assume LEX R (CONS h t) t' ==> LEX S (CONS h t) t' [8];
      ~S h h'
      ==> R h h'
      ==> LENGTH t = LENGTH t'
      ==> h = h' /\ LEX S t t' [9]
      proof
        assume ~S h h' [10];
        assume R h h' [11];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LEX_LENGTH]),2,5,8,11,10;
      S h h'
      ==> ~R h h'
      ==> h = h' /\ LEX R t t'
      ==> LENGTH t = LENGTH t' [12]
      proof
        assume S h h' [13];
        assume ~R h h' [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LEX_LENGTH]),2,5,8,14,13;
      ~S h h'
      ==> ~R h h'
      ==> h = h' /\ LEX R t t'
      ==> h = h' /\ LEX S t t' [15]
      proof
        assume ~S h h' [16];
        assume ~R h h' [17];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LEX_LENGTH]),2,5,8,17,16;
      (if R h h' then LENGTH t = LENGTH t' else h = h' /\ LEX R t t')
      ==> (if S h h'
           then LENGTH t = LENGTH t'
           else h = h' /\ LEX S t t') [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),2,5,8,9,12,15;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEX]),2,5,8,18;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),2,5,6,7;
  !x y. LEX R x y ==> LEX S x y [19]
    by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),2,3,4;
  !y. LEX R x y ==> LEX S x y [20]
    by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "x:A list"), (parse_term "x:A list"))),2,19;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "y:A list"), (parse_term "y:A list"))),2,20;
|miz}));;

monotonicity_theorems := MONO_LEX::(!monotonicity_theorems);;

let LEX_MAP = Miz3_inline.prove
 (`!l1 l2. LEX (\x y. R (f x) (f y)) l1 l2 ==> LEX R (MAP f l1) (MAP f l2)`,
  ("@binding:Logic/lpo.ml:192:4:LEX_MAP:0", {miz|parameter R be ?250859->?250859->bool;
parameter f be ?250847->?250859;
!l1 l2. LEX (\x y. R (f x) (f y)) l1 l2 ==> LEX R (MAP f l1) (MAP f l2) [1]
proof
  !l2. LEX (\x y. R (f x) (f y)) [] l2 ==> LEX R (MAP f []) (MAP f l2) [2]
    by REWRITE_TAC [LEX; MAP];
  !h t.
      (!l2.
           LEX (\x y. R (f x) (f y)) t l2
           ==> LEX R (MAP f t) (MAP f l2))
      ==> (!l2.
               LEX (\x y. R (f x) (f y)) (CONS h t) l2
               ==> LEX R (MAP f (CONS h t)) (MAP f l2)) [3]
  proof
    let h be ?250847;
    let t be (?250847)list;
    assume !l2.
               LEX (\x y. R (f x) (f y)) t l2
               ==> LEX R (MAP f t) (MAP f l2) [4];
    LEX (\x y. R (f x) (f y)) (CONS h t) []
    ==> LEX R (CONS (f h) (MAP f t)) (MAP f []) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX; MAP]),4;
    !h' t'.
    (LEX (\x y. R (f x) (f y)) (CONS h t) t'
    ==> LEX R (CONS (f h) (MAP f t)) (MAP f t'))
    ==> LEX (\x y. R (f x) (f y)) (CONS h t) (CONS h' t')
    ==> LEX R (CONS (f h) (MAP f t)) (MAP f (CONS h' t')) [6]
    proof
      let h' be ?250847;
      let t' be (?250847)list;
      assume LEX (\x y. R (f x) (f y)) (CONS h t) t'
             ==> LEX R (CONS (f h) (MAP f t)) (MAP f t') [7];
      R (f h) (f h')
      ==> LENGTH t = LENGTH t'
      ==> (if T
           then LENGTH (MAP f t) = LENGTH (MAP f t')
           else f h = f h' /\ LEX R (MAP f t) (MAP f t')) [8]
      proof
        assume R (f h) (f h') [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LENGTH_MAP]),4,7,9;
      ~R (f h) (f h')
      ==> h = h' /\ LEX (\x y. R (f x) (f y)) t t'
      ==> (if F
           then LENGTH (MAP f t) = LENGTH (MAP f t')
           else f h = f h' /\ LEX R (MAP f t) (MAP f t')) [10]
      proof
        assume ~R (f h) (f h') [11];
        h = h' /\ LEX (\x y. R (f x) (f y)) t t'
        ==> f h = f h' /\ LEX R (MAP f t) (MAP f t') [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),4,7,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH_MAP]),4,7,11,12;
      (if R (f h) (f h')
       then LENGTH t = LENGTH t'
       else h = h' /\ LEX (\x y. R (f x) (f y)) t t')
      ==> (if R (f h) (f h')
           then LENGTH (MAP f t) = LENGTH (MAP f t')
           else f h = f h' /\ LEX R (MAP f t) (MAP f t')) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,7,8,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEX; MAP]),4,7,13;
    !l2.
    LEX (\x y. R (f x) (f y)) (CONS h t) l2
    ==> LEX R (CONS (f h) (MAP f t)) (MAP f l2) [14]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEX; MAP]),4,14;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LEX_REFL = Miz3_inline.prove
 (`!R l. (!x. MEM x l ==> ~(R x x)) ==> ~(LEX(R) l l)`,
  ("@binding:Logic/lpo.ml:198:4:LEX_REFL:0", {miz|!R l. (!(x :?250881). MEM x l ==> ~R x x) ==> ~LEX R l l [1]
proof
  let R be ?250881->?250881->bool;
  ((!x. MEM x [] ==> ~R x x) ==> ~LEX R [] []) [2]
    by ASM_REWRITE_TAC [LEX; MEM];
  !h t.
      ((!x. MEM x t ==> ~R x x) ==> ~LEX R t t)
      ==> (!x. MEM x (CONS h t) ==> ~R x x)
      ==> ~LEX R (CONS h t) (CONS h t) [3]
  proof
    let h be ?250881;
    let t be (?250881)list;
    assume (!x. MEM x t ==> ~R x x) ==> ~LEX R t t [4];
    R h h ==> (!x. x = h \/ MEM x t ==> ~R x x) ==> ~T [5]
    proof
      assume R h h [6];
      ~(!x. x = h \/ MEM x t ==> ~R x x) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),4,6,7;
    ~R h h ==> (!x. x = h \/ MEM x t ==> ~R x x) ==> ~LEX R t t [8]
    proof
      assume ~R h h [9];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,9;
    (!x. x = h \/ MEM x t ==> ~R x x) ==> ~(if R h h then T else LEX R t t) [10]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LEX; MEM]),4,10;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Stronger variant of WF preservation under lexicographic extension.        *)
(* ------------------------------------------------------------------------- *)

let LEX_LENGTH_CHAIN = Miz3_inline.prove
 (`!lis R. (!n. LEX(R) (lis(SUC n)) (lis n))
           ==> !n. LENGTH(lis(n)) = LENGTH(lis(0))`,
  ("@binding:Logic/lpo.ml:207:4:LEX_LENGTH_CHAIN:0", {miz|!lis (R :?250906->?250906->bool).
    (!n. LEX (R :?250906->?250906->bool) (lis (SUC n)) (lis n))
    ==> (!n. LENGTH (lis n) = LENGTH (lis 0)) [1]
proof
  (!(R :?250906->?250906->bool).
   !lis.
       (!n. LEX R (lis (SUC n)) (lis n))
       ==> (!n. LENGTH (lis n) = LENGTH (lis 0))) [2]
  proof
    let R be ?250906->?250906->bool;
    let lis be num->(?250906)list;
    (!n. LEX R (lis (SUC n)) (lis n)) ==> (!n. LENGTH (lis n) = LENGTH (lis 0)) [3]
    proof
      assume !n. LEX R (lis (SUC n)) (lis n) [4];
      LENGTH (lis 0) = LENGTH (lis 0) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),4;
      !n.
          LENGTH (lis n) = LENGTH (lis 0)
          ==> LENGTH (lis (SUC n)) = LENGTH (lis 0) [6]
      proof
        let n be num;
        assume LENGTH (lis n) = LENGTH (lis 0) [7];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LEX_LENGTH]),4,7;
    qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let WF_LEX_STRONG_INDUCT = Miz3_inline.prove
 (`!n lis. (LENGTH(lis 0) = n)
           ==> ~((!n a:A. MEM a (lis n) ==> ~(NONWF(R) a)) /\
                 (!n. LEX(R) (lis(SUC n)) (lis n)))`,
  ("@binding:Logic/lpo.ml:213:4:WF_LEX_STRONG_INDUCT:0", {miz|parameter R be A->A->bool;
!n lis.
    LENGTH (lis 0) = n
    ==> ~((!n a. MEM a (lis n) ==> ~NONWF R a) /\
          (!n. LEX R (lis (SUC n)) (lis n))) [1]
proof
  !lis.
      (!n. LEX R (lis (SUC n)) (lis n))
      ==> (!n a. MEM a (lis n) ==> ~NONWF R a)
      ==> LENGTH (lis 0) = 0
      ==> F [2]
  proof
    let lis be num->(A)list;
    assume !n. LEX R (lis (SUC n)) (lis n) [3];
    assume !n a. MEM a (lis n) ==> ~NONWF R a [4];
    assume LENGTH (lis 0) = 0 [5];
    (!n. LENGTH (lis n) = LENGTH (lis 0)) ==> F [6]
    proof
      assume !n. LENGTH (lis n) = LENGTH (lis 0) [7];
      ~(!n. lis n = []) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LEX]),5,4,3;
      (!n. LENGTH (lis n) = LENGTH (lis 0)) ==> F [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH_EQ_NIL]),5,4,3,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!n. LENGTH (lis n :(A)list) = LENGTH (lis 0)")),5,4,3,7,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP LEX_LENGTH_CHAIN))),5,4,3,6;
  !lis.
      LENGTH (lis 0) = 0
      ==> ~((!n a. MEM a (lis n) ==> ~NONWF R a) /\
            (!n. LEX R (lis (SUC n)) (lis n))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !n.
      (!lis.
           LENGTH (lis 0) = n
           ==> ~((!n a. MEM a (lis n) ==> ~NONWF R a) /\
                 (!n. LEX R (lis (SUC n)) (lis n))))
      ==> (!lis.
               LENGTH (lis 0) = SUC n
               ==> ~((!n a. MEM a (lis n) ==> ~NONWF R a) /\
                     (!n. LEX R (lis (SUC n)) (lis n)))) [11]
  proof
    let n be num;
    assume !lis.
               LENGTH (lis 0) = n
               ==> ~((!n a. MEM a (lis n) ==> ~NONWF R a) /\
                     (!n. LEX R (lis (SUC n)) (lis n))) [12];
    !lis.
    (!n. LEX R (lis (SUC n)) (lis n))
    ==> (!n a. MEM a (lis n) ==> ~NONWF R a)
    ==> LENGTH (lis 0) = SUC n
    ==> F [13]
    proof
      let lis be num->(A)list;
      assume !n. LEX R (lis (SUC n)) (lis n) [14];
      assume !n a. MEM a (lis n) ==> ~NONWF R a [15];
      assume LENGTH (lis 0) = SUC n [16];
      (!n'. LENGTH (lis n') = SUC n) ==> F [17]
      proof
        assume !n'. LENGTH (lis n') = SUC n [18];
        !n. ~(lis n = []) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LEX_LENGTH_CHAIN; LENGTH; NOT_SUC]),12,15,14,18;
        !m.
            ~(lis m = [])
            ==> CONS ((\n. HD (lis n)) m) ((\n. TL (lis n)) m) = lis m [20]
        proof
          let m be num;
          ~(([] :(A)list) = ([] :(A)list))
          ==> CONS (HD ([] :(A)list)) (TL ([] :(A)list)) =
              ([] :(A)list) [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [HD; TL]),12,15,14,18;
          !h (t :(A)list).
              (~((t :(A)list) = [])
               ==> CONS (HD (t :(A)list)) (TL (t :(A)list)) =
                   (t :(A)list))
              ==> ~(CONS h (t :(A)list) = [])
              ==> CONS (HD (CONS h (t :(A)list)))
                  (TL (CONS h (t :(A)list))) =
                  CONS h (t :(A)list) [22]
          proof
            let h be A;
            let t be (A)list;
            assume ~(t = []) ==> CONS (HD t) (TL t) = t [23];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [HD; TL]),12,15,14,18,23;
          (!(l :(A)list). ~(l = []) ==> CONS (HD l) (TL l) = l) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),12,15,14,18,21,22;
          ~(lis m = []) ==> CONS (HD (lis m)) (TL (lis m)) = lis m [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "(lis:num->(A)list) m"), (parse_term "l:(A)list"))),12,15,14,18,24;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [])),12,15,14,18,25;
        !n.
            ~(lis n = [])
            ==> CONS ((\n. HD (lis n)) n) ((\n. TL (lis n)) n) = lis n [26]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num"))),12,15,14,18,20;
        (!n. ~(lis n = []))
        ==> (!n.
                 CONS ((\n. HD (lis n)) n) ((\n. TL (lis n)) n) = lis n) [27]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL)),12,15,14,18,26;
        !n. CONS ((\n. HD (lis n)) n) ((\n. TL (lis n)) n) = lis n [28]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. ~(lis n :(A)list = [])") MP_TAC)),12,15,14,18,19,27;
        ?tl. !n. CONS ((\n. HD (lis n)) n) (tl n) = lis n [29]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n:num. TL(lis n):A list"))),12,15,14,18,28;
        ?hd tl. !n. CONS (hd n) (tl n) = lis n [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n:num. HD(lis n):A")),12,15,14,18,29;
        !hd tl.
            (!n'. LENGTH (CONS (hd n') (tl n')) = SUC n)
            ==> (!n.
                     LEX R (CONS (hd (SUC n)) (tl (SUC n)))
                     (CONS (hd n) (tl n)))
            ==> (!n a. MEM a (CONS (hd n) (tl n)) ==> ~NONWF R a)
            ==> F [31]
        proof
          let hd be num->A;
          let tl be num->(A)list;
          assume !n'. LENGTH (CONS (hd n') (tl n')) = SUC n [32];
          assume !n.
                     LEX R (CONS (hd (SUC n)) (tl (SUC n)))
                     (CONS (hd n) (tl n)) [33];
          assume !n a. MEM a (CONS (hd n) (tl n)) ==> ~NONWF R a [34];
          (!n a. MEM a (tl n) ==> ~NONWF R a)
          ==> (!n. ~NONWF R (hd n))
          ==> F [35]
          proof
            assume !n a. MEM a (tl n) ==> ~NONWF R a [36];
            assume !n. ~NONWF R (hd n) [37];
            (!m. LENGTH (tl m) = n)
            ==> ~(!n.
                      if R (hd (SUC n)) (hd n)
                      then LENGTH (tl (SUC n)) = LENGTH (tl n)
                      else hd (SUC n) = hd n /\
                           LEX R (tl (SUC n)) (tl n)) [38]
            proof
              assume !m. LENGTH (tl m) = n [39];
              !h.
                  hd 0 = h
                  ==> (!tl.
                           (!m. LENGTH (tl m) = n) /\
                           (!n a. MEM a (tl n) ==> ~NONWF R a)
                           ==> ~(!n.
                                     R (hd (SUC n)) (hd n) \/
                                     ~R (hd (SUC n)) (hd n) /\
                                     hd (SUC n) = hd n /\
                                     LEX R (tl (SUC n)) (tl n))) [40]
              proof
                let h be A;
                assume hd 0 = h [41];
                ~NONWF R h [42]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),12,37,41;
                !h.
                    ~NONWF R h /\
                    (!b.
                         R b h
                         ==> (!hd.
                                  hd 0 = b
                                  ==> (!n. ~NONWF R (hd n))
                                  ==> (!tl.
                                           (!m. LENGTH (tl m) = n) /\
                                           (!n a.
                                                MEM a (tl n)
                                                ==> ~NONWF R a)
                                           ==> ~(!n.
                                                     R (hd (SUC n))
                                                     (hd n) \/
                                                     ~R (hd (SUC n))
                                                      (hd n) /\
                                                     hd (SUC n) = hd n /\
                                                     LEX R (tl (SUC n))
                                                     (tl n)))))
                    ==> (!hd.
                             hd 0 = h
                             ==> (!n. ~NONWF R (hd n))
                             ==> (!tl.
                                      (!m. LENGTH (tl m) = n) /\
                                      (!n a.
                                           MEM a (tl n) ==> ~NONWF R a)
                                      ==> ~(!n.
                                                R (hd (SUC n)) (hd n) \/
                                                ~R (hd (SUC n)) (hd n) /\
                                                hd (SUC n) = hd n /\
                                                LEX R (tl (SUC n))
                                                (tl n)))) [43]
                proof
                  let h be A;
                  (!b.
                       R b h
                       ==> (!hd.
                                hd 0 = b
                                ==> (!n. ~NONWF R (hd n))
                                ==> (!tl.
                                         (!m. LENGTH (tl m) = n) /\
                                         (!n a.
                                              MEM a (tl n)
                                              ==> ~NONWF R a)
                                         ==> ~(!n.
                                                   R (hd (SUC n))
                                                   (hd n) \/
                                                   ~R (hd (SUC n))
                                                    (hd n) /\
                                                   hd (SUC n) = hd n /\
                                                   LEX R (tl (SUC n))
                                                   (tl n)))))
                  ==> ~NONWF R h
                  ==> (!hd.
                           hd 0 = h
                           ==> (!n. ~NONWF R (hd n))
                           ==> (!tl.
                                    (!m. LENGTH (tl m) = n) /\
                                    (!n a. MEM a (tl n) ==> ~NONWF R a)
                                    ==> ~(!n.
                                              R (hd (SUC n)) (hd n) \/
                                              ~R (hd (SUC n)) (hd n) /\
                                              hd (SUC n) = hd n /\
                                              LEX R (tl (SUC n)) (tl n)))) [44]
                  proof
                    assume !b.
                               R b h
                               ==> (!hd.
                                        hd 0 = b
                                        ==> (!n. ~NONWF R (hd n))
                                        ==> (!tl.
                                                 (!m.
                                                      LENGTH (tl m) = n) /\
                                                 (!n a.
                                                      MEM a (tl n)
                                                      ==> ~NONWF R a)
                                                 ==> ~(!n.
                                                           R
                                                           (hd (SUC n))
                                                           (hd n) \/
                                                           ~R
                                                            (hd
                                                            (SUC n))
                                                            (hd n) /\
                                                           hd (SUC n) =
                                                           hd n /\
                                                           LEX R
                                                           (tl (SUC n))
                                                           (tl n)))) [45];
                    assume ~NONWF R h [46];
                    (!lis.
                         LENGTH (lis 0) = n
                         ==> ~((!n a. MEM a (lis n) ==> ~NONWF R a) /\
                               (!n. LEX R (lis (SUC n)) (lis n))))
                    ==> ~NONWF R h
                    ==> (!b.
                             R b h
                             ==> (!hd.
                                      hd 0 = b
                                      ==> (!n. ~NONWF R (hd n))
                                      ==> (!tl.
                                               (!m. LENGTH (tl m) = n) /\
                                               (!n a.
                                                    MEM a (tl n)
                                                    ==> ~NONWF R a)
                                               ==> ~(!n.
                                                         R (hd (SUC n))
                                                         (hd n) \/
                                                         ~R
                                                          (hd (SUC n))
                                                          (hd n) /\
                                                         hd (SUC n) =
                                                         hd n /\
                                                         LEX R
                                                         (tl (SUC n))
                                                         (tl n)))))
                    ==> (!hd.
                             hd 0 = h
                             ==> (!n. ~NONWF R (hd n))
                             ==> (!tl.
                                      (!m. LENGTH (tl m) = n) /\
                                      (!n a.
                                           MEM a (tl n) ==> ~NONWF R a)
                                      ==> ~(!n.
                                                R (hd (SUC n)) (hd n) \/
                                                ~R (hd (SUC n)) (hd n) /\
                                                hd (SUC n) = hd n /\
                                                LEX R (tl (SUC n))
                                                (tl n)))) [47]
                    proof
                      assume !lis.
                                 LENGTH (lis 0) = n
                                 ==> ~((!n a.
                                            MEM a (lis n)
                                            ==> ~NONWF R a) /\
                                       (!n.
                                            LEX R (lis (SUC n)) (lis n))) [48];
                      assume ~NONWF R h [49];
                      assume !b.
                                 R b h
                                 ==> (!hd.
                                          hd 0 = b
                                          ==> (!n. ~NONWF R (hd n))
                                          ==> (!tl.
                                                   (!m.
                                                        LENGTH (tl m) =
                                                        n) /\
                                                   (!n a.
                                                        MEM a (tl n)
                                                        ==> ~NONWF R a)
                                                   ==> ~(!n.
                                                             R
                                                             (hd
                                                             (SUC n))
                                                             (hd n) \/
                                                             ~R
                                                              (hd
                                                              (SUC n))
                                                              (hd n) /\
                                                             hd (SUC n) =
                                                             hd n /\
                                                             LEX R
                                                             (tl
                                                             (SUC n))
                                                             (tl n)))) [50];
                      !hd.
                          hd 0 = h
                          ==> (!n. ~NONWF R (hd n))
                          ==> (!tl.
                                   (!m. LENGTH (tl m) = n) /\
                                   (!n a. MEM a (tl n) ==> ~NONWF R a)
                                   ==> ~(!n.
                                             R (hd (SUC n)) (hd n) \/
                                             ~R (hd (SUC n)) (hd n) /\
                                             hd (SUC n) = hd n /\
                                             LEX R (tl (SUC n)) (tl n))) [51]
                      proof
                        let hd be num->A;
                        !tl.
                            (!n.
                                 R (hd (SUC n)) (hd n) \/
                                 ~R (hd (SUC n)) (hd n) /\
                                 hd (SUC n) = hd n /\
                                 LEX R (tl (SUC n)) (tl n))
                            ==> (!n a. MEM a (tl n) ==> ~NONWF R a)
                            ==> (!m. LENGTH (tl m) = n)
                            ==> (!n. ~NONWF R (hd n))
                            ==> hd 0 = h
                            ==> F [52]
                        proof
                          let tl be num->(A)list;
                          assume !n.
                                     R (hd (SUC n)) (hd n) \/
                                     ~R (hd (SUC n)) (hd n) /\
                                     hd (SUC n) = hd n /\
                                     LEX R (tl (SUC n)) (tl n) [53];
                          assume !n a. MEM a (tl n) ==> ~NONWF R a [54];
                          assume !m. LENGTH (tl m) = n [55];
                          assume !n. ~NONWF R (hd n) [56];
                          assume hd 0 = h [57];
                          ?m. R (hd (SUC m)) (hd m) [58]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),50,49,48,57,56,55,54,53;
                          !p.
                              (!m'.
                                   m' < p ==> ~R (hd (SUC m')) (hd m'))
                              ==> R (hd (SUC p)) (hd p)
                              ==> F [59]
                          proof
                            let p be num;
                            assume !m'.
                                       m' < p
                                       ==> ~R (hd (SUC m')) (hd m') [60];
                            assume R (hd (SUC p)) (hd p) [61];
                            0 <= p ==> hd 0 = h [62]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),49,48,57,56,55,54,53,61,60;
                            !n'.
                                (n' <= p ==> hd n' = h)
                                ==> SUC n' <= p
                                ==> hd (SUC n') = h [63]
                            proof
                              let n' be num;
                              assume n' <= p ==> hd n' = h [64];
                              n' < p ==> hd (SUC n') = h [65]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_IMP_LE]),49,48,57,56,55,54,53,61,60,64;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_SUC_LT]),49,48,57,56,55,54,53,61,60,64,65;
                            !n. n <= p ==> hd n = h [66]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),49,48,57,56,55,54,53,61,60,62,63;
                            R (hd (SUC p)) h [67] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!n. n <= p ==> (hd n :A = h)")
  (fun th -> ASM_MESON_TAC [th; LE_REFL])),49,48,57,56,55,54,53,61,60,66;
                            !m.
                                R (hd (SUC (SUC (p + m))))
                                (hd (SUC (p + m))) \/
                                ~R (hd (SUC (SUC (p + m))))
                                 (hd (SUC (p + m))) /\
                                hd (SUC (SUC (p + m))) =
                                hd (SUC (p + m)) /\
                                LEX R (tl (SUC p + SUC m))
                                (tl (SUC p + m)) [68]
                            proof
                              let m be num;
                              R (hd (SUC (SUC (p + m))))
                              (hd (SUC (p + m))) \/
                              ~R (hd (SUC (SUC (p + m))))
                               (hd (SUC (p + m))) /\
                              hd (SUC (SUC (p + m))) = hd (SUC (p + m)) /\
                              LEX R (tl (SUC (SUC (p + m))))
                              (tl (SUC (p + m)))
                              ==> R (hd (SUC (SUC (p + m))))
                                  (hd (SUC (p + m))) \/
                                  ~R (hd (SUC (SUC (p + m))))
                                   (hd (SUC (p + m))) /\
                                  hd (SUC (SUC (p + m))) =
                                  hd (SUC (p + m)) /\
                                  LEX R (tl (SUC p + SUC m))
                                  (tl (SUC p + m)) [69]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ADD_CLAUSES]),49,48,57,56,55,54,53,61,60;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (check ((o) is_disj concl)))
     (SPEC (parse_term "SUC(p + m)")))),49,48,57,56,55,54,53,61,60,69;
                            !n.
                                R (hd (SUC (SUC (p + n))))
                                (hd (SUC (p + n))) \/
                                ~R (hd (SUC (SUC (p + n))))
                                 (hd (SUC (p + n))) /\
                                hd (SUC (SUC (p + n))) =
                                hd (SUC (p + n)) /\
                                LEX R (tl (SUC p + SUC n))
                                (tl (SUC p + n)) [70]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num")),49,48,57,56,55,54,53,61,60,68;
                            ((!m. LENGTH ((\n. tl (SUC p + n)) m) = n) /\
                             (!n a.
                                  MEM a ((\n. tl (SUC p + n)) n)
                                  ==> ~NONWF R a)
                             ==> ~(!n.
                                       R (hd (SUC (SUC (p + n))))
                                       (hd (SUC (p + n))) \/
                                       ~R (hd (SUC (SUC (p + n))))
                                        (hd (SUC (p + n))) /\
                                       hd (SUC (SUC (p + n))) =
                                       hd (SUC (p + n)) /\
                                       LEX R
                                       ((\n. tl (SUC p + n)) (SUC n))
                                       ((\n. tl (SUC p + n)) n)))
                            ==> F [71]
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),49,48,57,56,55,54,53,61,60,70;
                            ~(!tl.
                                  (!m. LENGTH (tl m) = n) /\
                                  (!n a. MEM a (tl n) ==> ~NONWF R a)
                                  ==> ~(!n.
                                            R (hd (SUC (SUC (p + n))))
                                            (hd (SUC (p + n))) \/
                                            ~R (hd (SUC (SUC (p + n))))
                                             (hd (SUC (p + n))) /\
                                            hd (SUC (SUC (p + n))) =
                                            hd (SUC (p + n)) /\
                                            LEX R (tl (SUC n)) (tl n))) [72]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\n. tl(SUC p + n):A list")))),49,48,57,56,55,54,53,61,60,71;
                            ((\n. hd (SUC p + n)) 0 = hd (SUC p)
                             ==> (!n.
                                      ~NONWF R ((\n. hd (SUC p + n)) n))
                             ==> (!tl.
                                      (!m. LENGTH (tl m) = n) /\
                                      (!n a.
                                           MEM a (tl n) ==> ~NONWF R a)
                                      ==> ~(!n.
                                                R
                                                ((\n. hd (SUC p + n))
                                                (SUC n))
                                                ((\n. hd (SUC p + n))
                                                n) \/
                                                ~R
                                                 ((\n. hd (SUC p + n))
                                                 (SUC n))
                                                 ((\n. hd (SUC p + n))
                                                 n) /\
                                                (\n. hd (SUC p + n))
                                                (SUC n) =
                                                (\n. hd (SUC p + n)) n /\
                                                LEX R (tl (SUC n))
                                                (tl n))))
                            ==> F [73]
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES; NOT_IMP])),49,48,57,56,55,54,53,61,60,72;
                            (!hd'.
                                 hd' 0 = hd (SUC p)
                                 ==> (!n. ~NONWF R (hd' n))
                                 ==> (!tl.
                                          (!m. LENGTH (tl m) = n) /\
                                          (!n a.
                                               MEM a (tl n)
                                               ==> ~NONWF R a)
                                          ==> ~(!n.
                                                    R (hd' (SUC n))
                                                    (hd' n) \/
                                                    ~R (hd' (SUC n))
                                                     (hd' n) /\
                                                    hd' (SUC n) = hd' n /\
                                                    LEX R (tl (SUC n))
                                                    (tl n))))
                            ==> F [74]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\n. hd(SUC p + n):A")))),49,48,57,56,55,54,53,61,60,73;
                            (R (hd (SUC p)) h
                             ==> (!hd'.
                                      hd' 0 = hd (SUC p)
                                      ==> (!n. ~NONWF R (hd' n))
                                      ==> (!tl.
                                               (!m. LENGTH (tl m) = n) /\
                                               (!n a.
                                                    MEM a (tl n)
                                                    ==> ~NONWF R a)
                                               ==> ~(!n.
                                                         R
                                                         (hd' (SUC n))
                                                         (hd' n) \/
                                                         ~R
                                                          (hd' (SUC n))
                                                          (hd' n) /\
                                                         hd' (SUC n) =
                                                         hd' n /\
                                                         LEX R
                                                         (tl (SUC n))
                                                         (tl n)))))
                            ==> F [75]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),49,48,57,56,55,54,53,61,60,67,74;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(hd:num->A) (SUC p)")))),50,49,48,57,56,55,54,53,61,60,75;
                          (?m.
                               R (hd (SUC m)) (hd m) /\
                               (!m'.
                                    m' < m ==> ~R (hd (SUC m')) (hd m')))
                          ==> F [76]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),50,49,48,57,56,55,54,53,59;
                          (?m. R (hd (SUC m)) (hd m)) ==> F [77]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [num_WOP]),50,49,48,57,56,55,54,53,76;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?m. R (hd(SUC m):A) (hd m)") MP_TAC),50,49,48,57,56,55,54,53,58,77;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),50,49,48,52;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "hd:num->A")),50,49,48,51;
                    (!b.
                         R b h
                         ==> (!hd.
                                  hd 0 = b
                                  ==> (!n. ~NONWF R (hd n))
                                  ==> (!tl.
                                           (!m. LENGTH (tl m) = n) /\
                                           (!n a.
                                                MEM a (tl n)
                                                ==> ~NONWF R a)
                                           ==> ~(!n.
                                                     R (hd (SUC n))
                                                     (hd n) \/
                                                     ~R (hd (SUC n))
                                                      (hd n) /\
                                                     hd (SUC n) = hd n /\
                                                     LEX R (tl (SUC n))
                                                     (tl n))))) /\
                    ~NONWF R h /\
                    (!lis.
                         LENGTH (lis 0) = n
                         ==> ~((!n a. MEM a (lis n) ==> ~NONWF R a) /\
                               (!n. LEX R (lis (SUC n)) (lis n))))
                    ==> (!hd.
                             hd 0 = h
                             ==> (!n. ~NONWF R (hd n))
                             ==> (!tl.
                                      (!m. LENGTH (tl m) = n) /\
                                      (!n a.
                                           MEM a (tl n) ==> ~NONWF R a)
                                      ==> ~(!n.
                                                R (hd (SUC n)) (hd n) \/
                                                ~R (hd (SUC n)) (hd n) /\
                                                hd (SUC n) = hd n /\
                                                LEX R (tl (SUC n))
                                                (tl n)))) [78]
                      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),47;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),12,46,45,78;
                qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),12,44;
                !a.
                    ~NONWF R a /\
                    (!b.
                         R b a
                         ==> (!hd.
                                  hd 0 = b
                                  ==> (!n. ~NONWF R (hd n))
                                  ==> (!tl.
                                           (!m. LENGTH (tl m) = n) /\
                                           (!n a.
                                                MEM a (tl n)
                                                ==> ~NONWF R a)
                                           ==> ~(!n.
                                                     R (hd (SUC n))
                                                     (hd n) \/
                                                     ~R (hd (SUC n))
                                                      (hd n) /\
                                                     hd (SUC n) = hd n /\
                                                     LEX R (tl (SUC n))
                                                     (tl n)))))
                    ==> (!hd.
                             hd 0 = a
                             ==> (!n. ~NONWF R (hd n))
                             ==> (!tl.
                                      (!m. LENGTH (tl m) = n) /\
                                      (!n a.
                                           MEM a (tl n) ==> ~NONWF R a)
                                      ==> ~(!n.
                                                R (hd (SUC n)) (hd n) \/
                                                ~R (hd (SUC n)) (hd n) /\
                                                hd (SUC n) = hd n /\
                                                LEX R (tl (SUC n))
                                                (tl n)))) [79]
                  by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "h:A")),12,43;
                !h.
                    ~NONWF R h
                    ==> (!hd.
                             hd 0 = h
                             ==> (!n. ~NONWF R (hd n))
                             ==> (!tl.
                                      (!m. LENGTH (tl m) = n) /\
                                      (!n a.
                                           MEM a (tl n) ==> ~NONWF R a)
                                      ==> ~(!n.
                                                R (hd (SUC n)) (hd n) \/
                                                ~R (hd (SUC n)) (hd n) /\
                                                hd (SUC n) = hd n /\
                                                LEX R (tl (SUC n))
                                                (tl n)))) [80]
                  by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NONWF_INDUCT),12,79;
                !h hd.
                    ~NONWF R h
                    ==> hd 0 = h
                    ==> (!n. ~NONWF R (hd n))
                    ==> (!tl.
                             (!m. LENGTH (tl m) = n) /\
                             (!n a. MEM a (tl n) ==> ~NONWF R a)
                             ==> ~(!n.
                                       R (hd (SUC n)) (hd n) \/
                                       ~R (hd (SUC n)) (hd n) /\
                                       hd (SUC n) = hd n /\
                                       LEX R (tl (SUC n)) (tl n))) [81]
                  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),12,80;
                !hd.
                    ~NONWF R h
                    ==> hd 0 = h
                    ==> (!n. ~NONWF R (hd n))
                    ==> (!tl.
                             (!m. LENGTH (tl m) = n) /\
                             (!n a. MEM a (tl n) ==> ~NONWF R a)
                             ==> ~(!n.
                                       R (hd (SUC n)) (hd n) \/
                                       ~R (hd (SUC n)) (hd n) /\
                                       hd (SUC n) = hd n /\
                                       LEX R (tl (SUC n)) (tl n))) [82]
                  by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "h:A"), (parse_term "h:A"))),12,81;
                ~NONWF R h
                ==> hd 0 = h
                ==> (!n. ~NONWF R (hd n))
                ==> (!tl.
                         (!m. LENGTH (tl m) = n) /\
                         (!n a. MEM a (tl n) ==> ~NONWF R a)
                         ==> ~(!n.
                                   R (hd (SUC n)) (hd n) \/
                                   ~R (hd (SUC n)) (hd n) /\
                                   hd (SUC n) = hd n /\
                                   LEX R (tl (SUC n)) (tl n))) [83]
                  by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "hd:num->A"), (parse_term "hd:num->A"))),12,82;
                ~NONWF R h
                ==> (!tl.
                         (!m. LENGTH (tl m) = n) /\
                         (!n a. MEM a (tl n) ==> ~NONWF R a)
                         ==> ~(!n.
                                   R (hd (SUC n)) (hd n) \/
                                   ~R (hd (SUC n)) (hd n) /\
                                   hd (SUC n) = hd n /\
                                   LEX R (tl (SUC n)) (tl n))) [84]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_
       (then_ (UNDISCH_TAC (parse_term "!n:num. ~NONWF R (hd n :A)"))
          (UNDISCH_TAC (parse_term "hd 0 :A = h"))) (MP_TAC th))),12,37,41,83;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(NONWF(R) (h:A))") MP_TAC),12,37,41,42,84;
              !tl.
                  (!m. LENGTH (tl m) = n) /\
                  (!n a. MEM a (tl n) ==> ~NONWF R a)
                  ==> ~(!n.
                            R (hd (SUC n)) (hd n) \/
                            ~R (hd (SUC n)) (hd n) /\
                            hd (SUC n) = hd n /\
                            LEX R (tl (SUC n)) (tl n)) [85]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "h:A = hd 0")),12,37,40;
              (!m. LENGTH (tl m) = n) /\
              (!n a. MEM a (tl n) ==> ~NONWF R a)
              ==> ~(!n.
                        R (hd (SUC n)) (hd n) \/
                        ~R (hd (SUC n)) (hd n) /\
                        hd (SUC n) = hd n /\
                        LEX R (tl (SUC n)) (tl n)) [86]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "tl:num->(A)list"), (parse_term "tl:num->(A)list"))),12,37,85;
              (!m. LENGTH (tl m) = n)
              ==> (!n a. MEM a (tl n) ==> ~NONWF R a)
              ==> ~(!n.
                        R (hd (SUC n)) (hd n) \/
                        ~R (hd (SUC n)) (hd n) /\
                        hd (SUC n) = hd n /\
                        LEX R (tl (SUC n)) (tl n)) [87]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IMP_IMP]),12,37,86;
              (!n a. MEM a (tl n) ==> ~NONWF R a)
              ==> ~(!n.
                        R (hd (SUC n)) (hd n) \/
                        ~R (hd (SUC n)) (hd n) /\
                        hd (SUC n) = hd n /\
                        LEX R (tl (SUC n)) (tl n)) [88]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "!m. LENGTH ((tl:num->(A)list) m) = n")),12,37,39,87;
              ~(!n.
                    R (hd (SUC n)) (hd n) \/
                    ~R (hd (SUC n)) (hd n) /\
                    hd (SUC n) = hd n /\
                    LEX R (tl (SUC n)) (tl n)) [89]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!n:num a:A. MEM a (tl n) ==> ~NONWF R a")),12,37,36,39,88;
              ~(!n.
                    if R (hd (SUC n)) (hd n)
                    then T
                    else hd (SUC n) = hd n /\ LEX R (tl (SUC n)) (tl n)) [90]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(if p then T else r) <=> p \\/ ~p /\\ r")]),12,37,36,39,89;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,37,36,39,90;
            (!m. LENGTH (CONS (hd m) (tl m)) = SUC n)
            ==> ~(!n.
                      if R (hd (SUC n)) (hd n)
                      then LENGTH (tl (SUC n)) = LENGTH (tl n)
                      else hd (SUC n) = hd n /\
                           LEX R (tl (SUC n)) (tl n)) [91]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH; SUC_INJ]),12,37,36,38;
            ~(!n.
                  if R (hd (SUC n)) (hd n)
                  then LENGTH (tl (SUC n)) = LENGTH (tl n)
                  else hd (SUC n) = hd n /\ LEX R (tl (SUC n)) (tl n)) [92]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!m:num. LENGTH (CONS (hd m :A) (tl m)) = SUC n")),12,32,37,36,91;
            (!n.
                 LEX R (CONS (hd (SUC n)) (tl (SUC n)))
                 (CONS (hd n) (tl n)))
            ==> F [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LEX]),12,32,37,36,92;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!n:num. LEX R (CONS (hd(SUC n):A) (tl(SUC n))) (CONS (hd n) (tl n))")),12,33,32,37,36,93;
          ~((!n. ~NONWF R (hd n)) /\
            (!n a. MEM a (tl n) ==> ~NONWF R a)) [94]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),12,33,32,35;
          ~(!n a.
                (a = hd n ==> ~NONWF R a) /\
                (MEM a (tl n) ==> ~NONWF R a)) [95]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [FORALL_AND_THM; LEFT_FORALL_IMP_THM; EXISTS_REFL]),12,33,32,94;
          (!n a. MEM a (CONS (hd n) (tl n)) ==> ~NONWF R a) ==> F [96]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [MEM; TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]),12,33,32,95;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "!n:num a:A. MEM a (CONS (hd n) (tl n)) ==> ~NONWF R a")),12,34,33,32,96;
        (?hd tl. !n. CONS (hd n) (tl n) = lis n) ==> F [97]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (REPEAT_TCL CHOOSE_THEN (fun th -> RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])))),12,15,14,18,31;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?hd tl. !n:num. CONS (hd n :A) (tl n) = lis(n)")
  MP_TAC),12,15,14,18,30,97;
      (!n. LENGTH (lis n) = LENGTH (lis 0)) ==> F [98]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST1_TAC),12,16,15,14,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP LEX_LENGTH_CHAIN))),12,16,15,14,98;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),12,13;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),10,11;
|miz}));;

let WF_LEX_STRONG = Miz3_inline.prove
 (`!R lis. ~((!n a:A. MEM a (lis n) ==> ~(NONWF(R) a)) /\
             (!n. LEX(R) (lis(SUC n)) (lis n)))`,
  ("@binding:Logic/lpo.ml:276:4:WF_LEX_STRONG:0", {miz|!(R:A->A->bool) lis. (~((forall n a. MEM a (lis n) ==> ~NONWF R a) /\
  (forall n. LEX R (lis (SUC n)) (lis n)))) by MESON_TAC [WF_LEX_STRONG_INDUCT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Ad-hoc but useful lemma.                                                  *)
(* ------------------------------------------------------------------------- *)

let LEX_RESTRICT = Miz3_inline.prove
 (`!P R l1 l2. LEX R l1 l2 /\
               (!a. MEM a l1 ==> P(a)) /\ (!a. MEM a l2 ==> P(a))
               ==> LEX (\x y. P(x) /\ P(y) /\ R x y) l1 l2`,
  ("@binding:Logic/lpo.ml:285:4:LEX_RESTRICT:0", {miz|!(P:?251335->bool) R l1 l2. (LEX R l1 l2 /\
(forall a. MEM a l1 ==> P a) /\
(forall a. MEM a l2 ==> P a)
==> LEX (\x y. P x /\ P y /\ R x y) l1 l2)
proof
  let P be ?251335->bool;
  let R be ?251335->?251335->bool;
  (LEX R [] [] /\
  (forall a. MEM a [] ==> P a) /\
  (forall a. MEM a [] ==> P a)
  ==> LEX (\x y. P x /\ P y /\ R x y) [] []) [branch] by REWRITE_TAC [LEX; MEM];
  now [branch2]
    let h be ?251335;
    let t be (?251335)list;
    thus LEX R [] (CONS h t) /\
    (forall a. MEM a [] ==> P a) /\
    (forall a. MEM a (CONS h t) ==> P a)
    ==> LEX (\x y. P x /\ P y /\ R x y) [] (CONS h t) by REWRITE_TAC [LEX; MEM];
  end;
  now [branch3]
    let h be ?251335;
    let t be (?251335)list;
    thus (LEX R (CONS h t) [] /\
    (forall a. MEM a (CONS h t) ==> P a) /\
    (forall a. MEM a [] ==> P a)
    ==> LEX (\x y. P x /\ P y /\ R x y) (CONS h t) []) by REWRITE_TAC [LEX; MEM];
  end;
  now [branch4]
    let h h' be ?251335;
    let t t' be (?251335)list;
    assume forall l2.
        LEX R t l2 /\
        (forall a. MEM a t ==> P a) /\
        (forall a. MEM a l2 ==> P a)
        ==> LEX (\x y. P x /\ P y /\ R x y) t l2 [hyp3];
    assume LEX R (CONS h t) t' /\
    (forall a. MEM a (CONS h t) ==> P a) /\
    (forall a. MEM a t' ==> P a)
    ==> LEX (\x y. P x /\ P y /\ R x y) (CONS h t) t' [hyp4];
    thus LEX R (CONS h t) (CONS h' t') /\
    (forall a. MEM a (CONS h t) ==> P a) /\
    (forall a. MEM a (CONS h' t') ==> P a)
    ==> LEX (\x y. P x /\ P y /\ R x y) (CONS h t) (CONS h' t')
    proof
      LENGTH t = LENGTH t' /\
      (forall a. a = h \/ MEM a t ==> P a) /\
      (forall a. a = h' \/ MEM a t' ==> P a)
      ==> LENGTH t = LENGTH t' [branch5] by ASM_SIMP_TAC [];
      now [branch6]
        assume R h h' [hyp7];
        assume ~(P h /\ P h') [hyp8];
        thus LENGTH t = LENGTH t' /\
        (forall a. a = h \/ MEM a t ==> P a) /\
        (forall a. a = h' \/ MEM a t' ==> P a)
        ==> h = h' /\ LEX (\x y. P x /\ P y /\ R x y) t t' by ASM_MESON_TAC [], hyp3, hyp4, hyp7, hyp8;
      end;
      (h = h' /\ LEX R t t') /\
      (forall a. a = h \/ MEM a t ==> P a) /\
      (forall a. a = h' \/ MEM a t' ==> P a)
      ==> h = h' /\ LEX (\x y. P x /\ P y /\ R x y) t t' [branch7] by ASM_SIMP_TAC [], hyp3;
      (if R h h' then LENGTH t = LENGTH t' else h = h' /\ LEX R t t') /\
      (forall a. a = h \/ MEM a t ==> P a) /\
      (forall a. a = h' \/ MEM a t' ==> P a)
      ==> (if P h /\ P h' /\ R h h'
           then LENGTH t = LENGTH t'
           else h = h' /\ LEX (\x y. P x /\ P y /\ R x y) t t') [sufficient] by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [])), hyp3, hyp4, branch5, branch6, branch7;
    qed by REWRITE_TAC [LEX; MEM], sufficient;
  end;
qed by REPEAT LIST_INDUCT_TAC, branch, branch2, branch3, branch4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Subterm relationship.                                                     *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("subterm",(12,"right"));;
parse_as_infix("psubterm",(12,"right"));;

let subterm_RULES,subterm_INDUCT,subterm_CASES = new_inductive_definition
  `(!t. t subterm t) /\
   (!s a f args. s subterm a /\ MEM a args ==> s subterm (Fn f args))`;;

let psubterm = new_definition
  `s psubterm t <=> s subterm t /\ ~(s = t)`;;

(* ------------------------------------------------------------------------- *)
(* A lemma we don't seem able to avoid.                                      *)
(* ------------------------------------------------------------------------- *)

let DESCENDANT_SMALLER = Miz3_inline.prove
 (`!f args s. MEM s args ==> termsize s < termsize (Fn f args)`,
  ("@binding:Logic/lpo.ml:312:4:DESCENDANT_SMALLER:0", {miz|!f args s. MEM s args ==> termsize s < termsize (Fn f args) [1]
proof
  let f be num;
  !s. MEM s [] ==> termsize s < ITLIST (+) (MAP termsize []) 1 [2]
    by REWRITE_TAC [MEM; MAP; ITLIST];
  !h t.
      (!s. MEM s t ==> termsize s < ITLIST (+) (MAP termsize t) 1)
      ==> (!s.
               MEM s (CONS h t)
               ==> termsize s < ITLIST (+) (MAP termsize (CONS h t)) 1) [3]
  proof
    let h be term;
    let t be (term)list;
    assume !s. MEM s t ==> termsize s < ITLIST (+) (MAP termsize t) 1 [4];
    !s.
    s = h \/ MEM s t
    ==> termsize s < termsize h + ITLIST (+) (MAP termsize t) 1 [5] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "0 < b ==> a < a + b");
  ARITH_RULE (parse_term "a < c ==> a < b + c");
  ITLIST_ADD_1_POS]),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; MAP; ITLIST]),4,5;
  !args s. MEM s args ==> termsize s < ITLIST (+) (MAP termsize args) 1 [6]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [termsize]),6;
|miz}));;

let DESCENDANT_DISTINCT = Miz3_inline.prove
 (`!f args. ~(MEM (Fn f args) args)`,
  ("@binding:Logic/lpo.ml:319:4:DESCENDANT_DISTINCT:0", {miz|forall f args. ~MEM (Fn f args) args by MESON_TAC [DESCENDANT_SMALLER; LT_REFL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Trivial properties of subterm and psubterm relations.                     *)
(* ------------------------------------------------------------------------- *)

let SUBTERM_REFL = Miz3_inline.prove
 (`!t. t subterm t`,
  ("@binding:Logic/lpo.ml:327:4:SUBTERM_REFL:0", {miz|forall t. t subterm t by REWRITE_TAC [subterm_RULES];
|miz}));;

let SUBTERM_TRANS = Miz3_inline.prove
 (`!s t u. s subterm t /\ t subterm u ==> s subterm u`,
  ("@binding:Logic/lpo.ml:331:4:SUBTERM_TRANS:0", {miz|forall s t u. s subterm t /\ t subterm u ==> s subterm u
proof
  (forall t s. s subterm t ==> s subterm t) /\
  (forall s a f args.
       (forall s'. s' subterm s ==> s' subterm a) /\ MEM a args
       ==> (forall s'. s' subterm s ==> s' subterm Fn f args)) [sufficient2] by (REWRITE_TAC [] THEN MESON_TAC [subterm_RULES]);
  forall t u. t subterm u ==> (forall s. s subterm t ==> s subterm u) [sufficient] by MATCH_MP_TAC subterm_INDUCT, sufficient2;
qed by SUBGOAL_THEN
  `!t u. t subterm u ==> !s. s subterm t ==> s subterm u`
  (fun th -> MESON_TAC [th]), sufficient;
|miz}));;

let SUBTERM_ANTISYM = Miz3_inline.prove
 (`!s t. s subterm t /\ t subterm s ==> (s = t)`,
  ("@binding:Logic/lpo.ml:337:4:SUBTERM_ANTISYM:0", {miz|forall s t. s subterm t /\ t subterm s ==> s = t
proof
  (forall v t. V v subterm t /\ t subterm V v ==> V v = t) /\
  (forall s l.
       ALL (\s. forall t. s subterm t /\ t subterm s ==> s = t) l
       ==> (forall t.
                Fn s l subterm t /\ t subterm Fn s l ==> Fn s l = t)) [sufficient]
  proof
    thus forall v t. V v subterm t /\ t subterm V v ==> V v = t
    proof
      let v be num;
      let t be term;
    qed by (ONCE_REWRITE_TAC [subterm_CASES] THEN SIMP_TAC [term_DISTINCT]);
    thus forall s l.
        ALL (\s. forall t. s subterm t /\ t subterm s ==> s = t) l
        ==> (forall t. Fn s l subterm t /\ t subterm Fn s l ==> Fn s l = t)
    proof
      let s be num;
      let l be (term)list;
      (forall x.
           MEM x l ==> (forall t. x subterm t /\ t subterm x ==> x = t))
      ==> (forall t. Fn s l subterm t /\ t subterm Fn s l ==> Fn s l = t) [sufficient2]
      proof
        assume forall x. MEM x l ==> (forall t. x subterm t /\ t subterm x ==> x = t) [hyp];
        let t be term;
        now [sufficient3]
          assume Fn s l subterm t [hyp2];
          thus t subterm Fn s l ==> Fn s l = t
          proof
            now [sufficient7]
              let a be term;
              let args be (term)list;
              let f be num;
              assume f = s [hyp3];
              assume args = l [hyp4];
              assume t subterm a [hyp5];
              assume MEM a args [hyp6];
              thus t = Fn s l
              proof
                now [sufficient8]
                  assume MEM a l [hyp7];
                  thus t = Fn s l by ASM_MESON_TAC [subterm_RULES; SUBTERM_TRANS], hyp, hyp2, hyp5, hyp7;
                end;
              qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient8;
            end;
            t = Fn s l \/
            (exists a f args. (f = s /\ args = l) /\ t subterm a /\ MEM a args)
            ==> t = Fn s l [sufficient6] by STRIP_TAC, hyp, hyp2, sufficient7;
            Fn s l = t \/
            (exists a f args. (s = f /\ l = args) /\ t subterm a /\ MEM a args)
            ==> Fn s l = t [sufficient5] by CONV_TAC (ONCE_DEPTH_CONV SYM_CONV), hyp, hyp2, sufficient6;
            Fn s l = t \/
            (exists a f args. Fn s l = Fn f args /\ t subterm a /\ MEM a args)
            ==> Fn s l = t [sufficient4] by REWRITE_TAC [term_INJ], sufficient5;
          qed by ONCE_REWRITE_TAC [subterm_CASES], sufficient4;
        end;
      qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, sufficient3;
    qed by REWRITE_TAC [GSYM ALL_MEM], sufficient2;
  end;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let SUBTERM_FVT = Miz3_inline.prove
 (`!x t. x IN FVT(t) ==> V(x) subterm t`,
  ("@binding:Logic/lpo.ml:348:4:SUBTERM_FVT:0", {miz|forall x t. x IN FVT t ==> V x subterm t
proof
  let x be num;
  forall s l.
      ALL (\t. x IN FVT t ==> V x subterm t) l
      ==> EX (\s. x IN s) (MAP FVT l)
      ==> V x subterm Fn s l [sufficient2] by (REWRITE_TAC [MEM_MAP; GSYM EX_MEM; GSYM ALL_MEM] THEN MESON_TAC [subterm_RULES]);
  (forall v. x IN FVT (V v) ==> V x subterm V v) /\
  (forall s l.
       ALL (\t. x IN FVT t ==> V x subterm t) l
       ==> x IN FVT (Fn s l)
       ==> V x subterm Fn s l) [sufficient] by SIMP_TAC [FVT; IN_SING; IN_LIST_UNION; SUBTERM_REFL], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let PSUBTERM_ANTISYM = Miz3_inline.prove
 (`!s t. ~(s psubterm t /\ t psubterm s)`,
  ("@binding:Logic/lpo.ml:355:4:PSUBTERM_ANTISYM:0", {miz|!(s:term) (t:term).
    ~((s:term) psubterm (t:term) /\ (t:term) psubterm (s:term)) [1]
proof
  !(s:term) (t:term).
      ~(((s:term) subterm (t:term) /\ ~((s:term) = (t:term))) /\
        (t:term) subterm (s:term) /\
        ~((t:term) = (s:term))) [2] by MESON_TAC [SUBTERM_ANTISYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psubterm]),2;
|miz}));;

let SUBTERM_PSUBTERM_TRANS = Miz3_inline.prove
 (`!s t u. s subterm t /\ t psubterm u ==> s psubterm u`,
  ("@binding:Logic/lpo.ml:359:4:SUBTERM_PSUBTERM_TRANS:0", {miz|!(s:term) (t:term) (u:term).
    (s:term) subterm (t:term) /\ (t:term) psubterm (u:term)
    ==> (s:term) psubterm (u:term) [1]
proof
  !(s:term) (t:term) (u:term).
      (s:term) subterm (t:term) /\
      (t:term) subterm (u:term) /\
      ~((t:term) = (u:term))
      ==> (s:term) subterm (u:term) /\ ~((s:term) = (u:term)) [2]
    by MESON_TAC [SUBTERM_TRANS; SUBTERM_ANTISYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psubterm]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful alternative characterization of psubterm.                          *)
(* ------------------------------------------------------------------------- *)

let PSUBTERM_CASES = Miz3_inline.prove
 (`!s t. s psubterm t <=>
         ?f args u. (t = Fn f args) /\ MEM u args /\ s subterm u`,
  ("@binding:Logic/lpo.ml:367:4:PSUBTERM_CASES:0", {miz|forall s t.
    s psubterm t <=>
    (exists f args u. t = Fn f args /\ MEM u args /\ s subterm u)
proof
  let s t be term;
  s psubterm t
  ==> (exists f args u. t = Fn f args /\ MEM u args /\ s subterm u) [forward]
  proof
    now [sufficient2]
      assume ~(s = t) [hyp];
      thus s subterm t
      ==> (exists f args u. t = Fn f args /\ MEM u args /\ s subterm u) by (GEN_REWRITE_TAC LAND_CONV [subterm_CASES] THEN ASM_MESON_TAC []), hyp;
    end;
    s subterm t /\ ~(s = t)
    ==> (exists f args u. t = Fn f args /\ MEM u args /\ s subterm u) [sufficient] by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), sufficient2;
  qed by REWRITE_TAC [psubterm], sufficient;
  (exists f args u. t = Fn f args /\ MEM u args /\ s subterm u)
  ==> s psubterm t [backward]
  proof
    now [sufficient4]
      let f be num;
      let args be (term)list;
      let a be term;
      thus t = Fn f args /\ MEM a args /\ s subterm a ==> s psubterm t
      proof
        assume t = Fn f args /\ MEM a args /\ s subterm a [hyp2];
        exists t. s subterm t /\ t psubterm Fn f args [sufficient6]
        proof
          take a;
        qed by (ASM_REWRITE_TAC [psubterm] THEN ASM_MESON_TAC [DESCENDANT_DISTINCT; subterm_RULES]), hyp2;
        s psubterm Fn f args [sufficient5] by MATCH_MP_TAC SUBTERM_PSUBTERM_TRANS, sufficient6;
      qed by ASM_REWRITE_TAC [], hyp2, sufficient5;
    end;
    forall f args u.
        t = Fn f args /\ MEM u args /\ s subterm u ==> s psubterm t [sufficient3] by MAP_EVERY X_GEN_TAC
      [`f:num`; `args:term list`; `a:term`], sufficient4;
  qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient3;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Stability of subterm relationships under instantiation.                   *)
(* ------------------------------------------------------------------------- *)

let SUBTERM_INSTANTIATION = Miz3_inline.prove
 (`!i s t. s subterm t ==> (termsubst i s) subterm (termsubst i t)`,
  ("@binding:Logic/lpo.ml:385:4:SUBTERM_INSTANTIATION:0", {miz|forall i s t. s subterm t ==> termsubst i s subterm termsubst i t
proof
  let i be num->term;
  (forall t. termsubst i t subterm termsubst i t) /\
  (forall s a f args.
       termsubst i s subterm termsubst i a /\ MEM a args
       ==> termsubst i s subterm termsubst i (Fn f args)) [sufficient] by (REWRITE_TAC [termsubst; subterm_RULES] THEN ASM_MESON_TAC [MEM_MAP; subterm_RULES]);
qed by MATCH_MP_TAC subterm_INDUCT, sufficient;
|miz}));;

let PSUBTERM_INSTANTIATION = Miz3_inline.prove
 (`!i s t. s psubterm t ==> (termsubst i s) psubterm (termsubst i t)`,
  ("@binding:Logic/lpo.ml:391:4:PSUBTERM_INSTANTIATION:0", {miz|forall i s t. s psubterm t ==> termsubst i s psubterm termsubst i t
proof
  let i be num->term;
  let s t be term;
  forall f.
      (exists args u. t = Fn f args /\ MEM u args /\ s subterm u)
      ==> (exists args u.
               termsubst i t = Fn f args /\
               MEM u args /\
               termsubst i s subterm u) [sufficient2]
  proof
    let f be num;
    forall args u.
        t = Fn f args /\ MEM u args /\ s subterm u
        ==> (exists args u.
                 termsubst i t = Fn f args /\
                 MEM u args /\
                 termsubst i s subterm u) [sufficient3]
    proof
      let args be (term)list;
      let u be term;
      assume t = Fn f args /\ MEM u args /\ s subterm u [hyp];
      termsubst i t = Fn f (MAP (termsubst i) args) /\
      MEM (termsubst i u) (MAP (termsubst i) args) /\
      termsubst i s subterm termsubst i u [sufficient4] by (ASM_REWRITE_TAC [MEM_MAP; termsubst] THEN ASM_MESON_TAC [SUBTERM_INSTANTIATION]), hyp;
    qed by MAP_EVERY EXISTS_TAC
      [`MAP (termsubst i) args`; `termsubst i u`], hyp, sufficient4;
  qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient3;
  (exists f args u. t = Fn f args /\ MEM u args /\ s subterm u)
  ==> (exists f args u.
           termsubst i t = Fn f args /\
           MEM u args /\
           termsubst i s subterm u) [sufficient] by MATCH_MP_TAC MONO_EXISTS, sufficient2;
qed by ONCE_REWRITE_TAC [PSUBTERM_CASES], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Inductive definition of the LPO.                                          *)
(* ------------------------------------------------------------------------- *)

let lpo_RULES,lpo_INDUCT,lpo_CASES = new_inductive_definition
  `(!x s. x IN FVT(s) /\ ~(s = V x) ==> V x << s) /\
   (!fs sargs ft targs si.
          MEM si sargs /\ (Fn ft targs << si \/ (si = Fn ft targs))
          ==> Fn ft targs << Fn fs sargs) /\
   (!fs ft sargs targs.
          (fs > ft \/ (fs = ft) /\ LENGTH sargs > LENGTH targs) /\
          ALL (\ti. ti << Fn fs sargs) targs
          ==> Fn ft targs << Fn fs sargs) /\
   (!f sargs targs.
          ALL (\ti. ti << Fn f sargs) targs /\ LEX(<<) targs sargs
          ==> Fn f targs << Fn f sargs)`;;

(* ------------------------------------------------------------------------- *)
(* Nicer cases theorem; essentially a recursive version of the definition.   *)
(* ------------------------------------------------------------------------- *)

let LPO_CASES = Miz3_inline.prove
 (`(!s x. (s << V x) <=> F) /\
   (!x t. V x << t <=> x IN FVT(t) /\ ~(t = V x)) /\
   (!f fargs g gargs.
          Fn f fargs << Fn g gargs <=>
                (?gi. MEM gi gargs /\
                      (Fn f fargs << gi \/ (Fn f fargs = gi))) \/
                (!fi. MEM fi fargs ==> fi << Fn g gargs) /\
                ((f < g \/ (f = g) /\ (LENGTH fargs < LENGTH gargs)) \/
                 (f = g) /\ LEX(<<) fargs gargs))`,
  ("@binding:Logic/lpo.ml:422:4:LPO_CASES:0", {miz|(forall s x. s << V x <=> false) /\
(forall x t. V x << t <=> x IN FVT t /\ ~(t = V x)) /\
(forall f fargs g gargs.
     Fn f fargs << Fn g gargs <=>
     (exists gi. MEM gi gargs /\ (Fn f fargs << gi \/ Fn f fargs = gi)) \/
     (forall fi. MEM fi fargs ==> fi << Fn g gargs) /\
     ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
      f = g /\ LEX (<<) fargs gargs))
proof
  forall s x. s << V x <=> false [branch]
  proof
    let s be term;
    let x be num;
    ~(exists x'. s = V x' /\ x' = x /\ ~(x = x')) [sufficient2] by MESON_TAC [];
    (exists x'. s = V x' /\ x' IN FVT (V x) /\ ~(V x = V x')) \/
    (exists fs sargs ft targs si.
         s = Fn ft targs /\
         V x = Fn fs sargs /\
         MEM si sargs /\
         (Fn ft targs << si \/ si = Fn ft targs)) \/
    (exists fs ft sargs targs.
         s = Fn ft targs /\
         V x = Fn fs sargs /\
         (fs > ft \/ fs = ft /\ LENGTH sargs > LENGTH targs) /\
         ALL (\ti. ti << Fn fs sargs) targs) \/
    (exists f sargs targs.
         s = Fn f targs /\
         V x = Fn f sargs /\
         ALL (\ti. ti << Fn f sargs) targs /\
         LEX (<<) targs sargs) <=>
    false [sufficient] by REWRITE_TAC [term_DISTINCT; term_INJ; FVT; IN_SING; GSYM ALL_MEM; GT], sufficient2;
  qed by GEN_REWRITE_TAC LAND_CONV [lpo_CASES], sufficient;
  forall x t. V x << t <=> x IN FVT t /\ ~(t = V x) [branch2]
  proof
    let x be num;
    let t be term;
    (exists x'. x' = x /\ x' IN FVT t /\ ~(V x' = t)) <=>
    x IN FVT t /\ ~(t = V x) [sufficient5] by MESON_TAC [];
    (exists x'. x = x' /\ x' IN FVT t /\ ~(t = V x')) <=>
    x IN FVT t /\ ~(t = V x) [sufficient4] by TRY (CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV))), sufficient5;
    (exists x'. V x = V x' /\ x' IN FVT t /\ ~(t = V x')) \/
    (exists fs sargs ft targs si.
         V x = Fn ft targs /\
         t = Fn fs sargs /\
         MEM si sargs /\
         (Fn ft targs << si \/ si = Fn ft targs)) \/
    (exists fs ft sargs targs.
         V x = Fn ft targs /\
         t = Fn fs sargs /\
         (fs > ft \/ fs = ft /\ LENGTH sargs > LENGTH targs) /\
         ALL (\ti. ti << Fn fs sargs) targs) \/
    (exists f sargs targs.
         V x = Fn f targs /\
         t = Fn f sargs /\
         ALL (\ti. ti << Fn f sargs) targs /\
         LEX (<<) targs sargs) <=>
    x IN FVT t /\ ~(t = V x) [sufficient3] by REWRITE_TAC [term_DISTINCT; term_INJ; FVT; IN_SING; GSYM ALL_MEM; GT], sufficient4;
  qed by GEN_REWRITE_TAC LAND_CONV [lpo_CASES], sufficient3;
  forall f fargs g gargs.
      Fn f fargs << Fn g gargs <=>
      (exists gi. MEM gi gargs /\ (Fn f fargs << gi \/ Fn f fargs = gi)) \/
      (forall fi. MEM fi fargs ==> fi << Fn g gargs) /\
      ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
       f = g /\ LEX (<<) fargs gargs) [branch3]
  proof
    let f be num;
    let fargs be (term)list;
    let g be num;
    let gargs be (term)list;
    (exists fs sargs ft targs si.
         (ft = f /\ targs = fargs) /\
         (fs = g /\ sargs = gargs) /\
         MEM si gargs /\
         (Fn f fargs << si \/ Fn f fargs = si)) \/
    (exists fs ft sargs targs.
         (ft = f /\ targs = fargs) /\
         (fs = g /\ sargs = gargs) /\
         (f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) /\
         (forall x. MEM x fargs ==> x << Fn g gargs)) \/
    (exists f' sargs targs.
         (f' = f /\ targs = fargs) /\
         (f = g /\ sargs = gargs) /\
         (forall x. MEM x fargs ==> x << Fn g gargs) /\
         LEX (<<) fargs gargs) <=>
    (exists gi. MEM gi gargs /\ (Fn f fargs << gi \/ Fn f fargs = gi)) \/
    (forall fi. MEM fi fargs ==> fi << Fn g gargs) /\
    ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
     f = g /\ LEX (<<) fargs gargs) [sufficient11] by (REWRITE_TAC [RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM; EXISTS_REFL] THEN MESON_TAC []);
    (exists fs sargs ft targs si.
         ~(ft = f /\ targs = fargs
           ==> fs = g /\ sargs = gargs
           ==> ~(MEM si gargs /\ (Fn f fargs << si \/ Fn f fargs = si)))) \/
    (exists fs ft sargs targs.
         ~(ft = f /\ targs = fargs
           ==> fs = g /\ sargs = gargs
           ==> ~((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) /\
                 (forall x. MEM x fargs ==> x << Fn g gargs)))) \/
    (exists f' sargs targs.
         ~(f' = f /\ targs = fargs
           ==> f = g /\ sargs = gargs
           ==> ~((forall x. MEM x fargs ==> x << Fn g gargs) /\
                 LEX (<<) fargs gargs))) <=>
    (exists gi. MEM gi gargs /\ (Fn f fargs << gi \/ Fn f fargs = gi)) \/
    (forall fi. MEM fi fargs ==> fi << Fn g gargs) /\
    ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
     f = g /\ LEX (<<) fargs gargs) [sufficient10] by REWRITE_TAC [NOT_IMP; DE_MORGAN_THM], sufficient11;
    (exists fs sargs ft targs si.
         ~(ft = f /\ targs = fargs
           ==> fs = g /\ sargs = gargs
           ==> ~(MEM si sargs /\ (Fn ft targs << si \/ Fn ft targs = si)))) \/
    (exists fs ft sargs targs.
         ~(ft = f /\ targs = fargs
           ==> fs = g /\ sargs = gargs
           ==> ~((ft < fs \/ ft = fs /\ LENGTH targs < LENGTH sargs) /\
                 (forall x. MEM x targs ==> x << Fn fs sargs)))) \/
    (exists f' sargs targs.
         ~(f' = f /\ targs = fargs
           ==> f' = g /\ sargs = gargs
           ==> ~((forall x. MEM x targs ==> x << Fn f' sargs) /\
                 LEX (<<) targs sargs))) <=>
    (exists gi. MEM gi gargs /\ (Fn f fargs << gi \/ Fn f fargs = gi)) \/
    (forall fi. MEM fi fargs ==> fi << Fn g gargs) /\
    ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
     f = g /\ LEX (<<) fargs gargs) [sufficient9] by SIMP_TAC [], sufficient10;
    (exists fs sargs ft targs si.
         (ft = f /\ targs = fargs) /\
         (fs = g /\ sargs = gargs) /\
         MEM si sargs /\
         (Fn ft targs << si \/ Fn ft targs = si)) \/
    (exists fs ft sargs targs.
         (ft = f /\ targs = fargs) /\
         (fs = g /\ sargs = gargs) /\
         (ft < fs \/ ft = fs /\ LENGTH targs < LENGTH sargs) /\
         (forall x. MEM x targs ==> x << Fn fs sargs)) \/
    (exists f' sargs targs.
         (f' = f /\ targs = fargs) /\
         (f' = g /\ sargs = gargs) /\
         (forall x. MEM x targs ==> x << Fn f' sargs) /\
         LEX (<<) targs sargs) <=>
    (exists gi. MEM gi gargs /\ (Fn f fargs << gi \/ Fn f fargs = gi)) \/
    (forall fi. MEM fi fargs ==> fi << Fn g gargs) /\
    ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
     f = g /\ LEX (<<) fargs gargs) [sufficient8] by REWRITE_TAC [TAUT `(a /\ b) /\ c <=> ~(a /\ b ==> ~c)`], sufficient9;
    (exists fs sargs ft targs si.
         (f = ft /\ fargs = targs) /\
         (g = fs /\ gargs = sargs) /\
         MEM si sargs /\
         (Fn ft targs << si \/ si = Fn ft targs)) \/
    (exists fs ft sargs targs.
         (f = ft /\ fargs = targs) /\
         (g = fs /\ gargs = sargs) /\
         (ft < fs \/ fs = ft /\ LENGTH targs < LENGTH sargs) /\
         (forall x. MEM x targs ==> x << Fn fs sargs)) \/
    (exists f' sargs targs.
         (f = f' /\ fargs = targs) /\
         (g = f' /\ gargs = sargs) /\
         (forall x. MEM x targs ==> x << Fn f' sargs) /\
         LEX (<<) targs sargs) <=>
    (exists gi. MEM gi gargs /\ (Fn f fargs << gi \/ Fn f fargs = gi)) \/
    (forall fi. MEM fi fargs ==> fi << Fn g gargs) /\
    ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
     f = g /\ LEX (<<) fargs gargs) [sufficient7] by TRY (CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV))), sufficient8;
    (exists x.
         Fn f fargs = V x /\ x IN FVT (Fn g gargs) /\ ~(Fn g gargs = V x)) \/
    (exists fs sargs ft targs si.
         Fn f fargs = Fn ft targs /\
         Fn g gargs = Fn fs sargs /\
         MEM si sargs /\
         (Fn ft targs << si \/ si = Fn ft targs)) \/
    (exists fs ft sargs targs.
         Fn f fargs = Fn ft targs /\
         Fn g gargs = Fn fs sargs /\
         (fs > ft \/ fs = ft /\ LENGTH sargs > LENGTH targs) /\
         ALL (\ti. ti << Fn fs sargs) targs) \/
    (exists f' sargs targs.
         Fn f fargs = Fn f' targs /\
         Fn g gargs = Fn f' sargs /\
         ALL (\ti. ti << Fn f' sargs) targs /\
         LEX (<<) targs sargs) <=>
    (exists gi. MEM gi gargs /\ (Fn f fargs << gi \/ Fn f fargs = gi)) \/
    (forall fi. MEM fi fargs ==> fi << Fn g gargs) /\
    ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
     f = g /\ LEX (<<) fargs gargs) [sufficient6] by REWRITE_TAC [term_DISTINCT; term_INJ; FVT; IN_SING; GSYM ALL_MEM; GT], sufficient7;
  qed by GEN_REWRITE_TAC LAND_CONV [lpo_CASES], sufficient6;
qed by REPEAT CONJ_TAC, branch, branch2, branch3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO does not introduce new variables.                                     *)
(* ------------------------------------------------------------------------- *)

let LPO_FVT = Miz3_inline.prove
 (`!s t. s << t ==> FVT(s) SUBSET FVT(t)`,
  ("@binding:Logic/lpo.ml:445:4:LPO_FVT:0", {miz|forall s t. s << t ==> FVT s SUBSET FVT t
proof
  forall x s. x IN FVT s /\ ~(s = V x) ==> FVT (V x) SUBSET FVT s [branch]
  proof
    let x be num;
    let s be term;
  qed by SIMP_TAC
    [FVT; SUBSET; IN_SING; IN_LIST_UNION; GSYM EX_MEM; GSYM ALL_MEM; MEM_MAP];
  forall fs sargs ft targs si.
      MEM si sargs /\
      (FVT (Fn ft targs) SUBSET FVT si \/ si = Fn ft targs)
      ==> FVT (Fn ft targs) SUBSET FVT (Fn fs sargs) [branch2]
  proof
    let fs be num;
    let sargs be (term)list;
    let ft be num;
    let targs be (term)list;
    let si be term;
    forall t.
        MEM si sargs /\ ((forall x. x IN FVT t ==> x IN FVT si) \/ si = t)
        ==> (forall x.
                 x IN FVT t
                 ==> (exists x'.
                          x IN x' /\ (exists x. MEM x sargs /\ x' = FVT x))) [sufficient3] by MESON_TAC [];
    forall t.
        MEM si sargs /\ (FVT t SUBSET FVT si \/ si = t)
        ==> FVT t SUBSET FVT (Fn fs sargs) [sufficient2] by SIMP_TAC
      [FVT; SUBSET; IN_SING; IN_LIST_UNION; GSYM EX_MEM; GSYM ALL_MEM; MEM_MAP], sufficient3;
  qed by SPEC_TAC (`Fn ft targs`, `t:term`), sufficient2;
  forall fs ft sargs targs.
      (fs > ft \/ fs = ft /\ LENGTH sargs > LENGTH targs) /\
      ALL (\ti. FVT ti SUBSET FVT (Fn fs sargs)) targs
      ==> FVT (Fn ft targs) SUBSET FVT (Fn fs sargs) [branch3]
  proof
    let fs ft be num;
    let sargs targs be (term)list;
  qed by (SIMP_TAC
    [FVT; SUBSET; IN_SING; IN_LIST_UNION; GSYM EX_MEM; GSYM ALL_MEM; MEM_MAP] THEN MESON_TAC []);
  forall f sargs targs.
      ALL (\ti. FVT ti SUBSET FVT (Fn f sargs)) targs /\
      LEX (\s t. FVT s SUBSET FVT t) targs sargs
      ==> FVT (Fn f targs) SUBSET FVT (Fn f sargs) [branch4]
  proof
    let f be num;
    let sargs targs be (term)list;
    (forall x.
         MEM x targs
         ==> (forall x'.
                  x' IN FVT x
                  ==> (exists x.
                           x' IN x /\
                           (exists x'. MEM x' sargs /\ x = FVT x')))) /\
    LEX (\s t. forall x. x IN FVT s ==> x IN FVT t) targs sargs
    ==> (forall x.
             (exists x'. x IN x' /\ (exists x. MEM x targs /\ x' = FVT x))
             ==> (exists x'.
                      x IN x' /\ (exists x. MEM x sargs /\ x' = FVT x))) [sufficient4] by MESON_TAC [];
  qed by SIMP_TAC
    [FVT; SUBSET; IN_SING; IN_LIST_UNION; GSYM EX_MEM; GSYM ALL_MEM; MEM_MAP], sufficient4;
  (forall x s. x IN FVT s /\ ~(s = V x) ==> FVT (V x) SUBSET FVT s) /\
  (forall fs sargs ft targs si.
       MEM si sargs /\
       (FVT (Fn ft targs) SUBSET FVT si \/ si = Fn ft targs)
       ==> FVT (Fn ft targs) SUBSET FVT (Fn fs sargs)) /\
  (forall fs ft sargs targs.
       (fs > ft \/ fs = ft /\ LENGTH sargs > LENGTH targs) /\
       ALL (\ti. FVT ti SUBSET FVT (Fn fs sargs)) targs
       ==> FVT (Fn ft targs) SUBSET FVT (Fn fs sargs)) /\
  (forall f sargs targs.
       ALL (\ti. FVT ti SUBSET FVT (Fn f sargs)) targs /\
       LEX (\s t. FVT s SUBSET FVT t) targs sargs
       ==> FVT (Fn f targs) SUBSET FVT (Fn f sargs)) [sufficient] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4;
qed by MATCH_MP_TAC lpo_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO is transitive (quite a tedious proof; follows Baader & Nipkow).       *)
(* ------------------------------------------------------------------------- *)

let LPO_TRANS_INDUCT = Miz3_inline.prove
 (`!n r s t.
        (termsize r + termsize s + termsize t = n) /\ t << s /\ s << r
        ==> t << r`,
  ("@binding:Logic/lpo.ml:457:4:LPO_TRANS_INDUCT:0", {miz|!n r s t.
    termsize r + termsize s + termsize t = n /\ t << s /\ s << r
    ==> t << r [1]
proof
  !n.
      (!m.
           m < n
           ==> (!r s t.
                    termsize r + termsize s + termsize t = m /\
                    t << s /\
                    s << r
                    ==> t << r))
      ==> (!r s t.
               termsize r + termsize s + termsize t = n /\
               t << s /\
               s << r
               ==> t << r) [2]
  proof
    let n be num;
    (!m.
    m < n
    ==> (!r s t.
        termsize r + termsize s + termsize t = m /\ t << s /\ s << r
        ==> t << r))
    ==> (!r s t.
    termsize r + termsize s + termsize t = n /\ t << s /\ s << r
    ==> t << r) [3]
    proof
      assume !m.
                 m < n
                 ==> (!r s t.
                          termsize r + termsize s + termsize t = m /\
                          t << s /\
                          s << r
                          ==> t << r) [4];
      !s t r.
          termsize r + termsize s + termsize t = n /\ t << s /\ s << r
          ==> t << r [5]
      proof
        let s t r be term;
        !x.
            termsize r + termsize s + termsize (V x) = n /\
            V x << s /\
            s << r
            ==> V x << r [6]
        proof
          let x be num;
          s << r
          ==> V x << s
          ==> termsize r + termsize s + termsize (V x) = n
          ==> V x << r [7]
          proof
            assume s << r [8];
            assume V x << s [9];
            assume termsize r + termsize s + termsize (V x) = n [10];
            (!x. x IN FVT s ==> x IN FVT r)
            ==> (!x'. x' = x ==> x' IN FVT s)
            ==> x IN FVT r [11]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC []),4,10,9,8;
            FVT s SUBSET FVT r
            ==> FVT (V x) SUBSET FVT s
            ==> x IN FVT r [12]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FVT; SUBSET; IN_SING]),4,10,9,8,11;
            FVT (V x) SUBSET FVT s ==> x IN FVT r [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (MATCH_MP LPO_FVT (ASSUME (parse_term "s << r")))),4,10,9,8,12;
            x IN FVT r [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (MATCH_MP LPO_FVT (ASSUME (parse_term "V x << s")))),4,10,9,8,13;
            ~(r = V x) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LPO_CASES]),4,10,9,8;
            x IN FVT r /\ ~(r = V x) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,14,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (el 0 (CONJUNCTS lpo_RULES))),4,10,9,8,16;
        qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,7;
        (?v. t = V v)
        ==> termsize r + termsize s + termsize t = n /\
            t << s /\
            s << r
        ==> t << r [17]
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:num") SUBST_ALL_TAC)),4,6;
        !h ts.
            termsize r + termsize s + termsize (Fn h ts) = n /\
            Fn h ts << s /\
            s << r
            ==> Fn h ts << r [18]
        proof
          let h be num;
          let ts be (term)list;
          (!m.
               m < termsize r + termsize s + termsize (Fn h ts)
               ==> (!r s t.
                        termsize r + termsize s + termsize t = m /\
                        t << s /\
                        s << r
                        ==> t << r))
          ==> Fn h ts << s /\ s << r
          ==> Fn h ts << r [19]
          proof
            assume !m.
                       m < termsize r + termsize s + termsize (Fn h ts)
                       ==> (!r s t.
                                termsize r + termsize s + termsize t =
                                m /\
                                t << s /\
                                s << r
                                ==> t << r) [20];
            (?v. r = V v) ==> Fn h ts << s /\ s << r ==> Fn h ts << r [21]
              by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LPO_CASES]),20;
            !f rs.
                (!m.
                     m <
                     termsize (Fn f rs) +
                     termsize s +
                     termsize (Fn h ts)
                     ==> (!r s t.
                              termsize r + termsize s + termsize t = m /\
                              t << s /\
                              s << r
                              ==> t << r))
                ==> Fn h ts << s /\ s << Fn f rs
                ==> Fn h ts << Fn f rs [22]
            proof
              let f be num;
              let rs be (term)list;
              assume !m.
                         m <
                         termsize (Fn f rs) +
                         termsize s +
                         termsize (Fn h ts)
                         ==> (!r s t.
                                  termsize r + termsize s + termsize t =
                                  m /\
                                  t << s /\
                                  s << r
                                  ==> t << r) [23];
              (?v. s = V v)
              ==> Fn h ts << s /\ s << Fn f rs
              ==> Fn h ts << Fn f rs [24]
                by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LPO_CASES]),23;
              !g ss.
                  (!m.
                       m <
                       termsize (Fn f rs) +
                       termsize (Fn g ss) +
                       termsize (Fn h ts)
                       ==> (!r s t.
                                termsize r + termsize s + termsize t =
                                m /\
                                t << s /\
                                s << r
                                ==> t << r))
                  ==> Fn h ts << Fn g ss /\ Fn g ss << Fn f rs
                  ==> Fn h ts << Fn f rs [25]
              proof
                let g be num;
                let ss be (term)list;
                assume !m.
                           m <
                           termsize (Fn f rs) +
                           termsize (Fn g ss) +
                           termsize (Fn h ts)
                           ==> (!r s t.
                                    termsize r +
                                    termsize s +
                                    termsize t =
                                    m /\
                                    t << s /\
                                    s << r
                                    ==> t << r) [26];
                Fn g ss << Fn f rs
                ==> Fn h ts << Fn g ss
                ==> Fn h ts << Fn f rs [27]
                proof
                  assume Fn g ss << Fn f rs [28];
                  assume Fn h ts << Fn g ss [29];
                  Fn g ss << Fn f rs
                  ==> Fn h ts << Fn g ss
                  ==> (!m r s t.
                           m <
                           termsize (Fn f rs) +
                           termsize (Fn g ss) +
                           termsize (Fn h ts)
                           ==> termsize r + termsize s + termsize t = m /\
                               t << s /\
                               s << r
                           ==> t << r)
                  ==> Fn h ts << Fn f rs [30]
                  proof
                    assume Fn g ss << Fn f rs [31];
                    assume Fn h ts << Fn g ss [32];
                    assume !m r s t.
                               m <
                               termsize (Fn f rs) +
                               termsize (Fn g ss) +
                               termsize (Fn h ts)
                               ==> termsize r + termsize s + termsize t =
                                   m /\
                                   t << s /\
                                   s << r
                               ==> t << r [33];
                    Fn g ss << Fn f rs
                    ==> Fn h ts << Fn g ss
                    ==> (!m r s t.
                             m <
                             termsize (Fn f rs) +
                             termsize (Fn g ss) +
                             termsize (Fn h ts) /\
                             termsize r + termsize s + termsize t = m /\
                             t << s /\
                             s << r
                             ==> t << r)
                    ==> Fn h ts << Fn f rs [34]
                    proof
                      assume Fn g ss << Fn f rs [35];
                      assume Fn h ts << Fn g ss [36];
                      assume !m r s t.
                                 m <
                                 termsize (Fn f rs) +
                                 termsize (Fn g ss) +
                                 termsize (Fn h ts) /\
                                 termsize r + termsize s + termsize t =
                                 m /\
                                 t << s /\
                                 s << r
                                 ==> t << r [37];
                      (?ri.
                           MEM ri rs /\ (Fn g ss << ri \/ Fn g ss = ri))
                      ==> Fn h ts << Fn f rs [38]
                      proof
                        assume ?ri.
                                   MEM ri rs /\
                                   (Fn g ss << ri \/ Fn g ss = ri) [39];
                        !ri.
                            Fn g ss << ri \/ Fn g ss = ri
                            ==> MEM ri rs
                            ==> Fn h ts << Fn f rs [40]
                        proof
                          let ri be term;
                          assume Fn g ss << ri \/ Fn g ss = ri [41];
                          assume MEM ri rs [42];
                          Fn g ss << ri
                          ==> Fn h ts << ri \/ ri = Fn h ts [43]
                          proof
                            assume Fn g ss << ri [44];
                            termsize ri < termsize (Fn f rs) [45]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DESCENDANT_SMALLER),37,36,35,42,44,42;
                            termsize ri +
                            termsize (Fn g ss) +
                            termsize (Fn h ts) <
                            termsize (Fn f rs) +
                            termsize (Fn g ss) +
                            termsize (Fn h ts) /\
                            termsize ri +
                            termsize (Fn g ss) +
                            termsize (Fn h ts) =
                            termsize ri +
                            termsize (Fn g ss) +
                            termsize (Fn h ts) /\
                            Fn h ts << Fn g ss /\
                            Fn g ss << ri [46]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_ADD_RCANCEL]),37,36,35,42,44,45;
                            ?s.
                                termsize ri +
                                termsize (Fn g ss) +
                                termsize (Fn h ts) <
                                termsize (Fn f rs) +
                                termsize (Fn g ss) +
                                termsize (Fn h ts) /\
                                termsize ri +
                                termsize s +
                                termsize (Fn h ts) =
                                termsize ri +
                                termsize (Fn g ss) +
                                termsize (Fn h ts) /\
                                Fn h ts << s /\
                                s << ri [47]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Fn g ss")),37,36,35,42,44,46;
                            ?m s.
                                m <
                                termsize (Fn f rs) +
                                termsize (Fn g ss) +
                                termsize (Fn h ts) /\
                                termsize ri +
                                termsize s +
                                termsize (Fn h ts) =
                                m /\
                                Fn h ts << s /\
                                s << ri [48]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "termsize ri + termsize(Fn g ss) + termsize (Fn h ts)")),37,36,35,42,44,47;
                            Fn h ts << ri [49]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),37,36,35,42,44,48;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ1_TAC),37,36,35,42,44,49;
                          Fn g ss = ri
                          ==> Fn h ts << ri \/ ri = Fn h ts [50]
                          proof
                            assume Fn g ss = ri [51];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),37,36,35,42,51;
                          Fn h ts << ri \/ ri = Fn h ts [52]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),37,36,35,42,41,43,50;
                          MEM ri rs /\ (Fn h ts << ri \/ ri = Fn h ts) [53]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),37,36,35,42,41,52;
                          ?si.
                              MEM si rs /\
                              (Fn h ts << si \/ si = Fn h ts) [54]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ri:term")),37,36,35,42,41,53;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (el 1 (CONJUNCTS lpo_RULES))),37,36,35,42,41,54;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (X_CHOOSE_THEN (parse_term "ri:term")
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))),37,36,35,39,40;
                      ~(?ri.
                            MEM ri rs /\
                            (Fn g ss << ri \/ Fn g ss = ri))
                      ==> Fn h ts << Fn f rs [55]
                      proof
                        assume ~(?ri.
                                     MEM ri rs /\
                                     (Fn g ss << ri \/ Fn g ss = ri)) [56];
                        (?fs sargs ft targs si.
                             (g = ft /\ ss = targs) /\
                             (f = fs /\ rs = sargs) /\
                             MEM si sargs /\
                             (Fn ft targs << si \/ si = Fn ft targs)) \/
                        (?fs ft sargs targs.
                             (g = ft /\ ss = targs) /\
                             (f = fs /\ rs = sargs) /\
                             (fs > ft \/
                              fs = ft /\ LENGTH sargs > LENGTH targs) /\
                             (!x. MEM x targs ==> x << Fn fs sargs)) \/
                        (?f' sargs targs.
                             (g = f' /\ ss = targs) /\
                             (f = f' /\ rs = sargs) /\
                             (!x. MEM x targs ==> x << Fn f' sargs) /\
                             LEX (<<) targs sargs)
                        ==> (!si. MEM si ss ==> si << Fn f rs) [57]
                          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),37,36,56;
                        (?x.
                             Fn g ss = V x /\
                             x IN FVT (Fn f rs) /\
                             ~(Fn f rs = V x)) \/
                        (?fs sargs ft targs si.
                             Fn g ss = Fn ft targs /\
                             Fn f rs = Fn fs sargs /\
                             MEM si sargs /\
                             (Fn ft targs << si \/ si = Fn ft targs)) \/
                        (?fs ft sargs targs.
                             Fn g ss = Fn ft targs /\
                             Fn f rs = Fn fs sargs /\
                             (fs > ft \/
                              fs = ft /\ LENGTH sargs > LENGTH targs) /\
                             ALL (\ti. ti << Fn fs sargs) targs) \/
                        (?f' sargs targs.
                             Fn g ss = Fn f' targs /\
                             Fn f rs = Fn f' sargs /\
                             ALL (\ti. ti << Fn f' sargs) targs /\
                             LEX (<<) targs sargs)
                        ==> (!si. MEM si ss ==> si << Fn f rs) [58]
                          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; GSYM ALL_MEM]),37,36,56,57;
                        Fn g ss << Fn f rs
                        ==> (!si. MEM si ss ==> si << Fn f rs) [59]
                          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [lpo_CASES]),37,36,56,58;
                        !si. MEM si ss ==> si << Fn f rs [60]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Fn g ss << Fn f rs")),37,36,35,56,59;
                        (!si. MEM si ss ==> si << Fn f rs)
                        ==> Fn h ts << Fn f rs [61]
                        proof
                          assume !si. MEM si ss ==> si << Fn f rs [62];
                          (?si.
                               MEM si ss /\
                               (Fn h ts << si \/ Fn h ts = si))
                          ==> Fn h ts << Fn f rs [63]
                          proof
                            assume ?si.
                                       MEM si ss /\
                                       (Fn h ts << si \/ Fn h ts = si) [64];
                            !si.
                                Fn h ts << si \/ Fn h ts = si
                                ==> MEM si ss
                                ==> Fn h ts << Fn f rs [65]
                            proof
                              let si be term;
                              assume Fn h ts << si \/ Fn h ts = si [66];
                              assume MEM si ss [67];
                              Fn h ts << si ==> Fn h ts << Fn f rs [68]
                              proof
                                assume Fn h ts << si [69];
                                termsize si < termsize (Fn g ss) [70]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DESCENDANT_SMALLER),37,36,35,56,62,67,69,67;
                                termsize (Fn f rs) +
                                termsize si +
                                termsize (Fn h ts) <
                                termsize (Fn f rs) +
                                termsize (Fn g ss) +
                                termsize (Fn h ts) /\
                                termsize (Fn f rs) +
                                termsize si +
                                termsize (Fn h ts) =
                                termsize (Fn f rs) +
                                termsize si +
                                termsize (Fn h ts) /\
                                Fn h ts << si /\
                                si << Fn f rs [71]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LT_ADD_LCANCEL; LT_ADD_RCANCEL]),37,36,35,56,62,67,69,70;
                                ?s.
                                    termsize (Fn f rs) +
                                    termsize si +
                                    termsize (Fn h ts) <
                                    termsize (Fn f rs) +
                                    termsize (Fn g ss) +
                                    termsize (Fn h ts) /\
                                    termsize (Fn f rs) +
                                    termsize s +
                                    termsize (Fn h ts) =
                                    termsize (Fn f rs) +
                                    termsize si +
                                    termsize (Fn h ts) /\
                                    Fn h ts << s /\
                                    s << Fn f rs [72]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "si:term")),37,36,35,56,62,67,69,71;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     then_ (MATCH_MP_TAC th)
       (EXISTS_TAC
          (parse_term "termsize(Fn f rs) + termsize si + termsize (Fn h ts)")))),37,36,35,56,62,67,69,72;
                              Fn h ts = si ==> Fn h ts << Fn f rs [73]
                              proof
                                assume Fn h ts = si [74];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),37,36,35,56,62,67,74;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),37,36,35,56,62,67,66,68,73;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (X_CHOOSE_THEN (parse_term "si:term")
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))),37,36,35,56,62,64,65;
                          ~(?si.
                                MEM si ss /\
                                (Fn h ts << si \/ Fn h ts = si))
                          ==> Fn h ts << Fn f rs [75]
                          proof
                            assume ~(?si.
                                         MEM si ss /\
                                         (Fn h ts << si \/
                                          Fn h ts = si)) [76];
                            (?fs sargs ft targs si.
                                 (h = ft /\ ts = targs) /\
                                 (g = fs /\ ss = sargs) /\
                                 MEM si sargs /\
                                 (Fn ft targs << si \/
                                  si = Fn ft targs)) \/
                            (?fs ft sargs targs.
                                 (h = ft /\ ts = targs) /\
                                 (g = fs /\ ss = sargs) /\
                                 (fs > ft \/
                                  fs = ft /\
                                  LENGTH sargs > LENGTH targs) /\
                                 (!x. MEM x targs ==> x << Fn fs sargs)) \/
                            (?f sargs targs.
                                 (h = f /\ ts = targs) /\
                                 (g = f /\ ss = sargs) /\
                                 (!x. MEM x targs ==> x << Fn f sargs) /\
                                 LEX (<<) targs sargs)
                            ==> (!ti. MEM ti ts ==> ti << Fn g ss) [77]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),37,35,56,62,76;
                            (?x.
                                 Fn h ts = V x /\
                                 x IN FVT (Fn g ss) /\
                                 ~(Fn g ss = V x)) \/
                            (?fs sargs ft targs si.
                                 Fn h ts = Fn ft targs /\
                                 Fn g ss = Fn fs sargs /\
                                 MEM si sargs /\
                                 (Fn ft targs << si \/
                                  si = Fn ft targs)) \/
                            (?fs ft sargs targs.
                                 Fn h ts = Fn ft targs /\
                                 Fn g ss = Fn fs sargs /\
                                 (fs > ft \/
                                  fs = ft /\
                                  LENGTH sargs > LENGTH targs) /\
                                 ALL (\ti. ti << Fn fs sargs) targs) \/
                            (?f sargs targs.
                                 Fn h ts = Fn f targs /\
                                 Fn g ss = Fn f sargs /\
                                 ALL (\ti. ti << Fn f sargs) targs /\
                                 LEX (<<) targs sargs)
                            ==> (!ti. MEM ti ts ==> ti << Fn g ss) [78]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; GSYM ALL_MEM]),37,35,56,62,76,77;
                            Fn h ts << Fn g ss
                            ==> (!ti. MEM ti ts ==> ti << Fn g ss) [79]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [lpo_CASES]),37,35,56,62,76,78;
                            !ti. MEM ti ts ==> ti << Fn g ss [80]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Fn h ts << Fn g ss")),37,36,35,56,62,76,79;
                            (!ti. MEM ti ts ==> ti << Fn g ss)
                            ==> Fn h ts << Fn f rs [81]
                            proof
                              assume !ti. MEM ti ts ==> ti << Fn g ss [82];
                              !ti. MEM ti ts ==> ti << Fn f rs [83]
                              proof
                                let ti be term;
                                assume MEM ti ts [84];
                                termsize (Fn f rs) +
                                termsize (Fn g ss) +
                                termsize ti <
                                termsize (Fn f rs) +
                                termsize (Fn g ss) +
                                termsize (Fn h ts) /\
                                termsize (Fn f rs) +
                                termsize (Fn g ss) +
                                termsize ti =
                                termsize (Fn f rs) +
                                termsize (Fn g ss) +
                                termsize ti /\
                                ti << Fn g ss /\
                                Fn g ss << Fn f rs [85]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LT_ADD_LCANCEL; DESCENDANT_SMALLER]),37,36,35,56,62,76,82,84;
                                ?s.
                                    termsize (Fn f rs) +
                                    termsize (Fn g ss) +
                                    termsize ti <
                                    termsize (Fn f rs) +
                                    termsize (Fn g ss) +
                                    termsize (Fn h ts) /\
                                    termsize (Fn f rs) +
                                    termsize s +
                                    termsize ti =
                                    termsize (Fn f rs) +
                                    termsize (Fn g ss) +
                                    termsize ti /\
                                    ti << s /\
                                    s << Fn f rs [86]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Fn g ss")),37,36,35,56,62,76,82,84,85;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     then_ (MATCH_MP_TAC th)
       (EXISTS_TAC
          (parse_term "termsize (Fn f rs) + termsize (Fn g ss) + termsize ti")))),37,36,35,56,62,76,82,84,86;
                              (!ti. MEM ti ts ==> ti << Fn f rs)
                              ==> Fn h ts << Fn f rs [87]
                              proof
                                assume !ti. MEM ti ts ==> ti << Fn f rs [88];
                                g < f \/ g = f /\ LENGTH ss < LENGTH rs
                                ==> (h < g \/
                                     h = g /\ LENGTH ts < LENGTH ss) \/
                                    h = g /\ LEX (<<) ts ss
                                ==> (?gi.
                                         MEM gi rs /\
                                         (Fn h ts << gi \/
                                          Fn h ts = gi)) \/
                                    (h < f \/
                                     h = f /\ LENGTH ts < LENGTH rs) \/
                                    h = f /\ LEX (<<) ts rs [89]
                                proof
                                  assume g < f \/
                                         g = f /\ LENGTH ss < LENGTH rs [90];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_TRANS; LEX_LENGTH]),37,56,62,76,82,88,90;
                                g = f /\ LEX (<<) ss rs
                                ==> (h < g \/
                                     h = g /\ LENGTH ts < LENGTH ss) \/
                                    h = g /\ LEX (<<) ts ss
                                ==> (?gi.
                                         MEM gi rs /\
                                         (Fn h ts << gi \/
                                          Fn h ts = gi)) \/
                                    (h < f \/
                                     h = f /\ LENGTH ts < LENGTH rs) \/
                                    h = f /\ LEX (<<) ts rs [91]
                                proof
                                  assume g = f /\ LEX (<<) ss rs [92];
                                  h < g \/
                                  h = g /\ LENGTH ts < LENGTH ss
                                  ==> (?gi.
                                           MEM gi rs /\
                                           (Fn h ts << gi \/
                                            Fn h ts = gi)) \/
                                      (h < f \/
                                       h = f /\ LENGTH ts < LENGTH rs) \/
                                      h = f /\ LEX (<<) ts rs [93]
                                  proof
                                    assume h < g \/
                                           h = g /\
                                           LENGTH ts < LENGTH ss [94];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_TRANS; LEX_LENGTH]),37,56,62,76,82,88,92,94;
                                  h = g /\ LEX (<<) ts ss
                                  ==> (?gi.
                                           MEM gi rs /\
                                           (Fn h ts << gi \/
                                            Fn h ts = gi)) \/
                                      (h < f \/
                                       h = f /\ LENGTH ts < LENGTH rs) \/
                                      h = f /\ LEX (<<) ts rs [95]
                                  proof
                                    assume h = g /\ LEX (<<) ts ss [96];
                                    !b c a.
                                        MEM a rs /\
                                        MEM b ss /\
                                        MEM c ts /\
                                        c << b /\
                                        b << a
                                        ==> c << a [97]
                                    proof
                                      let b c a be term;
                                      b << a
                                      ==> c << b
                                      ==> MEM c ts
                                      ==> MEM b ss
                                      ==> MEM a rs
                                      ==> c << a [98]
                                      proof
                                        assume b << a [99];
                                        assume c << b [100];
                                        assume MEM c ts [101];
                                        assume MEM b ss [102];
                                        assume MEM a rs [103];
                                        termsize a < termsize (Fn f rs) [104]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DESCENDANT_SMALLER]),37,56,62,76,82,88,103,102,101,100,99;
                                        termsize b < termsize (Fn g ss) [105]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DESCENDANT_SMALLER]),37,56,62,76,82,88,103,102,101,100,99;
                                        termsize c < termsize (Fn h ts) [106]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DESCENDANT_SMALLER]),37,56,62,76,82,88,103,102,101,100,99;
                                        termsize a +
                                        termsize b +
                                        termsize c <
                                        termsize (Fn f rs) +
                                        termsize (Fn g ss) +
                                        termsize (Fn h ts) [107]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT (then_ (MATCH_MP_TAC LT_ADD2) CONJ_TAC)),37,56,62,76,82,88,103,102,101,100,99,104,105,106;
                                        termsize a +
                                        termsize b +
                                        termsize c <
                                        termsize (Fn f rs) +
                                        termsize (Fn g ss) +
                                        termsize (Fn h ts) /\
                                        termsize a +
                                        termsize b +
                                        termsize c =
                                        termsize a +
                                        termsize b +
                                        termsize c /\
                                        c << b /\
                                        b << a [108]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),37,56,62,76,82,88,103,102,101,100,99,107;
                                        ?s.
                                            termsize a +
                                            termsize b +
                                            termsize c <
                                            termsize (Fn f rs) +
                                            termsize (Fn g ss) +
                                            termsize (Fn h ts) /\
                                            termsize a +
                                            termsize s +
                                            termsize c =
                                            termsize a +
                                            termsize b +
                                            termsize c /\
                                            c << s /\
                                            s << a [109]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "b:term")),37,56,62,76,82,88,103,102,101,100,99,108;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     then_ (MATCH_MP_TAC th)
       (EXISTS_TAC (parse_term "termsize a + termsize b + termsize c")))),37,56,62,76,82,88,103,102,101,100,99,109;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),37,56,62,76,82,88,98;
                                    !r s t.
                                        MEM r rs /\
                                        MEM s ss /\
                                        MEM t ts /\
                                        t << s /\
                                        s << r
                                        ==> t << r [110]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a:term"; parse_term "b:term"; parse_term "c:term"]),37,56,62,76,82,88,97;
                                    ((!r s t.
                                         MEM r [] /\
                                         MEM s [] /\
                                         MEM t [] /\
                                         t << s /\
                                         s << r
                                         ==> t << r)
                                    ==> LEX (<<) [] []
                                    ==> LEX (<<) [] []
                                    ==> LEX (<<) [] []) [111]
                                      from REWRITE_TAC [LEX; MEM];
                                    !h t.
                                        ((!r s t'.
                                              MEM r t /\
                                              MEM s [] /\
                                              MEM t' [] /\
                                              t' << s /\
                                              s << r
                                              ==> t' << r)
                                         ==> LEX (<<) [] t
                                         ==> LEX (<<) [] []
                                         ==> LEX (<<) [] t)
                                        ==> (!r s t'.
                                                 MEM r (CONS h t) /\
                                                 MEM s [] /\
                                                 MEM t' [] /\
                                                 t' << s /\
                                                 s << r
                                                 ==> t' << r)
                                        ==> LEX (<<) [] (CONS h t)
                                        ==> LEX (<<) [] []
                                        ==> LEX (<<) [] (CONS h t) [112]
                                    proof
                                      let h be term;
                                      let t be (term)list;
                                      assume (!r s t'.
                                                  MEM r (t :(term)list) /\
                                                  MEM s [] /\
                                                  MEM t' [] /\
                                                  t' << s /\
                                                  s << r
                                                  ==> t' << r)
                                             ==> LEX (<<) []
                                                 (t :(term)list)
                                             ==> LEX (<<) [] []
                                             ==> LEX (<<) []
                                                 (t :(term)list) [113];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX; MEM]),113;
                                    (!h t.
                                        (!rs.
                                             (!r s t'.
                                                  MEM r rs /\
                                                  MEM s t /\
                                                  MEM t' [] /\
                                                  t' << s /\
                                                  s << r
                                                  ==> t' << r)
                                             ==> LEX (<<) t rs
                                             ==> LEX (<<) [] t
                                             ==> LEX (<<) [] rs)
                                        ==> (!r s t'.
                                                 MEM r [] /\
                                                 MEM s (CONS h t) /\
                                                 MEM t' [] /\
                                                 t' << s /\
                                                 s << r
                                                 ==> t' << r)
                                        ==> LEX (<<) (CONS h t) []
                                        ==> LEX (<<) [] (CONS h t)
                                        ==> LEX (<<) [] []) [114]
                                    proof
                                      let h be term;
                                      let t be (term)list;
                                      assume !rs.
                                                 (!r s t'.
                                                      MEM r rs /\
                                                      MEM s
                                                      (t :(term)list) /\
                                                      MEM t' [] /\
                                                      t' << s /\
                                                      s << r
                                                      ==> t' << r)
                                                 ==> LEX (<<)
                                                     (t :(term)list)
                                                     rs
                                                 ==> LEX (<<) []
                                                     (t :(term)list)
                                                 ==> LEX (<<) [] rs [115];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX; MEM]),115;
                                    !h h' t t'.
                                        ((!r s t''.
                                              MEM r t' /\
                                              MEM s (CONS h t) /\
                                              MEM t'' [] /\
                                              t'' << s /\
                                              s << r
                                              ==> t'' << r)
                                         ==> LEX (<<) (CONS h t) t'
                                         ==> LEX (<<) [] (CONS h t)
                                         ==> LEX (<<) [] t')
                                        ==> (!rs.
                                                 (!r s t'.
                                                      MEM r rs /\
                                                      MEM s t /\
                                                      MEM t' [] /\
                                                      t' << s /\
                                                      s << r
                                                      ==> t' << r)
                                                 ==> LEX (<<) t rs
                                                 ==> LEX (<<) [] t
                                                 ==> LEX (<<) [] rs)
                                        ==> (!r s t''.
                                                 MEM r (CONS h' t') /\
                                                 MEM s (CONS h t) /\
                                                 MEM t'' [] /\
                                                 t'' << s /\
                                                 s << r
                                                 ==> t'' << r)
                                        ==> LEX (<<) (CONS h t)
                                            (CONS h' t')
                                        ==> LEX (<<) [] (CONS h t)
                                        ==> LEX (<<) [] (CONS h' t') [116]
                                    proof
                                      let h h' be term;
                                      let t t' be (term)list;
                                      assume (!r s t''.
                                                  MEM r t' /\
                                                  MEM s
                                                  (CONS (h :term)
                                                  (t :(term)list)) /\
                                                  MEM t'' [] /\
                                                  t'' << s /\
                                                  s << r
                                                  ==> t'' << r)
                                             ==> LEX (<<)
                                                 (CONS (h :term)
                                                 (t :(term)list))
                                                 t'
                                             ==> LEX (<<) []
                                                 (CONS (h :term)
                                                 (t :(term)list))
                                             ==> LEX (<<) [] t' [117];
                                      assume !rs.
                                                 (!r s t'.
                                                      MEM r rs /\
                                                      MEM s
                                                      (t :(term)list) /\
                                                      MEM t' [] /\
                                                      t' << s /\
                                                      s << r
                                                      ==> t' << r)
                                                 ==> LEX (<<)
                                                     (t :(term)list)
                                                     rs
                                                 ==> LEX (<<) []
                                                     (t :(term)list)
                                                 ==> LEX (<<) [] rs [118];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LEX; MEM]),118,117;
                                    (!h t.
                                        (!ss rs.
                                             (!r s t'.
                                                  MEM r rs /\
                                                  MEM s ss /\
                                                  MEM t' t /\
                                                  t' << s /\
                                                  s << r
                                                  ==> t' << r)
                                             ==> LEX (<<) ss rs
                                             ==> LEX (<<) t ss
                                             ==> LEX (<<) t rs)
                                        ==> (!r s t'.
                                                 MEM r [] /\
                                                 MEM s [] /\
                                                 MEM t' (CONS h t) /\
                                                 t' << s /\
                                                 s << r
                                                 ==> t' << r)
                                        ==> LEX (<<) [] []
                                        ==> LEX (<<) (CONS h t) []
                                        ==> LEX (<<) (CONS h t) []) [119]
                                    proof
                                      let h be term;
                                      let t be (term)list;
                                      assume !ss rs.
                                                 (!r s t'.
                                                      MEM r rs /\
                                                      MEM s ss /\
                                                      MEM t'
                                                      (t :(term)list) /\
                                                      t' << s /\
                                                      s << r
                                                      ==> t' << r)
                                                 ==> LEX (<<) ss rs
                                                 ==> LEX (<<)
                                                     (t :(term)list)
                                                     ss
                                                 ==> LEX (<<)
                                                     (t :(term)list)
                                                     rs [120];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX; MEM]),120;
                                    !h h' t t'.
                                        ((!r s t''.
                                              MEM r t' /\
                                              MEM s [] /\
                                              MEM t'' (CONS h t) /\
                                              t'' << s /\
                                              s << r
                                              ==> t'' << r)
                                         ==> LEX (<<) [] t'
                                         ==> LEX (<<) (CONS h t) []
                                         ==> LEX (<<) (CONS h t) t')
                                        ==> (!ss rs.
                                                 (!r s t'.
                                                      MEM r rs /\
                                                      MEM s ss /\
                                                      MEM t' t /\
                                                      t' << s /\
                                                      s << r
                                                      ==> t' << r)
                                                 ==> LEX (<<) ss rs
                                                 ==> LEX (<<) t ss
                                                 ==> LEX (<<) t rs)
                                        ==> (!r s t''.
                                                 MEM r (CONS h' t') /\
                                                 MEM s [] /\
                                                 MEM t'' (CONS h t) /\
                                                 t'' << s /\
                                                 s << r
                                                 ==> t'' << r)
                                        ==> LEX (<<) [] (CONS h' t')
                                        ==> LEX (<<) (CONS h t) []
                                        ==> LEX (<<) (CONS h t)
                                            (CONS h' t') [121]
                                    proof
                                      let h h' be term;
                                      let t t' be (term)list;
                                      assume (!r s t''.
                                                  MEM r t' /\
                                                  MEM s [] /\
                                                  MEM t''
                                                  (CONS (h :term)
                                                  (t :(term)list)) /\
                                                  t'' << s /\
                                                  s << r
                                                  ==> t'' << r)
                                             ==> LEX (<<) [] t'
                                             ==> LEX (<<)
                                                 (CONS (h :term)
                                                 (t :(term)list))
                                                 []
                                             ==> LEX (<<)
                                                 (CONS (h :term)
                                                 (t :(term)list))
                                                 t' [122];
                                      assume !ss rs.
                                                 (!r s t'.
                                                      MEM r rs /\
                                                      MEM s ss /\
                                                      MEM t'
                                                      (t :(term)list) /\
                                                      t' << s /\
                                                      s << r
                                                      ==> t' << r)
                                                 ==> LEX (<<) ss rs
                                                 ==> LEX (<<)
                                                     (t :(term)list)
                                                     ss
                                                 ==> LEX (<<)
                                                     (t :(term)list)
                                                     rs [123];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LEX; MEM]),123,122;
                                    (!h' h t' t.
                                        (!rs.
                                             (!r s t''.
                                                  MEM r rs /\
                                                  MEM s t' /\
                                                  MEM t'' (CONS h t) /\
                                                  t'' << s /\
                                                  s << r
                                                  ==> t'' << r)
                                             ==> LEX (<<) t' rs
                                             ==> LEX (<<) (CONS h t) t'
                                             ==> LEX (<<) (CONS h t) rs)
                                        ==> (!ss rs.
                                                 (!r s t'.
                                                      MEM r rs /\
                                                      MEM s ss /\
                                                      MEM t' t /\
                                                      t' << s /\
                                                      s << r
                                                      ==> t' << r)
                                                 ==> LEX (<<) ss rs
                                                 ==> LEX (<<) t ss
                                                 ==> LEX (<<) t rs)
                                        ==> (!r s t''.
                                                 MEM r [] /\
                                                 MEM s (CONS h' t') /\
                                                 MEM t'' (CONS h t) /\
                                                 t'' << s /\
                                                 s << r
                                                 ==> t'' << r)
                                        ==> LEX (<<) (CONS h' t') []
                                        ==> LEX (<<) (CONS h t)
                                            (CONS h' t')
                                        ==> LEX (<<) (CONS h t) []) [124]
                                    proof
                                      let h' h be term;
                                      let t' t be (term)list;
                                      assume !rs.
                                                 (!r s t''.
                                                      MEM r rs /\
                                                      MEM s t' /\
                                                      MEM t''
                                                      (CONS (h :term)
                                                      (t :(term)list)) /\
                                                      t'' << s /\
                                                      s << r
                                                      ==> t'' << r)
                                                 ==> LEX (<<) t' rs
                                                 ==> LEX (<<)
                                                     (CONS (h :term)
                                                     (t :(term)list))
                                                     t'
                                                 ==> LEX (<<)
                                                     (CONS (h :term)
                                                     (t :(term)list))
                                                     rs [125];
                                      assume !ss rs.
                                                 (!r s t'.
                                                      MEM r rs /\
                                                      MEM s ss /\
                                                      MEM t'
                                                      (t :(term)list) /\
                                                      t' << s /\
                                                      s << r
                                                      ==> t' << r)
                                                 ==> LEX (<<) ss rs
                                                 ==> LEX (<<)
                                                     (t :(term)list)
                                                     ss
                                                 ==> LEX (<<)
                                                     (t :(term)list)
                                                     rs [126];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LEX; MEM]),126,125;
                                    !h' h h'' t' t t''.
                                        ((!r s t'''.
                                              MEM r t'' /\
                                              MEM s (CONS h' t') /\
                                              MEM t''' (CONS h t) /\
                                              t''' << s /\
                                              s << r
                                              ==> t''' << r)
                                         ==> LEX (<<) (CONS h' t') t''
                                         ==> LEX (<<) (CONS h t)
                                             (CONS h' t')
                                         ==> LEX (<<) (CONS h t) t'')
                                        ==> (!rs.
                                                 (!r s t''.
                                                      MEM r rs /\
                                                      MEM s t' /\
                                                      MEM t''
                                                      (CONS h t) /\
                                                      t'' << s /\
                                                      s << r
                                                      ==> t'' << r)
                                                 ==> LEX (<<) t' rs
                                                 ==> LEX (<<)
                                                     (CONS h t)
                                                     t'
                                                 ==> LEX (<<)
                                                     (CONS h t)
                                                     rs)
                                        ==> (!ss rs.
                                                 (!r s t'.
                                                      MEM r rs /\
                                                      MEM s ss /\
                                                      MEM t' t /\
                                                      t' << s /\
                                                      s << r
                                                      ==> t' << r)
                                                 ==> LEX (<<) ss rs
                                                 ==> LEX (<<) t ss
                                                 ==> LEX (<<) t rs)
                                        ==> (!r s t'''.
                                                 MEM r (CONS h'' t'') /\
                                                 MEM s (CONS h' t') /\
                                                 MEM t''' (CONS h t) /\
                                                 t''' << s /\
                                                 s << r
                                                 ==> t''' << r)
                                        ==> LEX (<<) (CONS h' t')
                                            (CONS h'' t'')
                                        ==> LEX (<<) (CONS h t)
                                            (CONS h' t')
                                        ==> LEX (<<) (CONS h t)
                                            (CONS h'' t'') [127]
                                    proof
                                      let h' h h'' be term;
                                      let t' t t'' be (term)list;
                                      assume (!r s t'''.
                                                  MEM r t'' /\
                                                  MEM s (CONS h' t') /\
                                                  MEM t'''
                                                  (CONS (h :term)
                                                  (t :(term)list)) /\
                                                  t''' << s /\
                                                  s << r
                                                  ==> t''' << r)
                                             ==> LEX (<<) (CONS h' t')
                                                 t''
                                             ==> LEX (<<)
                                                 (CONS (h :term)
                                                 (t :(term)list))
                                                 (CONS h' t')
                                             ==> LEX (<<)
                                                 (CONS (h :term)
                                                 (t :(term)list))
                                                 t'' [128];
                                      assume !rs.
                                                 (!r s t''.
                                                      MEM r rs /\
                                                      MEM s t' /\
                                                      MEM t''
                                                      (CONS (h :term)
                                                      (t :(term)list)) /\
                                                      t'' << s /\
                                                      s << r
                                                      ==> t'' << r)
                                                 ==> LEX (<<) t' rs
                                                 ==> LEX (<<)
                                                     (CONS (h :term)
                                                     (t :(term)list))
                                                     t'
                                                 ==> LEX (<<)
                                                     (CONS (h :term)
                                                     (t :(term)list))
                                                     rs [129];
                                      assume !ss rs.
                                                 (!r s t'.
                                                      MEM r rs /\
                                                      MEM s ss /\
                                                      MEM t'
                                                      (t :(term)list) /\
                                                      t' << s /\
                                                      s << r
                                                      ==> t' << r)
                                                 ==> LEX (<<) ss rs
                                                 ==> LEX (<<)
                                                     (t :(term)list)
                                                     ss
                                                 ==> LEX (<<)
                                                     (t :(term)list)
                                                     rs [130];
                                      (h :term) << h''
                                      ==> (h :term) << h'
                                      ==> h' << h''
                                      ==> (!r s t'''.
                                               (r = h'' \/ MEM r t'') /\
                                               (s = h' \/ MEM s t') /\
                                               (t''' = (h :term) \/
                                                MEM t'''
                                                (t :(term)list)) /\
                                               t''' << s /\
                                               s << r
                                               ==> t''' << r)
                                      ==> LENGTH t' = LENGTH t''
                                      ==> LENGTH (t :(term)list) =
                                          LENGTH t'
                                      ==> LENGTH (t :(term)list) =
                                          LENGTH t'' [131]
                                      proof
                                        assume (h :term) << h'' [132];
                                        assume (h :term) << h' [133];
                                        assume h' << h'' [134];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),130,129,128,134,133,132;
                                      ~((h :term) << h'')
                                      ==> (h :term) << h'
                                      ==> h' << h''
                                      ==> (!r s t'''.
                                               (r = h'' \/ MEM r t'') /\
                                               (s = h' \/ MEM s t') /\
                                               (t''' = (h :term) \/
                                                MEM t'''
                                                (t :(term)list)) /\
                                               t''' << s /\
                                               s << r
                                               ==> t''' << r)
                                      ==> LENGTH t' = LENGTH t''
                                      ==> LENGTH (t :(term)list) =
                                          LENGTH t'
                                      ==> (h :term) = h'' /\
                                          LEX (<<) (t :(term)list) t'' [135]
                                      proof
                                        assume ~((h :term) << h'') [136];
                                        assume (h :term) << h' [137];
                                        assume h' << h'' [138];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),130,129,128,138,137,136;
                                      (h :term) << h''
                                      ==> ~((h :term) << h')
                                      ==> h' << h''
                                      ==> (!r s t'''.
                                               (r = h'' \/ MEM r t'') /\
                                               (s = h' \/ MEM s t') /\
                                               (t''' = (h :term) \/
                                                MEM t'''
                                                (t :(term)list)) /\
                                               t''' << s /\
                                               s << r
                                               ==> t''' << r)
                                      ==> LENGTH t' = LENGTH t''
                                      ==> (h :term) = h' /\
                                          LEX (<<) (t :(term)list) t'
                                      ==> LENGTH (t :(term)list) =
                                          LENGTH t'' [139]
                                      proof
                                        assume (h :term) << h'' [140];
                                        assume ~((h :term) << h') [141];
                                        assume h' << h'' [142];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),130,129,128,142,141,140;
                                      ~((h :term) << h'')
                                      ==> ~((h :term) << h')
                                      ==> h' << h''
                                      ==> (!r s t'''.
                                               (r = h'' \/ MEM r t'') /\
                                               (s = h' \/ MEM s t') /\
                                               (t''' = (h :term) \/
                                                MEM t'''
                                                (t :(term)list)) /\
                                               t''' << s /\
                                               s << r
                                               ==> t''' << r)
                                      ==> LENGTH t' = LENGTH t''
                                      ==> (h :term) = h' /\
                                          LEX (<<) (t :(term)list) t'
                                      ==> (h :term) = h'' /\
                                          LEX (<<) (t :(term)list) t'' [143]
                                      proof
                                        assume ~((h :term) << h'') [144];
                                        assume ~((h :term) << h') [145];
                                        assume h' << h'' [146];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),130,129,128,146,145,144;
                                      (h :term) << h''
                                      ==> (h :term) << h'
                                      ==> ~(h' << h'')
                                      ==> (!r s t'''.
                                               (r = h'' \/ MEM r t'') /\
                                               (s = h' \/ MEM s t') /\
                                               (t''' = (h :term) \/
                                                MEM t'''
                                                (t :(term)list)) /\
                                               t''' << s /\
                                               s << r
                                               ==> t''' << r)
                                      ==> h' = h'' /\ LEX (<<) t' t''
                                      ==> LENGTH (t :(term)list) =
                                          LENGTH t'
                                      ==> LENGTH (t :(term)list) =
                                          LENGTH t'' [147]
                                      proof
                                        assume (h :term) << h'' [148];
                                        assume (h :term) << h' [149];
                                        assume ~(h' << h'') [150];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),130,129,128,150,149,148;
                                      ~((h :term) << h'')
                                      ==> (h :term) << h'
                                      ==> ~(h' << h'')
                                      ==> (!r s t'''.
                                               (r = h'' \/ MEM r t'') /\
                                               (s = h' \/ MEM s t') /\
                                               (t''' = (h :term) \/
                                                MEM t'''
                                                (t :(term)list)) /\
                                               t''' << s /\
                                               s << r
                                               ==> t''' << r)
                                      ==> h' = h'' /\ LEX (<<) t' t''
                                      ==> LENGTH (t :(term)list) =
                                          LENGTH t'
                                      ==> (h :term) = h'' /\
                                          LEX (<<) (t :(term)list) t'' [151]
                                      proof
                                        assume ~((h :term) << h'') [152];
                                        assume (h :term) << h' [153];
                                        assume ~(h' << h'') [154];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),130,129,128,154,153,152;
                                      (h :term) << h''
                                      ==> ~((h :term) << h')
                                      ==> ~(h' << h'')
                                      ==> (!r s t'''.
                                               (r = h'' \/ MEM r t'') /\
                                               (s = h' \/ MEM s t') /\
                                               (t''' = (h :term) \/
                                                MEM t'''
                                                (t :(term)list)) /\
                                               t''' << s /\
                                               s << r
                                               ==> t''' << r)
                                      ==> h' = h'' /\ LEX (<<) t' t''
                                      ==> (h :term) = h' /\
                                          LEX (<<) (t :(term)list) t'
                                      ==> LENGTH (t :(term)list) =
                                          LENGTH t'' [155]
                                      proof
                                        assume (h :term) << h'' [156];
                                        assume ~((h :term) << h') [157];
                                        assume ~(h' << h'') [158];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),130,129,128,158,157,156;
                                      ~((h :term) << h'')
                                      ==> ~((h :term) << h')
                                      ==> ~(h' << h'')
                                      ==> (!r s t'''.
                                               (r = h'' \/ MEM r t'') /\
                                               (s = h' \/ MEM s t') /\
                                               (t''' = (h :term) \/
                                                MEM t'''
                                                (t :(term)list)) /\
                                               t''' << s /\
                                               s << r
                                               ==> t''' << r)
                                      ==> h' = h'' /\ LEX (<<) t' t''
                                      ==> (h :term) = h' /\
                                          LEX (<<) (t :(term)list) t'
                                      ==> (h :term) = h'' /\
                                          LEX (<<) (t :(term)list) t'' [159]
                                      proof
                                        assume ~((h :term) << h'') [160];
                                        assume ~((h :term) << h') [161];
                                        assume ~(h' << h'') [162];
                                        (!r s t'''.
                                             (r = h'' \/ MEM r t'') /\
                                             (s = h' \/ MEM s t') /\
                                             (t''' = (h :term) \/
                                              MEM t''' (t :(term)list)) /\
                                             t''' << s /\
                                             s << r
                                             ==> t''' << r)
                                        ==> h' = h'' /\ LEX (<<) t' t''
                                        ==> (h :term) = h' /\
                                            LEX (<<) (t :(term)list) t'
                                        ==> (h :term) = h'' /\
                                            LEX (<<) (t :(term)list)
                                            t'' [163]
                                        proof
                                          assume !r s t'''.
                                                     (r = h'' \/
                                                      MEM r t'') /\
                                                     (s = h' \/
                                                      MEM s t') /\
                                                     (t''' = (h :term) \/
                                                      MEM t'''
                                                      (t :(term)list)) /\
                                                     t''' << s /\
                                                     s << r
                                                     ==> t''' << r [164];
                                          !r s t'''.
                                              MEM r t'' /\
                                              MEM s t' /\
                                              MEM t''' (t :(term)list) /\
                                              t''' << s /\
                                              s << r
                                              ==> t''' << r [165]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),130,129,128,162,161,160,164;
                                          LEX (<<) t' t''
                                          ==> LEX (<<) (t :(term)list)
                                              t'
                                          ==> LEX (<<) (t :(term)list)
                                              t'' [166]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),130,129,128,162,161,160,164,165;
                                          (h' = h'' /\ (h :term) = h'
                                           ==> (h :term) = h'') /\
                                          (LEX (<<) t' t''
                                           ==> LEX (<<) (t :(term)list)
                                               t'
                                           ==> LEX (<<) (t :(term)list)
                                               t'') [167]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),130,129,128,162,161,160,164,166;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(a1 /\\ a2 ==> a3) /\\ (b1 ==> b2 ==> b3)\n                     ==> a1 /\\ b1 ==> a2 /\\ b2 ==> a3 /\\ b3"))),130,129,128,162,161,160,164,167;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),130,129,128,162,161,160,163;
                                      (!r s t'''.
                                           (r = h'' \/ MEM r t'') /\
                                           (s = h' \/ MEM s t') /\
                                           (t''' = (h :term) \/
                                            MEM t''' (t :(term)list)) /\
                                           t''' << s /\
                                           s << r
                                           ==> t''' << r)
                                      ==> (if h' << h''
                                           then LENGTH t' = LENGTH t''
                                           else h' = h'' /\
                                                LEX (<<) t' t'')
                                      ==> (if (h :term) << h'
                                           then LENGTH (t :(term)list) =
                                                LENGTH t'
                                           else (h :term) = h' /\
                                                LEX (<<)
                                                (t :(term)list)
                                                t')
                                      ==> (if (h :term) << h''
                                           then LENGTH (t :(term)list) =
                                                LENGTH t''
                                           else (h :term) = h'' /\
                                                LEX (<<)
                                                (t :(term)list)
                                                t'') [168]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""] 8 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),130,129,128,131,135,139,143,147,151,155,159;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEX; MEM]),130,129,128,168;
                                    !ts ss rs.
                                        (!r s t.
                                             MEM r rs /\
                                             MEM s ss /\
                                             MEM t ts /\
                                             t << s /\
                                             s << r
                                             ==> t << r)
                                        ==> LEX (<<) ss rs
                                        ==> LEX (<<) ts ss
                                        ==> LEX (<<) ts rs [169]
                                      by MIZ3_HOL_BRANCHES [] 8 (REPEAT LIST_INDUCT_TAC),111,112,114,116,119,121,124,127;
                                    (!r s t.
                                         MEM r rs /\
                                         MEM s ss /\
                                         MEM t ts /\
                                         t << s /\
                                         s << r
                                         ==> t << r)
                                    ==> LEX (<<) ss rs
                                    ==> LEX (<<) ts ss
                                    ==> LEX (<<) ts rs [170] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s))
  [parse_term "rs:term list";
  parse_term "ss:term list";
  parse_term "ts:term list"]),37,56,62,76,82,88,169;
                                    LEX (<<) ss rs
                                    ==> LEX (<<) ts ss
                                    ==> LEX (<<) ts rs [171] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!r s t. MEM r rs /\\ MEM s ss /\\ MEM t ts /\\\n            t << s /\\ s << r ==> t << r")
  MP_TAC),37,56,62,76,82,88,110,170;
                                    LEX (<<) ts ss ==> LEX (<<) ts rs [172]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC CONJUNCT2)),37,56,62,76,82,88,92,171;
                                    LEX (<<) ts rs [173]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC CONJUNCT2)),37,56,62,76,82,88,92,96,172;
                                    h = f /\ LEX (<<) ts rs [174]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),37,56,62,76,82,88,92,96,173;
                                    (h < f \/
                                     h = f /\ LENGTH ts < LENGTH rs) \/
                                    h = f /\ LEX (<<) ts rs [175]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),37,56,62,76,82,88,92,96,174;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),37,56,62,76,82,88,92,96,175;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),37,56,62,76,82,88,92,93,95;
                                (g < f \/
                                 g = f /\ LENGTH ss < LENGTH rs) \/
                                g = f /\ LEX (<<) ss rs
                                ==> (h < g \/
                                     h = g /\ LENGTH ts < LENGTH ss) \/
                                    h = g /\ LEX (<<) ts ss
                                ==> (?gi.
                                         MEM gi rs /\
                                         (Fn h ts << gi \/
                                          Fn h ts = gi)) \/
                                    (h < f \/
                                     h = f /\ LENGTH ts < LENGTH rs) \/
                                    h = f /\ LEX (<<) ts rs [176]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),37,56,62,76,82,88,89,91;
                                (?gi.
                                     MEM gi rs /\
                                     (Fn g ss << gi \/ Fn g ss = gi)) \/
                                (!fi. MEM fi ss ==> fi << Fn f rs) /\
                                ((g < f \/
                                  g = f /\ LENGTH ss < LENGTH rs) \/
                                 g = f /\ LEX (<<) ss rs)
                                ==> (?gi.
                                         MEM gi ss /\
                                         (Fn h ts << gi \/
                                          Fn h ts = gi)) \/
                                    (!fi. MEM fi ts ==> fi << Fn g ss) /\
                                    ((h < g \/
                                      h = g /\ LENGTH ts < LENGTH ss) \/
                                     h = g /\ LEX (<<) ts ss)
                                ==> (?gi.
                                         MEM gi rs /\
                                         (Fn h ts << gi \/
                                          Fn h ts = gi)) \/
                                    (!fi. MEM fi ts ==> fi << Fn f rs) /\
                                    ((h < f \/
                                      h = f /\ LENGTH ts < LENGTH rs) \/
                                     h = f /\ LEX (<<) ts rs) [177]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),37,56,62,76,82,88,176;
                                Fn g ss << Fn f rs
                                ==> Fn h ts << Fn g ss
                                ==> Fn h ts << Fn f rs [178]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [LPO_CASES]),37,56,62,76,82,88,177;
                                Fn h ts << Fn g ss
                                ==> Fn h ts << Fn f rs [179]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Fn g ss << Fn f rs")),37,35,56,62,76,82,88,178;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Fn h ts << Fn g ss")),37,36,35,56,62,76,82,88,179;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!ti. MEM ti ts ==> ti << Fn f rs") ASSUME_TAC),37,36,35,56,62,76,82,83,87;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!ti. MEM ti ts ==> ti << Fn g ss") ASSUME_TAC),37,36,35,56,62,76,80,81;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term "?si. MEM si ss /\\ (Fn h ts << si \\/ (Fn h ts = si))")),37,36,35,56,62,63,75;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!si. MEM si ss ==> si << Fn f rs") ASSUME_TAC),37,36,35,56,60,61;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term "?ri. MEM ri rs /\\ (Fn g ss << ri \\/ (Fn g ss = ri))")),37,36,35,38,55;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IMP_IMP])),33,32,31,34;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM])),26,29,28,30;
              qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),26,27;
              (?s' l. s = Fn s' l)
              ==> Fn h ts << s /\ s << Fn f rs
              ==> Fn h ts << Fn f rs [180] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "g:num")
     (X_CHOOSE_THEN (parse_term "ss:term list") SUBST_ALL_TAC))),23,25;
            qed
              by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC (SPEC (parse_term "s:term") term_CASES)),23,24,180;
            (?s l. r = Fn s l)
            ==> Fn h ts << s /\ s << r
            ==> Fn h ts << r [181] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "f:num")
     (X_CHOOSE_THEN (parse_term "rs:term list") SUBST_ALL_TAC))),20,22;
          qed
            by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC (SPEC (parse_term "r:term") term_CASES)),20,21,181;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) SUBST_ALL_TAC SYM) MP_TAC)),4,19;
        (?s l. t = Fn s l)
        ==> termsize r + termsize s + termsize t = n /\
            t << s /\
            s << r
        ==> t << r [182] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "h:num")
     (X_CHOOSE_THEN (parse_term "ts:term list") SUBST_ALL_TAC))),4,18;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC (SPEC (parse_term "t:term") term_CASES)),4,17,182;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let LPO_TRANS = Miz3_inline.prove
 (`!s t u. s << t /\ t << u ==> s << u`,
  ("@binding:Logic/lpo.ml:547:4:LPO_TRANS:0", {miz|forall s t u. s << t /\ t << u ==> s << u by MESON_TAC [LPO_TRANS_INDUCT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO has the subterm property.                                             *)
(* ------------------------------------------------------------------------- *)

let LPO_SUBTERM_LEMMA = Miz3_inline.prove
 (`!f args a. MEM a args ==> a << Fn f args`,
  ("@binding:Logic/lpo.ml:555:4:LPO_SUBTERM_LEMMA:0", {miz|forall f args a. MEM a args ==> a << Fn f args
proof
  let f be num;
  let args be (term)list;
  (forall v.
       MEM (V v) args ==> v IN FVT (Fn f args) /\ ~(Fn f args = V v)) /\
  (forall s l.
       ALL (\a. MEM a args ==> a << Fn f args) l
       ==> MEM (Fn s l) args
       ==> (exists gi. MEM gi args /\ (Fn s l << gi \/ Fn s l = gi)) \/
           (forall fi. MEM fi l ==> fi << Fn f args) /\
           ((s < f \/ s = f /\ LENGTH l < LENGTH args) \/
            s = f /\ LEX (<<) l args)) [sufficient2]
  proof
    thus forall v. MEM (V v) args ==> v IN FVT (Fn f args) /\ ~(Fn f args = V v)
    proof
      now [sufficient4]
        let x be num;
        thus MEM (V x) args
        ==> (exists x'. x IN x' /\ (exists x. MEM x args /\ x' = FVT x)) /\
            ~(Fn f args = V x)
        proof
          assume MEM (V x) args [hyp];
          exists x'. x IN x' /\ (exists x. MEM x args /\ x' = FVT x) [sufficient5]
          proof
            take FVT (V x);
            exists x'. MEM x' args /\ {x} = FVT x' [sufficient6]
            proof
              take V x;
            qed by ASM_REWRITE_TAC [FVT], hyp;
          qed by REWRITE_TAC [FVT; IN_SING], sufficient6;
        qed by REWRITE_TAC [term_DISTINCT], sufficient5;
      end;
      forall v.
          MEM (V v) args
          ==> (exists x. v IN x /\ (exists x'. MEM x' args /\ x = FVT x')) /\
              ~(Fn f args = V v) [sufficient3] by X_GEN_TAC `x:num`, sufficient4;
    qed by REWRITE_TAC [FVT; IN_LIST_UNION; GSYM EX_MEM; GSYM ALL_MEM; MEM_MAP], sufficient3;
    thus forall s l.
        ALL (\a. MEM a args ==> a << Fn f args) l
        ==> MEM (Fn s l) args
        ==> (exists gi. MEM gi args /\ (Fn s l << gi \/ Fn s l = gi)) \/
            (forall fi. MEM fi l ==> fi << Fn f args) /\
            ((s < f \/ s = f /\ LENGTH l < LENGTH args) \/
             s = f /\ LEX (<<) l args) by MESON_TAC [];
  end;
  (forall v. MEM (V v) args ==> V v << Fn f args) /\
  (forall s l.
       ALL (\a. MEM a args ==> a << Fn f args) l
       ==> MEM (Fn s l) args
       ==> Fn s l << Fn f args) [sufficient] by ONCE_REWRITE_TAC [LPO_CASES], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let LPO_SUBTERM = Miz3_inline.prove
 (`!s t. s subterm t ==> (s = t) \/ s << t`,
  ("@binding:Logic/lpo.ml:565:4:LPO_SUBTERM:0", {miz|forall s t. s subterm t ==> s = t \/ s << t
proof
  now [first]
    let a s be term;
    let f be num;
    let args be (term)list;
    assume s = a [hyp];
    assume MEM a args [hyp2];
    thus s = Fn f args \/ s << Fn f args by ASM_MESON_TAC [LPO_SUBTERM_LEMMA], hyp, hyp2;
  end;
  now [second]
    let a s be term;
    let f be num;
    let args be (term)list;
    assume s << a [hyp3];
    assume MEM a args [hyp4];
    thus s = Fn f args \/ s << Fn f args
    proof
      exists t. s << t /\ t << Fn f args [sufficient4]
      proof
        take a;
      qed by ASM_SIMP_TAC [LPO_SUBTERM_LEMMA], hyp3, hyp4;
      s << Fn f args [sufficient3] by MATCH_MP_TAC LPO_TRANS, sufficient4;
    qed by DISJ2_TAC, hyp3, hyp4, sufficient3;
  end;
  forall s a f args.
      (s = a \/ s << a) /\ MEM a args ==> s = Fn f args \/ s << Fn f args [sufficient2] by REPEAT STRIP_TAC, first, second;
  (forall t. t = t \/ t << t) /\
  (forall s a f args.
       (s = a \/ s << a) /\ MEM a args
       ==> s = Fn f args \/ s << Fn f args) [sufficient] by REWRITE_TAC [], sufficient2;
qed by MATCH_MP_TAC subterm_INDUCT, sufficient;
|miz}));;

let LPO_PSUBTERM = Miz3_inline.prove
 (`!s t. s psubterm t ==> s << t`,
  ("@binding:Logic/lpo.ml:572:4:LPO_PSUBTERM:0", {miz|!(s:term) (t:term). (s:term) psubterm (t:term) ==> (s:term) << (t:term) [1]
proof
  !(s:term) (t:term).
      (s:term) subterm (t:term) /\ ~((s:term) = (t:term))
      ==> (s:term) << (t:term) [2] by MESON_TAC [LPO_SUBTERM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psubterm]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO is compatible with instantiation.                                     *)
(* ------------------------------------------------------------------------- *)

let LPO_INSTANTIATION = Miz3_inline.prove
 (`!i s t. s << t ==> termsubst i s << termsubst i t`,
  ("@binding:Logic/lpo.ml:580:4:LPO_INSTANTIATION:0", {miz|forall i s t. s << t ==> termsubst i s << termsubst i t
proof
  let i be num->term;
  forall x s.
      x IN FVT s /\ ~(s = V x) ==> termsubst i (V x) << termsubst i s [branch]
  proof
    let x be num;
    let s be term;
    assume x IN FVT s /\ ~(s = V x) [hyp];
    x IN FVT s [part] by MESON_TAC, hyp;
    ~(s = V x) [part2] by MESON_TAC, hyp;
    V x psubterm s [sufficient3] by (ASM_REWRITE_TAC [psubterm] THEN ASM_SIMP_TAC [SUBTERM_FVT]), part, part2;
    termsubst i (V x) psubterm termsubst i s [sufficient2] by MATCH_MP_TAC PSUBTERM_INSTANTIATION, sufficient3;
  qed by MATCH_MP_TAC LPO_PSUBTERM, sufficient2;
  forall fs sargs ft targs si.
      MEM si sargs /\
      (termsubst i (Fn ft targs) << termsubst i si \/ si = Fn ft targs)
      ==> termsubst i (Fn ft targs) << termsubst i (Fn fs sargs) [branch2]
  proof
    let fs be num;
    let sargs be (term)list;
    let ft be num;
    let targs be (term)list;
    let si be term;
    assume MEM si sargs /\
    (termsubst i (Fn ft targs) << termsubst i si \/ si = Fn ft targs) [hyp2];
    MEM si sargs [part3] by MESON_TAC, hyp2;
    termsubst i (Fn ft targs) << termsubst i si \/ si = Fn ft targs [part4] by MESON_TAC, hyp2;
    exists si.
        MEM si (MAP (termsubst i) sargs) /\
        (Fn ft (MAP (termsubst i) targs) << si \/
         si = Fn ft (MAP (termsubst i) targs)) [sufficient5] by (REWRITE_TAC [MEM_MAP] THEN ASM_MESON_TAC [termsubst]), part3, part4;
    Fn ft (MAP (termsubst i) targs) << Fn fs (MAP (termsubst i) sargs) [sufficient4] by MATCH_MP_TAC (el 1 (CONJUNCTS lpo_RULES)), sufficient5;
  qed by REWRITE_TAC [termsubst], sufficient4;
  forall fs ft sargs targs.
      (fs > ft \/ fs = ft /\ LENGTH sargs > LENGTH targs) /\
      ALL (\ti. termsubst i ti << termsubst i (Fn fs sargs)) targs
      ==> termsubst i (Fn ft targs) << termsubst i (Fn fs sargs) [branch3]
  proof
    let fs ft be num;
    let sargs targs be (term)list;
    assume (fs > ft \/ fs = ft /\ LENGTH sargs > LENGTH targs) /\
    ALL (\ti. termsubst i ti << termsubst i (Fn fs sargs)) targs [hyp3];
    fs > ft \/ fs = ft /\ LENGTH sargs > LENGTH targs [part5] by MESON_TAC, hyp3;
    ALL (\ti. termsubst i ti << termsubst i (Fn fs sargs)) targs [part6] by MESON_TAC, hyp3;
    (forall x.
         MEM x targs
         ==> (\ti. termsubst i ti << termsubst i (Fn fs sargs)) x)
    ==> (fs > ft \/
         fs = ft /\
         LENGTH (MAP (termsubst i) sargs) >
         LENGTH (MAP (termsubst i) targs)) /\
        ALL (\ti. ti << Fn fs (MAP (termsubst i) sargs))
        (MAP (termsubst i) targs) [sufficient8] by (REWRITE_TAC [GSYM ALL_MEM; MEM_MAP; termsubst; LENGTH_MAP] THEN ASM_MESON_TAC []), part5;
    (fs > ft \/
     fs = ft /\
     LENGTH (MAP (termsubst i) sargs) > LENGTH (MAP (termsubst i) targs)) /\
    ALL (\ti. ti << Fn fs (MAP (termsubst i) sargs))
    (MAP (termsubst i) targs) [sufficient7] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM ALL_MEM])), part5, part6, sufficient8;
    Fn ft (MAP (termsubst i) targs) << Fn fs (MAP (termsubst i) sargs) [sufficient6] by MATCH_MP_TAC (el 2 (CONJUNCTS lpo_RULES)), sufficient7;
  qed by REWRITE_TAC [termsubst], sufficient6;
  forall f sargs targs.
      ALL (\ti. termsubst i ti << termsubst i (Fn f sargs)) targs /\
      LEX (\s t. termsubst i s << termsubst i t) targs sargs
      ==> termsubst i (Fn f targs) << termsubst i (Fn f sargs) [branch4]
  proof
    let f be num;
    let sargs targs be (term)list;
    assume ALL (\ti. termsubst i ti << termsubst i (Fn f sargs)) targs /\
    LEX (\s t. termsubst i s << termsubst i t) targs sargs [hyp4];
    ALL (\ti. termsubst i ti << termsubst i (Fn f sargs)) targs [part7] by MESON_TAC, hyp4;
    LEX (\s t. termsubst i s << termsubst i t) targs sargs [part8] by MESON_TAC, hyp4;
    now [sufficient12]
      assume ALL (\ti. termsubst i ti << Fn f (MAP (termsubst i) sargs)) targs [hyp5];
      thus ALL (\x. termsubst i x << Fn f (MAP (termsubst i) sargs)) targs /\
      LEX (<<) (MAP (termsubst i) targs) (MAP (termsubst i) sargs) by ASM_SIMP_TAC [LEX_MAP], hyp5, part8;
    end;
    ALL (\x. termsubst i x << Fn f (MAP (termsubst i) sargs)) targs /\
    LEX (<<) (MAP (termsubst i) targs) (MAP (termsubst i) sargs) [sufficient11] by RULE_ASSUM_TAC (REWRITE_RULE [termsubst]), part7, part8, sufficient12;
    ALL (\ti. ti << Fn f (MAP (termsubst i) sargs))
    (MAP (termsubst i) targs) /\
    LEX (<<) (MAP (termsubst i) targs) (MAP (termsubst i) sargs) [sufficient10] by REWRITE_TAC [ALL_MAP; o_DEF], sufficient11;
    Fn f (MAP (termsubst i) targs) << Fn f (MAP (termsubst i) sargs) [sufficient9] by MATCH_MP_TAC (el 3 (CONJUNCTS lpo_RULES)), sufficient10;
  qed by REWRITE_TAC [termsubst], sufficient9;
  (forall x s.
       x IN FVT s /\ ~(s = V x) ==> termsubst i (V x) << termsubst i s) /\
  (forall fs sargs ft targs si.
       MEM si sargs /\
       (termsubst i (Fn ft targs) << termsubst i si \/ si = Fn ft targs)
       ==> termsubst i (Fn ft targs) << termsubst i (Fn fs sargs)) /\
  (forall fs ft sargs targs.
       (fs > ft \/ fs = ft /\ LENGTH sargs > LENGTH targs) /\
       ALL (\ti. termsubst i ti << termsubst i (Fn fs sargs)) targs
       ==> termsubst i (Fn ft targs) << termsubst i (Fn fs sargs)) /\
  (forall f sargs targs.
       ALL (\ti. termsubst i ti << termsubst i (Fn f sargs)) targs /\
       LEX (\s t. termsubst i s << termsubst i t) targs sargs
       ==> termsubst i (Fn f targs) << termsubst i (Fn f sargs)) [sufficient] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4;
qed by MATCH_MP_TAC lpo_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO is a congruence.                                                      *)
(* ------------------------------------------------------------------------- *)

let LPO_CONGRUENCE = Miz3_inline.prove
 (`!s t. s << t
         ==> Fn f (APPEND largs (CONS s rargs))
              << Fn f (APPEND largs (CONS t rargs))`,
  ("@binding:Logic/lpo.ml:604:4:LPO_CONGRUENCE:0", {miz|parameter f be num;
parameter largs rargs be (term)list;
!s t.
    s << t
    ==> Fn f (APPEND largs (CONS s rargs)) <<
        Fn f (APPEND largs (CONS t rargs)) [1]
proof
  let s t be term;
  assume s << t [2];
  !u.
      MEM u (APPEND largs (CONS s rargs))
      ==> u << Fn f (APPEND largs (CONS t rargs)) [3]
  proof
    let u be term;
    MEM u (APPEND largs (CONS s rargs))
    ==> u << Fn f (APPEND largs (CONS t rargs)) [4]
    proof
      assume MEM u (APPEND largs (CONS s rargs)) [5];
      u = s ==> u << Fn f (APPEND largs (CONS t rargs)) [6]
      proof
        assume u = s [7];
        Fn f (APPEND largs (CONS t rargs)) =
        Fn f (APPEND largs (CONS t rargs)) /\
        MEM t (APPEND largs (CONS t rargs)) /\
        t subterm t [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MEM; SUBTERM_REFL; MEM_APPEND]),2,5,7;
        ?f' args u.
            Fn f (APPEND largs (CONS t rargs)) = Fn f' args /\
            MEM u args /\
            t subterm u [9] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "f:num";
  parse_term "APPEND largs (CONS (t:term) rargs)";
  parse_term "t:term"]),2,5,7,8;
        t psubterm Fn f (APPEND largs (CONS t rargs)) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [PSUBTERM_CASES]),2,5,7,9;
        t << Fn f (APPEND largs (CONS t rargs)) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LPO_PSUBTERM),2,5,7,10;
        u << t /\ t << Fn f (APPEND largs (CONS t rargs)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,5,7,11;
        ?t'. u << t' /\ t' << Fn f (APPEND largs (CONS t rargs)) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "t:term")),2,5,7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LPO_TRANS),2,5,7,13;
      ~(u = s) ==> u << Fn f (APPEND largs (CONS t rargs)) [14]
      proof
        assume ~(u = s) [15];
        MEM u (APPEND largs (CONS t rargs)) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [MEM; MEM_APPEND]),2,5,15;
        Fn f (APPEND largs (CONS t rargs)) =
        Fn f (APPEND largs (CONS t rargs)) /\
        MEM u (APPEND largs (CONS t rargs)) /\
        u subterm u [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBTERM_REFL]),2,5,15,16;
        ?f' args u'.
            Fn f (APPEND largs (CONS t rargs)) = Fn f' args /\
            MEM u' args /\
            u subterm u' [18] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "f:num";
  parse_term "APPEND largs (CONS (t:term) rargs)";
  parse_term "u:term"]),2,5,15,17;
        u psubterm Fn f (APPEND largs (CONS t rargs)) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [PSUBTERM_CASES]),2,5,15,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LPO_PSUBTERM),2,5,15,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "u:term = s")),2,5,6,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),2,4;
  !x.
      MEM x (APPEND largs (CONS s rargs))
      ==> x << Fn f (APPEND largs (CONS t rargs)) [20]
    by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "u:term")),2,3;
  ALL (\ti. ti << Fn f (APPEND largs (CONS t rargs)))
  (APPEND largs (CONS s rargs)) [21]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM ALL_MEM]),2,20;
  LEX (<<) (APPEND [] (CONS s rargs)) (APPEND [] (CONS t rargs)) [22]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LEX; APPEND]),2;
  !h t'.
      LEX (<<) (APPEND t' (CONS s rargs)) (APPEND t' (CONS t rargs))
      ==> LEX (<<) (APPEND (CONS h t') (CONS s rargs))
          (APPEND (CONS h t') (CONS t rargs)) [23]
  proof
    let h be term;
    let t' be (term)list;
    assume LEX (<<) (APPEND t' (CONS s rargs))
           (APPEND t' (CONS t rargs)) [24];
    h << h
    ==> LENGTH (APPEND t' (CONS s rargs)) = LENGTH (APPEND t' (CONS t rargs)) [25]
    proof
      assume h << h [26];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LENGTH; LENGTH_APPEND]),2,24,26;
    if h << h
     then LENGTH (APPEND t' (CONS s rargs)) = LENGTH (APPEND t' (CONS t rargs))
     else T [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (COND_CASES_TAC),2,24,25;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LEX; APPEND]),2,24,27;
  !largs.
      LEX (<<) (APPEND largs (CONS s rargs))
      (APPEND largs (CONS t rargs)) [28]
    by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),2,22,23;
  LEX (<<) (APPEND largs (CONS s rargs)) (APPEND largs (CONS t rargs)) [29]
    by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "largs:term list"), (parse_term "largs:term list"))),2,28;
  ALL (\ti. ti << Fn f (APPEND largs (CONS t rargs)))
  (APPEND largs (CONS s rargs)) /\
  LEX (<<) (APPEND largs (CONS s rargs)) (APPEND largs (CONS t rargs)) [30]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,21,29;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (last (CONJUNCTS lpo_RULES))),2,30;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO is irreflexive.                                                       *)
(* ------------------------------------------------------------------------- *)

let LPO_REFL = Miz3_inline.prove
 (`!t. ~(t << t)`,
  ("@binding:Logic/lpo.ml:631:4:LPO_REFL:0", {miz|forall t. ~(t << t)
proof
  (forall v. ~(V v << V v)) /\
  (forall s l. ALL (\t. ~(t << t)) l ==> ~(Fn s l << Fn s l)) [sufficient]
  proof
    thus forall v. ~(V v << V v)
    proof
      let v be num;
    qed by (ONCE_REWRITE_TAC [LPO_CASES] THEN REWRITE_TAC []);
    thus forall s l. ALL (\t. ~(t << t)) l ==> ~(Fn s l << Fn s l)
    proof
      let s be num;
      let l be (term)list;
      (forall x. MEM x l ==> ~(x << x))
      ==> ~(exists gi. MEM gi l /\ (Fn s l << gi \/ Fn s l = gi)) [sufficient5] by ASM_MESON_TAC
        [LPO_PSUBTERM;
        LPO_TRANS;
        PSUBTERM_CASES;
        SUBTERM_REFL;
        DESCENDANT_SMALLER;
        LT_REFL];
      (forall x. MEM x l ==> ~(x << x))
      ==> ~((exists gi. MEM gi l /\ (Fn s l << gi \/ Fn s l = gi)) \/
            (forall fi. MEM fi l ==> fi << Fn s l) /\ LEX (<<) l l) [sufficient4] by ASM_SIMP_TAC [LEX_REFL], sufficient5;
      ALL (\t. ~(t << t)) l
      ==> ~((exists gi. MEM gi l /\ (Fn s l << gi \/ Fn s l = gi)) \/
            (forall fi. MEM fi l ==> fi << Fn s l) /\
            ((s < s \/ LENGTH l < LENGTH l) \/ LEX (<<) l l)) [sufficient3] by REWRITE_TAC [GSYM ALL_MEM; LT_REFL], sufficient4;
      ALL (\t. ~(t << t)) l
      ==> ~((exists gi. MEM gi l /\ (Fn s l << gi \/ Fn s l = gi)) \/
            (forall fi. MEM fi l ==> fi << Fn s l) /\
            ((s < s \/ s = s /\ LENGTH l < LENGTH l) \/
             s = s /\ LEX (<<) l l)) [sufficient2] by REWRITE_TAC [], sufficient3;
    qed by ONCE_REWRITE_TAC [LPO_CASES], sufficient2;
  end;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO is wellfounded over a finite signature.                               *)
(* ------------------------------------------------------------------------- *)

let LPO_WF = Miz3_inline.prove
 (`!A. FINITE(A)
       ==> WF(\s t. functions_term(s) SUBSET A /\
                    functions_term(t) SUBSET A /\
                    s << t)`,
  ("@binding:Logic/lpo.ml:644:4:LPO_WF:0", {miz|!A.
    FINITE A
    ==> WF
        (\s t.
             functions_term s SUBSET A /\
             functions_term t SUBSET A /\
             s << t) [1]
proof
  let A be num#num->bool;
  FINITE A
  ==> WF
      (\s t.
           functions_term s SUBSET A /\
           functions_term t SUBSET A /\
           s << t) [2]
  proof
    assume FINITE A [3];
    !t.
    (!n s.
    NONWF
    (\s t.
        functions_term s SUBSET A /\
        functions_term t SUBSET A /\
        s << t)
    s /\
    functions_term s SUBSET A /\
    functions_term (t n) SUBSET A /\
    s << t n
    ==> termsize (t (SUC n)) <= termsize s)
    ==> (!s.
       NONWF
       (\s t.
            functions_term s SUBSET A /\
            functions_term t SUBSET A /\
            s << t)
       s
       ==> termsize (t 0) <= termsize s)
    ==> (!n.
       functions_term (t (SUC n)) SUBSET A /\
       functions_term (t n) SUBSET A /\
       t (SUC n) << t n)
    ==> F [4]
    proof
      let t be num->term;
      assume !n s.
                 NONWF
                 (\s t.
                      functions_term s SUBSET A /\
                      functions_term t SUBSET A /\
                      s << t)
                 s /\
                 functions_term s SUBSET A /\
                 functions_term (t n) SUBSET A /\
                 s << t n
                 ==> termsize (t (SUC n)) <= termsize s [5];
      assume !s.
                 NONWF
                 (\s t.
                      functions_term s SUBSET A /\
                      functions_term t SUBSET A /\
                      s << t)
                 s
                 ==> termsize (t 0) <= termsize s [6];
      (!n. t (SUC n) << t n)
      ==> (!n. functions_term (t n) SUBSET A)
      ==> F [7]
      proof
        assume !n. t (SUC n) << t n [8];
        assume !n. functions_term (t n) SUBSET A [9];
        !n.
            ?f args.
                t n = Fn f args /\
                ALL
                (\t.
                     ~NONWF
                      (\s t.
                           functions_term s SUBSET A /\
                           functions_term t SUBSET A /\
                           s << t)
                      t)
                args [10]
        proof
          let n be num;
          (?v. t n = V v)
          ==> (?f args.
                   t n = Fn f args /\
                   ALL
                   (\t.
                        ~NONWF
                         (\s t.
                              functions_term s SUBSET A /\
                              functions_term t SUBSET A /\
                              s << t)
                         t)
                   args) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LPO_CASES]),3,6,5,9,8;
          !f.
              (?l. t n = Fn f l)
              ==> (?args.
                       t n = Fn f args /\
                       ALL
                       (\t.
                            ~NONWF
                             (\s t.
                                  functions_term s SUBSET A /\
                                  functions_term t SUBSET A /\
                                  s << t)
                             t)
                       args) [12]
          proof
            let f be num;
            !args.
                t n = Fn f args
                ==> t n = Fn f args /\
                    ALL
                    (\t.
                         ~NONWF
                          (\s t.
                               functions_term s SUBSET A /\
                               functions_term t SUBSET A /\
                               s << t)
                          t)
                    args [13]
            proof
              let args be (term)list;
              t n = Fn f args
              ==> t n = Fn f args /\
                  ALL
                  (\t.
                       ~NONWF
                        (\s t.
                             functions_term s SUBSET A /\
                             functions_term t SUBSET A /\
                             s << t)
                        t)
                  args [14]
              proof
                assume t n = Fn f args [15];
                !u.
                    MEM u args
                    ==> ~NONWF
                         (\s t.
                              functions_term s SUBSET A /\
                              functions_term t SUBSET A /\
                              s << t)
                         u [16]
                proof
                  let u be term;
                  MEM u args
                  ==> ~NONWF
                       (\s t.
                            functions_term s SUBSET A /\
                            functions_term t SUBSET A /\
                            s << t)
                       u [17]
                  proof
                    assume MEM u args [18];
                    NONWF
                    (\s t.
                         functions_term s SUBSET A /\
                         functions_term t SUBSET A /\
                         s << t)
                    u
                    ==> F [19]
                    proof
                      assume NONWF
                             (\s t.
                                  functions_term s SUBSET A /\
                                  functions_term t SUBSET A /\
                                  s << t)
                             u [20];
                      n = 0 ==> F [21]
                      proof
                        assume n = 0 [22];
                        NONWF
                        (\s t.
                             functions_term s SUBSET A /\
                             functions_term t SUBSET A /\
                             s << t)
                        u
                        ==> MEM u args
                        ==> t 0 = Fn f args
                        ==> ~(termsize (t 0) <= termsize u) [23]
                        proof
                          assume NONWF
                                 (\s t.
                                      functions_term s SUBSET A /\
                                      functions_term t SUBSET A /\
                                      s << t)
                                 u [24];
                          assume MEM u args [25];
                          assume t 0 = Fn f args [26];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [NOT_LE; DESCENDANT_SMALLER]),3,5,9,8,26,25,24;
                        ~(termsize (t 0) <= termsize u) [27]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "n = 0") SUBST_ALL_TAC),3,5,9,8,15,18,20,22,23;
                        (NONWF
                         (\s t.
                              functions_term s SUBSET A /\
                              functions_term t SUBSET A /\
                              s << t)
                         u
                         ==> termsize (t 0) <= termsize u)
                        ==> F [28]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,9,8,15,18,20,22,27;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "u:term")))),3,6,5,9,8,15,18,20,22,28;
                      ~(n = 0) ==> F [29]
                      proof
                        assume ~(n = 0) [30];
                        (!x.
                             x = f,LENGTH args \/
                             (?x'.
                                  x IN x' /\
                                  (?x.
                                       MEM x args /\
                                       x' = functions_term x))
                             ==> x IN A)
                        ==> (!x. x IN functions_term u ==> x IN A) [31]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,6,8,15,18,20,30;
                        functions_term (t n) SUBSET A
                        ==> functions_term u SUBSET A [32]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [functions_term; SUBSET; IN_LIST_UNION; IN_INSERT; MEM_MAP; GSYM EX_MEM]),3,6,8,15,18,20,30,31;
                        functions_term u SUBSET A [33] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "!n:num. functions_term (t n) SUBSET A")
  ((o) MP_TAC (SPEC (parse_term "n:num")))),3,6,9,8,15,18,20,30,32;
                        Fn f args = Fn f args /\
                        MEM u args /\
                        u subterm u [34]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SUBTERM_REFL]),3,6,9,8,15,18,20,30;
                        ?f' args' u'.
                            Fn f args = Fn f' args' /\
                            MEM u' args' /\
                            u subterm u' [35]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "f:num"; parse_term "args:term list"; parse_term "u:term"]),3,6,9,8,15,18,20,30,34;
                        u psubterm Fn f args [36]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [PSUBTERM_CASES]),3,6,9,8,15,18,20,30,35;
                        u << Fn f args [37]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LPO_PSUBTERM),3,6,9,8,15,18,20,30,36;
                        u << t n [38]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,9,8,15,18,20,30,37;
                        t (SUC (n - 1)) << t (n - 1) [39]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,9,8,15,18,20,30;
                        t n << t (n - 1) [40]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV)
       [MATCH_MP (ARITH_RULE (parse_term "~(n = 0) ==> (n = SUC(n - 1))")) th])),3,6,9,8,15,18,20,30,39;
                        u << t n /\ t n << t (n - 1) [41]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,6,9,8,15,18,20,30,38,40;
                        ?t'. u << t' /\ t' << t (n - 1) [42]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(t:num->term)(n)")),3,6,9,8,15,18,20,30,41;
                        u << t (n - 1) [43]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LPO_TRANS),3,6,9,8,15,18,20,30,42;
                        termsize u < termsize (Fn f args) [44]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DESCENDANT_SMALLER),3,6,9,8,15,18,20,30,18;
                        functions_term u SUBSET A /\
                        u << t (n - 1) /\
                        termsize u < termsize (Fn f args) [45]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),3,6,9,8,15,18,20,30,33,43,44;
                        ~(functions_term u SUBSET A /\ u << t (n - 1)
                          ==> termsize (Fn f args) <= termsize u) [46]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP; GSYM CONJ_ASSOC; NOT_LE]),3,6,9,8,15,18,20,30,45;
                        (NONWF
                         (\s t.
                              functions_term s SUBSET A /\
                              functions_term t SUBSET A /\
                              s << t)
                         u /\
                         functions_term u SUBSET A /\
                         functions_term (t (n - 1)) SUBSET A /\
                         u << t (n - 1)
                         ==> termsize (t (SUC (n - 1))) <= termsize u)
                        ==> F [47]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n = 0) ==> (SUC(n - 1) = n)")]),3,6,9,8,15,18,20,30,46;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "n - 1"; parse_term "u:term"]))),3,6,5,9,8,15,18,20,30,47;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,6,5,9,8,15,18,20,21,29;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,6,5,9,8,15,18,19;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,6,5,9,8,15,17;
                !x.
                    MEM x args
                    ==> ~NONWF
                         (\s t.
                              functions_term s SUBSET A /\
                              functions_term t SUBSET A /\
                              s << t)
                         x [48]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:term")),3,6,5,9,8,15,16;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM ALL_MEM]),3,6,5,9,8,15,48;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),3,6,5,9,8,14;
            !l.
                t n = Fn f l
                ==> t n = Fn f l /\
                    ALL
                    (\t.
                         ~NONWF
                          (\s t.
                               functions_term s SUBSET A /\
                               functions_term t SUBSET A /\
                               s << t)
                          t)
                    l [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "args:term list")),3,6,5,9,8,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,6,5,9,8,49;
          !s.
              (?l. t n = Fn s l)
              ==> (?args.
                       t n = Fn s args /\
                       ALL
                       (\t.
                            ~NONWF
                             (\s t.
                                  functions_term s SUBSET A /\
                                  functions_term t SUBSET A /\
                                  s << t)
                             t)
                       args) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "f:num")),3,6,5,9,8,12;
          (?s l. t n = Fn s l)
          ==> (?f args.
                   t n = Fn f args /\
                   ALL
                   (\t.
                        ~NONWF
                         (\s t.
                              functions_term s SUBSET A /\
                              functions_term t SUBSET A /\
                              s << t)
                         t)
                   args) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,6,5,9,8,50;
          (?v. t n = V v) \/ (?s l. t n = Fn s l)
          ==> (?f args.
                   t n = Fn f args /\
                   ALL
                   (\t.
                        ~NONWF
                         (\s t.
                              functions_term s SUBSET A /\
                              functions_term t SUBSET A /\
                              s << t)
                         t)
                   args) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),3,6,5,9,8,11,51;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "(t:num->term) n") term_CASES)),3,6,5,9,8,52;
        !fn args.
            (!n x.
                 MEM x (args n)
                 ==> ~NONWF
                      (\s t.
                           functions_term s SUBSET A /\
                           functions_term t SUBSET A /\
                           s << t)
                      x)
            ==> (!n. t n = Fn (fn n) (args n))
            ==> F [53]
        proof
          let fn be num->num;
          let args be num->(term)list;
          assume !n x.
                     MEM x (args n)
                     ==> ~NONWF
                          (\s t.
                               functions_term s SUBSET A /\
                               functions_term t SUBSET A /\
                               s << t)
                          x [54];
          assume !n. t n = Fn (fn n) (args n) [55];
          !n. fn n,LENGTH (args n) IN A [56]
          proof
            let n be num;
            fn n,LENGTH (args n) IN functions_term (t n) [57]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [functions_term; IN_INSERT]),3,6,5,8,55,54;
            (!x. x IN functions_term (t n) ==> x IN A)
            ==> fn n,LENGTH (args n) IN A [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),3,6,5,8,55,54,57;
            (!n. functions_term (t n) SUBSET A)
            ==> fn n,LENGTH (args n) IN A [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (REWRITE_RULE [SUBSET])) (SPEC (parse_term "n:num")))),3,6,5,8,55,54,58;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!n:num. functions_term (t n) SUBSET A")),3,6,5,9,8,55,54,59;
          FINITE A /\ (!n. fn n,LENGTH (args n) IN A) [60]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,9,8,55,54,56;
          ?s. FINITE s /\ (!n. fn n,LENGTH (args n) IN s) [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A:num#num->bool")),3,6,5,9,8,55,54,60;
          ?far s. subseq s /\ (!n. fn (s n),LENGTH (args (s n)) = far) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SEQUENCE_PARTITION_LEMMA),3,6,5,9,8,55,54,61;
          !ar f k.
              (!n. LENGTH (args (k n)) = ar)
              ==> (!n. fn (k n) = f)
              ==> subseq k
              ==> F [63]
          proof
            let ar f be num;
            let k be num->num;
            assume !n. LENGTH (args (k n)) = ar [64];
            assume !n. fn (k n) = f [65];
            assume subseq k [66];
            !n d. t (n + d) << t n \/ t (n + d) = t n [67]
            proof
              let n be num;
              t (n + 0) << t n \/ t (n + 0) = t n [68]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ADD_CLAUSES]),3,6,5,9,8,55,54,66,65,64;
              !d.
                  t (n + d) << t n \/ t (n + d) = t n
                  ==> t (n + SUC d) << t n \/ t (n + SUC d) = t n [69]
              proof
                let d be num;
                assume t (n + d) << t n \/ t (n + d) = t n [70];
                t (SUC (n + d)) << t n \/ t (SUC (n + d)) = t n [71]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LPO_TRANS]),3,6,5,9,8,55,54,66,65,64,70;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),3,6,5,9,8,55,54,66,65,64,70,71;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),3,6,5,9,8,55,54,66,65,64,68,69;
            !m n. m <= n ==> t n << t m \/ t n = t m [72] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!n d. t(n + d) << t(n) \\/ (t(n + d) = t(n))")
  (fun th -> MESON_TAC [th; LE_EXISTS])),3,6,5,9,8,55,54,66,65,64,67;
            (!m n. m <= n ==> t n << t m \/ t n = t m) ==> F [73]
            proof
              assume !m n. m <= n ==> t n << t m \/ t n = t m [74];
              !m n. SUC m <= n ==> t n << t m [75]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LPO_TRANS]),3,6,5,9,8,55,54,66,65,64,74;
              !m n. m < n ==> t n << t m [76]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM LE_SUC_LT]),3,6,5,9,8,55,54,66,65,64,74,75;
              (!n. k n < k (SUC n))
              ==> (!n. k n < k (SUC n) ==> t (k (SUC n)) << t (k n))
              ==> F [77]
              proof
                assume !n. k n < k (SUC n) [78];
                !n a. MEM a (args n) ==> functions_term a SUBSET A [79]
                proof
                  let n be num;
                  let a be term;
                  (!x.
                       x = fn n,LENGTH (args n) \/
                       (?x'.
                            x IN x' /\
                            (?x.
                                 MEM x (args n) /\
                                 x' = functions_term x))
                       ==> x IN A)
                  ==> MEM a (args n)
                  ==> (!x. x IN functions_term a ==> x IN A) [80]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,6,5,8,55,54,66,65,64,74,78;
                  functions_term (t n) SUBSET A
                  ==> MEM a (args n)
                  ==> functions_term a SUBSET A [81]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [functions_term; SUBSET; IN_LIST_UNION; IN_INSERT; MEM_MAP; GSYM EX_MEM]),3,6,5,8,55,54,66,65,64,74,78,80;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "!n:num. functions_term (t n) SUBSET A")
  ((o) MP_TAC (SPEC (parse_term "n:num")))),3,6,5,9,8,55,54,66,65,64,74,78,81;
                !a n. MEM a (args n) ==> functions_term a SUBSET A [82]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),3,6,5,9,8,55,54,66,65,64,74,78,79;
                (!a n. MEM a (args n) ==> functions_term a SUBSET A)
                ==> ~(!n.
                          (?gi.
                               MEM gi (args (k n)) /\
                               (Fn f (args (k (SUC n))) << gi \/
                                Fn f (args (k (SUC n))) = gi)) \/
                          (!fi.
                               MEM fi (args (k (SUC n)))
                               ==> fi << Fn f (args (k n))) /\
                          (LENGTH (args (k (SUC n))) <
                           LENGTH (args (k n)) \/
                           LEX (<<) (args (k (SUC n))) (args (k n)))) [83]
                proof
                  assume !a n.
                             MEM a (args n)
                             ==> functions_term a SUBSET A [84];
                  !n a.
                      ~(MEM a (args (k n)) /\
                        (Fn f (args (k (SUC n))) << a \/
                         Fn f (args (k (SUC n))) = a)) [85]
                  proof
                    let n be num;
                    let a be term;
                    MEM a (args (k n))
                    ==> ~(Fn f (args (k (SUC n))) << a) /\
                        ~(Fn f (args (k (SUC n))) = a) [86]
                    proof
                      assume MEM a (args (k n)) [87];
                      Fn f (args (k (SUC n))) << a \/
                      Fn f (args (k (SUC n))) = a
                      ==> (?s.
                               s 0 = a /\
                               (!n.
                                    functions_term (s (SUC n)) SUBSET A /\
                                    functions_term (s n) SUBSET A /\
                                    s (SUC n) << s n)) [88]
                      proof
                        assume Fn f (args (k (SUC n))) << a \/
                               Fn f (args (k (SUC n))) = a [89];
                        !m.
                            functions_term (t (k (SUC n) + SUC m)) SUBSET
                            A /\
                            functions_term
                            (if m = 0 then a else t (k (SUC n) + m)) SUBSET
                            A /\
                            t (k (SUC n) + SUC m) <<
                            (if m = 0 then a else t (k (SUC n) + m)) [90]
                        proof
                          let m be num;
                          m = 0
                          ==> functions_term (t (k (SUC n) + SUC m)) SUBSET
                              A /\
                              functions_term a SUBSET A /\
                              t (k (SUC n) + SUC m) << a [91]
                          proof
                            assume m = 0 [92];
                            functions_term (t (k (SUC n) + SUC m)) SUBSET
                            A [93]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,6,5,9,8,55,54,66,65,64,74,78,84,87,89,92;
                            functions_term a SUBSET A [94]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,6,5,9,8,55,54,66,65,64,74,78,84,87,89,92;
                            Fn f (args (k (SUC n))) << a \/
                            Fn f (args (k (SUC n))) = a
                            ==> Fn (fn (SUC (k (SUC n) + 0)))
                                (args (SUC (k (SUC n) + 0))) <<
                                Fn (fn (k (SUC n) + 0))
                                (args (k (SUC n) + 0))
                            ==> Fn (fn (k (SUC n) + 0))
                                (args (k (SUC n) + 0)) <<
                                Fn f (args (k (SUC n))) \/
                                Fn (fn (k (SUC n) + 0))
                                (args (k (SUC n) + 0)) =
                                Fn f (args (k (SUC n)))
                            ==> Fn (fn (SUC (k (SUC n) + 0)))
                                (args (SUC (k (SUC n) + 0))) <<
                                a [95]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [LPO_TRANS]),3,6,5,9,55,54,66,65,64,74,78,84,87,92;
                            Fn f (args (k (SUC n))) << a \/
                            Fn f (args (k (SUC n))) = a
                            ==> t (SUC (k (SUC n) + m)) <<
                                t (k (SUC n) + m)
                            ==> t (k (SUC n) + m) << t (k (SUC n)) \/
                                t (k (SUC n) + m) = t (k (SUC n))
                            ==> t (SUC (k (SUC n) + m)) << a [96]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,9,55,54,66,65,64,74,78,84,87,92,95;
                            t (SUC (k (SUC n) + m)) <<
                            t (k (SUC n) + m)
                            ==> t (k (SUC n) + m) << t (k (SUC n)) \/
                                t (k (SUC n) + m) = t (k (SUC n))
                            ==> t (SUC (k (SUC n) + m)) << a [97]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_disj concl)))),3,6,5,9,55,54,66,65,64,74,78,84,87,89,92,96;
                            t (SUC (k (SUC n) + m)) <<
                            t (k (SUC n) + m)
                            ==> t (k (SUC n) + m) << t (k (SUC n)) \/
                                t (k (SUC n) + m) = t (k (SUC n))
                            ==> t (k (SUC n) + SUC m) << a [98]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),3,6,5,9,55,54,66,65,64,74,78,84,87,89,92,97;
                            (!n. t (SUC n) << t n)
                            ==> t (k (SUC n) + m) << t (k (SUC n)) \/
                                t (k (SUC n) + m) = t (k (SUC n))
                            ==> t (k (SUC n) + SUC m) << a [99]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "k(SUC n) + m")))),3,6,5,9,55,54,66,65,64,74,78,84,87,89,92,98;
                            t (k (SUC n) + m) << t (k (SUC n)) \/
                            t (k (SUC n) + m) = t (k (SUC n))
                            ==> t (k (SUC n) + SUC m) << a [100]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!n:num. t(SUC n) << t n")),3,6,5,9,8,55,54,66,65,64,74,78,84,87,89,92,99;
                            (k (SUC n) <= k (SUC n) + m
                             ==> t (k (SUC n) + m) << t (k (SUC n)) \/
                                 t (k (SUC n) + m) = t (k (SUC n)))
                            ==> t (k (SUC n) + SUC m) << a [101]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_ADD]),3,6,5,9,8,55,54,66,65,64,74,78,84,87,89,92,100;
                            t (k (SUC n) + SUC m) << a [102]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (SPECL [parse_term "k(SUC n):num"; parse_term "k(SUC n) + m"]))),3,6,5,9,8,55,54,66,65,64,74,78,84,87,89,92,101;
                            functions_term a SUBSET A /\
                            t (k (SUC n) + SUC m) << a [103]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,6,5,9,8,55,54,66,65,64,74,78,84,87,89,92,94,102;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,6,5,9,8,55,54,66,65,64,74,78,84,87,89,92,93,103;
                          ~(m = 0)
                          ==> functions_term (t (k (SUC n) + SUC m)) SUBSET
                              A /\
                              functions_term (t (k (SUC n) + m)) SUBSET
                              A /\
                              t (k (SUC n) + SUC m) <<
                              t (k (SUC n) + m) [104]
                          proof
                            assume ~(m = 0) [105];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ADD_CLAUSES]),3,6,5,9,8,55,54,66,65,64,74,78,84,87,89,105;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,6,5,9,8,55,54,66,65,64,74,78,84,87,89,91,104;
                        !n'.
                            functions_term (t (k (SUC n) + SUC n')) SUBSET
                            A /\
                            functions_term
                            (if n' = 0 then a else t (k (SUC n) + n')) SUBSET
                            A /\
                            t (k (SUC n) + SUC n') <<
                            (if n' = 0 then a else t (k (SUC n) + n')) [106]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num")),3,6,5,9,8,55,54,66,65,64,74,78,84,87,89,90;
                        (\r. if r = 0 then a else t (k (SUC n) + r)) 0 =
                        a /\
                        (!n'.
                             functions_term
                             ((\r.
                                   if r = 0
                                   then a
                                   else t (k (SUC n) + r))
                             (SUC n')) SUBSET
                             A /\
                             functions_term
                             ((\r.
                                   if r = 0
                                   then a
                                   else t (k (SUC n) + r))
                             n') SUBSET
                             A /\
                             (\r.
                                  if r = 0
                                  then a
                                  else t (k (SUC n) + r))
                             (SUC n') <<
                             (\r.
                                  if r = 0
                                  then a
                                  else t (k (SUC n) + r))
                             n') [107]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_SUC])),3,6,5,9,8,55,54,66,65,64,74,78,84,87,89,106;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\r:num. if r = 0 then a:term else t(k(SUC n) + r)")),3,6,5,9,8,55,54,66,65,64,74,78,84,87,89,107;
                      ~(?s.
                            s 0 = a /\
                            (!n.
                                 (\s t.
                                      functions_term s SUBSET A /\
                                      functions_term t SUBSET A /\
                                      s << t)
                                 (s (SUC n))
                                 (s n)))
                      ==> ~(Fn f (args (k (SUC n))) << a) /\
                          ~(Fn f (args (k (SUC n))) = a) [108]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NONWF; TAUT (parse_term "~p ==> ~q /\\ ~r <=> q \\/ r ==> p")])),3,6,5,9,8,55,54,66,65,64,74,78,84,87,88;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [NONWF]))
     (C MATCH_MP (ASSUME (parse_term "MEM (a:term) (args((k:num->num) n))"))))),3,6,5,9,8,55,54,66,65,64,74,78,84,87,108;
                    ~MEM a (args (k n)) \/
                    ~(Fn f (args (k (SUC n))) << a) /\
                    ~(Fn f (args (k (SUC n))) = a) [109]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(a ==> b) ==> ~a \\/ b"))),3,6,5,9,8,55,54,66,65,64,74,78,84,86;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DE_MORGAN_THM]),3,6,5,9,8,55,54,66,65,64,74,78,84,109;
                  (!n.
                       LENGTH (args (k (SUC n))) < LENGTH (args (k n)) \/
                       LEX (<<) (args (k (SUC n))) (args (k n)))
                  ==> (!n fi.
                           MEM fi (args (k (SUC n)))
                           ==> fi << Fn f (args (k n)))
                  ==> F [110]
                  proof
                    assume !n.
                               LENGTH (args (k (SUC n))) <
                               LENGTH (args (k n)) \/
                               LEX (<<) (args (k (SUC n))) (args (k n)) [111];
                    assume !n fi.
                               MEM fi (args (k (SUC n)))
                               ==> fi << Fn f (args (k n)) [112];
                    !n.
                        LEX
                        (\s t.
                             functions_term s SUBSET A /\
                             functions_term t SUBSET A /\
                             s << t)
                        (args (k (SUC n)))
                        (args (k n)) [113]
                    proof
                      let n be num;
                      LEX (<<) (args (k (SUC n))) (args (k n)) [114]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_REFL]),3,6,5,9,8,55,54,66,65,64,74,78,84,112,111;
                      LEX (<<) (args (k (SUC n))) (args (k n)) /\
                      (!a.
                           MEM a (args (k (SUC n)))
                           ==> functions_term a SUBSET A) /\
                      (!a.
                           MEM a (args (k n))
                           ==> functions_term a SUBSET A) [115]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,9,8,55,54,66,65,64,74,78,84,112,111,114;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LEX_RESTRICT),3,6,5,9,8,55,54,66,65,64,74,78,84,112,111,115;
                    ~((!n a.
                           MEM a ((\n. args (k n)) n)
                           ==> ~NONWF
                                (\s t.
                                     functions_term s SUBSET A /\
                                     functions_term t SUBSET A /\
                                     s << t)
                                a) /\
                      (!n.
                           LEX
                           (\s t.
                                functions_term s SUBSET A /\
                                functions_term t SUBSET A /\
                                s << t)
                           ((\n. args (k n)) (SUC n))
                           ((\n. args (k n)) n)))
                    ==> F [116]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),3,6,5,9,8,55,54,66,65,64,74,78,84,112,111,113;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term
        "(\\s t.\n                     functions_term s SUBSET A /\\\n                     functions_term t SUBSET A /\\\n                     s << t)";
     parse_term "\\n:num. (args:num->term list)(k n)"] WF_LEX_STRONG)),3,6,5,9,8,55,54,66,65,64,74,78,84,112,111,116;
                  ~((!n fi.
                         MEM fi (args (k (SUC n)))
                         ==> fi << Fn f (args (k n))) /\
                    (!n.
                         LENGTH (args (k (SUC n))) <
                         LENGTH (args (k n)) \/
                         LEX (<<) (args (k (SUC n))) (args (k n)))) [117]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,6,5,9,8,55,54,66,65,64,74,78,84,110;
                  ~(!n.
                        (!fi.
                             MEM fi (args (k (SUC n)))
                             ==> fi << Fn f (args (k n))) /\
                        (LENGTH (args (k (SUC n))) <
                         LENGTH (args (k n)) \/
                         LEX (<<) (args (k (SUC n))) (args (k n)))) [118]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),3,6,5,9,8,55,54,66,65,64,74,78,84,117;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n a. ~(MEM a (args ((k:num->num) n)) /\\\n            (Fn f (args (k (SUC n))) << a \\/ (Fn f (args (k (SUC n))) = a)))")
  (fun th -> REWRITE_TAC [th])),3,6,5,9,8,55,54,66,65,64,74,78,84,85,118;
                ~(!n.
                      (?gi.
                           MEM gi (args (k n)) /\
                           (Fn f (args (k (SUC n))) << gi \/
                            Fn f (args (k (SUC n))) = gi)) \/
                      (!fi.
                           MEM fi (args (k (SUC n)))
                           ==> fi << Fn f (args (k n))) /\
                      (LENGTH (args (k (SUC n))) < LENGTH (args (k n)) \/
                       LEX (<<) (args (k (SUC n))) (args (k n)))) [119] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!a n:num. MEM a (args n) ==> functions_term a SUBSET A")
  ASSUME_TAC),3,6,5,9,8,55,54,66,65,64,74,78,82,83;
                ~(!n.
                      (?gi.
                           MEM gi (args (k n)) /\
                           (Fn f (args (k (SUC n))) << gi \/
                            Fn f (args (k (SUC n))) = gi)) \/
                      (!fi.
                           MEM fi (args (k (SUC n)))
                           ==> fi << Fn f (args (k n))) /\
                      ((f < f \/
                        f = f /\
                        LENGTH (args (k (SUC n))) < LENGTH (args (k n))) \/
                       f = f /\
                       LEX (<<) (args (k (SUC n))) (args (k n)))) [120]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT_REFL]),3,6,5,9,8,55,54,66,65,64,74,78,119;
                ~(!n. Fn f (args (k (SUC n))) << Fn f (args (k n))) [121]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [LPO_CASES]),3,6,5,9,8,55,54,66,65,64,74,78,120;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,9,8,55,54,66,65,64,74,78,121;
              (!n. k n < k (SUC n) ==> t (k (SUC n)) << t (k n)) ==> F [122]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (GEN_REWRITE_RULE I [SUBSEQ_SUC]))),3,6,5,9,8,55,54,66,65,64,74,77;
              (!m n. m < n ==> t n << t m) ==> F [123]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (GEN (parse_term "n:num")))
     (SPECL [parse_term "(k:num->num) n"; parse_term "k(SUC n):num"]))),3,6,5,9,8,55,54,66,65,64,74,122;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. m < n ==> t(n) << t(m)") MP_TAC),3,6,5,9,8,55,54,66,65,64,74,76,123;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. m <= n ==> t(n) << t(m) \\/ (t(n) = t(m))")
  ASSUME_TAC),3,6,5,9,8,55,54,66,65,64,72,73;
          ~(?p1 p2 s.
                subseq s /\
                (!n. fn (s n) = p1) /\
                (!n. LENGTH (args (s n)) = p2)) [124]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "f:num")
     (X_CHOOSE_THEN (parse_term "ar:num")
        (X_CHOOSE_THEN (parse_term "k:num->num") STRIP_ASSUME_TAC)))),3,6,5,9,8,55,54,63;
          (?p1 p2 s.
               subseq s /\ (!n. fn (s n),LENGTH (args (s n)) = p1,p2))
          ==> F [125]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; FORALL_AND_THM]),3,6,5,9,8,55,54,124;
          (?far s.
               subseq s /\ (!n. fn (s n),LENGTH (args (s n)) = far))
          ==> F [126]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [EXISTS_PAIR_THM]),3,6,5,9,8,55,54,125;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?far:num#num s. subseq s /\\\n                    (!n:num. fn(s n),LENGTH(args(s n):term list) = far)")
  MP_TAC),3,6,5,9,8,55,54,62,126;
        ~(?f args.
              (!n. t n = Fn (f n) (args n)) /\
              (!n x.
                   MEM x (args n)
                   ==> ~NONWF
                        (\s t.
                             functions_term s SUBSET A /\
                             functions_term t SUBSET A /\
                             s << t)
                        x)) [127]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "fn:num->num")
     (X_CHOOSE_THEN (parse_term "args:num->term list") STRIP_ASSUME_TAC))),3,6,5,9,8,53;
        (!n.
             ?f args.
                 t n = Fn f args /\
                 ALL
                 (\t.
                      ~NONWF
                       (\s t.
                            functions_term s SUBSET A /\
                            functions_term t SUBSET A /\
                            s << t)
                       t)
                 args)
        ==> F [128]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SKOLEM_THM; FORALL_AND_THM; GSYM ALL_MEM]),3,6,5,9,8,127;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n:num. ?f args. (t(n) = Fn f args) /\\\n                      ALL (\\t. ~(NONWF(\\s t. functions_term(s) SUBSET A /\\\n                                             functions_term(t) SUBSET A /\\\n                                             s << t) t)) args")
  MP_TAC),3,6,5,9,8,10,128;
      ~((!n. functions_term (t (SUC n)) SUBSET A) /\
        (!n. functions_term (t n) SUBSET A) /\
        (!n. t (SUC n) << t n)) [129]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC CONJUNCT2)),3,6,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),3,6,5,129;
    ~(?t.
    (!n.
     functions_term (t (SUC n)) SUBSET A /\
     functions_term (t n) SUBSET A /\
     t (SUC n) << t n) /\
    (!s.
     NONWF
     (\s t.
          functions_term s SUBSET A /\
          functions_term t SUBSET A /\
          s << t)
     s
     ==> termsize (t 0) <= termsize s) /\
    (!n s.
     NONWF
     (\s t.
          functions_term s SUBSET A /\
          functions_term t SUBSET A /\
          s << t)
     s /\
     functions_term s SUBSET A /\
     functions_term (t n) SUBSET A /\
     s << t n
     ==> termsize (t (SUC n)) <= termsize s)) [130] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "t:num->term")
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))),3,4;
    ~(?t.
    (!n.
     (\s t.
          functions_term s SUBSET A /\
          functions_term t SUBSET A /\
          s << t)
     (t (SUC n))
     (t n)) /\
    (!s.
     NONWF
     (\s t.
          functions_term s SUBSET A /\
          functions_term t SUBSET A /\
          s << t)
     s
     ==> termsize (t 0) <= termsize s) /\
    (!n s.
     NONWF
     (\s t.
          functions_term s SUBSET A /\
          functions_term t SUBSET A /\
          s << t)
     s /\
     (\s t.
          functions_term s SUBSET A /\
          functions_term t SUBSET A /\
          s << t)
     s
     (t n)
     ==> termsize (t (SUC n)) <= termsize s)) [131]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),3,130;
    ?m.
    ~(?t.
    (!n.
         (\s t.
              functions_term s SUBSET A /\
              functions_term t SUBSET A /\
              s << t)
         (t (SUC n))
         (t n)) /\
    (!s.
         NONWF
         (\s t.
              functions_term s SUBSET A /\
              functions_term t SUBSET A /\
              s << t)
         s
         ==> m (t 0) <= m s) /\
    (!n s.
         NONWF
         (\s t.
              functions_term s SUBSET A /\
              functions_term t SUBSET A /\
              s << t)
         s /\
         (\s t.
              functions_term s SUBSET A /\
              functions_term t SUBSET A /\
              s << t)
         s
         (t n)
         ==> m (t (SUC n)) <= m s)) [132]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "termsize"))),3,131;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (GEN_ALL (snd (EQ_IMP_RULE (SPEC_ALL WF_MINIMAL_DCHAIN))))),3,132;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Converse subterm property (not really needed, in fact).                   *)
(* ------------------------------------------------------------------------- *)

let LPO_SUBTERM_NOT = Miz3_inline.prove
 (`!t s. s subterm t ==> ~(t << s)`,
  ("@binding:Logic/lpo.ml:772:4:LPO_SUBTERM_NOT:0", {miz|forall t s. s subterm t ==> ~(t << s) by MESON_TAC [LPO_SUBTERM; LPO_TRANS; LPO_REFL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Completeness on ground terms.                                             *)
(* ------------------------------------------------------------------------- *)

let LEX_TOTAL = Miz3_inline.prove
 (`!fargs gargs.
        (LENGTH fargs = LENGTH gargs) /\
        (!fi gi. MEM fi fargs /\ MEM gi gargs
                 ==> fi << gi \/ gi << fi \/ (fi = gi))
        ==> LEX(<<) fargs gargs \/ LEX(<<) gargs fargs \/ (fargs = gargs)`,
  ("@binding:Logic/lpo.ml:780:4:LEX_TOTAL:0", {miz|!fargs gargs. (LENGTH fargs = LENGTH gargs /\
(forall fi gi.
     MEM fi fargs /\ MEM gi gargs ==> fi << gi \/ gi << fi \/ fi = gi)
==> LEX (<<) fargs gargs \/ LEX (<<) gargs fargs \/ fargs = gargs)
proof
  (forall gargs. 0 = LENGTH gargs ==> LEX (<<) gargs [] \/ [] = gargs) /\
  (forall a0 a1.
       (forall gargs.
            LENGTH a1 = LENGTH gargs /\
            (forall fi gi.
                 MEM fi a1 /\ MEM gi gargs
                 ==> fi << gi \/ gi << fi \/ fi = gi)
            ==> LEX (<<) a1 gargs \/ LEX (<<) gargs a1 \/ a1 = gargs)
       ==> (forall gargs.
                SUC (LENGTH a1) = LENGTH gargs /\
                (forall fi gi.
                     (fi = a0 \/ MEM fi a1) /\ MEM gi gargs
                     ==> fi << gi \/ gi << fi \/ fi = gi)
                ==> LEX (<<) (CONS a0 a1) gargs \/
                    LEX (<<) gargs (CONS a0 a1) \/
                    CONS a0 a1 = gargs)) [sufficient2]
  proof
    thus forall gargs. 0 = LENGTH gargs ==> LEX (<<) gargs [] \/ [] = gargs by MESON_TAC [LENGTH_EQ_NIL];
    thus forall a0 a1.
        (forall gargs.
             LENGTH a1 = LENGTH gargs /\
             (forall fi gi.
                  MEM fi a1 /\ MEM gi gargs
                  ==> fi << gi \/ gi << fi \/ fi = gi)
             ==> LEX (<<) a1 gargs \/ LEX (<<) gargs a1 \/ a1 = gargs)
        ==> (forall gargs.
                 SUC (LENGTH a1) = LENGTH gargs /\
                 (forall fi gi.
                      (fi = a0 \/ MEM fi a1) /\ MEM gi gargs
                      ==> fi << gi \/ gi << fi \/ fi = gi)
                 ==> LEX (<<) (CONS a0 a1) gargs \/
                     LEX (<<) gargs (CONS a0 a1) \/
                     CONS a0 a1 = gargs)
    proof
      now [sufficient3]
        let s be term;
        let ss be (term)list;
        thus (forall gargs.
             LENGTH ss = LENGTH gargs /\
             (forall fi gi.
                  MEM fi ss /\ MEM gi gargs ==> fi << gi \/ gi << fi \/ fi = gi)
             ==> LEX (<<) ss gargs \/ LEX (<<) gargs ss \/ ss = gargs)
        ==> (forall gargs.
                 SUC (LENGTH ss) = LENGTH gargs /\
                 (forall fi gi.
                      (fi = s \/ MEM fi ss) /\ MEM gi gargs
                      ==> fi << gi \/ gi << fi \/ fi = gi)
                 ==> LEX (<<) (CONS s ss) gargs \/
                     LEX (<<) gargs (CONS s ss) \/
                     CONS s ss = gargs)
        proof
          assume forall gargs.
              LENGTH ss = LENGTH gargs /\
              (forall fi gi.
                   MEM fi ss /\ MEM gi gargs ==> fi << gi \/ gi << fi \/ fi = gi)
              ==> LEX (<<) ss gargs \/ LEX (<<) gargs ss \/ ss = gargs [hyp];
          now [sufficient6]
            let t be term;
            let ts be (term)list;
            thus (SUC (LENGTH ss) = LENGTH ts /\
             (forall fi gi.
                  (fi = s \/ MEM fi ss) /\ MEM gi ts
                  ==> fi << gi \/ gi << fi \/ fi = gi)
             ==> LEX (<<) (CONS s ss) ts \/
                 LEX (<<) ts (CONS s ss) \/
                 CONS s ss = ts)
            ==> SUC (LENGTH ss) = SUC (LENGTH ts) /\
                (forall fi gi.
                     (fi = s \/ MEM fi ss) /\ (gi = t \/ MEM gi ts)
                     ==> fi << gi \/ gi << fi \/ fi = gi)
            ==> (if s << t then LENGTH ss = LENGTH ts else s = t /\ LEX (<<) ss ts) \/
                (if t << s then LENGTH ts = LENGTH ss else t = s /\ LEX (<<) ts ss) \/
                CONS s ss = CONS t ts
            proof
              LENGTH ss = LENGTH ts /\
              (forall fi gi.
                   (fi = s \/ MEM fi ss) /\ (gi = t \/ MEM gi ts)
                   ==> fi << gi \/ gi << fi \/ fi = gi)
              ==> (if s << t then true else s = t /\ LEX (<<) ss ts) \/
                  (if t << s then true else t = s /\ LEX (<<) ts ss) \/
                  CONS s ss = CONS t ts [sufficient8]
              proof
                assume LENGTH ss = LENGTH ts /\
                (forall fi gi.
                     (fi = s \/ MEM fi ss) /\ (gi = t \/ MEM gi ts)
                     ==> fi << gi \/ gi << fi \/ fi = gi) [hyp2];
                LENGTH ss = LENGTH ts /\
                (forall fi gi.
                     MEM fi ss /\ MEM gi ts ==> fi << gi \/ gi << fi \/ fi = gi)
                ==> LEX (<<) ss ts \/ LEX (<<) ts ss \/ ss = ts [fact] by SPEC `ts:term list`, hyp;
                LENGTH ss = LENGTH ts /\
                (forall fi gi.
                     MEM fi ss /\ MEM gi ts ==> fi << gi \/ gi << fi \/ fi = gi) [first] by ASM_MESON_TAC [], hyp2;
                LEX (<<) ss ts \/ LEX (<<) ts ss \/ ss = ts
                ==> (if s << t then true else s = t /\ LEX (<<) ss ts) \/
                    (if t << s then true else t = s /\ LEX (<<) ts ss) \/
                    CONS s ss = CONS t ts [second]
                proof
                  now [sufficient10]
                    assume ~(s << t) [hyp3];
                    assume ~(t << s) [hyp4];
                    thus LEX (<<) ss ts \/ LEX (<<) ts ss \/ ss = ts
                    ==> s = t /\ LEX (<<) ss ts \/
                        t = s /\ LEX (<<) ts ss \/
                        CONS s ss = CONS t ts by ASM_MESON_TAC [], hyp2, hyp3, hyp4;
                  end;
                qed by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [])), hyp2, sufficient10;
                (LENGTH ss = LENGTH ts /\
                 (forall fi gi.
                      MEM fi ss /\ MEM gi ts ==> fi << gi \/ gi << fi \/ fi = gi)
                 ==> LEX (<<) ss ts \/ LEX (<<) ts ss \/ ss = ts)
                ==> (if s << t then true else s = t /\ LEX (<<) ss ts) \/
                    (if t << s then true else t = s /\ LEX (<<) ts ss) \/
                    CONS s ss = CONS t ts [sufficient9] by ANTS_TAC, hyp2, first, second;
              qed by MATCH_MP_TAC, sufficient9, fact;
              SUC (LENGTH ss) = SUC (LENGTH ts) /\
              (forall fi gi.
                   (fi = s \/ MEM fi ss) /\ (gi = t \/ MEM gi ts)
                   ==> fi << gi \/ gi << fi \/ fi = gi)
              ==> (if s << t then LENGTH ss = LENGTH ts else s = t /\ LEX (<<) ss ts) \/
                  (if t << s then LENGTH ts = LENGTH ss else t = s /\ LEX (<<) ts ss) \/
                  CONS s ss = CONS t ts [sufficient7] by SIMP_TAC [SUC_INJ], hyp, sufficient8;
            qed by DISCH_THEN (K ALL_TAC), hyp, sufficient7;
          end;
          forall a0 a1.
              (SUC (LENGTH ss) = LENGTH a1 /\
               (forall fi gi.
                    (fi = s \/ MEM fi ss) /\ MEM gi a1
                    ==> fi << gi \/ gi << fi \/ fi = gi)
               ==> LEX (<<) (CONS s ss) a1 \/
                   LEX (<<) a1 (CONS s ss) \/
                   CONS s ss = a1)
              ==> SUC (LENGTH ss) = SUC (LENGTH a1) /\
                  (forall fi gi.
                       (fi = s \/ MEM fi ss) /\ (gi = a0 \/ MEM gi a1)
                       ==> fi << gi \/ gi << fi \/ fi = gi)
              ==> (if s << a0
                   then LENGTH ss = LENGTH a1
                   else s = a0 /\ LEX (<<) ss a1) \/
                  (if a0 << s
                   then LENGTH a1 = LENGTH ss
                   else a0 = s /\ LEX (<<) a1 ss) \/
                  CONS s ss = CONS a0 a1 [sufficient5] by MAP_EVERY X_GEN_TAC [`t:term`; `ts:term list`], hyp, sufficient6;
          (SUC (LENGTH ss) = LENGTH ([] :(term)list) /\
           (forall fi gi.
                (fi = s \/ MEM fi ss) /\ MEM gi ([] :(term)list)
                ==> fi << gi \/ gi << fi \/ fi = gi)
           ==> LEX (<<) (CONS s ss) ([] :(term)list) \/
               LEX (<<) ([] :(term)list) (CONS s ss) \/
               CONS s ss = ([] :(term)list)) /\
          (forall a0 a1.
               (SUC (LENGTH ss) = LENGTH a1 /\
                (forall fi gi.
                     (fi = s \/ MEM fi ss) /\ MEM gi a1
                     ==> fi << gi \/ gi << fi \/ fi = gi)
                ==> LEX (<<) (CONS s ss) a1 \/
                    LEX (<<) a1 (CONS s ss) \/
                    CONS s ss = a1)
               ==> SUC (LENGTH ss) = LENGTH (CONS a0 a1) /\
                   (forall fi gi.
                        (fi = s \/ MEM fi ss) /\ MEM gi (CONS a0 a1)
                        ==> fi << gi \/ gi << fi \/ fi = gi)
               ==> LEX (<<) (CONS s ss) (CONS a0 a1) \/
                   LEX (<<) (CONS a0 a1) (CONS s ss) \/
                   CONS s ss = CONS a0 a1) [sufficient4] by REWRITE_TAC [LEX; MEM; LENGTH; NOT_SUC], sufficient5;
        qed by MATCH_MP_TAC list_INDUCT, sufficient4;
      end;
    qed by MAP_EVERY X_GEN_TAC [`s:term`; `ss:term list`], sufficient3;
  end;
  (forall gargs.
       LENGTH ([] :(term)list) = LENGTH gargs /\
       (forall fi gi.
            MEM fi ([] :(term)list) /\ MEM gi gargs
            ==> fi << gi \/ gi << fi \/ fi = gi)
       ==> LEX (<<) ([] :(term)list) gargs \/
           LEX (<<) gargs ([] :(term)list) \/
           ([] :(term)list) = gargs) /\
  (forall a0 a1.
       (forall gargs.
            LENGTH a1 = LENGTH gargs /\
            (forall fi gi.
                 MEM fi a1 /\ MEM gi gargs
                 ==> fi << gi \/ gi << fi \/ fi = gi)
            ==> LEX (<<) a1 gargs \/ LEX (<<) gargs a1 \/ a1 = gargs)
       ==> (forall gargs.
                LENGTH (CONS a0 a1) = LENGTH gargs /\
                (forall fi gi.
                     MEM fi (CONS a0 a1) /\ MEM gi gargs
                     ==> fi << gi \/ gi << fi \/ fi = gi)
                ==> LEX (<<) (CONS a0 a1) gargs \/
                    LEX (<<) gargs (CONS a0 a1) \/
                    CONS a0 a1 = gargs)) [sufficient] by REWRITE_TAC [LEX; MEM; LENGTH; NOT_SUC], sufficient2;
qed by MATCH_MP_TAC list_INDUCT, sufficient;
|miz}));;

let LPO_GROUND_COMPLETE = Miz3_inline.prove
 (`!s t. (FVT(s) = {}) /\ (FVT(t) = {}) ==> s << t \/ t << s \/ (s = t)`,
  ("@binding:Logic/lpo.ml:797:4:LPO_GROUND_COMPLETE:0", {miz|!s t. FVT s = {} /\ FVT t = {} ==> s << t \/ t << s \/ s = t [1]
proof
  !n.
      (!m.
           m < n
           ==> (!s t.
                    termsize s + termsize t = m /\
                    FVT s = {} /\
                    FVT t = {}
                    ==> s << t \/ t << s \/ s = t))
      ==> (!s t.
               termsize s + termsize t = n /\ FVT s = {} /\ FVT t = {}
               ==> s << t \/ t << s \/ s = t) [2]
  proof
    let n be num;
    (!m.
    m < n
    ==> (!s t.
        termsize s + termsize t = m /\ FVT s = {} /\ FVT t = {}
        ==> s << t \/ t << s \/ s = t))
    ==> (!s t.
    termsize s + termsize t = n /\ FVT s = {} /\ FVT t = {}
    ==> s << t \/ t << s \/ s = t) [3]
    proof
      assume !m.
                 m < n
                 ==> (!s t.
                          termsize s + termsize t = m /\
                          FVT s = {} /\
                          FVT t = {}
                          ==> s << t \/ t << s \/ s = t) [4];
      !v t.
          termsize (V v) + termsize t = n /\
          (!x. ~(x = v)) /\
          (!x. ~(x IN FVT t))
          ==> V v << t \/ t << V v \/ V v = t [5]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
      !v t.
          termsize (V v) + termsize t = n /\
          FVT (V v) = {} /\
          FVT t = {}
          ==> V v << t \/ t << V v \/ V v = t [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FVT; EXTENSION; IN_SING; NOT_IN_EMPTY]),4,5;
      !f fargs.
          ALL
          (\s.
               !t.
                   termsize s + termsize t = n /\
                   FVT s = {} /\
                   FVT t = {}
                   ==> s << t \/ t << s \/ s = t)
          fargs
          ==> (!t.
                   termsize (Fn f fargs) + termsize t = n /\
                   FVT (Fn f fargs) = {} /\
                   FVT t = {}
                   ==> Fn f fargs << t \/
                       t << Fn f fargs \/
                       Fn f fargs = t) [7]
      proof
        let f be num;
        let fargs be (term)list;
        !v.
            termsize (Fn f fargs) + termsize (V v) = n /\
            (!x. ~(x IN LIST_UNION (MAP FVT fargs))) /\
            (!x. ~(x = v))
            ==> Fn f fargs << V v \/
                V v << Fn f fargs \/
                Fn f fargs = V v [8]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
        !v.
            termsize (Fn f fargs) + termsize (V v) = n /\
            FVT (Fn f fargs) = {} /\
            FVT (V v) = {}
            ==> Fn f fargs << V v \/
                V v << Fn f fargs \/
                Fn f fargs = V v [9]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FVT; EXTENSION; IN_SING; NOT_IN_EMPTY]),4,8;
        !g gargs.
            ALL
            (\t.
                 termsize (Fn f fargs) + termsize t = n /\
                 FVT (Fn f fargs) = {} /\
                 FVT t = {}
                 ==> Fn f fargs << t \/
                     t << Fn f fargs \/
                     Fn f fargs = t)
            gargs
            ==> termsize (Fn f fargs) + termsize (Fn g gargs) = n /\
                FVT (Fn f fargs) = {} /\
                FVT (Fn g gargs) = {}
            ==> Fn f fargs << Fn g gargs \/
                Fn g gargs << Fn f fargs \/
                Fn f fargs = Fn g gargs [10]
        proof
          let g be num;
          let gargs be (term)list;
          FVT (Fn g gargs) = {}
          ==> FVT (Fn f fargs) = {}
          ==> termsize (Fn f fargs) + termsize (Fn g gargs) = n
          ==> Fn f fargs << Fn g gargs \/
              Fn g gargs << Fn f fargs \/
              Fn f fargs = Fn g gargs [11]
          proof
            assume FVT (Fn g gargs) = {} [12];
            assume FVT (Fn f fargs) = {} [13];
            assume termsize (Fn f fargs) + termsize (Fn g gargs) = n [14];
            FVT (Fn g gargs) = {}
            ==> FVT (Fn f fargs) = {}
            ==> (!m.
                     m < termsize (Fn f fargs) + termsize (Fn g gargs)
                     ==> (!s t.
                              termsize s + termsize t = m /\
                              FVT s = {} /\
                              FVT t = {}
                              ==> s << t \/ t << s \/ s = t))
            ==> (!fi.
                     MEM fi fargs
                     ==> fi << Fn g gargs \/
                         Fn g gargs << fi \/
                         fi = Fn g gargs) /\
                (!gi.
                     MEM gi gargs
                     ==> gi << Fn f fargs \/
                         Fn f fargs << gi \/
                         gi = Fn f fargs) /\
                (!fi gi.
                     MEM fi fargs /\ MEM gi gargs
                     ==> fi << gi \/ gi << fi \/ fi = gi) [15]
            proof
              assume FVT (Fn g gargs) = {} [16];
              assume FVT (Fn f fargs) = {} [17];
              assume !m.
                         m <
                         termsize (Fn f fargs) + termsize (Fn g gargs)
                         ==> (!s t.
                                  termsize s + termsize t = m /\
                                  FVT s = {} /\
                                  FVT t = {}
                                  ==> s << t \/ t << s \/ s = t) [18];
              FVT (Fn g gargs) = {}
              ==> FVT (Fn f fargs) = {}
              ==> (!m s t.
                       m <
                       termsize (Fn f fargs) + termsize (Fn g gargs) /\
                       termsize s + termsize t = m /\
                       FVT s = {} /\
                       FVT t = {}
                       ==> s << t \/ t << s \/ s = t)
              ==> (!fi.
                       MEM fi fargs
                       ==> fi << Fn g gargs \/
                           Fn g gargs << fi \/
                           fi = Fn g gargs) /\
                  (!gi.
                       MEM gi gargs
                       ==> gi << Fn f fargs \/
                           Fn f fargs << gi \/
                           gi = Fn f fargs) /\
                  (!fi gi.
                       MEM fi fargs /\ MEM gi gargs
                       ==> fi << gi \/ gi << fi \/ fi = gi) [19]
              proof
                assume FVT (Fn g gargs) = {} [20];
                assume FVT (Fn f fargs) = {} [21];
                assume !m s t.
                           m <
                           termsize (Fn f fargs) +
                           termsize (Fn g gargs) /\
                           termsize s + termsize t = m /\
                           FVT s = {} /\
                           FVT t = {}
                           ==> s << t \/ t << s \/ s = t [22];
                !fi.
                    MEM fi fargs
                    ==> fi << Fn g gargs \/
                        Fn g gargs << fi \/
                        fi = Fn g gargs [23]
                proof
                  let fi be term;
                  assume MEM fi fargs [24];
                  FVT fi = {} [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [FVT_FUN_EMPTY]),22,21,20,24;
                  termsize fi + termsize (Fn g gargs) <
                  termsize (Fn f fargs) + termsize (Fn g gargs) /\
                  FVT fi = {} /\
                  FVT (Fn g gargs) = {} [26] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LT_ADD_LCANCEL;
  LT_ADD_RCANCEL;
  DESCENDANT_SMALLER;
  ARITH_RULE (parse_term "a + b < b + c <=> a < c");
  LT_ADD2]),22,21,20,24,25;
                  ?m.
                      termsize fi + termsize (Fn g gargs) = m /\
                      m < termsize (Fn f fargs) + termsize (Fn g gargs) /\
                      FVT fi = {} /\
                      FVT (Fn g gargs) = {} [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1]),22,21,20,24,26;
                  ?m.
                      m < termsize (Fn f fargs) + termsize (Fn g gargs) /\
                      termsize fi + termsize (Fn g gargs) = m /\
                      FVT fi = {} /\
                      FVT (Fn g gargs) = {} [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c /\\ d <=> b /\\ a /\\ c /\\ d")]),22,21,20,24,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),22,21,20,24,28;
                !gi.
                    MEM gi gargs
                    ==> gi << Fn f fargs \/
                        Fn f fargs << gi \/
                        gi = Fn f fargs [29]
                proof
                  let gi be term;
                  assume MEM gi gargs [30];
                  FVT gi = {} [31]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [FVT_FUN_EMPTY]),22,21,20,30;
                  termsize gi + termsize (Fn f fargs) <
                  termsize (Fn f fargs) + termsize (Fn g gargs) /\
                  FVT gi = {} /\
                  FVT (Fn f fargs) = {} [32] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LT_ADD_LCANCEL;
  LT_ADD_RCANCEL;
  DESCENDANT_SMALLER;
  ARITH_RULE (parse_term "a + b < b + c <=> a < c");
  LT_ADD2]),22,21,20,30,31;
                  ?m.
                      termsize gi + termsize (Fn f fargs) = m /\
                      m < termsize (Fn f fargs) + termsize (Fn g gargs) /\
                      FVT gi = {} /\
                      FVT (Fn f fargs) = {} [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1]),22,21,20,30,32;
                  ?m.
                      m < termsize (Fn f fargs) + termsize (Fn g gargs) /\
                      termsize gi + termsize (Fn f fargs) = m /\
                      FVT gi = {} /\
                      FVT (Fn f fargs) = {} [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c /\\ d <=> b /\\ a /\\ c /\\ d")]),22,21,20,30,33;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),22,21,20,30,34;
                !fi gi.
                    MEM gi gargs
                    ==> MEM fi fargs
                    ==> fi << gi \/ gi << fi \/ fi = gi [35]
                proof
                  let fi gi be term;
                  assume MEM gi gargs [36];
                  assume MEM fi fargs [37];
                  FVT fi = {} /\ FVT gi = {} [38]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [FVT_FUN_EMPTY]),22,21,20,37,36;
                  termsize fi + termsize gi <
                  termsize (Fn f fargs) + termsize (Fn g gargs) /\
                  FVT fi = {} /\
                  FVT gi = {} [39] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LT_ADD_LCANCEL;
  LT_ADD_RCANCEL;
  DESCENDANT_SMALLER;
  ARITH_RULE (parse_term "a + b < b + c <=> a < c");
  LT_ADD2]),22,21,20,37,36,38;
                  ?m.
                      termsize fi + termsize gi = m /\
                      m < termsize (Fn f fargs) + termsize (Fn g gargs) /\
                      FVT fi = {} /\
                      FVT gi = {} [40]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1]),22,21,20,37,36,39;
                  ?m.
                      m < termsize (Fn f fargs) + termsize (Fn g gargs) /\
                      termsize fi + termsize gi = m /\
                      FVT fi = {} /\
                      FVT gi = {} [41]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c /\\ d <=> b /\\ a /\\ c /\\ d")]),22,21,20,37,36,40;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),22,21,20,37,36,41;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT STRIP_TAC),22,21,20,23,29,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP])),18,17,16,19;
            (!fi.
                 MEM fi fargs
                 ==> fi << Fn g gargs \/
                     Fn g gargs << fi \/
                     fi = Fn g gargs) /\
            (!gi.
                 MEM gi gargs
                 ==> gi << Fn f fargs \/
                     Fn f fargs << gi \/
                     gi = Fn f fargs) /\
            (!fi gi.
                 MEM fi fargs /\ MEM gi gargs
                 ==> fi << gi \/ gi << fi \/ fi = gi) [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "termsize (Fn f fargs) + termsize (Fn g gargs) = n")
  ((o) SUBST_ALL_TAC SYM)),4,14,13,12,15;
            (!fi gi.
                 MEM fi fargs /\ MEM gi gargs
                 ==> fi << gi \/ gi << fi \/ fi = gi)
            ==> (!gi.
                     MEM gi gargs
                     ==> gi << Fn f fargs \/
                         Fn f fargs << gi \/
                         gi = Fn f fargs)
            ==> (!fi.
                     MEM fi fargs
                     ==> fi << Fn g gargs \/
                         Fn g gargs << fi \/
                         fi = Fn g gargs)
            ==> Fn f fargs << Fn g gargs \/
                Fn g gargs << Fn f fargs \/
                Fn f fargs = Fn g gargs [43]
            proof
              assume !fi gi.
                         MEM fi fargs /\ MEM gi gargs
                         ==> fi << gi \/ gi << fi \/ fi = gi [44];
              assume !gi.
                         MEM gi gargs
                         ==> gi << Fn f fargs \/
                             Fn f fargs << gi \/
                             gi = Fn f fargs [45];
              assume !fi.
                         MEM fi fargs
                         ==> fi << Fn g gargs \/
                             Fn g gargs << fi \/
                             fi = Fn g gargs [46];
              (?a. MEM a gargs /\ (Fn f fargs << a \/ Fn f fargs = a)) \/
              ~(?a. MEM a gargs /\ (Fn f fargs << a \/ Fn f fargs = a)) /\
              (!a. MEM a gargs ==> a << Fn f fargs) [47]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,14,13,12,46,45,44;
              (?a. MEM a gargs /\ (Fn f fargs << a \/ Fn f fargs = a))
              ==> ((?gi.
                        MEM gi gargs /\
                        (Fn f fargs << gi \/ Fn f fargs = gi)) \/
                   (!fi. MEM fi fargs ==> fi << Fn g gargs) /\
                   ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
                    f = g /\ LEX (<<) fargs gargs)) \/
                  ((?gi.
                        MEM gi fargs /\
                        (Fn g gargs << gi \/ Fn g gargs = gi)) \/
                   (!fi. MEM fi gargs ==> fi << Fn f fargs) /\
                   ((g < f \/ g = f /\ LENGTH gargs < LENGTH fargs) \/
                    g = f /\ LEX (<<) gargs fargs)) \/
                  Fn f fargs = Fn g gargs [48]
              proof
                assume ?a.
                           MEM a gargs /\
                           (Fn f fargs << a \/ Fn f fargs = a) [49];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,14,13,12,46,45,44,49;
              ~(?a. MEM a gargs /\ (Fn f fargs << a \/ Fn f fargs = a)) /\
              (!a. MEM a gargs ==> a << Fn f fargs)
              ==> ((?gi.
                        MEM gi gargs /\
                        (Fn f fargs << gi \/ Fn f fargs = gi)) \/
                   (!fi. MEM fi fargs ==> fi << Fn g gargs) /\
                   ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
                    f = g /\ LEX (<<) fargs gargs)) \/
                  ((?gi.
                        MEM gi fargs /\
                        (Fn g gargs << gi \/ Fn g gargs = gi)) \/
                   (!fi. MEM fi gargs ==> fi << Fn f fargs) /\
                   ((g < f \/ g = f /\ LENGTH gargs < LENGTH fargs) \/
                    g = f /\ LEX (<<) gargs fargs)) \/
                  Fn f fargs = Fn g gargs [50]
              proof
                assume ~(?a.
                             MEM a gargs /\
                             (Fn f fargs << a \/ Fn f fargs = a)) /\
                       (!a. MEM a gargs ==> a << Fn f fargs) [51];
                (?a.
                     MEM a fargs /\ (Fn g gargs << a \/ Fn g gargs = a)) \/
                ~(?a.
                      MEM a fargs /\
                      (Fn g gargs << a \/ Fn g gargs = a)) /\
                (!a. MEM a fargs ==> a << Fn g gargs) [52]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,14,13,12,46,45,44,51;
                (?a.
                     MEM a fargs /\ (Fn g gargs << a \/ Fn g gargs = a))
                ==> ((?gi.
                          MEM gi gargs /\
                          (Fn f fargs << gi \/ Fn f fargs = gi)) \/
                     (!fi. MEM fi fargs ==> fi << Fn g gargs) /\
                     ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
                      f = g /\ LEX (<<) fargs gargs)) \/
                    ((?gi.
                          MEM gi fargs /\
                          (Fn g gargs << gi \/ Fn g gargs = gi)) \/
                     (!fi. MEM fi gargs ==> fi << Fn f fargs) /\
                     ((g < f \/ g = f /\ LENGTH gargs < LENGTH fargs) \/
                      g = f /\ LEX (<<) gargs fargs)) \/
                    Fn f fargs = Fn g gargs [53]
                proof
                  assume ?a.
                             MEM a fargs /\
                             (Fn g gargs << a \/ Fn g gargs = a) [54];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,14,13,12,46,45,44,51,54;
                ~(?a.
                      MEM a fargs /\
                      (Fn g gargs << a \/ Fn g gargs = a)) /\
                (!a. MEM a fargs ==> a << Fn g gargs)
                ==> ((?gi.
                          MEM gi gargs /\
                          (Fn f fargs << gi \/ Fn f fargs = gi)) \/
                     (!fi. MEM fi fargs ==> fi << Fn g gargs) /\
                     ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
                      f = g /\ LEX (<<) fargs gargs)) \/
                    ((?gi.
                          MEM gi fargs /\
                          (Fn g gargs << gi \/ Fn g gargs = gi)) \/
                     (!fi. MEM fi gargs ==> fi << Fn f fargs) /\
                     ((g < f \/ g = f /\ LENGTH gargs < LENGTH fargs) \/
                      g = f /\ LEX (<<) gargs fargs)) \/
                    Fn f fargs = Fn g gargs [55]
                proof
                  assume ~(?a.
                               MEM a fargs /\
                               (Fn g gargs << a \/ Fn g gargs = a)) /\
                         (!a. MEM a fargs ==> a << Fn g gargs) [56];
                  f < g
                  ==> ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
                       f = g /\ LEX (<<) fargs gargs) \/
                      ((g < f \/ g = f /\ LENGTH gargs < LENGTH fargs) \/
                       g = f /\ LEX (<<) gargs fargs) \/
                      f = g /\ fargs = gargs [57]
                  proof
                    assume f < g [58];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_REFL]),4,14,13,12,46,45,44,51,56,58;
                  g < f
                  ==> ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
                       f = g /\ LEX (<<) fargs gargs) \/
                      ((g < f \/ g = f /\ LENGTH gargs < LENGTH fargs) \/
                       g = f /\ LEX (<<) gargs fargs) \/
                      f = g /\ fargs = gargs [59]
                  proof
                    assume g < f [60];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_REFL]),4,14,13,12,46,45,44,51,56,60;
                  f = g
                  ==> ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
                       f = g /\ LEX (<<) fargs gargs) \/
                      ((g < f \/ g = f /\ LENGTH gargs < LENGTH fargs) \/
                       g = f /\ LEX (<<) gargs fargs) \/
                      f = g /\ fargs = gargs [61]
                  proof
                    assume f = g [62];
                    LENGTH fargs < LENGTH gargs
                    ==> (LENGTH fargs < LENGTH gargs \/
                         LEX (<<) fargs gargs) \/
                        (LENGTH gargs < LENGTH fargs \/
                         LEX (<<) gargs fargs) \/
                        fargs = gargs [63]
                    proof
                      assume LENGTH fargs < LENGTH gargs [64];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_REFL]),4,14,13,12,46,45,44,51,56,62,64;
                    LENGTH gargs < LENGTH fargs
                    ==> (LENGTH fargs < LENGTH gargs \/
                         LEX (<<) fargs gargs) \/
                        (LENGTH gargs < LENGTH fargs \/
                         LEX (<<) gargs fargs) \/
                        fargs = gargs [65]
                    proof
                      assume LENGTH gargs < LENGTH fargs [66];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_REFL]),4,14,13,12,46,45,44,51,56,62,66;
                    LENGTH fargs = LENGTH gargs
                    ==> (LENGTH fargs < LENGTH gargs \/
                         LEX (<<) fargs gargs) \/
                        (LENGTH gargs < LENGTH fargs \/
                         LEX (<<) gargs fargs) \/
                        fargs = gargs [67]
                    proof
                      assume LENGTH fargs = LENGTH gargs [68];
                      LENGTH fargs = LENGTH gargs /\
                      (!fi gi.
                           MEM fi fargs /\ MEM gi gargs
                           ==> fi << gi \/ gi << fi \/ fi = gi) [69]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),4,14,13,12,46,45,44,51,56,62,68;
                      LEX (<<) fargs gargs \/
                      LEX (<<) gargs fargs \/
                      fargs = gargs [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LEX_TOTAL),4,14,13,12,46,45,44,51,56,62,68,69;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_REFL]),4,14,13,12,46,45,44,51,56,62,68,70;
                    (LENGTH fargs < LENGTH gargs \/
                     LEX (<<) fargs gargs) \/
                    (LENGTH gargs < LENGTH fargs \/
                     LEX (<<) gargs fargs) \/
                    fargs = gargs [71]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPECL
     [parse_term "LENGTH(fargs:term list)";
     parse_term "LENGTH(gargs:term list)"] LT_CASES)),4,14,13,12,46,45,44,51,56,62,63,65,67;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_REFL]),4,14,13,12,46,45,44,51,56,62,71;
                  ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
                   f = g /\ LEX (<<) fargs gargs) \/
                  ((g < f \/ g = f /\ LENGTH gargs < LENGTH fargs) \/
                   g = f /\ LEX (<<) gargs fargs) \/
                  f = g /\ fargs = gargs [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPECL [parse_term "f:num"; parse_term "g:num"] LT_CASES)),4,14,13,12,46,45,44,51,56,57,59,61;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [term_INJ]),4,14,13,12,46,45,44,51,56,72;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (SUBGOAL_THEN
  (parse_term
     "(?a. MEM a fargs /\\ (Fn g gargs << a \\/ (Fn g gargs = a))) \\/\n    ~(?a. MEM a fargs /\\ (Fn g gargs << a \\/ (Fn g gargs = a))) /\\\n    (!a. MEM a fargs ==> a << Fn g gargs)")
  DISJ_CASES_TAC),4,14,13,12,46,45,44,51,52,53,55;
              ((?gi.
                    MEM gi gargs /\
                    (Fn f fargs << gi \/ Fn f fargs = gi)) \/
               (!fi. MEM fi fargs ==> fi << Fn g gargs) /\
               ((f < g \/ f = g /\ LENGTH fargs < LENGTH gargs) \/
                f = g /\ LEX (<<) fargs gargs)) \/
              ((?gi.
                    MEM gi fargs /\
                    (Fn g gargs << gi \/ Fn g gargs = gi)) \/
               (!fi. MEM fi gargs ==> fi << Fn f fargs) /\
               ((g < f \/ g = f /\ LENGTH gargs < LENGTH fargs) \/
                g = f /\ LEX (<<) gargs fargs)) \/
              Fn f fargs = Fn g gargs [73] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 3 (SUBGOAL_THEN
  (parse_term
     "(?a. MEM a gargs /\\ (Fn f fargs << a \\/ (Fn f fargs = a))) \\/\n    ~(?a. MEM a gargs /\\ (Fn f fargs << a \\/ (Fn f fargs = a))) /\\\n    (!a. MEM a gargs ==> a << Fn f fargs)")
  DISJ_CASES_TAC),4,14,13,12,46,45,44,47,48,50;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [LPO_CASES]),4,14,13,12,46,45,44,73;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(!fi. MEM fi fargs\n          ==> fi << Fn g gargs \\/ Fn g gargs << fi \\/ (fi = Fn g gargs)) /\\\n    (!gi. MEM gi gargs\n          ==> gi << Fn f fargs \\/ Fn f fargs << gi \\/ (gi = Fn f fargs)) /\\\n    (!fi gi. MEM fi fargs /\\ MEM gi gargs\n          ==> fi << gi \\/ gi << fi \\/ (fi = gi))")
  STRIP_ASSUME_TAC),4,14,13,12,42,43;
          termsize (Fn f fargs) + termsize (Fn g gargs) = n /\
          FVT (Fn f fargs) = {} /\
          FVT (Fn g gargs) = {}
          ==> Fn f fargs << Fn g gargs \/
              Fn g gargs << Fn f fargs \/
              Fn f fargs = Fn g gargs [74]
            by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,11;
        qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),4,74;
        !s l.
            ALL
            (\t.
                 termsize (Fn f fargs) + termsize t = n /\
                 FVT (Fn f fargs) = {} /\
                 FVT t = {}
                 ==> Fn f fargs << t \/
                     t << Fn f fargs \/
                     Fn f fargs = t)
            l
            ==> termsize (Fn f fargs) + termsize (Fn s l) = n /\
                FVT (Fn f fargs) = {} /\
                FVT (Fn s l) = {}
            ==> Fn f fargs << Fn s l \/
                Fn s l << Fn f fargs \/
                Fn f fargs = Fn s l [75]
          by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "g:num"; parse_term "gargs:term list"]),4,10;
        (!v.
             termsize (Fn f fargs) + termsize (V v) = n /\
             FVT (Fn f fargs) = {} /\
             FVT (V v) = {}
             ==> Fn f fargs << V v \/
                 V v << Fn f fargs \/
                 Fn f fargs = V v) /\
        (!s l.
             ALL
             (\t.
                  termsize (Fn f fargs) + termsize t = n /\
                  FVT (Fn f fargs) = {} /\
                  FVT t = {}
                  ==> Fn f fargs << t \/
                      t << Fn f fargs \/
                      Fn f fargs = t)
             l
             ==> termsize (Fn f fargs) + termsize (Fn s l) = n /\
                 FVT (Fn f fargs) = {} /\
                 FVT (Fn s l) = {}
             ==> Fn f fargs << Fn s l \/
                 Fn s l << Fn f fargs \/
                 Fn f fargs = Fn s l) [76]
          by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,9,75;
        !t.
            termsize (Fn f fargs) + termsize t = n /\
            FVT (Fn f fargs) = {} /\
            FVT t = {}
            ==> Fn f fargs << t \/ t << Fn f fargs \/ Fn f fargs = t [77]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC term_INDUCT),4,76;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),4,77;
      !s l.
          ALL
          (\s.
               !t.
                   termsize s + termsize t = n /\
                   FVT s = {} /\
                   FVT t = {}
                   ==> s << t \/ t << s \/ s = t)
          l
          ==> (!t.
                   termsize (Fn s l) + termsize t = n /\
                   FVT (Fn s l) = {} /\
                   FVT t = {}
                   ==> Fn s l << t \/ t << Fn s l \/ Fn s l = t) [78]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "f:num"; parse_term "fargs:term list"]),4,7;
      (!v t.
           termsize (V v) + termsize t = n /\
           FVT (V v) = {} /\
           FVT t = {}
           ==> V v << t \/ t << V v \/ V v = t) /\
      (!s l.
           ALL
           (\s.
                !t.
                    termsize s + termsize t = n /\
                    FVT s = {} /\
                    FVT t = {}
                    ==> s << t \/ t << s \/ s = t)
           l
           ==> (!t.
                    termsize (Fn s l) + termsize t = n /\
                    FVT (Fn s l) = {} /\
                    FVT t = {}
                    ==> Fn s l << t \/ t << Fn s l \/ Fn s l = t)) [79]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,6,78;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC term_INDUCT),4,79;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !n s t.
      termsize s + termsize t = n /\ FVT s = {} /\ FVT t = {}
      ==> s << t \/ t << s \/ s = t [80]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!n s t. (termsize(s) + termsize(t) = n) /\\ (FVT(s) = {}) /\\ (FVT(t) = {})\n             ==> s << t \\/ t << s \\/ (s = t)")
  (fun th -> MESON_TAC [th])),80;
|miz}));;

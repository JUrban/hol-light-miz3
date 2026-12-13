(* ========================================================================= *)
(* Birthday problem.                                                         *)
(* ========================================================================= *)

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Restricted function space.                                                *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("-->",(13,"right"));;

let funspace = new_definition
 `(s --> t) = {f:A->B | (!x. x IN s ==> f(x) IN t) /\
                        (!x. ~(x IN s) ==> f(x) = @y. T)}`;;

(* ------------------------------------------------------------------------- *)
(* Sizes.                                                                    *)
(* ------------------------------------------------------------------------- *)

let FUNSPACE_EMPTY = Miz3_inline.prove
 (`({} --> t) = {(\x. @y. T)}`,
  ("@binding:100/birthday.ml:21:4:FUNSPACE_EMPTY:0", {miz|parameter t be ?143000->bool;
({} :?142996->bool) --> t = {(\x. @y. true)}
proof
  (!(x :?142996->?143000).
   (forall x'. x x' = (@y. true)) <=> x = (\x. @y. true)) [sufficient] by REWRITE_TAC [FUN_EQ_THM];
qed by REWRITE_TAC [EXTENSION; IN_SING; funspace; IN_ELIM_THM; NOT_IN_EMPTY], sufficient;
|miz}));;

let HAS_SIZE_FUNSPACE = Miz3_inline.prove
 (`!s:A->bool t:B->bool m n.
        s HAS_SIZE m /\ t HAS_SIZE n ==> (s --> t) HAS_SIZE (n EXP m)`,
  ("@binding:100/birthday.ml:26:4:HAS_SIZE_FUNSPACE:0", {miz|(!(s :A->bool).
 (!(t :B->bool).
  !m n. s HAS_SIZE m /\ t HAS_SIZE n ==> s --> t HAS_SIZE n EXP m)) [1]
proof
  (!(t :B->bool).
   !n m. 0 = m /\ FINITE t /\ CARD t = n ==> SUC m = n EXP m) [2]
  proof
    let t be B->bool;
    let n m be num;
    n = CARD t ==> FINITE t ==> m = 0 ==> SUC m = n EXP m [3]
    proof
      assume n = CARD t [4];
      assume FINITE t [5];
      assume m = 0 [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [EXP; ARITH]),6,5,4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),3;
  (!(t :B->bool).
   !m n. 0 = m /\ FINITE t /\ CARD t = n ==> SUC m = n EXP m) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !t m n.
      CARD ({} :A->bool) = m /\
      (FINITE :(B->bool)->bool) t /\
      CARD t = n
      ==> FINITE (({} :A->bool) --> t) /\
          CARD (({} :A->bool) --> t) = n EXP m [8]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [CARD_CLAUSES; FINITE_RULES; FUNSPACE_EMPTY; NOT_IN_EMPTY]),7;
  (!(x :A).
   !s (t :B->bool) n m.
       (t :B->bool) HAS_SIZE n
       ==> CARD (x INSERT s) = m
       ==> FINITE s
       ==> ~(x IN s)
       ==> (!(t :B->bool).
            !m n.
                CARD s = m /\ t HAS_SIZE n ==> s --> t HAS_SIZE n EXP m)
       ==> x INSERT s --> (t :B->bool) HAS_SIZE n EXP m) [9]
  proof
    let x be A;
    let s be A->bool;
    let t be B->bool;
    let n m be num;
    assume t HAS_SIZE n [10];
    assume CARD (x INSERT s) = m [11];
    assume FINITE s [12];
    assume ~(x IN s) [13];
    assume (!(t :B->bool).
            !m n.
                CARD s = m /\ t HAS_SIZE n ==> s --> t HAS_SIZE n EXP m) [14];
    !f.
    ((!x'. x' IN x INSERT s ==> f x' IN t) /\
    (!x'. ~(x' IN x INSERT s) ==> f x' = (@y. T))) =
    (?p1 p2.
    f = (\u. if u = x then p1 else p2 u) /\
    p1 IN t /\
    (!x. x IN s ==> p2 x IN t) /\
    (!x. ~(x IN s) ==> p2 x = (@y. T))) [15]
    proof
      let f be A->B;
      (!x'. ~(x' IN x INSERT s) ==> f x' = (@y. T))
      ==> (!x'. x' IN x INSERT s ==> f x' IN t)
      ==> (?p1 p2.
               f = (\u. if u = x then p1 else p2 u) /\
               p1 IN t /\
               (!x. x IN s ==> p2 x IN t) /\
               (!x. ~(x IN s) ==> p2 x = (@y. T))) [16]
      proof
        assume !x'. ~(x' IN x INSERT s) ==> f x' = (@y. T) [17];
        assume !x'. x' IN x INSERT s ==> f x' IN t [18];
        (!x'.
             f x' =
             (if x' = x then f x else if x' = x then @y. T else f x')) /\
        f x IN t /\
        (!x'. x' IN s ==> (if x' = x then @y. T else f x') IN t) /\
        (!x'.
             ~(x' IN s) ==> (if x' = x then @y. T else f x') = (@y. T)) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_INSERT]),14,13,12,11,10,18,17;
        f =
        (\u.
             if u = x
             then f x
             else (\u. if u = x then @y. T else f u) u) /\
        f x IN t /\
        (!x'. x' IN s ==> (\u. if u = x then @y. T else f u) x' IN t) /\
        (!x'.
             ~(x' IN s)
             ==> (\u. if u = x then @y. T else f u) x' = (@y. T)) [20]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM])),14,13,12,11,10,18,17,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(f:A->B) x";
  parse_term "\\u. if u = x then @y. T else (f:A->B) u"]),14,13,12,11,10,18,17,20;
      (!x'. x' IN x INSERT s ==> f x' IN t) /\
      (!x'. ~(x' IN x INSERT s) ==> f x' = (@y. T))
      ==> (?p1 p2.
               f = (\u. if u = x then p1 else p2 u) /\
               p1 IN t /\
               (!x. x IN s ==> p2 x IN t) /\
               (!x. ~(x IN s) ==> p2 x = (@y. T))) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),14,13,12,11,10,16;
      !y g.
          f = (\u. if u = x then y else g u) /\
          y IN t /\
          (!x. x IN s ==> g x IN t) /\
          (!x. ~(x IN s) ==> g x = (@y. T))
          ==> (!x'. x' IN x INSERT s ==> f x' IN t) /\
              (!x'. ~(x' IN x INSERT s) ==> f x' = (@y. T)) [22]
      proof
        let y be B;
        let g be A->B;
        (!x. ~(x IN s) ==> g x = (@y. T))
        ==> (!x. x IN s ==> g x IN t)
        ==> y IN t
        ==> f = (\u. if u = x then y else g u)
        ==> (!x'. x' IN x INSERT s ==> f x' IN t) /\
            (!x'. ~(x' IN x INSERT s) ==> f x' = (@y. T)) [23]
        proof
          assume !x. ~(x IN s) ==> g x = (@y. T) [24];
          assume !x. x IN s ==> g x IN t [25];
          assume y IN t [26];
          assume f = (\u. if u = x then y else g u) [27];
          (!x'.
               x' IN x INSERT s
               ==> (\u. if u = x then y else g u) x' IN t) /\
          (!x'.
               ~(x' IN x INSERT s)
               ==> (\u. if u = x then y else g u) x' = (@y. T)) [28]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_INSERT])),14,13,12,11,10,26,25,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),14,13,12,11,10,27,26,25,24,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),14,13,12,11,10,23;
      !p1 p2.
          f = (\u. if u = x then p1 else p2 u) /\
          p1 IN t /\
          (!x. x IN s ==> p2 x IN t) /\
          (!x. ~(x IN s) ==> p2 x = (@y. T))
          ==> (!x'. x' IN x INSERT s ==> f x' IN t) /\
              (!x'. ~(x' IN x INSERT s) ==> f x' = (@y. T)) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:B"; parse_term "g:A->B"]),14,13,12,11,10,22;
      (?p1 p2.
           f = (\u. if u = x then p1 else p2 u) /\
           p1 IN t /\
           (!x. x IN s ==> p2 x IN t) /\
           (!x. ~(x IN s) ==> p2 x = (@y. T)))
      ==> (!x'. x' IN x INSERT s ==> f x' IN t) /\
          (!x'. ~(x' IN x INSERT s) ==> f x' = (@y. T)) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),14,13,12,11,10,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (EQ_TAC),14,13,12,11,10,21,30;
    !x'.
    ((!x''. x'' IN x INSERT s ==> x' x'' IN t) /\
    (!x''. ~(x'' IN x INSERT s) ==> x' x'' = (@y. T))) =
    (?p1 p2.
    x' = (\u. if u = x then p1 else p2 u) /\
    p1 IN t /\
    (!x. x IN s ==> p2 x IN t) /\
    (!x. ~(x IN s) ==> p2 x = (@y. T))) [31]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "f:A->B")),14,13,12,11,10,15;
    !x'.
    ((!x''. x'' IN x INSERT s ==> x' x'' IN t) /\
    (!x''. ~(x'' IN x INSERT s) ==> x' x'' = (@y. T))) =
    (?p1 p2.
    x' = (\u. if u = x then p1 else p2 u) /\
    (?y g.
        p1 = y /\
        p2 = g /\
        y IN t /\
        (!x. x IN s ==> g x IN t) /\
        (!x. ~(x IN s) ==> g x = (@y. T)))) [32]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),14,13,12,11,10,31;
    !x'.
    ((!x''. x'' IN x INSERT s ==> x' x'' IN t) /\
    (!x''. ~(x'' IN x INSERT s) ==> x' x'' = (@y. T))) =
    (?x''.
    x' = (\(y,g) u. if u = x then y else g u) x'' /\
    (?y g.
        x'' = y,g /\
        y IN t /\
        (!x. x IN s ==> g x IN t) /\
        (!x. ~(x IN s) ==> g x = (@y. T)))) [33]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; EXISTS_PAIR_THM; GSYM CONJ_ASSOC]),14,13,12,11,10,32;
    !x'.
    ((!x''. x'' IN x INSERT s ==> x' x'' IN t) /\
    (!x''. ~(x'' IN x INSERT s) ==> x' x'' = (@y. T))) =
    (?x''.
    x' = (\(y,g) u. if u = x then y else g u) x'' /\
    (?y g.
        (y IN t /\
         (!x. x IN s ==> g x IN t) /\
         (!x. ~(x IN s) ==> g x = (@y. T))) /\
        x'' = y,g)) [34]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b /\\ c) /\\ d <=> d /\\ a /\\ b /\\ c")]),14,13,12,11,10,33;
    x INSERT s --> t =
    IMAGE (\(y,g) u. if u = x then y else g u) {y,g | y IN t /\ g IN s --> t} [35]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; funspace; IN_ELIM_THM]),14,13,12,11,10,34;
    !p1 p1' p2 p2'.
    (p1 IN t /\
    (!x. x IN s ==> p2 x IN t) /\
    (!x. ~(x IN s) ==> p2 x = (@y. T))) /\
    (p1' IN t /\
    (!x. x IN s ==> p2' x IN t) /\
    (!x. ~(x IN s) ==> p2' x = (@y. T))) /\
    (!x'. (if x' = x then p1 else p2 x') = (if x' = x then p1' else p2' x'))
    ==> p1 = p1' /\ (!x. p2 x = p2' x) [36]
    proof
      let p1 p1' be B;
      let p2 p2' be A->B;
      (!x'.
           (if x' = x then p1 else p2 x') =
           (if x' = x then p1' else p2' x'))
      ==> (!x. ~(x IN s) ==> p2' x = (@y. T))
      ==> (!x. x IN s ==> p2' x IN t)
      ==> p1' IN t
      ==> (!x. ~(x IN s) ==> p2 x = (@y. T))
      ==> (!x. x IN s ==> p2 x IN t)
      ==> p1 IN t
      ==> p1 = p1' /\ (!x. p2 x = p2' x) [37]
      proof
        assume !x'.
                   (if x' = x then p1 else p2 x') =
                   (if x' = x then p1' else p2' x') [38];
        assume !x. ~(x IN s) ==> p2' x = (@y. T) [39];
        assume !x. x IN s ==> p2' x IN t [40];
        assume p1' IN t [41];
        assume !x. ~(x IN s) ==> p2 x = (@y. T) [42];
        assume !x. x IN s ==> p2 x IN t [43];
        assume p1 IN t [44];
        p1 = p1' [45]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_INSERT]),14,13,12,11,10,44,43,42,41,40,39,38;
        !u. p2 u = p2' u [46]
        proof
          let u be A;
          u = x ==> p2 u = p2' u [47]
          proof
            assume u = x [48];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,44,43,42,41,40,39,38,48;
          ~(u = x) ==> p2 u = p2' u [49]
          proof
            assume ~(u = x) [50];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,44,43,42,41,40,39,38,50;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u:A = x")),14,13,12,11,10,44,43,42,41,40,39,38,47,49;
        !x. p2 x = p2' x [51]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:A")),14,13,12,11,10,44,43,42,41,40,39,38,46;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,44,43,42,41,40,39,38,45,51;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),14,13,12,11,10,37;
    !p1 p2 p1' p2'.
    (p1 IN t /\
    (!x. x IN s ==> p2 x IN t) /\
    (!x. ~(x IN s) ==> p2 x = (@y. T))) /\
    (p1' IN t /\
    (!x. x IN s ==> p2' x IN t) /\
    (!x. ~(x IN s) ==> p2' x = (@y. T))) /\
    (!x'. (if x' = x then p1 else p2 x') = (if x' = x then p1' else p2' x'))
    ==> p1 = p1' /\ (!x. p2 x = p2' x) [52]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),14,13,12,11,10,36;
    !p1 p2 p1' p2'.
    (p1 IN t /\ p2 IN s --> t) /\
    (p1' IN t /\ p2' IN s --> t) /\
    (\u. if u = x then p1 else p2 u) = (\u. if u = x then p1' else p2' u)
    ==> p1 = p1' /\ p2 = p2' [53]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; funspace; IN_ELIM_THM]),14,13,12,11,10,52;
    !p1 p2 p1' p2'.
    (?y g. p1 = y /\ p2 = g /\ y IN t /\ g IN s --> t) /\
    (?y g. p1' = y /\ p2' = g /\ y IN t /\ g IN s --> t) /\
    (\u. if u = x then p1 else p2 u) = (\u. if u = x then p1' else p2' u)
    ==> p1 = p1' /\ p2 = p2' [54]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),14,13,12,11,10,53;
    !p1 p2 p1' p2'.
    (?y g. p1,p2 = y,g /\ y IN t /\ g IN s --> t) /\
    (?y g. p1',p2' = y,g /\ y IN t /\ g IN s --> t) /\
    (\u. if u = x then p1 else p2 u) = (\u. if u = x then p1' else p2' u)
    ==> p1,p2 = p1',p2' [55]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; EXISTS_PAIR_THM; GSYM CONJ_ASSOC]),14,13,12,11,10,54;
    !p1 p2 p1' p2'.
    (?y g. (y IN t /\ g IN s --> t) /\ p1,p2 = y,g) /\
    (?y g. (y IN t /\ g IN s --> t) /\ p1',p2' = y,g) /\
    (\u. if u = x then p1 else p2 u) = (\u. if u = x then p1' else p2' u)
    ==> p1,p2 = p1',p2' [56]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ d <=> d /\\ a /\\ b")]),14,13,12,11,10,55;
    !x' y.
    x' IN {y,g | y IN t /\ g IN s --> t} /\
    y IN {y,g | y IN t /\ g IN s --> t} /\
    (\(y,g) u. if u = x then y else g u) x' =
    (\(y,g) u. if u = x then y else g u) y
    ==> x' = y [57]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_THM]),14,13,12,11,10,56;
    t HAS_SIZE n /\ s --> t HAS_SIZE n EXP CARD s [58]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,10;
    {y,g | y IN t /\ g IN s --> t} HAS_SIZE n * n EXP CARD s [59]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_PRODUCT),14,13,12,10,58;
    {y,g | y IN t /\ g IN s --> t} HAS_SIZE n EXP CARD (x INSERT s) [60]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; EXP]),14,13,12,10,59;
    {y,g | y IN t /\ g IN s --> t} HAS_SIZE n EXP m [61]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),14,13,12,11,10,60;
    (!x' y.
    x' IN {y,g | y IN t /\ g IN s --> t} /\
    y IN {y,g | y IN t /\ g IN s --> t} /\
    (\(y,g) u. if u = x then y else g u) x' =
    (\(y,g) u. if u = x then y else g u) y
    ==> x' = y) /\
    {y,g | y IN t /\ g IN s --> t} HAS_SIZE n EXP m [62]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,57,61;
    IMAGE (\(y,g) u. if u = x then y else g u) {y,g | y IN t /\ g IN s --> t} HAS_SIZE
    n EXP m [63]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),14,13,12,11,10,62;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(x INSERT s) --> t =\n        IMAGE (\\(y:B,g) u:A. if u = x then y else g(u))\n              {y,g | y IN t /\\ g IN s --> t}")
  SUBST1_TAC),14,13,12,11,10,35,63;
  !x (s :A->bool).
      (!(t :B->bool).
       !m n.
           CARD (s :A->bool) = m /\ t HAS_SIZE n
           ==> (s :A->bool) --> t HAS_SIZE n EXP m) /\
      ~(x IN (s :A->bool)) /\
      FINITE (s :A->bool)
      ==> (!(t :B->bool).
           !m n.
               CARD (x INSERT (s :A->bool)) = m /\ t HAS_SIZE n
               ==> x INSERT (s :A->bool) --> t HAS_SIZE n EXP m) [64]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),9;
  !x (s :A->bool).
      (!(t :B->bool).
       !m n.
           CARD (s :A->bool) = m /\ FINITE t /\ CARD t = n
           ==> FINITE ((s :A->bool) --> t) /\
               CARD ((s :A->bool) --> t) = n EXP m) /\
      ~(x IN (s :A->bool)) /\
      FINITE (s :A->bool)
      ==> (!(t :B->bool).
           !m n.
               CARD (x INSERT (s :A->bool)) = m /\
               FINITE t /\
               CARD t = n
               ==> FINITE (x INSERT (s :A->bool) --> t) /\
                   CARD (x INSERT (s :A->bool) --> t) = n EXP m) [65]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM HAS_SIZE]),64;
  (!(t :B->bool).
   !m n.
       CARD ({} :A->bool) = m /\ FINITE t /\ CARD t = n
       ==> FINITE (({} :A->bool) --> t) /\
           CARD (({} :A->bool) --> t) = n EXP m) /\
  (!(x :A).
   !s.
       (!(t :B->bool).
        !m n.
            CARD s = m /\ FINITE t /\ CARD t = n
            ==> FINITE (s --> t) /\ CARD (s --> t) = n EXP m) /\
       ~(x IN s) /\
       FINITE s
       ==> (!(t :B->bool).
            !m n.
                CARD (x INSERT s) = m /\ FINITE t /\ CARD t = n
                ==> FINITE (x INSERT s --> t) /\
                    CARD (x INSERT s --> t) = n EXP m)) [66]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,65;
  (!(s :A->bool).
   FINITE s
   ==> (!(t :B->bool).
        !m n.
            CARD s = m /\ FINITE t /\ CARD t = n
            ==> FINITE (s --> t) /\ CARD (s --> t) = n EXP m)) [67]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),66;
  (!(s :A->bool).
   (!(t :B->bool).
    !m n.
        FINITE s
        ==> CARD s = m /\ FINITE t /\ CARD t = n
        ==> FINITE (s --> t) /\ CARD (s --> t) = n EXP m)) [68]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),67;
  (!(s :A->bool).
   (!(t :B->bool).
    !m n.
        FINITE s /\ CARD s = m /\ FINITE t /\ CARD t = n
        ==> FINITE (s --> t) /\ CARD (s --> t) = n EXP m)) [69]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),68;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE; GSYM CONJ_ASSOC]),69;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The restriction to injective functions.                                   *)
(* ------------------------------------------------------------------------- *)

let FACT_DIVIDES = Miz3_inline.prove
 (`!m n. m <= n ==> ?d. FACT(n) = d * FACT(m)`,
  ("@binding:100/birthday.ml:75:4:FACT_DIVIDES:0", {miz|forall m n. m <= n ==> (exists d. FACT n = d * FACT m)
proof
  forall m n d. n = m + d ==> (exists d. FACT n = d * FACT m) [sufficient]
  proof
    let m be num;
    exists d'. FACT (m + 0) = d' * FACT m [base] by (REWRITE_TAC [ADD_CLAUSES; FACT] THEN ASM_MESON_TAC [MULT_AC; MULT_CLAUSES]);
    now [step]
      let d be num;
      assume exists d'. FACT (m + d) = d' * FACT m [hyp];
      thus exists d'. FACT (m + SUC d) = d' * FACT m by (REWRITE_TAC [ADD_CLAUSES; FACT] THEN ASM_MESON_TAC [MULT_AC; MULT_CLAUSES]), hyp;
    end;
    forall d. exists d'. FACT (m + d) = d' * FACT m [sufficient3] by INDUCT_TAC, base, step;
    forall d n. n = m + d ==> (exists d. FACT n = d * FACT m) [sufficient2] by SIMP_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL], sufficient3;
  qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
qed by REWRITE_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let FACT_DIV_MULT = Miz3_inline.prove
 (`!m n. m <= n ==> FACT n = (FACT(n) DIV FACT(m)) * FACT(m)`,
  ("@binding:100/birthday.ml:83:4:FACT_DIV_MULT:0", {miz|forall m n. m <= n ==> FACT n = FACT n DIV FACT m * FACT m
proof
  let m n be num;
  now [sufficient]
    let d be num;
    assume FACT n = d * FACT m [hyp];
    thus FACT n = FACT n DIV FACT m * FACT m
    proof
      d * FACT m = (d * FACT m) DIV FACT m * FACT m [sufficient2] by (GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) ONCE_DEPTH_CONV) [MULT_SYM] THEN ASM_SIMP_TAC [DIV_MULT; GSYM LT_NZ; FACT_LT]), hyp;
    qed by ASM_REWRITE_TAC [], hyp, sufficient2;
  end;
qed by DISCH_THEN ((o) STRIP_ASSUME_TAC (MATCH_MP FACT_DIVIDES)), sufficient;
|miz}));;

let HAS_SIZE_FUNSPACE_INJECTIVE = Miz3_inline.prove
 (`!s:A->bool t:B->bool m n.
        s HAS_SIZE m /\ t HAS_SIZE n
        ==> {f | f IN (s --> t) /\
                 (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)}
            HAS_SIZE (if n < m then 0 else (FACT n) DIV (FACT(n - m)))`,
  ("@binding:100/birthday.ml:90:4:HAS_SIZE_FUNSPACE_INJECTIVE:0", {miz|(!(s :A->bool).
 (!(t :B->bool).
  !m n.
      s HAS_SIZE m /\ t HAS_SIZE n
      ==> {f | f IN s --> t /\
               (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)} HAS_SIZE
          (if n < m then 0 else FACT n DIV FACT (n - m)))) [1]
proof
  (!(t :B->bool).
   !n m.
       0 = m /\ FINITE t /\ CARD t = n
       ==> FINITE {(f :A->B) | (f :A->B) IN {(\x. @y. T)}} /\
           CARD {(f :A->B) | (f :A->B) IN {(\x. @y. T)}} =
           (if n < m then m else FACT n DIV FACT (n - m))) [2]
  proof
    let t be B->bool;
    let n m be num;
    n = CARD t
    ==> FINITE t
    ==> m = 0
    ==> FINITE {(f :A->B) | (f :A->B) IN {(\x. @y. T)}} /\
    CARD {(f :A->B) | (f :A->B) IN {(\x. @y. T)}} =
    (if n < m then m else FACT n DIV FACT (n - m)) [3]
    proof
      assume n = CARD t [4];
      assume FINITE t [5];
      assume m = 0 [6];
      SUC 0 = 1 [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ARITH]),6,5,4;
      (if (\x. @y. T) IN ({} :(A->B)->bool) then 0 else SUC 0) =
      (if CARD t < 0 then 0 else FACT (CARD t) DIV FACT (CARD t - 0)) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [NOT_IN_EMPTY; LT; SUB_0; DIV_REFL; GSYM LT_NZ; FACT_LT]),6,5,4,7;
      (FINITE :((A->B)->bool)->bool) {(\x. @y. T)} /\
      (CARD :((A->B)->bool)->num) {(\x. @y. T)} =
      (if n < m then m else FACT n DIV FACT (n - m)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_RULES; CARD_CLAUSES; FACT]),6,5,4,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{x | x IN s} = s")]),6,5,4,9;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),3;
  (!(t :B->bool).
   !m n.
       0 = m /\ FINITE t /\ CARD t = n
       ==> FINITE {(f :A->B) | (f :A->B) IN {(\x. @y. T)}} /\
           CARD {(f :A->B) | (f :A->B) IN {(\x. @y. T)}} =
           (if n < m then m else FACT n DIV FACT (n - m))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !t m n.
      CARD ({} :A->bool) = m /\ FINITE t /\ CARD t = n
      ==> FINITE
          {f | f IN ({} :A->bool) --> t /\
               (!x y.
                    x IN ({} :A->bool) /\
                    y IN ({} :A->bool) /\
                    (f x :B) = f y
                    ==> x = y)} /\
          CARD
          {f | f IN ({} :A->bool) --> t /\
               (!x y.
                    x IN ({} :A->bool) /\
                    y IN ({} :A->bool) /\
                    (f x :B) = f y
                    ==> x = y)} =
          (if n < m then 0 else FACT n DIV FACT (n - m)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [CARD_CLAUSES; FINITE_RULES; FUNSPACE_EMPTY; NOT_IN_EMPTY]),10;
  (!(t :B->bool).
   (!(x :A).
    !s n m.
        t HAS_SIZE n
        ==> CARD (x INSERT s) = m
        ==> FINITE s
        ==> ~(x IN s)
        ==> (!(t :B->bool).
             !m n.
                 CARD s = m /\ t HAS_SIZE n
                 ==> {f | f IN s --> t /\
                          (!(x :A).
                           !y. x IN s /\ y IN s /\ f x = f y ==> x = y)} HAS_SIZE
                     (if n < m then 0 else FACT n DIV FACT (n - m)))
        ==> {f | f IN x INSERT s --> t /\
                 (!x' y.
                      x' IN x INSERT s /\ y IN x INSERT s /\ f x' = f y
                      ==> x' = y)} HAS_SIZE
            (if n < m then 0 else FACT n DIV FACT (n - m)))) [12]
  proof
    let t be B->bool;
    let x be A;
    let s be A->bool;
    let n m be num;
    assume t HAS_SIZE n [13];
    assume CARD (x INSERT s) = m [14];
    assume FINITE s [15];
    assume ~(x IN s) [16];
    assume !(t :B->bool) m n.
               CARD s = m /\ (t :B->bool) HAS_SIZE n
               ==> {f | f IN s --> (t :B->bool) /\
                        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)} HAS_SIZE
                   (if n < m then 0 else FACT n DIV FACT (n - m)) [17];
    !f.
    ((!x'. x' IN x INSERT s ==> f x' IN t) /\
    (!x'. ~(x' IN x INSERT s) ==> f x' = (@y. T)) /\
    (!u v. u IN x INSERT s /\ v IN x INSERT s /\ f u = f v ==> u = v)) =
    (?p1 p2.
    f = (\u. if u = x then p1 else p2 u) /\
    p1 IN t /\
    (!x. x IN s ==> p2 x IN t DELETE p1) /\
    (!x. ~(x IN s) ==> p2 x = (@y. T)) /\
    (!u v. u IN s /\ v IN s /\ p2 u = p2 v ==> u = v)) [18]
    proof
      let f be A->B;
      (!u v.
           (u = x \/ u IN s) /\ (v = x \/ v IN s) /\ f u = f v
           ==> u = v)
      ==> (!x'. ~(x' = x \/ x' IN s) ==> f x' = (@y. T))
      ==> (!x'. x' = x \/ x' IN s ==> f x' IN t)
      ==> (?p1 p2.
               f = (\u. if u = x then p1 else p2 u) /\
               p1 IN t /\
               (!x. x IN s ==> p2 x IN t /\ ~(p2 x = p1)) /\
               (!x. ~(x IN s) ==> p2 x = (@y. T)) /\
               (!u v. u IN s /\ v IN s /\ p2 u = p2 v ==> u = v)) [19]
      proof
        assume !u v.
                   (u = x \/ u IN s) /\ (v = x \/ v IN s) /\ f u = f v
                   ==> u = v [20];
        assume !x'. ~(x' = x \/ x' IN s) ==> f x' = (@y. T) [21];
        assume !x'. x' = x \/ x' IN s ==> f x' IN t [22];
        (!x'.
             f x' =
             (if x' = x then f x else if x' = x then @y. T else f x')) /\
        f x IN t /\
        (!x'.
             x' IN s
             ==> (if x' = x then @y. T else f x') IN t /\
                 ~((if x' = x then @y. T else f x') = f x)) /\
        (!x'.
             ~(x' IN s) ==> (if x' = x then @y. T else f x') = (@y. T)) /\
        (!u v.
             u IN s /\
             v IN s /\
             (if u = x then @y. T else f u) =
             (if v = x then @y. T else f v)
             ==> u = v) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,22,21,20;
        f =
        (\u.
             if u = x
             then f x
             else (\u. if u = x then @y. T else f u) u) /\
        f x IN t /\
        (!x'.
             x' IN s
             ==> (\u. if u = x then @y. T else f u) x' IN t /\
                 ~((\u. if u = x then @y. T else f u) x' = f x)) /\
        (!x'.
             ~(x' IN s)
             ==> (\u. if u = x then @y. T else f u) x' = (@y. T)) /\
        (!u v.
             u IN s /\
             v IN s /\
             (\u. if u = x then @y. T else f u) u =
             (\u. if u = x then @y. T else f u) v
             ==> u = v) [24]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM])),17,16,15,14,13,22,21,20,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(f:A->B) x";
  parse_term "\\u. if u = x then @y. T else (f:A->B) u"]),17,16,15,14,13,22,21,20,24;
      (!x'. x' = x \/ x' IN s ==> f x' IN t) /\
      (!x'. ~(x' = x \/ x' IN s) ==> f x' = (@y. T)) /\
      (!u v.
           (u = x \/ u IN s) /\ (v = x \/ v IN s) /\ f u = f v
           ==> u = v)
      ==> (?p1 p2.
               f = (\u. if u = x then p1 else p2 u) /\
               p1 IN t /\
               (!x. x IN s ==> p2 x IN t /\ ~(p2 x = p1)) /\
               (!x. ~(x IN s) ==> p2 x = (@y. T)) /\
               (!u v. u IN s /\ v IN s /\ p2 u = p2 v ==> u = v)) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),17,16,15,14,13,19;
      (!x'. x' IN x INSERT s ==> f x' IN t) /\
      (!x'. ~(x' IN x INSERT s) ==> f x' = (@y. T)) /\
      (!u v. u IN x INSERT s /\ v IN x INSERT s /\ f u = f v ==> u = v)
      ==> (?p1 p2.
               f = (\u. if u = x then p1 else p2 u) /\
               p1 IN t /\
               (!x. x IN s ==> p2 x IN t DELETE p1) /\
               (!x. ~(x IN s) ==> p2 x = (@y. T)) /\
               (!u v. u IN s /\ v IN s /\ p2 u = p2 v ==> u = v)) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; IN_DELETE]),17,16,15,14,13,25;
      !y g.
          f = (\u. if u = x then y else g u) /\
          y IN t /\
          (!x. x IN s ==> g x IN t /\ ~(g x = y)) /\
          (!x. ~(x IN s) ==> g x = (@y. T)) /\
          (!u v. u IN s /\ v IN s /\ g u = g v ==> u = v)
          ==> (!x'. x' = x \/ x' IN s ==> f x' IN t) /\
              (!x'. ~(x' = x \/ x' IN s) ==> f x' = (@y. T)) /\
              (!u v.
                   (u = x \/ u IN s) /\ (v = x \/ v IN s) /\ f u = f v
                   ==> u = v) [27]
      proof
        let y be B;
        let g be A->B;
        (!u v. u IN s /\ v IN s /\ g u = g v ==> u = v)
        ==> (!x. ~(x IN s) ==> g x = (@y. T))
        ==> (!x. x IN s ==> g x IN t /\ ~(g x = y))
        ==> y IN t
        ==> f = (\u. if u = x then y else g u)
        ==> (!x'. x' = x \/ x' IN s ==> f x' IN t) /\
            (!x'. ~(x' = x \/ x' IN s) ==> f x' = (@y. T)) /\
            (!u v.
                 (u = x \/ u IN s) /\ (v = x \/ v IN s) /\ f u = f v
                 ==> u = v) [28]
        proof
          assume !u v. u IN s /\ v IN s /\ g u = g v ==> u = v [29];
          assume !x. ~(x IN s) ==> g x = (@y. T) [30];
          assume !x. x IN s ==> g x IN t /\ ~(g x = y) [31];
          assume y IN t [32];
          assume f = (\u. if u = x then y else g u) [33];
          (!x'.
               x' = x \/ x' IN s
               ==> (\u. if u = x then y else g u) x' IN t) /\
          (!x'.
               ~(x' = x \/ x' IN s)
               ==> (\u. if u = x then y else g u) x' = (@y. T)) /\
          (!u v.
               (u = x \/ u IN s) /\
               (v = x \/ v IN s) /\
               (\u. if u = x then y else g u) u =
               (\u. if u = x then y else g u) v
               ==> u = v) [34]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [])),17,16,15,14,13,32,31,30,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),17,16,15,14,13,33,32,31,30,29,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),17,16,15,14,13,28;
      !p1 p2.
          f = (\u. if u = x then p1 else p2 u) /\
          p1 IN t /\
          (!x. x IN s ==> p2 x IN t /\ ~(p2 x = p1)) /\
          (!x. ~(x IN s) ==> p2 x = (@y. T)) /\
          (!u v. u IN s /\ v IN s /\ p2 u = p2 v ==> u = v)
          ==> (!x'. x' = x \/ x' IN s ==> f x' IN t) /\
              (!x'. ~(x' = x \/ x' IN s) ==> f x' = (@y. T)) /\
              (!u v.
                   (u = x \/ u IN s) /\ (v = x \/ v IN s) /\ f u = f v
                   ==> u = v) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:B"; parse_term "g:A->B"]),17,16,15,14,13,27;
      (?p1 p2.
           f = (\u. if u = x then p1 else p2 u) /\
           p1 IN t /\
           (!x. x IN s ==> p2 x IN t DELETE p1) /\
           (!x. ~(x IN s) ==> p2 x = (@y. T)) /\
           (!u v. u IN s /\ v IN s /\ p2 u = p2 v ==> u = v))
      ==> (!x'. x' IN x INSERT s ==> f x' IN t) /\
          (!x'. ~(x' IN x INSERT s) ==> f x' = (@y. T)) /\
          (!u v.
               u IN x INSERT s /\ v IN x INSERT s /\ f u = f v
               ==> u = v) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; IN_DELETE; LEFT_IMP_EXISTS_THM]),17,16,15,14,13,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (EQ_TAC),17,16,15,14,13,26,36;
    !x'.
    ((!x''. x'' IN x INSERT s ==> x' x'' IN t) /\
    (!x''. ~(x'' IN x INSERT s) ==> x' x'' = (@y. T)) /\
    (!u v. u IN x INSERT s /\ v IN x INSERT s /\ x' u = x' v ==> u = v)) =
    (?p1 p2.
    x' = (\u. if u = x then p1 else p2 u) /\
    p1 IN t /\
    (!x. x IN s ==> p2 x IN t DELETE p1) /\
    (!x. ~(x IN s) ==> p2 x = (@y. T)) /\
    (!u v. u IN s /\ v IN s /\ p2 u = p2 v ==> u = v)) [37]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "f:A->B")),17,16,15,14,13,18;
    !x'.
    ((!x''. x'' IN x INSERT s ==> x' x'' IN t) /\
    (!x''. ~(x'' IN x INSERT s) ==> x' x'' = (@y. T)) /\
    (!u v. u IN x INSERT s /\ v IN x INSERT s /\ x' u = x' v ==> u = v)) =
    (?p1 p2.
    x' = (\u. if u = x then p1 else p2 u) /\
    (?y g.
        p1 = y /\
        p2 = g /\
        y IN t /\
        (!x. x IN s ==> g x IN t DELETE y) /\
        (!x. ~(x IN s) ==> g x = (@y. T)) /\
        (!u v. u IN s /\ v IN s /\ g u = g v ==> u = v))) [38]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),17,16,15,14,13,37;
    !x'.
    (((!x''. x'' IN x INSERT s ==> x' x'' IN t) /\
    (!x''. ~(x'' IN x INSERT s) ==> x' x'' = (@y. T))) /\
    (!u v. u IN x INSERT s /\ v IN x INSERT s /\ x' u = x' v ==> u = v)) =
    (?x''.
    x' = (\(y,g) u. if u = x then y else g u) x'' /\
    (?y g.
        x'' = y,g /\
        y IN t /\
        ((!x. x IN s ==> g x IN t DELETE y) /\
         (!x. ~(x IN s) ==> g x = (@y. T))) /\
        (!u v. u IN s /\ v IN s /\ g u = g v ==> u = v))) [39]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; EXISTS_PAIR_THM; GSYM CONJ_ASSOC]),17,16,15,14,13,38;
    !x'.
    (((!x''. x'' IN x INSERT s ==> x' x'' IN t) /\
    (!x''. ~(x'' IN x INSERT s) ==> x' x'' = (@y. T))) /\
    (!u v. u IN x INSERT s /\ v IN x INSERT s /\ x' u = x' v ==> u = v)) =
    (?x''.
    x' = (\(y,g) u. if u = x then y else g u) x'' /\
    (?y g.
        (y IN t /\
         ((!x. x IN s ==> g x IN t DELETE y) /\
          (!x. ~(x IN s) ==> g x = (@y. T))) /\
         (!u v. u IN s /\ v IN s /\ g u = g v ==> u = v)) /\
        x'' = y,g)) [40]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b /\\ c) /\\ d <=> d /\\ a /\\ b /\\ c")]),17,16,15,14,13,39;
    {f | f IN x INSERT s --> t /\
    (!u v. u IN x INSERT s /\ v IN x INSERT s /\ f u = f v ==> u = v)} =
    IMAGE (\(y,g) u. if u = x then y else g u)
    {y,g | y IN t /\
    g IN
    {f | f IN s --> t DELETE y /\
      (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)}} [41]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; funspace; IN_ELIM_THM]),17,16,15,14,13,40;
    !p1 p1' p2 p2'.
    (p1 IN t /\
    ((!x. x IN s ==> p2 x IN t /\ ~(p2 x = p1)) /\
    (!x. ~(x IN s) ==> p2 x = (@y. T))) /\
    (!u v. u IN s /\ v IN s /\ p2 u = p2 v ==> u = v)) /\
    (p1' IN t /\
    ((!x. x IN s ==> p2' x IN t /\ ~(p2' x = p1')) /\
    (!x. ~(x IN s) ==> p2' x = (@y. T))) /\
    (!u v. u IN s /\ v IN s /\ p2' u = p2' v ==> u = v)) /\
    (!x'. (if x' = x then p1 else p2 x') = (if x' = x then p1' else p2' x'))
    ==> p1 = p1' /\ (!x. p2 x = p2' x) [42]
    proof
      let p1 p1' be B;
      let p2 p2' be A->B;
      (!x'.
           (if x' = x then p1 else p2 x') =
           (if x' = x then p1' else p2' x'))
      ==> (!u v. u IN s /\ v IN s /\ p2' u = p2' v ==> u = v)
      ==> (!x. ~(x IN s) ==> p2' x = (@y. T))
      ==> (!x. x IN s ==> p2' x IN t /\ ~(p2' x = p1'))
      ==> p1' IN t
      ==> (!u v. u IN s /\ v IN s /\ p2 u = p2 v ==> u = v)
      ==> (!x. ~(x IN s) ==> p2 x = (@y. T))
      ==> (!x. x IN s ==> p2 x IN t /\ ~(p2 x = p1))
      ==> p1 IN t
      ==> p1 = p1' /\ (!x. p2 x = p2' x) [43]
      proof
        assume !x'.
                   (if x' = x then p1 else p2 x') =
                   (if x' = x then p1' else p2' x') [44];
        assume !u v. u IN s /\ v IN s /\ p2' u = p2' v ==> u = v [45];
        assume !x. ~(x IN s) ==> p2' x = (@y. T) [46];
        assume !x. x IN s ==> p2' x IN t /\ ~(p2' x = p1') [47];
        assume p1' IN t [48];
        assume !u v. u IN s /\ v IN s /\ p2 u = p2 v ==> u = v [49];
        assume !x. ~(x IN s) ==> p2 x = (@y. T) [50];
        assume !x. x IN s ==> p2 x IN t /\ ~(p2 x = p1) [51];
        assume p1 IN t [52];
        p1 = p1' [53]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_INSERT]),17,16,15,14,13,52,51,50,49,48,47,46,45,44;
        !u. p2 u = p2' u [54]
        proof
          let u be A;
          u = x ==> p2 u = p2' u [55]
          proof
            assume u = x [56];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,52,51,50,49,48,47,46,45,44,56;
          ~(u = x) ==> p2 u = p2' u [57]
          proof
            assume ~(u = x) [58];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,52,51,50,49,48,47,46,45,44,58;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u:A = x")),17,16,15,14,13,52,51,50,49,48,47,46,45,44,55,57;
        !x. p2 x = p2' x [59]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:A")),17,16,15,14,13,52,51,50,49,48,47,46,45,44,54;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),17,16,15,14,13,52,51,50,49,48,47,46,45,44,53,59;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),17,16,15,14,13,43;
    !p1 p2 p1' p2'.
    (p1 IN t /\
    ((!x. x IN s ==> p2 x IN t /\ ~(p2 x = p1)) /\
    (!x. ~(x IN s) ==> p2 x = (@y. T))) /\
    (!u v. u IN s /\ v IN s /\ p2 u = p2 v ==> u = v)) /\
    (p1' IN t /\
    ((!x. x IN s ==> p2' x IN t /\ ~(p2' x = p1')) /\
    (!x. ~(x IN s) ==> p2' x = (@y. T))) /\
    (!u v. u IN s /\ v IN s /\ p2' u = p2' v ==> u = v)) /\
    (!x'. (if x' = x then p1 else p2 x') = (if x' = x then p1' else p2' x'))
    ==> p1 = p1' /\ (!x. p2 x = p2' x) [60]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),17,16,15,14,13,42;
    !p1 p2 p1' p2'.
    (p1 IN t /\
    p2 IN s --> t DELETE p1 /\
    (!u v. u IN s /\ v IN s /\ p2 u = p2 v ==> u = v)) /\
    (p1' IN t /\
    p2' IN s --> t DELETE p1' /\
    (!u v. u IN s /\ v IN s /\ p2' u = p2' v ==> u = v)) /\
    (\u. if u = x then p1 else p2 u) = (\u. if u = x then p1' else p2' u)
    ==> p1 = p1' /\ p2 = p2' [61]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; funspace; IN_ELIM_THM; IN_INSERT; IN_DELETE]),17,16,15,14,13,60;
    !p1 p2 p1' p2'.
    (?y g.
    p1 = y /\
    p2 = g /\
    y IN t /\
    g IN s --> t DELETE y /\
    (!u v. u IN s /\ v IN s /\ g u = g v ==> u = v)) /\
    (?y g.
    p1' = y /\
    p2' = g /\
    y IN t /\
    g IN s --> t DELETE y /\
    (!u v. u IN s /\ v IN s /\ g u = g v ==> u = v)) /\
    (\u. if u = x then p1 else p2 u) = (\u. if u = x then p1' else p2' u)
    ==> p1 = p1' /\ p2 = p2' [62]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),17,16,15,14,13,61;
    !p1 p2 p1' p2'.
    (?y g.
    p1,p2 = y,g /\
    y IN t /\
    g IN s --> t DELETE y /\
    (!u v. u IN s /\ v IN s /\ g u = g v ==> u = v)) /\
    (?y g.
    p1',p2' = y,g /\
    y IN t /\
    g IN s --> t DELETE y /\
    (!u v. u IN s /\ v IN s /\ g u = g v ==> u = v)) /\
    (\u. if u = x then p1 else p2 u) = (\u. if u = x then p1' else p2' u)
    ==> p1,p2 = p1',p2' [63]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; EXISTS_PAIR_THM; GSYM CONJ_ASSOC]),17,16,15,14,13,62;
    !p1 p2 p1' p2'.
    (?y g.
    (y IN t /\
    g IN s --> t DELETE y /\
    (!u v. u IN s /\ v IN s /\ g u = g v ==> u = v)) /\
    p1,p2 = y,g) /\
    (?y g.
    (y IN t /\
    g IN s --> t DELETE y /\
    (!u v. u IN s /\ v IN s /\ g u = g v ==> u = v)) /\
    p1',p2' = y,g) /\
    (\u. if u = x then p1 else p2 u) = (\u. if u = x then p1' else p2' u)
    ==> p1,p2 = p1',p2' [64]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ d <=> d /\\ a /\\ b")]),17,16,15,14,13,63;
    !x' y.
    x' IN
    {y,g | y IN t /\
     g IN
     {f | f IN s --> t DELETE y /\
          (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)}} /\
    y IN
    {y,g | y IN t /\
     g IN
     {f | f IN s --> t DELETE y /\
          (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)}} /\
    (\(y,g) u. if u = x then y else g u) x' =
    (\(y,g) u. if u = x then y else g u) y
    ==> x' = y [65]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_THM]),17,16,15,14,13,64;
    n = 0
    ==> (if n < SUC (CARD s) then 0 else FACT n DIV FACT (n - SUC (CARD s))) =
    n *
    (if n - 1 < CARD s then 0 else FACT (n - 1) DIV FACT (n - 1 - CARD s)) [66]
    proof
      assume n = 0 [67];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; LT_0]),17,16,15,13,67;
    ~(n = 0)
    ==> (if n < SUC (CARD s) then 0 else FACT n DIV FACT (n - SUC (CARD s))) =
    n *
    (if n - 1 < CARD s then 0 else FACT (n - 1) DIV FACT (n - 1 - CARD s)) [68]
    proof
      assume ~(n = 0) [69];
      n < SUC (CARD s)
      ==> 0 =
          n * (if T then 0 else FACT (n - 1) DIV FACT (n - 1 - CARD s)) [70]
      proof
        assume n < SUC (CARD s) [71];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES]),17,16,15,13,69,71;
      ~(n < SUC (CARD s))
      ==> FACT n DIV FACT (n - SUC (CARD s)) =
          n * (if F then 0 else FACT (n - 1) DIV FACT (n - 1 - CARD s)) [72]
      proof
        assume ~(n < SUC (CARD s)) [73];
        ~(0 = 0)
        ==> FACT 0 DIV FACT (0 - 1 - CARD s) =
            0 * FACT (0 - 1) DIV FACT (0 - 1 - CARD s) [74]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [FACT; SUC_SUB1]),17,16,15,13,73;
        !n'.
            (~(n' = 0)
             ==> FACT n' DIV FACT (n' - 1 - CARD s) =
                 n' * FACT (n' - 1) DIV FACT (n' - 1 - CARD s))
            ==> ~(SUC n' = 0)
            ==> FACT (SUC n') DIV FACT (SUC n' - 1 - CARD s) =
                SUC n' *
                FACT (SUC n' - 1) DIV FACT (SUC n' - 1 - CARD s) [75]
        proof
          let n' be num;
          assume ~(n' = 0)
                 ==> FACT n' DIV FACT (n' - 1 - CARD s) =
                     n' * FACT (n' - 1) DIV FACT (n' - 1 - CARD s) [76];
          ~(SUC n' = 0)
          ==> (SUC n' * FACT n') DIV FACT (n' - CARD s) =
              SUC n' * FACT n' DIV FACT (n' - CARD s) [77]
          proof
            assume ~(SUC n' = 0) [78];
            n' - CARD s <= n' [79]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),17,16,15,13,73,76,78;
            FACT n' =
            FACT n' DIV FACT (n' - CARD s) * FACT (n' - CARD s) [80]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FACT_DIV_MULT),17,16,15,13,73,76,78,79;
            SUC n' * FACT n' =
            SUC n' *
            FACT n' DIV FACT (n' - CARD s) *
            FACT (n' - CARD s) [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),17,16,15,13,73,76,78,80;
            SUC n' * FACT n' =
            (SUC n' * FACT n' DIV FACT (n' - CARD s)) *
            FACT (n' - CARD s) +
            0 /\
            0 < FACT (n' - CARD s) [82]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; FACT_LT; GSYM MULT_ASSOC]),17,16,15,13,73,76,78,81;
            ?r.
                SUC n' * FACT n' =
                (SUC n' * FACT n' DIV FACT (n' - CARD s)) *
                FACT (n' - CARD s) +
                r /\
                r < FACT (n' - CARD s) [83]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),17,16,15,13,73,76,78,82;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIV_UNIQ),17,16,15,13,73,76,78,83;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FACT; SUC_SUB1]),17,16,15,13,73,76,77;
        !n.
            ~(n = 0)
            ==> FACT n DIV FACT (n - 1 - CARD s) =
                n * FACT (n - 1) DIV FACT (n - 1 - CARD s) [84]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),17,16,15,13,73,74,75;
        ~(n = 0)
        ==> FACT n DIV FACT (n - 1 - CARD s) =
            n * FACT (n - 1) DIV FACT (n - 1 - CARD s) [85]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),17,16,15,13,73,84;
        FACT n DIV FACT (n - 1 - CARD s) =
        n * FACT (n - 1) DIV FACT (n - 1 - CARD s) [86]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(n = 0)")),17,16,15,13,69,73,85;
        FACT n DIV FACT (n - SUC (CARD s)) =
        n * FACT (n - 1) DIV FACT (n - 1 - CARD s) [87]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "n - SUC(m) = n - 1 - m")]),17,16,15,13,69,73,86;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),17,16,15,13,69,73,87;
      (if n < SUC (CARD s)
       then 0
       else FACT n DIV FACT (n - SUC (CARD s))) =
      n *
      (if n < SUC (CARD s)
       then 0
       else FACT (n - 1) DIV FACT (n - 1 - CARD s)) [88]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),17,16,15,13,69,70,72;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "~(n = 0) ==> (n - 1 < m <=> n < SUC m)")]),17,16,15,13,69,88;
    (if n < SUC (CARD s) then 0 else FACT n DIV FACT (n - SUC (CARD s))) =
    n * (if n - 1 < CARD s then 0 else FACT (n - 1) DIV FACT (n - 1 - CARD s)) [89]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),17,16,15,13,66,68;
    !y.
    y IN t
    ==> {f | f IN s --> t DELETE y /\
       (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)} HAS_SIZE
    (if n - 1 < CARD s then 0 else FACT (n - 1) DIV FACT (n - 1 - CARD s)) [90]
    proof
      let y be B;
      y IN t
      ==> {f | f IN s --> t DELETE y /\
               (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)} HAS_SIZE
          (if n - 1 < CARD s
           then 0
           else FACT (n - 1) DIV FACT (n - 1 - CARD s)) [91]
      proof
        assume y IN t [92];
        y IN t
        ==> FINITE t /\ CARD t = n
        ==> CARD s = CARD s /\ t DELETE y HAS_SIZE n - 1 [93]
        proof
          assume y IN t [94];
          assume FINITE t /\ CARD t = n [95];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [HAS_SIZE; FINITE_DELETE; CARD_DELETE]),16,15,95,94;
        CARD s = CARD s /\ t DELETE y HAS_SIZE n - 1 [96]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [HAS_SIZE])),16,15,13,92,93;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),17,16,15,13,92,96;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),17,16,15,13,91;
    t HAS_SIZE n /\
    (!y.
    y IN t
    ==> {f | f IN s --> t DELETE y /\
        (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)} HAS_SIZE
    (if n - 1 < CARD s
     then 0
     else FACT (n - 1) DIV FACT (n - 1 - CARD s))) [97]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,15,13,90;
    {y,g | y IN t /\
    g IN
    {f | f IN s --> t DELETE y /\
      (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)}} HAS_SIZE
    n * (if n - 1 < CARD s then 0 else FACT (n - 1) DIV FACT (n - 1 - CARD s)) [98]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_PRODUCT_DEPENDENT),17,16,15,13,97;
    {y,g | y IN t /\
    g IN
    {f | f IN s --> t DELETE y /\
      (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)}} HAS_SIZE
    (if n < SUC (CARD s) then 0 else FACT n DIV FACT (n - SUC (CARD s))) [99] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(if n < SUC (CARD s) then 0 else FACT n DIV FACT (n - SUC (CARD s))) =\n    n * (if (n - 1) < CARD(s:A->bool) then 0\n         else FACT(n - 1) DIV FACT (n - 1 - CARD s))")
  SUBST1_TAC),17,16,15,13,89,98;
    {y,g | y IN t /\
    g IN
    {f | f IN s --> t DELETE y /\
      (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)}} HAS_SIZE
    (if n < CARD (x INSERT s) then 0 else FACT n DIV FACT (n - CARD (x INSERT s))) [100]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; EXP]),17,16,15,13,99;
    {y,g | y IN t /\
    g IN
    {f | f IN s --> t DELETE y /\
      (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)}} HAS_SIZE
    (if n < m then 0 else FACT n DIV FACT (n - m)) [101]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),17,16,15,14,13,100;
    (!x' y.
    x' IN
    {y,g | y IN t /\
      g IN
      {f | f IN s --> t DELETE y /\
           (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)}} /\
    y IN
    {y,g | y IN t /\
      g IN
      {f | f IN s --> t DELETE y /\
           (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)}} /\
    (\(y,g) u. if u = x then y else g u) x' =
    (\(y,g) u. if u = x then y else g u) y
    ==> x' = y) /\
    {y,g | y IN t /\
    g IN
    {f | f IN s --> t DELETE y /\
      (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)}} HAS_SIZE
    (if n < m then 0 else FACT n DIV FACT (n - m)) [102]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),17,16,15,14,13,65,101;
    IMAGE (\(y,g) u. if u = x then y else g u)
    {y,g | y IN t /\
    g IN
    {f | f IN s --> t DELETE y /\
      (!u v. u IN s /\ v IN s /\ f u = f v ==> u = v)}} HAS_SIZE
    (if n < m then 0 else FACT n DIV FACT (n - m)) [103]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),17,16,15,14,13,102;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{f | f IN (x INSERT s) --> t /\\\n    (!u v. u IN (x INSERT s) /\\ v IN (x INSERT s) /\\ f u = f v ==> u = v)} =\n        IMAGE (\\(y:B,g) u:A. if u = x then y else g(u))\n              {y,g | y IN t /\\\n                     g IN {f | f IN (s --> (t DELETE y)) /\\\n                               !u v. u IN s /\\ v IN s /\\ f u = f v ==> u = v}}")
  SUBST1_TAC),17,16,15,14,13,41,103;
  !x (s :A->bool).
      (!(t :B->bool).
       !m n.
           CARD (s :A->bool) = m /\ t HAS_SIZE n
           ==> {f | f IN (s :A->bool) --> t /\
                    (!x y.
                         x IN (s :A->bool) /\
                         y IN (s :A->bool) /\
                         f x = f y
                         ==> x = y)} HAS_SIZE
               (if n < m then 0 else FACT n DIV FACT (n - m))) /\
      ~(x IN (s :A->bool)) /\
      FINITE (s :A->bool)
      ==> (!(t :B->bool).
           !m n.
               CARD (x INSERT (s :A->bool)) = m /\ t HAS_SIZE n
               ==> {f | f IN x INSERT (s :A->bool) --> t /\
                        (!x' y.
                             x' IN x INSERT (s :A->bool) /\
                             y IN x INSERT (s :A->bool) /\
                             f x' = f y
                             ==> x' = y)} HAS_SIZE
                   (if n < m then 0 else FACT n DIV FACT (n - m))) [104]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),12;
  !x (s :A->bool).
      (!(t :B->bool).
       !m n.
           CARD (s :A->bool) = m /\ FINITE t /\ CARD t = n
           ==> FINITE
               {f | f IN (s :A->bool) --> t /\
                    (!x y.
                         x IN (s :A->bool) /\
                         y IN (s :A->bool) /\
                         f x = f y
                         ==> x = y)} /\
               CARD
               {f | f IN (s :A->bool) --> t /\
                    (!x y.
                         x IN (s :A->bool) /\
                         y IN (s :A->bool) /\
                         f x = f y
                         ==> x = y)} =
               (if n < m then 0 else FACT n DIV FACT (n - m))) /\
      ~(x IN (s :A->bool)) /\
      FINITE (s :A->bool)
      ==> (!(t :B->bool).
           !m n.
               CARD (x INSERT (s :A->bool)) = m /\
               FINITE t /\
               CARD t = n
               ==> FINITE
                   {f | f IN x INSERT (s :A->bool) --> t /\
                        (!x' y.
                             x' IN x INSERT (s :A->bool) /\
                             y IN x INSERT (s :A->bool) /\
                             f x' = f y
                             ==> x' = y)} /\
                   CARD
                   {f | f IN x INSERT (s :A->bool) --> t /\
                        (!x' y.
                             x' IN x INSERT (s :A->bool) /\
                             y IN x INSERT (s :A->bool) /\
                             f x' = f y
                             ==> x' = y)} =
                   (if n < m then 0 else FACT n DIV FACT (n - m))) [105]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM HAS_SIZE]),104;
  (!t m n.
       CARD ({} :A->bool) = m /\ FINITE t /\ CARD t = n
       ==> FINITE
           {f | f IN ({} :A->bool) --> t /\
                (!(x :A).
                 !y.
                     x IN ({} :A->bool) /\
                     y IN ({} :A->bool) /\
                     f x = (f y :B)
                     ==> x = y)} /\
           CARD
           {f | f IN ({} :A->bool) --> t /\
                (!(x :A).
                 !y.
                     x IN ({} :A->bool) /\
                     y IN ({} :A->bool) /\
                     f x = (f y :B)
                     ==> x = y)} =
           (if n < m then 0 else FACT n DIV FACT (n - m))) /\
  (!(x :A).
   !s.
       (!t m n.
            CARD s = m /\ FINITE t /\ CARD t = n
            ==> FINITE
                {f | f IN s --> t /\
                     (!(x :A).
                      !y. x IN s /\ y IN s /\ f x = (f y :B) ==> x = y)} /\
                CARD
                {f | f IN s --> t /\
                     (!(x :A).
                      !y. x IN s /\ y IN s /\ f x = (f y :B) ==> x = y)} =
                (if n < m then 0 else FACT n DIV FACT (n - m))) /\
       ~(x IN s) /\
       FINITE s
       ==> (!t m n.
                CARD (x INSERT s) = m /\ FINITE t /\ CARD t = n
                ==> FINITE
                    {f | f IN x INSERT s --> t /\
                         (!x' y.
                              x' IN x INSERT s /\
                              y IN x INSERT s /\
                              f x' = (f y :B)
                              ==> x' = y)} /\
                    CARD
                    {f | f IN x INSERT s --> t /\
                         (!x' y.
                              x' IN x INSERT s /\
                              y IN x INSERT s /\
                              f x' = (f y :B)
                              ==> x' = y)} =
                    (if n < m then 0 else FACT n DIV FACT (n - m)))) [106]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),11,105;
  (!(s :A->bool).
   FINITE s
   ==> (!(t :B->bool).
        !m n.
            CARD s = m /\ FINITE t /\ CARD t = n
            ==> FINITE
                {f | f IN s --> t /\
                     (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)} /\
                CARD
                {f | f IN s --> t /\
                     (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)} =
                (if n < m then 0 else FACT n DIV FACT (n - m)))) [107]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),106;
  (!(s :A->bool).
   (!(t :B->bool).
    !m n.
        FINITE s
        ==> CARD s = m /\ FINITE t /\ CARD t = n
        ==> FINITE
            {f | f IN s --> t /\
                 (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)} /\
            CARD
            {f | f IN s --> t /\
                 (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)} =
            (if n < m then 0 else FACT n DIV FACT (n - m)))) [108]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),107;
  (!(s :A->bool).
   (!(t :B->bool).
    !m n.
        FINITE s /\ CARD s = m /\ FINITE t /\ CARD t = n
        ==> FINITE
            {f | f IN s --> t /\
                 (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)} /\
            CARD
            {f | f IN s --> t /\
                 (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)} =
            (if n < m then 0 else FACT n DIV FACT (n - m)))) [109]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),108;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE; GSYM CONJ_ASSOC]),109;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* So the actual birthday result.                                            *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_DIFF = Miz3_inline.prove
 (`!s t:A->bool m n.
        s SUBSET t /\ s HAS_SIZE m /\ t HAS_SIZE n
        ==> (t DIFF s) HAS_SIZE (n - m)`,
  ("@binding:100/birthday.ml:167:4:HAS_SIZE_DIFF:0", {miz|!(s:A->bool) t m n. (s SUBSET t /\ s HAS_SIZE m /\ t HAS_SIZE n ==> t DIFF s HAS_SIZE n - m)
proof
  (!(s :A->bool).
   forall t m n.
       s SUBSET t /\ (FINITE s /\ CARD s = m) /\ FINITE t /\ CARD t = n
       ==> CARD (t DIFF s) = n - m) [sufficient]
  proof
    let s t be A->bool;
    let m n be num;
    now [sufficient2]
      assume s SUBSET t [hyp];
      thus (FINITE s /\ CARD s = m) /\ FINITE t /\ CARD t = n
      ==> CARD (t DIFF s) = n - m
      proof
        now [sufficient3]
          assume FINITE s [hyp2];
          assume CARD s = m [hyp3];
          assume FINITE t [hyp4];
          thus CARD t = n ==> CARD (t DIFF s) = n - m
          proof
            t = s UNION t DIFF s [fact] by MATCH_MP (SET_RULE `s SUBSET t ==> t = s UNION (t DIFF s)`), hyp;
            CARD (t DIFF s) = CARD (s UNION t DIFF s) - CARD s [sufficient7] by ASM_SIMP_TAC
              [CARD_UNION;
              FINITE_DIFF;
              ADD_SUB2;
              SET_RULE `s INTER (t DIFF s) = {}`], hyp2, hyp4;
            t = s UNION t DIFF s ==> CARD (t DIFF s) = CARD t - CARD s [sufficient6] by DISCH_THEN (fun th -> GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [th]), hyp, hyp2, hyp4, sufficient7;
            CARD (t DIFF s) = CARD t - CARD s [sufficient5] by MATCH_MP_TAC, sufficient6, fact;
            CARD (t DIFF s) = CARD t - m [sufficient4] by FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM), hyp, hyp2, hyp3, hyp4, sufficient5;
          qed by DISCH_THEN ((o) SUBST_ALL_TAC SYM), hyp, hyp2, hyp3, hyp4, sufficient4;
        end;
      qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)), hyp, sufficient3;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient2;
qed by SIMP_TAC [HAS_SIZE; FINITE_DIFF], sufficient;
|miz}));;

let BIRTHDAY_THM = Miz3_inline.prove
 (`!s:A->bool t:B->bool m n.
        s HAS_SIZE m /\ t HAS_SIZE n
        ==> {f | f IN (s --> t) /\
                 ?x y. x IN s /\ y IN s /\ ~(x = y) /\ f(x) = f(y)}
            HAS_SIZE (if m <= n then (n EXP m) - (FACT n) DIV (FACT(n - m))
                      else n EXP m)`,
  ("@binding:100/birthday.ml:181:4:BIRTHDAY_THM:0", {miz|!(s:A->bool) (t:B->bool) m n. (s HAS_SIZE m /\ t HAS_SIZE n
==> {f | f IN s --> t /\
         (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} HAS_SIZE
    (if m <= n then n EXP m - FACT n DIV FACT (n - m) else n EXP m))
proof
  let s be A->bool;
  let t be B->bool;
  let m n be num;
  assume s HAS_SIZE m /\ t HAS_SIZE n [hyp];
  {f | f IN s --> t /\
       (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)} SUBSET
  s --> t /\
  {f | f IN s --> t /\
       (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)} HAS_SIZE
  (if n < m then 0 else FACT n DIV FACT (n - m)) /\
  s --> t HAS_SIZE n EXP m [sufficient3] by (ASM_SIMP_TAC [HAS_SIZE_FUNSPACE_INJECTIVE; HAS_SIZE_FUNSPACE] THEN SIMP_TAC [SUBSET; IN_ELIM_THM]), hyp;
  (s --> t) DIFF
  {f | f IN s --> t /\
       (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)} HAS_SIZE
  n EXP m - (if n < m then 0 else FACT n DIV FACT (n - m)) [sufficient2] by MATCH_MP_TAC HAS_SIZE_DIFF, sufficient3;
  (s --> t) DIFF
  {f | f IN s --> t /\
       (forall x y. x IN s /\ y IN s /\ f x = f y ==> x = y)} HAS_SIZE
  (if m <= n then n EXP m - FACT n DIV FACT (n - m) else n EXP m) [sufficient] by REWRITE_TAC
    [ARITH_RULE
       `(if a <= b then x - y else x) = x - (if b < a then 0 else y)`], sufficient2;
qed by REWRITE_TAC
  [SET_RULE
     `{f:A->B | f IN (s --> t) /\
              ?x y. x IN s /\ y IN s /\ ~(x = y) /\ f(x) = f(y)} =
    (s --> t) DIFF
    {f | f IN (s --> t) /\
                 (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)}`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The usual explicit instantiation.                                         *)
(* ------------------------------------------------------------------------- *)

let FACT_DIV_SIMP = Miz3_inline.prove
 (`!m n. m < n
         ==> (FACT n) DIV (FACT m) = n * FACT(n - 1) DIV FACT(m)`,
  ("@binding:100/birthday.ml:205:4:FACT_DIV_SIMP:0", {miz|forall m n. m < n ==> FACT n DIV FACT m = n * FACT (n - 1) DIV FACT m
proof
  let m be num;
  forall d.
      FACT (m + SUC d) DIV FACT m = (m + SUC d) * FACT (m + d) DIV FACT m [sufficient4]
  proof
    let d be num;
    exists r.
        FACT (m + SUC d) =
        ((m + SUC d) * FACT (m + d) DIV FACT m) * FACT m + r /\
        r < FACT m [sufficient5]
    proof
      take 0;
      FACT (m + SUC d) = ((m + SUC d) * FACT (m + d) DIV FACT m) * FACT m [sufficient6] by (SIMP_TAC [GSYM MULT_ASSOC; GSYM FACT_DIV_MULT; LE_ADD] THEN REWRITE_TAC [ADD_CLAUSES; FACT]);
    qed by REWRITE_TAC [FACT_LT; ARITH_RULE `x + 0 = x`], sufficient6;
  qed by MATCH_MP_TAC DIV_UNIQ, sufficient5;
  forall d.
      FACT (m + SUC d) DIV FACT m =
      (m + SUC d) * FACT ((m + SUC d) - 1) DIV FACT m [sufficient3] by REWRITE_TAC [ARITH_RULE `(m + SUC d) - 1 = m + d`; ADD_SUB2], sufficient4;
  forall d n.
      n = m + SUC d ==> FACT n DIV FACT m = n * FACT (n - 1) DIV FACT m [sufficient2] by SIMP_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL], sufficient3;
  forall n d.
      n = m + SUC d ==> FACT n DIV FACT m = n * FACT (n - 1) DIV FACT m [sufficient] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
qed by REWRITE_TAC [LT_EXISTS; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let BIRTHDAY_THM_EXPLICIT = Miz3_inline.prove
 (`!s t. s HAS_SIZE 23 /\ t HAS_SIZE 365
         ==> 2 * CARD {f | f IN (s --> t) /\
                           ?x y. x IN s /\ y IN s /\ ~(x = y) /\ f(x) = f(y)}
             >= CARD (s --> t)`,
  ("@binding:100/birthday.ml:218:4:BIRTHDAY_THM_EXPLICIT:0", {miz|!(s:?144075->bool) (t:?144071->bool). (s HAS_SIZE 23 /\ t HAS_SIZE 365
==> 2 *
    CARD
    {f | f IN s --> t /\
         (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} >=
    CARD (s --> t))
proof
  let s be ?144075->bool;
  let t be ?144071->bool;
  assume s HAS_SIZE 23 /\ t HAS_SIZE 365 [hyp];
  {f | f IN s --> t /\
       (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} HAS_SIZE
  (if 23 <= 365
   then 365 EXP 23 - FACT 365 DIV FACT (365 - 23)
   else 365 EXP 23) [fact] by MATCH_MP BIRTHDAY_THM, hyp;
  s --> t HAS_SIZE 365 EXP 23 [fact2] by MATCH_MP HAS_SIZE_FUNSPACE, hyp;
  FINITE (s --> t) /\ CARD (s --> t) = 365 EXP 23
  ==> FINITE
      {f | f IN s --> t /\
           (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} /\
      CARD
      {f | f IN s --> t /\
           (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} =
      365 EXP 23 -
      365 *
      364 *
      363 *
      362 *
      361 *
      360 *
      359 *
      358 *
      357 *
      356 *
      355 *
      354 *
      353 *
      352 *
      351 *
      350 *
      349 *
      348 *
      347 *
      346 *
      345 *
      344 *
      343 *
      1
  ==> 2 *
      CARD
      {f | f IN s --> t /\
           (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} >=
      CARD (s --> t) [sufficient6]
  proof
    assume FINITE (s --> t) /\ CARD (s --> t) = 365 EXP 23 [hyp2];
    assume FINITE
    {f | f IN s --> t /\
         (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} /\
    CARD
    {f | f IN s --> t /\
         (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} =
    365 EXP 23 -
    365 *
    364 *
    363 *
    362 *
    361 *
    360 *
    359 *
    358 *
    357 *
    356 *
    355 *
    354 *
    353 *
    352 *
    351 *
    350 *
    349 *
    348 *
    347 *
    346 *
    345 *
    344 *
    343 *
    1 [hyp3];
  qed by (ASM_REWRITE_TAC [] THEN CONV_TAC NUM_REDUCE_CONV), hyp, hyp2, hyp3;
  s --> t HAS_SIZE 365 EXP 23
  ==> {f | f IN s --> t /\
           (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} HAS_SIZE
      365 EXP 23 -
      365 *
      364 *
      363 *
      362 *
      361 *
      360 *
      359 *
      358 *
      357 *
      356 *
      355 *
      354 *
      353 *
      352 *
      351 *
      350 *
      349 *
      348 *
      347 *
      346 *
      345 *
      344 *
      343 *
      1
  ==> 2 *
      CARD
      {f | f IN s --> t /\
           (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} >=
      CARD (s --> t) [sufficient5] by REWRITE_TAC [HAS_SIZE], sufficient6;
  s --> t HAS_SIZE 365 EXP 23
  ==> {f | f IN s --> t /\
           (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} HAS_SIZE
      365 EXP 23 -
      365 *
      364 *
      363 *
      362 *
      361 *
      360 *
      359 *
      358 *
      357 *
      356 *
      355 *
      354 *
      353 *
      352 *
      351 *
      350 *
      349 *
      348 *
      347 *
      346 *
      345 *
      344 *
      343 *
      FACT 342 DIV FACT 342
  ==> 2 *
      CARD
      {f | f IN s --> t /\
           (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} >=
      CARD (s --> t) [sufficient4] by SIMP_TAC [DIV_REFL; GSYM LT_NZ; FACT_LT], hyp, sufficient5;
  s --> t HAS_SIZE 365 EXP 23
  ==> {f | f IN s --> t /\
           (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} HAS_SIZE
      (if 23 <= 365
       then 365 EXP 23 - FACT 365 DIV FACT 342
       else 365 EXP 23)
  ==> 2 *
      CARD
      {f | f IN s --> t /\
           (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} >=
      CARD (s --> t) [sufficient3] by REPEAT
    (CHANGED_TAC
       (then_ (SIMP_TAC [FACT_DIV_SIMP; ARITH_LE; ARITH_LT])
          (CONV_TAC (ONCE_DEPTH_CONV NUM_SUB_CONV)))), hyp, sufficient4;
  s --> t HAS_SIZE 365 EXP 23
  ==> {f | f IN s --> t /\
           (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} HAS_SIZE
      (if 23 <= 365
       then 365 EXP 23 - FACT 365 DIV FACT (365 - 23)
       else 365 EXP 23)
  ==> 2 *
      CARD
      {f | f IN s --> t /\
           (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} >=
      CARD (s --> t) [sufficient2] by CONV_TAC (ONCE_DEPTH_CONV NUM_SUB_CONV), hyp, sufficient3;
  {f | f IN s --> t /\
       (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} HAS_SIZE
  (if 23 <= 365
   then 365 EXP 23 - FACT 365 DIV FACT (365 - 23)
   else 365 EXP 23)
  ==> 2 *
      CARD
      {f | f IN s --> t /\
           (exists x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y)} >=
      CARD (s --> t) [sufficient] by MATCH_MP_TAC, sufficient2, fact2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

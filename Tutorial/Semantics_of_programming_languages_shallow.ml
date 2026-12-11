let assign = new_definition
  `Assign (f:S->S) (q:S->bool) = q o f`;;

parse_as_infix(";;",(18,"right"));;

let sequence = new_definition
 `(c1:(S->bool)->(S->bool)) ;; (c2:(S->bool)->(S->bool)) = c1 o c2`;;

let if_def = new_definition
 `If e (c:(S->bool)->(S->bool)) q = {s | if e s then c q s else q s}`;;

let ite_def = new_definition
 `Ite e (c1:(S->bool)->(S->bool)) c2 q =
    {s | if e s then c1 q s else c2 q s}`;;

let while_RULES,while_INDUCT,while_CASES = new_inductive_definition
         `!q s. If e (c ;; while e c) q s ==> while e c q s`;;

let while_def = new_definition
 `While e c q =
    {s | !w. (!s:S. (if e(s) then c w s else q s) ==> w s) ==> w s}`;;

let monotonic = new_definition
 `monotonic c <=> !q q'. q SUBSET q' ==> (c q) SUBSET (c q')`;;

let MONOTONIC_ASSIGN = Miz3_inline.prove
 (`monotonic (Assign f)`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:26:4:MONOTONIC_ASSIGN:0", {miz|parameter f be ?143103->?143103;
monotonic (Assign f) by SIMP_TAC [monotonic; assign; SUBSET; o_THM; IN];
|miz}));;

let MONOTONIC_IF = Miz3_inline.prove
 (`monotonic c ==> monotonic (If e c)`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:30:4:MONOTONIC_IF:0", {miz|parameter e be ?143109->bool;
parameter c be (?143109->bool)->?143109->bool;
monotonic c ==> monotonic (If e c) by (REWRITE_TAC [monotonic; if_def] THEN SET_TAC []);
|miz}));;

let MONOTONIC_ITE = Miz3_inline.prove
 (`monotonic c1 /\ monotonic c2 ==> monotonic (Ite e c1 c2)`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:34:4:MONOTONIC_ITE:0", {miz|parameter e be ?143126->bool;
parameter c1 c2 be (?143126->bool)->?143126->bool;
monotonic c1 /\ monotonic c2 ==> monotonic (Ite e c1 c2) by (REWRITE_TAC [monotonic; ite_def] THEN SET_TAC []);
|miz}));;

let MONOTONIC_SEQ = Miz3_inline.prove
 (`monotonic c1 /\ monotonic c2 ==> monotonic (c1 ;; c2)`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:38:4:MONOTONIC_SEQ:0", {miz|parameter c1 c2 be (?143144->bool)->?143144->bool;
monotonic c1 /\ monotonic c2 ==> monotonic (c1 ;; c2) by (REWRITE_TAC [monotonic; sequence; o_THM] THEN SET_TAC []);
|miz}));;

let MONOTONIC_WHILE = Miz3_inline.prove
 (`monotonic c ==> monotonic(While e c)`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:42:4:MONOTONIC_WHILE:0", {miz|parameter e be ?143156->bool;
parameter c be (?143156->bool)->?143156->bool;
monotonic c ==> monotonic (While e c) by (REWRITE_TAC [monotonic; while_def] THEN SET_TAC []);
|miz}));;

let WHILE_THM = Miz3_inline.prove_block
 (`!e c q:S->bool.
    monotonic c
    ==> (!s. If e (c ;; While e c) q s ==> While e c q s) /\
        (!w'. (!s. If e (c ;; (\q. w')) q s ==> w' s)
              ==> (!a. While e c q a ==> w' a)) /\
        (!s. While e c q s <=> If e (c ;; While e c) q s)`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:46:4:WHILE_THM:0", {miz|proof
  let e be S->bool;
  let c be (S->bool)->S->bool;
  let q be S->bool;
  assume monotonic c [hyp];
  monotonic c
  ==> (forall w w'.
           (forall s. w s ==> w' s)
           ==> (forall s.
                    (if e s then c w s else q s)
                    ==> (if e s then c w' s else q s))) [sufficient5] by (REWRITE_TAC [monotonic] THEN SET_TAC []);
  forall w w'.
      (forall s. w s ==> w' s)
      ==> (forall s.
               (if e s then c w s else q s)
               ==> (if e s then c w' s else q s)) [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
  While e c q =
  (\s.
       forall w'.
           (forall a. (if e a then c w' a else q a) ==> w' a) ==> w' s) /\
  (forall w w'.
       (forall s. w s ==> w' s)
       ==> (forall s.
                (if e s then c w s else q s)
                ==> (if e s then c w' s else q s))) [sufficient3] by REWRITE_TAC [FUN_EQ_THM; while_def; IN_ELIM_THM], sufficient4;
  (forall e c (w :S->bool) q.
       (w :S->bool) =
       (\a.
            forall w'.
                (forall a. (if e a then c w' a else q a) ==> w' a)
                ==> w' a) /\
       (forall (w :S->bool) w'.
            (forall a. (w :S->bool) a ==> w' a)
            ==> (forall a.
                     (if e a then c (w :S->bool) a else q a)
                     ==> (if e a then c w' a else q a)))
       ==> (forall s.
                (if e s then c (w :S->bool) s else q s)
                ==> (w :S->bool) s) /\
           (forall w'.
                (forall s. (if e s then c w' s else q s) ==> w' s)
                ==> (forall a. (w :S->bool) a ==> w' a)) /\
           (forall a.
                (w :S->bool) a <=>
                (if e a then c (w :S->bool) a else q a)))
  ==> (forall s.
           (if e s then c (While e c q) s else q s) ==> While e c q s) /\
      (forall w'.
           (forall s. (if e s then c w' s else q s) ==> w' s)
           ==> (forall a. While e c q a ==> w' a)) /\
      (forall s.
           While e c q s <=> (if e s then c (While e c q) s else q s)) [sufficient2] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient3;
  (forall e c (w :S->bool) q.
       (w :S->bool) =
       (\a.
            forall w'.
                (forall a. (if e a then c w' a else q a) ==> w' a)
                ==> w' a)
       ==> (forall (w :S->bool) w'.
                (forall a. (w :S->bool) a ==> w' a)
                ==> (forall a.
                         (if e a then c (w :S->bool) a else q a)
                         ==> (if e a then c w' a else q a)))
       ==> (forall s.
                (if e s then c (w :S->bool) s else q s)
                ==> (w :S->bool) s) /\
           (forall w'.
                (forall s. (if e s then c w' s else q s) ==> w' s)
                ==> (forall a. (w :S->bool) a ==> w' a)) /\
           (forall a.
                (w :S->bool) a <=>
                (if e a then c (w :S->bool) a else q a)))
  ==> (forall s. If e (c ;; While e c) q s ==> While e c q s) /\
      (forall w'.
           (forall s. If e (c ;; (\q. w')) q s ==> w' s)
           ==> (forall a. While e c q a ==> w' a)) /\
      (forall s. While e c q s <=> If e (c ;; While e c) q s) [sufficient] by REWRITE_TAC [if_def; sequence; o_THM; IN_ELIM_THM; IMP_IMP], sufficient2;
qed by (o) ((o) ((o) MP_TAC GEN_ALL) DISCH_ALL)
  derive_nonschematic_inductive_relations
  `!s:S. (if e s then c w s else q s) ==> w s`, hyp, sufficient;
|miz}));;

let WHILE_FIX = Miz3_inline.prove
 (`!e c. monotonic c ==> (While e c = If e (c ;; While e c))`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:61:4:WHILE_FIX:0", {miz|!(e:?143308->bool) c. (monotonic c ==> While e c = If e (c ;; While e c)) by (REWRITE_TAC [FUN_EQ_THM] THEN MESON_TAC [WHILE_THM]);
|miz}));;

let correct = new_definition
 `correct p c q <=> p SUBSET (c q)`;;

let CORRECT_PRESTRENGTH = Miz3_inline.prove
 (`!p p' c q. p SUBSET p' /\ correct p' c q ==> correct p c q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:68:4:CORRECT_PRESTRENGTH:0", {miz|!p p' (c:?143343->?143342->bool) q. (p SUBSET p' /\ correct p' c q ==> correct p c q) by REWRITE_TAC [correct; SUBSET_TRANS];
|miz}));;

let CORRECT_POSTWEAK = Miz3_inline.prove
 (`!p c q q'. monotonic c /\ correct p c q' /\ q' SUBSET q ==> correct p c q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:72:4:CORRECT_POSTWEAK:0", {miz|!p (c:(?143375->bool)->?143376->bool) q q'. (monotonic c /\ correct p c q' /\ q' SUBSET q ==> correct p c q) by (REWRITE_TAC [correct; monotonic] THEN SET_TAC []);
|miz}));;

let CORRECT_ASSIGN = Miz3_inline.prove
 (`!p f q. (p SUBSET (q o f)) ==> correct p (Assign f) q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:76:4:CORRECT_ASSIGN:0", {miz|!(p:?143412->bool) f q. (p SUBSET q o f ==> correct p (Assign f) q) by REWRITE_TAC [correct; assign];
|miz}));;

let CORRECT_SEQ = Miz3_inline.prove
 (`!p q r c1 c2.
        monotonic c1 /\ correct p c1 r /\ correct r c2 q
        ==> correct p (c1 ;; c2) q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:80:4:CORRECT_SEQ:0", {miz|!(p:?143448->bool) q r c1 c2. (monotonic c1 /\ correct p c1 r /\ correct r c2 q
==> correct p (c1 ;; c2) q) by (REWRITE_TAC [correct; sequence; monotonic; o_THM] THEN SET_TAC []);
|miz}));;

let CORRECT_ITE = Miz3_inline.prove
 (`!p e c1 c2 q.
       correct (p INTER e) c1 q /\ correct (p INTER (UNIV DIFF e)) c2 q
       ==> correct p (Ite e c1 c2) q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:86:4:CORRECT_ITE:0", {miz|!p e c1 c2 q. (correct (p INTER e) c1 q /\ correct (p INTER ((:?143523) DIFF e)) c2 q
==> correct p (Ite e c1 c2) q) by (REWRITE_TAC [correct; ite_def] THEN SET_TAC []);
|miz}));;

let CORRECT_IF = Miz3_inline.prove
 (`!p e c q.
       correct (p INTER e) c q /\ p INTER (UNIV DIFF e) SUBSET q
       ==> correct p (If e c) q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:92:4:CORRECT_IF:0", {miz|!p e c q. (correct (p INTER e) c q /\ p INTER ((:?143570) DIFF e) SUBSET q
==> correct p (If e c) q) by (REWRITE_TAC [correct; if_def] THEN SET_TAC []);
|miz}));;

let CORRECT_WHILE = Miz3_inline.prove_block
 (`!(<<) p c q e invariant.
      monotonic c /\
      WF(<<) /\
      p SUBSET invariant /\
      (UNIV DIFF e) INTER invariant SUBSET q /\
      (!X:S. correct (invariant INTER e INTER (\s. X = s)) c
                     (invariant INTER (\s. s << X)))
      ==> correct p (While e c) q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:98:4:CORRECT_WHILE:0", {miz|proof
  forall v p (c :(S->bool)->S->bool) q e invariant.
      monotonic (c :(S->bool)->S->bool) /\
      WF v /\
      (forall x. p x ==> invariant x) /\
      (forall x. ~e x /\ invariant x ==> q x) /\
      (forall X x.
           invariant x /\ e x /\ X = x
           ==> (c :(S->bool)->S->bool) (invariant INTER (\s. v s X)) x)
      ==> (forall x. p x ==> While e (c :(S->bool)->S->bool) q x) [sufficient]
  proof
    let << be S->S->bool;
    let p be S->bool;
    let c be (S->bool)->S->bool;
    let q e invariant be S->bool;
    assume monotonic c /\
    WF (<<) /\
    (forall x. p x ==> invariant x) /\
    (forall x. ~e x /\ invariant x ==> q x) /\
    (forall X x.
         invariant x /\ e x /\ X = x ==> c (invariant INTER (\s. s << X)) x) [hyp];
    monotonic c [part] by MESON_TAC, hyp;
    WF (<<) [part2] by MESON_TAC, hyp;
    forall x. p x ==> invariant x [part3] by MESON_TAC, hyp;
    forall x. ~e x /\ invariant x ==> q x [part4] by MESON_TAC, hyp;
    forall X x.
        invariant x /\ e x /\ X = x ==> c (invariant INTER (\s. s << X)) x [part5] by MESON_TAC, hyp;
    forall s. invariant s ==> While e c q s [first]
    proof
      forall s.
          (forall y. y << s ==> invariant y ==> While e c q y)
          ==> invariant s
          ==> While e c q s [sufficient2]
      proof
        let s be S;
        assume forall y. y << s ==> invariant y ==> While e c q y [hyp2];
        assume invariant s [hyp3];
        if e s then c (While e c q) s else q s [sufficient4]
        proof
          cases;
          suppose e s [case_hyp];
            invariant s /\ e s /\ s = s ==> c (invariant INTER (\s'. s' << s)) s [fact] by SPECL [`s:S`; `s:S`], part5;
            (forall q q' x. (forall x. q x ==> q' x) ==> c q x ==> c q' x)
            ==> c (invariant INTER (\s'. s' << s)) s
            ==> c (While e c q) s [sufficient8] by (DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [INTER; IN_ELIM_THM; IN]), part2, part3, part4, hyp2, hyp3, case_hyp;
            (forall q q'. q SUBSET q' ==> c q SUBSET c q')
            ==> c (invariant INTER (\s'. s' << s)) s
            ==> c (While e c q) s [sufficient7] by REWRITE_TAC [SUBSET; IN; RIGHT_IMP_FORALL_THM], sufficient8;
            c (invariant INTER (\s'. s' << s)) s ==> c (While e c q) s [sufficient6] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [monotonic])), part, part2, part3, part4, hyp2, hyp3, case_hyp, sufficient7;
            (invariant s /\ e s /\ s = s ==> c (invariant INTER (\s'. s' << s)) s)
            ==> c (While e c q) s [sufficient5] by ASM_REWRITE_TAC [], part, part2, part3, part4, hyp2, hyp3, case_hyp, sufficient6;
            c (While e c q) s [reduced] by MATCH_MP_TAC, sufficient5, fact;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~e s [case_hyp2];
            q s [reduced2] by ASM_MESON_TAC [], part, part2, part3, part4, part5, hyp2, hyp3, case_hyp2;
          qed by REWRITE_TAC, case_hyp2, reduced2;
        end;
        If e (c ;; While e c) q s [sufficient3] by REWRITE_TAC [if_def; sequence; o_THM; IN_ELIM_THM], sufficient4;
      qed by FIRST_ASSUM (fun th -> ONCE_REWRITE_TAC [MATCH_MP WHILE_FIX th]), part, part2, part3, part4, part5, hyp2, hyp3, sufficient3;
    qed by FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [WF_IND])), part, part2, part3, part4, part5, sufficient2;
    (forall s. invariant s ==> While e c q s)
    ==> (forall x. p x ==> While e c q x) [second] by ASM_MESON_TAC [], part, part2, part3, part4, part5;
  qed by SUBGOAL_THEN `!s:S. invariant s ==> While e c q s` MP_TAC, part, part2, part3, part4, part5, first, second;
qed by REWRITE_TAC [correct; SUBSET; IN_INTER; IN_UNIV; IN_DIFF; IN], sufficient;
|miz}));;

let assert_def = new_definition
 `assert (p:S->bool) (q:S->bool) = q`;;

let variant_def = new_definition
 `variant ((<<):S->S->bool) (q:S->bool) = q`;;

let CORRECT_SEQ_VC = Miz3_inline.prove
 (`!p q r c1 c2.
        monotonic c1 /\ correct p c1 r /\ correct r c2 q
        ==> correct p (c1 ;; assert r ;; c2) q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:127:4:CORRECT_SEQ_VC:0", {miz|!(p:?143739->bool) q r c1 c2. (monotonic c1 /\ correct p c1 r /\ correct r c2 q
==> correct p (c1 ;; assert r ;; c2) q) by (REWRITE_TAC [correct; sequence; monotonic; assert_def; o_THM] THEN SET_TAC []);
|miz}));;

let CORRECT_WHILE_VC = Miz3_inline.prove_block
 (`!(<<) p c q e invariant.
      monotonic c /\
      WF(<<) /\
      p SUBSET invariant /\
      (UNIV DIFF e) INTER invariant SUBSET q /\
      (!X:S. correct (invariant INTER e INTER (\s. X = s)) c
                     (invariant INTER (\s. s << X)))
      ==> correct p (While e (assert invariant ;; variant(<<) ;; c)) q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:133:4:CORRECT_WHILE_VC:0", {miz|proof
  let << be S->S->bool;
  let p be S->bool;
  let c be (S->bool)->S->bool;
  let q e invariant be S->bool;
  assume monotonic c /\
  WF (<<) /\
  p SUBSET invariant /\
  ((:S) DIFF e) INTER invariant SUBSET q /\
  (forall X.
       correct (invariant INTER e INTER (\s. X = s)) c
       (invariant INTER (\s. s << X))) [hyp];
qed by (REWRITE_TAC [sequence; variant_def; assert_def; o_DEF; ETA_AX] THEN ASM_MESON_TAC [CORRECT_WHILE]), hyp;
|miz}));;

let MONOTONIC_ASSERT = Miz3_inline.prove
 (`monotonic (assert p)`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:146:4:MONOTONIC_ASSERT:0", {miz|parameter p be ?143843->bool;
monotonic (assert p) by REWRITE_TAC [assert_def; monotonic];
|miz}));;

let MONOTONIC_VARIANT = Miz3_inline.prove
 (`monotonic (variant p)`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:150:4:MONOTONIC_VARIANT:0", {miz|parameter p be ?143849->?143849->bool;
monotonic (variant p) by REWRITE_TAC [variant_def; monotonic];
|miz}));;

let MONO_TAC =
  REPEAT(MATCH_MP_TAC MONOTONIC_WHILE ORELSE
         (MAP_FIRST MATCH_MP_TAC
           [MONOTONIC_SEQ; MONOTONIC_IF; MONOTONIC_ITE] THEN CONJ_TAC)) THEN
  MAP_FIRST MATCH_ACCEPT_TAC
   [MONOTONIC_ASSIGN; MONOTONIC_ASSERT; MONOTONIC_VARIANT];;

let VC_TAC =
  FIRST
   [MATCH_MP_TAC CORRECT_SEQ_VC THEN CONJ_TAC THENL [MONO_TAC; CONJ_TAC];
    MATCH_MP_TAC CORRECT_ITE THEN CONJ_TAC;
    MATCH_MP_TAC CORRECT_IF THEN CONJ_TAC;
    MATCH_MP_TAC CORRECT_WHILE_VC THEN REPEAT CONJ_TAC THENL
     [MONO_TAC; TRY(MATCH_ACCEPT_TAC WF_MEASURE); ALL_TAC; ALL_TAC;
      REWRITE_TAC[FORALL_PAIR_THM; MEASURE] THEN REPEAT GEN_TAC];
    MATCH_MP_TAC CORRECT_ASSIGN];;

needs "Library/prime.ml";;

(* ------------------------------------------------------------------------- *)
(* x = m, y = n;                                                             *)
(* while (!(x == 0 || y == 0))                                               *)
(*  { if (x < y) y = y - x;                                                  *)
(*    else x = x - y;                                                        *)
(*  }                                                                        *)
(* if (x == 0) x = y;                                                        *)
(* ------------------------------------------------------------------------- *)

g `correct
    (\(m,n,x,y). T)
    (Assign (\(m,n,x,y). m,n,m,n) ;;         // x,y := m,n
     assert (\(m,n,x,y). x = m /\ y = n) ;;
     While (\(m,n,x,y). ~(x = 0 \/ y = 0))
      (assert (\(m,n,x,y). gcd(x,y) = gcd(m,n)) ;;
       variant(MEASURE(\(m,n,x,y). x + y)) ;;
       Ite (\(m,n,x,y). x < y)
           (Assign (\(m,n,x,y). m,n,x,y - x))
           (Assign (\(m,n,x,y). m,n,x - y,y))) ;;
     assert (\(m,n,x,y). (x = 0 \/ y = 0) /\ gcd(x,y) = gcd(m,n)) ;;
     If (\(m,n,x,y). x = 0) (Assign (\(m,n,x,y). (m,n,y,y))))
  (\(m,n,x,y). gcd(m,n) = x)`;;

e(REPEAT VC_TAC);;

b();;
e(REPEAT VC_TAC THEN REWRITE_TAC[SUBSET; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `n:num`; `x:num`; `y:num`] THEN
  REWRITE_TAC[IN; INTER; UNIV; DIFF; o_DEF; IN_ELIM_THM; PAIR_EQ] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN SIMP_TAC[]);;

e(SIMP_TAC[GCD_SUB; LT_IMP_LE]);;
e ARITH_TAC;;

e(SIMP_TAC[GCD_SUB; NOT_LT] THEN ARITH_TAC);;

e(MESON_TAC[GCD_0]);;

e(MESON_TAC[GCD_0; GCD_SYM]);;

parse_as_infix("refines",(12,"right"));;

let refines = new_definition
 `c2 refines c1 <=> !q. c1(q) SUBSET c2(q)`;;

let REFINES_REFL = Miz3_inline.prove
 (`!c. c refines c`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:218:4:REFINES_REFL:0", {miz|!(c:?158206->?158207->bool). (c refines c) by REWRITE_TAC [refines; SUBSET_REFL];
|miz}));;

let REFINES_TRANS = Miz3_inline.prove
 (`!c1 c2 c3. c3 refines c2 /\ c2 refines c1 ==> c3 refines c1`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:222:4:REFINES_TRANS:0", {miz|!(c1:?158227->?158228->bool) c2 c3. (c3 refines c2 /\ c2 refines c1 ==> c3 refines c1) by (REWRITE_TAC [refines] THEN MESON_TAC [SUBSET_TRANS]);
|miz}));;

let REFINES_CORRECT = Miz3_inline.prove
 (`correct p c1 q /\ c2 refines c1 ==> correct p c2 q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:226:4:REFINES_CORRECT:0", {miz|parameter c1 c2 be ?158242->?158245->bool;
parameter p be ?158245->bool;
parameter q be ?158242;
correct p c1 q /\ c2 refines c1 ==> correct p c2 q by (REWRITE_TAC [correct; refines] THEN MESON_TAC [SUBSET_TRANS]);
|miz}));;

let REFINES_WHILE = Miz3_inline.prove
 (`c' refines c ==> While e c' refines While e c`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:230:4:REFINES_WHILE:0", {miz|parameter c' c be (?158272->bool)->?158272->bool;
parameter e be ?158272->bool;
c' refines c ==> While e c' refines While e c by (REWRITE_TAC [refines; while_def; SUBSET; IN_ELIM_THM; IN] THEN MESON_TAC []);
|miz}));;

let specification = new_definition
 `specification(p,q) r = if q SUBSET r then p else {}`;;

let REFINES_SPECIFICATION = Miz3_inline.prove
 (`c refines specification(p,q) ==> correct p c q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_shallow.ml:237:4:REFINES_SPECIFICATION:0", {miz|parameter p be ?158300->bool;
parameter c be (?158299->bool)->?158300->bool;
parameter q be ?158299->bool;
c refines specification (p,q) ==> correct p c q by (REWRITE_TAC [specification; correct; refines] THEN MESON_TAC [SUBSET_REFL; SUBSET_EMPTY]);
|miz}));;

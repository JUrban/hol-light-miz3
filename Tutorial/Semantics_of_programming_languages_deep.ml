let string_INDUCT,string_RECURSION =
  define_type "string = String (int list)";;

let expression_INDUCT,expression_RECURSION = define_type
"expression = Literal num
            | Variable string
            | Plus expression expression
            | Times expression expression";;

let command_INDUCT,command_RECURSION = define_type
  "command = Assign string expression
           | Sequence command command
           | If expression command command
           | While expression command";;

parse_as_infix(";;",(18,"right"));;
parse_as_infix(":=",(20,"right"));;
override_interface(";;",`Sequence`);;
override_interface(":=",`Assign`);;
overload_interface("+",`Plus`);;
overload_interface("*",`Times`);;

let value = define
 `(value (Literal n) s = n) /\
  (value (Variable x) s = s(x)) /\
  (value (e1 + e2) s = value e1 s + value e2 s) /\
  (value (e1 * e2) s = value e1 s * value e2 s)`;;

let sem_RULES,sem_INDUCT,sem_CASES = new_inductive_definition
  `(!x e s s'. s'(x) = value e s /\ (!y. ~(y = x) ==> s'(y) = s(y))
               ==> sem (x := e) s s') /\
   (!c1 c2 s s' s''. sem(c1) s s' /\ sem(c2) s' s'' ==> sem(c1 ;; c2) s s'') /\
   (!e c1 c2 s s'. ~(value e s = 0) /\ sem(c1) s s' ==> sem(If e c1 c2) s s') /\
   (!e c1 c2 s s'. value e s = 0 /\ sem(c2) s s' ==> sem(If e c1 c2) s s') /\
   (!e c s. value e s = 0 ==> sem(While e c) s s) /\
   (!e c s s' s''. ~(value e s = 0) /\ sem(c) s s' /\ sem(While e c) s' s''
                   ==> sem(While e c) s s'')`;;

(**** Fails
  define
   `sem(While e c) s s' <=> if value e s = 0 then (s' = s)
                            else ?s''. sem c s s'' /\ sem(While e c) s'' s'`;;
****)

let DETERMINISM = Miz3_inline.prove
 (`!c s s' s''. sem c s s' /\ sem c s s'' ==> (s' = s'')`,
  ("@binding:Tutorial/Semantics_of_programming_languages_deep.ml:45:4:DETERMINISM:0", {miz|forall c s s' s''. sem c s s' /\ sem c s s'' ==> s' = s''
proof
  forall x e s s'.
      s' x = value e s /\ (forall y. ~(y = x) ==> s' y = s y)
      ==> (forall s''. sem (x := e) s s'' ==> s' = s'') [branch]
  proof
    let x be (char)list;
    let e be expression;
    let s s' be (char)list->num;
    assume s' x = value e s /\ (forall y. ~(y = x) ==> s' y = s y) [hyp];
    forall s''.
        (exists x' e'.
             (x = x' /\ e = e') /\
             s'' x' = value e' s /\
             (forall y. ~(y = x') ==> s'' y = s y))
        ==> s' = s'' [sufficient4] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC []), hyp;
    forall s''.
        (exists x' e'.
             x := e = x' := e' /\
             s'' x' = value e' s /\
             (forall y. ~(y = x') ==> s'' y = s y)) \/
        (exists c1 c2 s'.
             x := e = c1 ;; c2 /\ sem c1 s s' /\ sem c2 s' s'') \/
        (exists e' c1 c2.
             x := e = If e' c1 c2 /\ ~(value e' s = 0) /\ sem c1 s s'') \/
        (exists e' c1 c2.
             x := e = If e' c1 c2 /\ value e' s = 0 /\ sem c2 s s'') \/
        (exists e' c. x := e = While e' c /\ s'' = s /\ value e' s = 0) \/
        (exists e' c s'.
             x := e = While e' c /\
             ~(value e' s = 0) /\
             sem c s s' /\
             sem (While e' c) s' s'')
        ==> s' = s'' [sufficient3] by REWRITE_TAC [distinctness "command"; injectivity "command"], sufficient4;
  qed by ONCE_REWRITE_TAC [sem_CASES], sufficient3;
  forall c1 c2 s s' s''.
      (forall s''. sem c1 s s'' ==> s' = s'') /\
      (forall s'''. sem c2 s' s''' ==> s'' = s''')
      ==> (forall s'''. sem (c1 ;; c2) s s''' ==> s'' = s''') [branch2]
  proof
    let c1 c2 be command;
    let s s' s'' be (char)list->num;
    assume (forall s''. sem c1 s s'' ==> s' = s'') /\
    (forall s'''. sem c2 s' s''' ==> s'' = s''') [hyp2];
    forall s'''.
        (exists c1' c2' s'.
             (c1 = c1' /\ c2 = c2') /\ sem c1' s s' /\ sem c2' s' s''')
        ==> s'' = s''' [sufficient6] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC []), hyp2;
    forall s'''.
        (exists x e.
             c1 ;; c2 = x := e /\
             s''' x = value e s /\
             (forall y. ~(y = x) ==> s''' y = s y)) \/
        (exists c1' c2' s'.
             c1 ;; c2 = c1' ;; c2' /\ sem c1' s s' /\ sem c2' s' s''') \/
        (exists e c1' c2'.
             c1 ;; c2 = If e c1' c2' /\ ~(value e s = 0) /\ sem c1' s s''') \/
        (exists e c1' c2'.
             c1 ;; c2 = If e c1' c2' /\ value e s = 0 /\ sem c2' s s''') \/
        (exists e c. c1 ;; c2 = While e c /\ s''' = s /\ value e s = 0) \/
        (exists e c s'.
             c1 ;; c2 = While e c /\
             ~(value e s = 0) /\
             sem c s s' /\
             sem (While e c) s' s''')
        ==> s'' = s''' [sufficient5] by REWRITE_TAC [distinctness "command"; injectivity "command"], sufficient6;
  qed by ONCE_REWRITE_TAC [sem_CASES], sufficient5;
  forall e c1 c2 s s'.
      ~(value e s = 0) /\ (forall s''. sem c1 s s'' ==> s' = s'')
      ==> (forall s''. sem (If e c1 c2) s s'' ==> s' = s'') [branch3]
  proof
    let e be expression;
    let c1 c2 be command;
    let s s' be (char)list->num;
    assume ~(value e s = 0) /\ (forall s''. sem c1 s s'' ==> s' = s'') [hyp3];
    forall s''.
        (exists e' c1' c2'.
             (e = e' /\ c1 = c1' /\ c2 = c2') /\
             ~(value e' s = 0) /\
             sem c1' s s'') \/
        (exists e' c1' c2'.
             (e = e' /\ c1 = c1' /\ c2 = c2') /\
             value e' s = 0 /\
             sem c2' s s'')
        ==> s' = s'' [sufficient8] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC []), hyp3;
    forall s''.
        (exists x e'.
             If e c1 c2 = x := e' /\
             s'' x = value e' s /\
             (forall y. ~(y = x) ==> s'' y = s y)) \/
        (exists c1' c2' s'.
             If e c1 c2 = c1' ;; c2' /\ sem c1' s s' /\ sem c2' s' s'') \/
        (exists e' c1' c2'.
             If e c1 c2 = If e' c1' c2' /\
             ~(value e' s = 0) /\
             sem c1' s s'') \/
        (exists e' c1' c2'.
             If e c1 c2 = If e' c1' c2' /\ value e' s = 0 /\ sem c2' s s'') \/
        (exists e' c. If e c1 c2 = While e' c /\ s'' = s /\ value e' s = 0) \/
        (exists e' c s'.
             If e c1 c2 = While e' c /\
             ~(value e' s = 0) /\
             sem c s s' /\
             sem (While e' c) s' s'')
        ==> s' = s'' [sufficient7] by REWRITE_TAC [distinctness "command"; injectivity "command"], sufficient8;
  qed by ONCE_REWRITE_TAC [sem_CASES], sufficient7;
  forall e c1 c2 s s'.
      value e s = 0 /\ (forall s''. sem c2 s s'' ==> s' = s'')
      ==> (forall s''. sem (If e c1 c2) s s'' ==> s' = s'') [branch4]
  proof
    let e be expression;
    let c1 c2 be command;
    let s s' be (char)list->num;
    assume value e s = 0 /\ (forall s''. sem c2 s s'' ==> s' = s'') [hyp4];
    forall s''.
        (exists e' c1' c2'.
             (e = e' /\ c1 = c1' /\ c2 = c2') /\
             ~(value e' s = 0) /\
             sem c1' s s'') \/
        (exists e' c1' c2'.
             (e = e' /\ c1 = c1' /\ c2 = c2') /\
             value e' s = 0 /\
             sem c2' s s'')
        ==> s' = s'' [sufficient10] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC []), hyp4;
    forall s''.
        (exists x e'.
             If e c1 c2 = x := e' /\
             s'' x = value e' s /\
             (forall y. ~(y = x) ==> s'' y = s y)) \/
        (exists c1' c2' s'.
             If e c1 c2 = c1' ;; c2' /\ sem c1' s s' /\ sem c2' s' s'') \/
        (exists e' c1' c2'.
             If e c1 c2 = If e' c1' c2' /\
             ~(value e' s = 0) /\
             sem c1' s s'') \/
        (exists e' c1' c2'.
             If e c1 c2 = If e' c1' c2' /\ value e' s = 0 /\ sem c2' s s'') \/
        (exists e' c. If e c1 c2 = While e' c /\ s'' = s /\ value e' s = 0) \/
        (exists e' c s'.
             If e c1 c2 = While e' c /\
             ~(value e' s = 0) /\
             sem c s s' /\
             sem (While e' c) s' s'')
        ==> s' = s'' [sufficient9] by REWRITE_TAC [distinctness "command"; injectivity "command"], sufficient10;
  qed by ONCE_REWRITE_TAC [sem_CASES], sufficient9;
  forall e c s.
      value e s = 0 ==> (forall s''. sem (While e c) s s'' ==> s = s'') [branch5]
  proof
    let e be expression;
    let c be command;
    let s be (char)list->num;
    assume value e s = 0 [hyp5];
    forall s''.
        (exists e' c'. (e = e' /\ c = c') /\ s'' = s /\ value e' s = 0) \/
        (exists e' c' s'.
             (e = e' /\ c = c') /\
             ~(value e' s = 0) /\
             sem c' s s' /\
             sem (While e' c') s' s'')
        ==> s = s'' [sufficient12] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC []), hyp5;
    forall s''.
        (exists x e'.
             While e c = x := e' /\
             s'' x = value e' s /\
             (forall y. ~(y = x) ==> s'' y = s y)) \/
        (exists c1 c2 s'.
             While e c = c1 ;; c2 /\ sem c1 s s' /\ sem c2 s' s'') \/
        (exists e' c1 c2.
             While e c = If e' c1 c2 /\ ~(value e' s = 0) /\ sem c1 s s'') \/
        (exists e' c1 c2.
             While e c = If e' c1 c2 /\ value e' s = 0 /\ sem c2 s s'') \/
        (exists e' c'.
             While e c = While e' c' /\ s'' = s /\ value e' s = 0) \/
        (exists e' c' s'.
             While e c = While e' c' /\
             ~(value e' s = 0) /\
             sem c' s s' /\
             sem (While e' c') s' s'')
        ==> s = s'' [sufficient11] by REWRITE_TAC [distinctness "command"; injectivity "command"], sufficient12;
  qed by ONCE_REWRITE_TAC [sem_CASES], sufficient11;
  forall e c s s' s''.
      ~(value e s = 0) /\
      (forall s''. sem c s s'' ==> s' = s'') /\
      (forall s'''. sem (While e c) s' s''' ==> s'' = s''')
      ==> (forall s'''. sem (While e c) s s''' ==> s'' = s''') [branch6]
  proof
    let e be expression;
    let c be command;
    let s s' s'' be (char)list->num;
    assume ~(value e s = 0) /\
    (forall s''. sem c s s'' ==> s' = s'') /\
    (forall s'''. sem (While e c) s' s''' ==> s'' = s''') [hyp6];
    forall s'''.
        (exists e' c'. (e = e' /\ c = c') /\ s''' = s /\ value e' s = 0) \/
        (exists e' c' s'.
             (e = e' /\ c = c') /\
             ~(value e' s = 0) /\
             sem c' s s' /\
             sem (While e' c') s' s''')
        ==> s'' = s''' [sufficient14] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC []), hyp6;
    forall s'''.
        (exists x e'.
             While e c = x := e' /\
             s''' x = value e' s /\
             (forall y. ~(y = x) ==> s''' y = s y)) \/
        (exists c1 c2 s'.
             While e c = c1 ;; c2 /\ sem c1 s s' /\ sem c2 s' s''') \/
        (exists e' c1 c2.
             While e c = If e' c1 c2 /\ ~(value e' s = 0) /\ sem c1 s s''') \/
        (exists e' c1 c2.
             While e c = If e' c1 c2 /\ value e' s = 0 /\ sem c2 s s''') \/
        (exists e' c'.
             While e c = While e' c' /\ s''' = s /\ value e' s = 0) \/
        (exists e' c' s'.
             While e c = While e' c' /\
             ~(value e' s = 0) /\
             sem c' s s' /\
             sem (While e' c') s' s''')
        ==> s'' = s''' [sufficient13] by REWRITE_TAC [distinctness "command"; injectivity "command"], sufficient14;
  qed by ONCE_REWRITE_TAC [sem_CASES], sufficient13;
  (forall x e s s'.
       s' x = value e s /\ (forall y. ~(y = x) ==> s' y = s y)
       ==> (forall s''. sem (x := e) s s'' ==> s' = s'')) /\
  (forall c1 c2 s s' s''.
       (forall s''. sem c1 s s'' ==> s' = s'') /\
       (forall s'''. sem c2 s' s''' ==> s'' = s''')
       ==> (forall s'''. sem (c1 ;; c2) s s''' ==> s'' = s''')) /\
  (forall e c1 c2 s s'.
       ~(value e s = 0) /\ (forall s''. sem c1 s s'' ==> s' = s'')
       ==> (forall s''. sem (If e c1 c2) s s'' ==> s' = s'')) /\
  (forall e c1 c2 s s'.
       value e s = 0 /\ (forall s''. sem c2 s s'' ==> s' = s'')
       ==> (forall s''. sem (If e c1 c2) s s'' ==> s' = s'')) /\
  (forall e c s.
       value e s = 0 ==> (forall s''. sem (While e c) s s'' ==> s = s'')) /\
  (forall e c s s' s''.
       ~(value e s = 0) /\
       (forall s''. sem c s s'' ==> s' = s'') /\
       (forall s'''. sem (While e c) s' s''' ==> s'' = s''')
       ==> (forall s'''. sem (While e c) s s''' ==> s'' = s''')) [sufficient2] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4, branch5, branch6;
  forall c s s'. sem c s s' ==> (forall s''. sem c s s'' ==> s' = s'') [sufficient] by MATCH_MP_TAC sem_INDUCT, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let wlp = new_definition
 `wlp c q s <=> !s'. sem c s s' ==> q s'`;;

let terminates = new_definition
 `terminates c s <=> ?s'. sem c s s'`;;

let wp = new_definition
 `wp c q s <=> terminates c s /\ wlp c q s`;;

let WP_TOTAL = Miz3_inline.prove
 (`!c. (wp c EMPTY = EMPTY)`,
  ("@binding:Tutorial/Semantics_of_programming_languages_deep.ml:62:4:WP_TOTAL:0", {miz|forall c. wp c {} = {} by (REWRITE_TAC [FUN_EQ_THM; wp; wlp; terminates; EMPTY] THEN MESON_TAC []);
|miz}));;

let WP_MONOTONIC = Miz3_inline.prove
 (`q SUBSET r ==> wp c q SUBSET wp c r`,
  ("@binding:Tutorial/Semantics_of_programming_languages_deep.ml:66:4:WP_MONOTONIC:0", {miz|parameter q r be ((char)list->num)->bool;
parameter c be command;
q SUBSET r ==> wp c q SUBSET wp c r by (REWRITE_TAC [SUBSET; IN; wp; wlp; terminates] THEN MESON_TAC []);
|miz}));;

let WP_DISJUNCTIVE = Miz3_inline.prove
 (`(wp c p) UNION (wp c q) = wp c (p UNION q)`,
  ("@binding:Tutorial/Semantics_of_programming_languages_deep.ml:70:4:WP_DISJUNCTIVE:0", {miz|parameter c be command;
parameter p q be ((char)list->num)->bool;
wp c p UNION wp c q = wp c (p UNION q) by (REWRITE_TAC [FUN_EQ_THM; IN; wp; wlp; IN_ELIM_THM; UNION; terminates] THEN MESON_TAC [DETERMINISM]);
|miz}));;

let WP_SEQ = Miz3_inline.prove
 (`!c1 c2 q. wp (c1 ;; c2) = wp c1 o wp c2`,
  ("@binding:Tutorial/Semantics_of_programming_languages_deep.ml:75:4:WP_SEQ:0", {miz|!c1 c2 (q:?143374). (wp (c1 ;; c2) = wp c1 o wp c2)
proof
  now [sufficient2]
    let c1 c2 be command;
    let x' be (char)list->num;
    let x be ((char)list->num)->bool;
    thus (exists s'. sem (c1 ;; c2) x' s') /\
    (forall s'. sem (c1 ;; c2) x' s' ==> x s') <=>
    (exists s'. sem c1 x' s') /\
    (forall s'.
         sem c1 x' s'
         ==> (exists s''. sem c2 s' s'') /\
             (forall s''. sem c2 s' s'' ==> x s''))
    proof
      (exists s'.
           (exists x e.
                c1 ;; c2 = x := e /\
                s' x = value e x' /\
                (forall y. ~(y = x) ==> s' y = x' y)) \/
           (exists c1' c2' s''.
                c1 ;; c2 = c1' ;; c2' /\ sem c1' x' s'' /\ sem c2' s'' s') \/
           (exists e c1' c2'.
                c1 ;; c2 = If e c1' c2' /\ ~(value e x' = 0) /\ sem c1' x' s') \/
           (exists e c1' c2'.
                c1 ;; c2 = If e c1' c2' /\ value e x' = 0 /\ sem c2' x' s') \/
           (exists e c. c1 ;; c2 = While e c /\ s' = x' /\ value e x' = 0) \/
           (exists e c s''.
                c1 ;; c2 = While e c /\
                ~(value e x' = 0) /\
                sem c x' s'' /\
                sem (While e c) s'' s')) /\
      (forall s'.
           (exists x e.
                c1 ;; c2 = x := e /\
                s' x = value e x' /\
                (forall y. ~(y = x) ==> s' y = x' y)) \/
           (exists c1' c2' s''.
                c1 ;; c2 = c1' ;; c2' /\ sem c1' x' s'' /\ sem c2' s'' s') \/
           (exists e c1' c2'.
                c1 ;; c2 = If e c1' c2' /\ ~(value e x' = 0) /\ sem c1' x' s') \/
           (exists e c1' c2'.
                c1 ;; c2 = If e c1' c2' /\ value e x' = 0 /\ sem c2' x' s') \/
           (exists e c. c1 ;; c2 = While e c /\ s' = x' /\ value e x' = 0) \/
           (exists e c s''.
                c1 ;; c2 = While e c /\
                ~(value e x' = 0) /\
                sem c x' s'' /\
                sem (While e c) s'' s')
           ==> x s') <=>
      (exists s'. sem c1 x' s') /\
      (forall s'.
           sem c1 x' s'
           ==> (exists s''. sem c2 s' s'') /\
               (forall s''. sem c2 s' s'' ==> x s'')) [sufficient3] by (REWRITE_TAC [injectivity "command"; distinctness "command"] THEN MESON_TAC [DETERMINISM]);
    qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [sem_CASES], sufficient3;
  end;
  forall c1 c2 x x'.
      (exists s'. sem (c1 ;; c2) x' s') /\
      (forall s'. sem (c1 ;; c2) x' s' ==> x s') <=>
      (exists s'. sem c1 x' s') /\
      (forall s'.
           sem c1 x' s'
           ==> (exists s''. sem c2 s' s'') /\
               (forall s''. sem c2 s' s'' ==> x s'')) [sufficient] by REPEAT GEN_TAC, sufficient2;
qed by REWRITE_TAC [wp; wlp; terminates; FUN_EQ_THM; o_THM], sufficient;
|miz}));;

let correct = new_definition
 `correct p c q <=> p SUBSET (wp c q)`;;

let CORRECT_PRESTRENGTH = Miz3_inline.prove
 (`!p p' c q. p SUBSET p' /\ correct p' c q ==> correct p c q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_deep.ml:85:4:CORRECT_PRESTRENGTH:0", {miz|forall p p' c q. p SUBSET p' /\ correct p' c q ==> correct p c q by REWRITE_TAC [correct; SUBSET_TRANS];
|miz}));;

let CORRECT_POSTWEAK = Miz3_inline.prove
 (`!p c q q'. correct p c q' /\ q' SUBSET q ==> correct p c q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_deep.ml:89:4:CORRECT_POSTWEAK:0", {miz|forall p c q q'. correct p c q' /\ q' SUBSET q ==> correct p c q by (REWRITE_TAC [correct] THEN MESON_TAC [WP_MONOTONIC; SUBSET_TRANS]);
|miz}));;

let CORRECT_SEQ = Miz3_inline.prove
 (`!p q r c1 c2.
        correct p c1 r /\ correct r c2 q ==> correct p (c1 ;; c2) q`,
  ("@binding:Tutorial/Semantics_of_programming_languages_deep.ml:93:4:CORRECT_SEQ:0", {miz|forall p q r c1 c2.
    correct p c1 r /\ correct r c2 q ==> correct p (c1 ;; c2) q by (REWRITE_TAC [correct; WP_SEQ; o_THM] THEN MESON_TAC [WP_MONOTONIC; SUBSET_TRANS]);
|miz}));;

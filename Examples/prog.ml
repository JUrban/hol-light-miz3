(* ========================================================================= *)
(* Simple WHILE-language with relational semantics.                          *)
(* ========================================================================= *)

prioritize_num();;

parse_as_infix("refined",(12,"right"));;

(* ------------------------------------------------------------------------- *)
(* Logical operations "lifted" to predicates, for readability.               *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("AND",(20,"right"));;
parse_as_infix("OR",(16,"right"));;
parse_as_infix("IMP",(13,"right"));;
parse_as_infix("IMPLIES",(12,"right"));;

let FALSE = new_definition
  `FALSE = \x:S. F`;;

let TRUE = new_definition
  `TRUE = \x:S. T`;;

let NOT = new_definition
  `NOT p = \x:S. ~(p x)`;;

let AND = new_definition
  `p AND q = \x:S. p x /\ q x`;;

let OR = new_definition
  `p OR q = \x:S. p x \/ q x`;;

let ANDS = new_definition
  `ANDS P = \x:S. !p. P p ==> p x`;;

let ORS = new_definition
  `ORS P = \x:S. ?p. P p /\ p x`;;

let IMP = new_definition
  `p IMP q = \x:S. p x ==> q x`;;

(* ------------------------------------------------------------------------- *)
(* This one is different, corresponding to "subset".                         *)
(* ------------------------------------------------------------------------- *)

let IMPLIES = new_definition
  `p IMPLIES q <=> !x:S. p x ==> q x`;;

(* ------------------------------------------------------------------------- *)
(* Simple procedure to prove tautologies at the predicate level.             *)
(* ------------------------------------------------------------------------- *)

let PRED_TAUT =
  let tac =
    REWRITE_TAC[FALSE; TRUE; NOT; AND; OR; ANDS; ORS; IMP;
                IMPLIES; FUN_EQ_THM] THEN MESON_TAC[] in
  fun tm -> prove(tm,tac);;

(* ------------------------------------------------------------------------- *)
(* Some applications.                                                        *)
(* ------------------------------------------------------------------------- *)

let IMPLIES_TRANS = (Miz3_inline.theorem "@binding:Examples/prog.ml:63:4:IMPLIES_TRANS:0" {miz|!(p:?143051->bool) q r. (p IMPLIES q /\ q IMPLIES r ==> p IMPLIES r) by PRED_TAUT;
|miz});;

(* ------------------------------------------------------------------------- *)
(* Enumerated type of basic commands, and other derived commands.            *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("Seq",(26,"right"));;

let command_INDUCTION,command_RECURSION = define_type
  "command = Assign (S->S)
           | Seq command command
           | Ite (S->bool) command command
           | While (S->bool) command";;

let SKIP = new_definition
  `SKIP = Assign I`;;

let ABORT = new_definition
  `ABORT = While TRUE SKIP`;;

let IF = new_definition
  `IF e c = Ite e c SKIP`;;

let DO = new_definition
  `DO c e = c Seq (While e c)`;;

let ASSERT = new_definition
  `ASSERT g = Ite g SKIP ABORT`;;

(* ------------------------------------------------------------------------- *)
(* Annotation commands, to allow insertion of loop (in)variants.             *)
(* ------------------------------------------------------------------------- *)

let AWHILE = new_definition
  `AWHILE (i:S->bool) (v:S->S->bool) (e:S->bool) c = While e c`;;

let ADO = new_definition
  `ADO (i:S->bool) (v:S->S->bool) c (e:S->bool) = DO c e`;;

(* ------------------------------------------------------------------------- *)
(* Useful properties of type constructors for commands.                      *)
(* ------------------------------------------------------------------------- *)

let command_DISTINCT =
  (Miz3_inline.theorem "@binding:Examples/prog.ml:107:4:command_DISTINCT:0" {miz|(!a a0' (a1' :(S)command). ~(Assign a = a0' Seq (a1' :(S)command))) /\
(!a a0' (a1' :(S)command) a2'.
     ~(Assign a = Ite a0' (a1' :(S)command) a2')) /\
(!a a0' (a1' :(S)command). ~(Assign a = While a0' (a1' :(S)command))) /\
(!a0 a1 a0' (a1' :(S)command) a2'.
     ~(a0 Seq a1 = Ite a0' (a1' :(S)command) a2')) /\
(!a0 a1 a0' (a1' :(S)command).
     ~(a0 Seq a1 = While a0' (a1' :(S)command))) /\
(!a0 a1 a2 a0' (a1' :(S)command).
     ~(Ite a0 a1 a2 = While a0' (a1' :(S)command))) [1] by ACCEPT_TAC (distinctness "command");
|miz});;

let command_INJECTIVE =
  (Miz3_inline.theorem "@binding:Examples/prog.ml:110:4:command_INJECTIVE:0" {miz|(!(a :S->S). !a'. (Assign a = Assign a') = a = a') /\
(!a0 (a1 :(S)command) a0' a1'.
     (a0 Seq (a1 :(S)command) = a0' Seq a1') =
     (a0 = a0' /\ (a1 :(S)command) = a1')) /\
(!a0 (a1 :(S)command) a2 a0' a1' a2'.
     (Ite a0 (a1 :(S)command) a2 = Ite a0' a1' a2') =
     (a0 = a0' /\ (a1 :(S)command) = a1' /\ a2 = a2')) /\
(!a0 (a1 :(S)command) a0' a1'.
     (While a0 (a1 :(S)command) = While a0' a1') =
     (a0 = a0' /\ (a1 :(S)command) = a1')) [1] by ACCEPT_TAC (injectivity "command");
|miz});;

(* ------------------------------------------------------------------------- *)
(* Relational semantics of commands.                                         *)
(* ------------------------------------------------------------------------- *)

let sem_RULES,sem_INDUCT,sem_CASES = new_inductive_definition
  `(!f s. sem(Assign f) s (f s)) /\
   (!c1 c2 s s' s''. sem(c1) s s' /\ sem(c2) s' s''
                     ==> sem(c1 Seq c2) s s'') /\
   (!e c1 c2 s s'. e s /\ sem(c1) s s' ==> sem(Ite e c1 c2) s s') /\
   (!e c1 c2 s s'. ~(e s) /\ sem(c2) s s' ==> sem(Ite e c1 c2) s s') /\
   (!e c s. ~(e s) ==> sem(While e c) s s) /\
   (!e c s s' s''. e s /\ sem(c) s s' /\ sem(While e c) s' s''
               ==> sem(While e c) s s'')`;;

(* ------------------------------------------------------------------------- *)
(* A more "denotational" view of the semantics.                              *)
(* ------------------------------------------------------------------------- *)

let SEM_ASSIGN = Miz3_inline.prove
 (`sem(Assign f) s s' <=> (s' = f s)`,
  ("@binding:Examples/prog.ml:131:4:SEM_ASSIGN:0", {miz|parameter s' s be ?143338;
parameter f be ?143338->?143338;
sem (Assign f) s s' <=> s' = f s
proof
  (exists f'. Assign f = Assign f' /\ s' = f' s) \/
  (exists c1 c2 s''.
       Assign f = c1 Seq c2 /\ sem c1 s s'' /\ sem c2 s'' s') \/
  (exists e c1 c2. Assign f = Ite e c1 c2 /\ e s /\ sem c1 s s') \/
  (exists e c1 c2. Assign f = Ite e c1 c2 /\ ~e s /\ sem c2 s s') \/
  (exists e c. Assign f = While e c /\ s' = s /\ ~e s) \/
  (exists e c s''.
       Assign f = While e c /\
       e s /\
       sem c s s'' /\
       sem (While e c) s'' s') <=>
  s' = f s [sufficient] by (REWRITE_TAC [command_DISTINCT; command_INJECTIVE] THEN MESON_TAC []);
qed by GEN_REWRITE_TAC LAND_CONV [sem_CASES], sufficient;
|miz}));;

let SEM_SEQ = Miz3_inline.prove
 (`sem(c1 Seq c2) s s' <=> ?s''. sem c1 s s'' /\ sem c2 s'' s'`,
  ("@binding:Examples/prog.ml:136:4:SEM_SEQ:0", {miz|parameter c1 c2 be (?143348)command;
parameter s s' be ?143348;
sem (c1 Seq c2) s s' <=> (exists s''. sem c1 s s'' /\ sem c2 s'' s')
proof
  (exists f. c1 Seq c2 = Assign f /\ s' = f s) \/
  (exists c1' c2' s''.
       c1 Seq c2 = c1' Seq c2' /\ sem c1' s s'' /\ sem c2' s'' s') \/
  (exists e c1' c2'. c1 Seq c2 = Ite e c1' c2' /\ e s /\ sem c1' s s') \/
  (exists e c1' c2'. c1 Seq c2 = Ite e c1' c2' /\ ~e s /\ sem c2' s s') \/
  (exists e c. c1 Seq c2 = While e c /\ s' = s /\ ~e s) \/
  (exists e c s''.
       c1 Seq c2 = While e c /\
       e s /\
       sem c s s'' /\
       sem (While e c) s'' s') <=>
  (exists s''. sem c1 s s'' /\ sem c2 s'' s') [sufficient] by (REWRITE_TAC [command_DISTINCT; command_INJECTIVE] THEN MESON_TAC []);
qed by GEN_REWRITE_TAC LAND_CONV [sem_CASES], sufficient;
|miz}));;

let SEM_ITE = Miz3_inline.prove
 (`sem(Ite e c1 c2) s s' <=> e s /\ sem c1 s s' \/
                             ~(e s) /\ sem c2 s s'`,
  ("@binding:Examples/prog.ml:141:4:SEM_ITE:0", {miz|parameter c1 c2 be (?143386)command;
parameter e be ?143386->bool;
parameter s s' be ?143386;
sem (Ite e c1 c2) s s' <=> e s /\ sem c1 s s' \/ ~e s /\ sem c2 s s'
proof
  (exists f. Ite e c1 c2 = Assign f /\ s' = f s) \/
  (exists c1' c2' s''.
       Ite e c1 c2 = c1' Seq c2' /\ sem c1' s s'' /\ sem c2' s'' s') \/
  (exists e' c1' c2'.
       Ite e c1 c2 = Ite e' c1' c2' /\ e' s /\ sem c1' s s') \/
  (exists e' c1' c2'.
       Ite e c1 c2 = Ite e' c1' c2' /\ ~e' s /\ sem c2' s s') \/
  (exists e' c. Ite e c1 c2 = While e' c /\ s' = s /\ ~e' s) \/
  (exists e' c s''.
       Ite e c1 c2 = While e' c /\
       e' s /\
       sem c s s'' /\
       sem (While e' c) s'' s') <=>
  e s /\ sem c1 s s' \/ ~e s /\ sem c2 s s' [sufficient] by (REWRITE_TAC [command_DISTINCT; command_INJECTIVE] THEN MESON_TAC []);
qed by GEN_REWRITE_TAC LAND_CONV [sem_CASES], sufficient;
|miz}));;

let SEM_SKIP = Miz3_inline.prove
 (`sem(SKIP) s s' <=> (s' = s)`,
  ("@binding:Examples/prog.ml:147:4:SEM_SKIP:0", {miz|parameter s' s be ?143399;
sem SKIP s s' <=> s' = s by REWRITE_TAC [SKIP; SEM_ASSIGN; I_THM];
|miz}));;

let SEM_IF = Miz3_inline.prove
 (`sem(IF e c) s s' <=> e s /\ sem c s s' \/ ~(e s) /\ (s = s')`,
  ("@binding:Examples/prog.ml:151:4:SEM_IF:0", {miz|parameter c be (?143425)command;
parameter e be ?143425->bool;
parameter s s' be ?143425;
sem (IF e c) s s' <=> e s /\ sem c s s' \/ ~e s /\ s = s' by REWRITE_TAC [IF; SEM_ITE; SEM_SKIP; EQ_SYM_EQ];
|miz}));;

let SEM_WHILE = Miz3_inline.prove
 (`sem(While e c) s s' <=> sem(IF e (c Seq While e c)) s s'`,
  ("@binding:Examples/prog.ml:155:4:SEM_WHILE:0", {miz|parameter e be ?143450->bool;
parameter c be (?143450)command;
parameter s s' be ?143450;
sem (While e c) s s' <=> sem (IF e (c Seq While e c)) s s'
proof
  (exists f. While e c = Assign f /\ s' = f s) \/
  (exists c1 c2 s''.
       While e c = c1 Seq c2 /\ sem c1 s s'' /\ sem c2 s'' s') \/
  (exists e' c1 c2. While e c = Ite e' c1 c2 /\ e' s /\ sem c1 s s') \/
  (exists e' c1 c2. While e c = Ite e' c1 c2 /\ ~e' s /\ sem c2 s s') \/
  (exists e' c'. While e c = While e' c' /\ s' = s /\ ~e' s) \/
  (exists e' c' s''.
       While e c = While e' c' /\
       e' s /\
       sem c' s s'' /\
       sem (While e' c') s'' s') <=>
  e s /\ (exists s''. sem c s s'' /\ sem (While e c) s'' s') \/
  ~e s /\ s = s' [sufficient2] by (REWRITE_TAC [command_DISTINCT; command_INJECTIVE] THEN MESON_TAC []);
  (exists f. While e c = Assign f /\ s' = f s) \/
  (exists c1 c2 s''.
       While e c = c1 Seq c2 /\ sem c1 s s'' /\ sem c2 s'' s') \/
  (exists e' c1 c2. While e c = Ite e' c1 c2 /\ e' s /\ sem c1 s s') \/
  (exists e' c1 c2. While e c = Ite e' c1 c2 /\ ~e' s /\ sem c2 s s') \/
  (exists e' c'. While e c = While e' c' /\ s' = s /\ ~e' s) \/
  (exists e' c' s''.
       While e c = While e' c' /\
       e' s /\
       sem c' s s'' /\
       sem (While e' c') s'' s') <=>
  sem (IF e (c Seq While e c)) s s' [sufficient] by REWRITE_TAC [FUN_EQ_THM; SEM_IF; SEM_SEQ], sufficient2;
qed by GEN_REWRITE_TAC LAND_CONV [sem_CASES], sufficient;
|miz}));;

let SEM_ABORT = Miz3_inline.prove
 (`sem(ABORT) s s' <=> F`,
  ("@binding:Examples/prog.ml:161:4:SEM_ABORT:0", {miz|parameter s s' be ?143482;
sem ABORT s s' <=> false by exec_tactic "let lemma =\n  prove\n    ((parse_term \"!c s s'. sem c s s' ==> ~(c = ABORT)\"),\n      (then_\n         (then_\n            (then_ (MATCH_MP_TAC sem_INDUCT)\n               (REWRITE_TAC [command_DISTINCT; command_INJECTIVE; ABORT]))\n            (REWRITE_TAC [FUN_EQ_THM; TRUE])) (MESON_TAC []))) in\nMESON_TAC [lemma]";
|miz}));;

let SEM_DO = Miz3_inline.prove
 (`sem(DO c e) s s' <=> sem(c Seq IF e (DO c e)) s s'`,
  ("@binding:Examples/prog.ml:170:4:SEM_DO:0", {miz|parameter c be (?143505)command;
parameter e be ?143505->bool;
parameter s s' be ?143505;
sem (DO c e) s s' <=> sem (c Seq IF e (DO c e)) s s' by REWRITE_TAC [DO; SEM_SEQ; GSYM SEM_WHILE];
|miz}));;

let SEM_ASSERT = Miz3_inline.prove
 (`sem(ASSERT g) s s' <=> g s /\ (s' = s)`,
  ("@binding:Examples/prog.ml:174:4:SEM_ASSERT:0", {miz|parameter g be ?143518->bool;
parameter s' s be ?143518;
sem (ASSERT g) s s' <=> g s /\ s' = s by REWRITE_TAC [ASSERT; SEM_ITE; SEM_SKIP; SEM_ABORT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proofs that all commands are deterministic.                               *)
(* ------------------------------------------------------------------------- *)

let deterministic = new_definition
  `deterministic r <=> !s s1 s2. r s s1 /\ r s s2 ==> (s1 = s2)`;;

let DETERMINISM = Miz3_inline.prove
 (`!c:(S)command. deterministic(sem c)`,
  ("@binding:Examples/prog.ml:185:4:DETERMINISM:0", {miz|!(c:(S)command). (deterministic (sem c))
proof
  (forall f (s :S) s2. sem (Assign f) (s :S) s2 ==> f (s :S) = s2) /\
  (forall c1 c2 (s :S) s' s''.
       (forall s2. sem c1 (s :S) s2 ==> s' = s2) /\
       (forall s2. sem c2 s' s2 ==> s'' = s2)
       ==> (forall s2. sem (c1 Seq c2) (s :S) s2 ==> s'' = s2)) /\
  (forall e c1 c2 (s :S) s'.
       e (s :S) /\ (forall s2. sem c1 (s :S) s2 ==> s' = s2)
       ==> (forall s2. sem (Ite e c1 c2) (s :S) s2 ==> s' = s2)) /\
  (forall e c1 c2 (s :S) s'.
       ~e (s :S) /\ (forall s2. sem c2 (s :S) s2 ==> s' = s2)
       ==> (forall s2. sem (Ite e c1 c2) (s :S) s2 ==> s' = s2)) /\
  (forall e c (s :S).
       ~e (s :S)
       ==> (forall s2. sem (While e c) (s :S) s2 ==> (s :S) = s2)) /\
  (forall e c (s :S) s' s''.
       e (s :S) /\
       (forall s2. sem c (s :S) s2 ==> s' = s2) /\
       (forall s2. sem (While e c) s' s2 ==> s'' = s2)
       ==> (forall s2. sem (While e c) (s :S) s2 ==> s'' = s2)) [sufficient3]
  proof
    thus (!(f :S->S). forall s s2. sem (Assign f) s s2 ==> f s = s2)
    proof
      let f be S->S;
      let s s2 be S;
      (exists f'. Assign f = Assign f' /\ s2 = f' s) \/
      (exists c1 c2 s'. Assign f = c1 Seq c2 /\ sem c1 s s' /\ sem c2 s' s2) \/
      (exists e c1 c2. Assign f = Ite e c1 c2 /\ e s /\ sem c1 s s2) \/
      (exists e c1 c2. Assign f = Ite e c1 c2 /\ ~e s /\ sem c2 s s2) \/
      (exists e c. Assign f = While e c /\ s2 = s /\ ~e s) \/
      (exists e c s'.
           Assign f = While e c /\ e s /\ sem c s s' /\ sem (While e c) s' s2)
      ==> f s = s2 [sufficient9] by (REWRITE_TAC [command_DISTINCT; command_INJECTIVE] THEN ASM_MESON_TAC []);
    qed by ONCE_REWRITE_TAC [sem_CASES], sufficient9;
    thus (forall c1 c2 (s :S) s' s''.
         (forall s2. sem c1 (s :S) s2 ==> s' = s2) /\
         (forall s2. sem c2 s' s2 ==> s'' = s2)
         ==> (forall s2. sem (c1 Seq c2) (s :S) s2 ==> s'' = s2)) /\
    (forall e c1 c2 (s :S) s'.
         e (s :S) /\ (forall s2. sem c1 (s :S) s2 ==> s' = s2)
         ==> (forall s2. sem (Ite e c1 c2) (s :S) s2 ==> s' = s2)) /\
    (forall e c1 c2 (s :S) s'.
         ~e (s :S) /\ (forall s2. sem c2 (s :S) s2 ==> s' = s2)
         ==> (forall s2. sem (Ite e c1 c2) (s :S) s2 ==> s' = s2)) /\
    (forall e c (s :S).
         ~e (s :S)
         ==> (forall s2. sem (While e c) (s :S) s2 ==> (s :S) = s2)) /\
    (forall e c (s :S) s' s''.
         e (s :S) /\
         (forall s2. sem c (s :S) s2 ==> s' = s2) /\
         (forall s2. sem (While e c) s' s2 ==> s'' = s2)
         ==> (forall s2. sem (While e c) (s :S) s2 ==> s'' = s2))
    proof
      (!(c1 :(S)command).
       forall c2 s s' s''.
           (forall s2. sem c1 s s2 ==> s' = s2) /\
           (forall s2. sem c2 s' s2 ==> s'' = s2)
           ==> (forall s2. sem (c1 Seq c2) s s2 ==> s'' = s2)) [branch]
      proof
        let c1 c2 be (S)command;
        let s s' s'' be S;
        assume (forall s2. sem c1 s s2 ==> s' = s2) /\
        (forall s2. sem c2 s' s2 ==> s'' = s2) [hyp];
        let s2 be S;
        (exists f. c1 Seq c2 = Assign f /\ s2 = f s) \/
        (exists c1' c2' s'.
             c1 Seq c2 = c1' Seq c2' /\ sem c1' s s' /\ sem c2' s' s2) \/
        (exists e c1' c2'. c1 Seq c2 = Ite e c1' c2' /\ e s /\ sem c1' s s2) \/
        (exists e c1' c2'. c1 Seq c2 = Ite e c1' c2' /\ ~e s /\ sem c2' s s2) \/
        (exists e c. c1 Seq c2 = While e c /\ s2 = s /\ ~e s) \/
        (exists e c s'.
             c1 Seq c2 = While e c /\
             e s /\
             sem c s s' /\
             sem (While e c) s' s2)
        ==> s'' = s2 [sufficient4] by (REWRITE_TAC [command_DISTINCT; command_INJECTIVE] THEN ASM_MESON_TAC []), hyp;
      qed by ONCE_REWRITE_TAC [sem_CASES], sufficient4;
      (!(e :S->bool).
       forall c1 c2 s s'.
           e s /\ (forall s2. sem c1 s s2 ==> s' = s2)
           ==> (forall s2. sem (Ite e c1 c2) s s2 ==> s' = s2)) [branch2]
      proof
        let e be S->bool;
        let c1 c2 be (S)command;
        let s s' be S;
        assume e s /\ (forall s2. sem c1 s s2 ==> s' = s2) [hyp2];
        let s2 be S;
        (exists f. Ite e c1 c2 = Assign f /\ s2 = f s) \/
        (exists c1' c2' s'.
             Ite e c1 c2 = c1' Seq c2' /\ sem c1' s s' /\ sem c2' s' s2) \/
        (exists e' c1' c2'.
             Ite e c1 c2 = Ite e' c1' c2' /\ e' s /\ sem c1' s s2) \/
        (exists e' c1' c2'.
             Ite e c1 c2 = Ite e' c1' c2' /\ ~e' s /\ sem c2' s s2) \/
        (exists e' c. Ite e c1 c2 = While e' c /\ s2 = s /\ ~e' s) \/
        (exists e' c s'.
             Ite e c1 c2 = While e' c /\
             e' s /\
             sem c s s' /\
             sem (While e' c) s' s2)
        ==> s' = s2 [sufficient5] by (REWRITE_TAC [command_DISTINCT; command_INJECTIVE] THEN ASM_MESON_TAC []), hyp2;
      qed by ONCE_REWRITE_TAC [sem_CASES], sufficient5;
      (!(e :S->bool).
       forall c1 c2 s s'.
           ~e s /\ (forall s2. sem c2 s s2 ==> s' = s2)
           ==> (forall s2. sem (Ite e c1 c2) s s2 ==> s' = s2)) [branch3]
      proof
        let e be S->bool;
        let c1 c2 be (S)command;
        let s s' be S;
        assume ~e s /\ (forall s2. sem c2 s s2 ==> s' = s2) [hyp3];
        let s2 be S;
        (exists f. Ite e c1 c2 = Assign f /\ s2 = f s) \/
        (exists c1' c2' s'.
             Ite e c1 c2 = c1' Seq c2' /\ sem c1' s s' /\ sem c2' s' s2) \/
        (exists e' c1' c2'.
             Ite e c1 c2 = Ite e' c1' c2' /\ e' s /\ sem c1' s s2) \/
        (exists e' c1' c2'.
             Ite e c1 c2 = Ite e' c1' c2' /\ ~e' s /\ sem c2' s s2) \/
        (exists e' c. Ite e c1 c2 = While e' c /\ s2 = s /\ ~e' s) \/
        (exists e' c s'.
             Ite e c1 c2 = While e' c /\
             e' s /\
             sem c s s' /\
             sem (While e' c) s' s2)
        ==> s' = s2 [sufficient6] by (REWRITE_TAC [command_DISTINCT; command_INJECTIVE] THEN ASM_MESON_TAC []), hyp3;
      qed by ONCE_REWRITE_TAC [sem_CASES], sufficient6;
      (!(e :S->bool).
       forall c s. ~e s ==> (forall s2. sem (While e c) s s2 ==> s = s2)) [branch4]
      proof
        let e be S->bool;
        let c be (S)command;
        let s be S;
        assume ~e s [hyp4];
        let s2 be S;
        (exists f. While e c = Assign f /\ s2 = f s) \/
        (exists c1 c2 s'. While e c = c1 Seq c2 /\ sem c1 s s' /\ sem c2 s' s2) \/
        (exists e' c1 c2. While e c = Ite e' c1 c2 /\ e' s /\ sem c1 s s2) \/
        (exists e' c1 c2. While e c = Ite e' c1 c2 /\ ~e' s /\ sem c2 s s2) \/
        (exists e' c'. While e c = While e' c' /\ s2 = s /\ ~e' s) \/
        (exists e' c' s'.
             While e c = While e' c' /\
             e' s /\
             sem c' s s' /\
             sem (While e' c') s' s2)
        ==> s = s2 [sufficient7] by (REWRITE_TAC [command_DISTINCT; command_INJECTIVE] THEN ASM_MESON_TAC []), hyp4;
      qed by ONCE_REWRITE_TAC [sem_CASES], sufficient7;
      (!(e :S->bool).
       forall c s s' s''.
           e s /\
           (forall s2. sem c s s2 ==> s' = s2) /\
           (forall s2. sem (While e c) s' s2 ==> s'' = s2)
           ==> (forall s2. sem (While e c) s s2 ==> s'' = s2)) [branch5]
      proof
        let e be S->bool;
        let c be (S)command;
        let s s' s'' be S;
        assume e s /\
        (forall s2. sem c s s2 ==> s' = s2) /\
        (forall s2. sem (While e c) s' s2 ==> s'' = s2) [hyp5];
        let s2 be S;
        (exists f. While e c = Assign f /\ s2 = f s) \/
        (exists c1 c2 s'. While e c = c1 Seq c2 /\ sem c1 s s' /\ sem c2 s' s2) \/
        (exists e' c1 c2. While e c = Ite e' c1 c2 /\ e' s /\ sem c1 s s2) \/
        (exists e' c1 c2. While e c = Ite e' c1 c2 /\ ~e' s /\ sem c2 s s2) \/
        (exists e' c'. While e c = While e' c' /\ s2 = s /\ ~e' s) \/
        (exists e' c' s'.
             While e c = While e' c' /\
             e' s /\
             sem c' s s' /\
             sem (While e' c') s' s2)
        ==> s'' = s2 [sufficient8] by (REWRITE_TAC [command_DISTINCT; command_INJECTIVE] THEN ASM_MESON_TAC []), hyp5;
      qed by ONCE_REWRITE_TAC [sem_CASES], sufficient8;
    qed by REPEAT CONJ_TAC, branch, branch2, branch3, branch4, branch5;
  end;
  (!(c :(S)command).
   forall s s1. sem c s s1 ==> (forall s2. sem c s s2 ==> s1 = s2)) [sufficient2] by MATCH_MP_TAC sem_INDUCT, sufficient3;
  (!(c :(S)command).
   forall s s1 s2. sem c s s1 /\ sem c s s2 ==> s1 = s2) [sufficient] by SUBGOAL_THEN
    `!c s s1. sem c s s1 ==> !s2:S. sem c s s2 ==> (s1 = s2)`
    (fun th -> MESON_TAC [th]), sufficient2;
qed by REWRITE_TAC [deterministic], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Termination, weakest liberal precondition and weakest precondition.       *)
(* ------------------------------------------------------------------------- *)

let terminates = new_definition
  `terminates c s <=> ?s'. sem c s s'`;;

let wlp = new_definition
  `wlp c q s <=> !s'. sem c s s' ==> q s'`;;

let wp = new_definition
  `wp c q s <=> terminates c s /\ wlp c q s`;;

(* ------------------------------------------------------------------------- *)
(* Dijkstra's healthiness conditions (the last because of determinism).      *)
(* ------------------------------------------------------------------------- *)

let WP_TOTAL = Miz3_inline.prove
 (`!c. (wp c FALSE = FALSE)`,
  ("@binding:Examples/prog.ml:213:4:WP_TOTAL:0", {miz|!(c:(?143647)command). (wp c FALSE = FALSE) by (REWRITE_TAC [FUN_EQ_THM; wp; wlp; terminates; FALSE] THEN MESON_TAC []);
|miz}));;

let WP_MONOTONIC = Miz3_inline.prove
 (`q IMPLIES r ==> wp c q IMPLIES wp c r`,
  ("@binding:Examples/prog.ml:217:4:WP_MONOTONIC:0", {miz|parameter q r be ?143662->bool;
parameter c be (?143662)command;
q IMPLIES r ==> wp c q IMPLIES wp c r by (REWRITE_TAC [IMPLIES; wp; wlp; terminates] THEN MESON_TAC []);
|miz}));;

let WP_CONJUNCTIVE = Miz3_inline.prove
 (`(wp c q) AND (wp c r) = wp c (q AND r)`,
  ("@binding:Examples/prog.ml:221:4:WP_CONJUNCTIVE:0", {miz|parameter c be (?143681)command;
parameter q r be ?143681->bool;
wp c q AND wp c r = wp c (q AND r) by (REWRITE_TAC [FUN_EQ_THM; wp; wlp; terminates; AND] THEN MESON_TAC []);
|miz}));;

let WP_DISJUNCTIVE = Miz3_inline.prove
 (`(wp c p) OR (wp c q) = wp c (p OR q)`,
  ("@binding:Examples/prog.ml:225:4:WP_DISJUNCTIVE:0", {miz|parameter c be (?143700)command;
parameter p q be ?143700->bool;
wp c p OR wp c q = wp c (p OR q) by (REWRITE_TAC [FUN_EQ_THM; wp; wlp; OR; terminates] THEN MESON_TAC [REWRITE_RULE [deterministic] DETERMINISM]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Weakest preconditions for the primitive and derived commands.             *)
(* ------------------------------------------------------------------------- *)

let WP_ASSIGN = Miz3_inline.prove
 (`!f q. wp (Assign f) q = q o f`,
  ("@binding:Examples/prog.ml:234:4:WP_ASSIGN:0", {miz|!(f:?143721->?143721) q. (wp (Assign f) q = q o f) by (REWRITE_TAC [wp; wlp; terminates; o_THM; FUN_EQ_THM; SEM_ASSIGN] THEN MESON_TAC []);
|miz}));;

let WP_SEQ = Miz3_inline.prove
 (`!c1 c2 q. wp (c1 Seq c2) q = wp c1 (wp c2 q)`,
  ("@binding:Examples/prog.ml:239:4:WP_SEQ:0", {miz|!(c1:(?143750)command) c2 q. (wp (c1 Seq c2) q = wp c1 (wp c2 q)) by (REWRITE_TAC [wp; wlp; terminates; SEM_SEQ; FUN_EQ_THM] THEN MESON_TAC [REWRITE_RULE [deterministic] DETERMINISM]);
|miz}));;

let WP_ITE = Miz3_inline.prove
 (`!e c1 c2 q. wp (Ite e c1 c2) q = (e AND wp c1 q) OR (NOT e AND wp c2 q)`,
  ("@binding:Examples/prog.ml:244:4:WP_ITE:0", {miz|!(e:?143794->bool) c1 c2 q. (wp (Ite e c1 c2) q = e AND wp c1 q OR NOT e AND wp c2 q) by (REWRITE_TAC [wp; wlp; terminates; SEM_ITE; FUN_EQ_THM; AND; OR; NOT] THEN MESON_TAC []);
|miz}));;

let WP_WHILE = Miz3_inline.prove
 (`!e c. wp (IF e (c Seq While e c)) q = wp (While e c) q`,
  ("@binding:Examples/prog.ml:249:4:WP_WHILE:0", {miz|parameter q be ?143824->bool;
forall e c. wp (IF e (c Seq While e c)) q = wp (While e c) q by REWRITE_TAC [FUN_EQ_THM; wp; wlp; terminates; GSYM SEM_WHILE];
|miz}));;

let WP_SKIP = Miz3_inline.prove
 (`!q. wp SKIP q = q`,
  ("@binding:Examples/prog.ml:253:4:WP_SKIP:0", {miz|!(q:?143836->bool). (wp SKIP q = q) by REWRITE_TAC [FUN_EQ_THM; SKIP; WP_ASSIGN; I_THM; o_THM];
|miz}));;

let WP_ABORT = Miz3_inline.prove
 (`!q. wp ABORT q = FALSE`,
  ("@binding:Examples/prog.ml:257:4:WP_ABORT:0", {miz|!(q:?143849->bool). (wp ABORT q = FALSE) by REWRITE_TAC [FUN_EQ_THM; wp; wlp; terminates; SEM_ABORT; FALSE];
|miz}));;

let WP_IF = Miz3_inline.prove
 (`!e c q. wp (IF e c) q = (e AND wp c q) OR (NOT e AND q)`,
  ("@binding:Examples/prog.ml:261:4:WP_IF:0", {miz|!(e:?143885->bool) c q. (wp (IF e c) q = e AND wp c q OR NOT e AND q) by REWRITE_TAC [IF; WP_ITE; WP_SKIP];
|miz}));;

let WP_DO = Miz3_inline.prove
 (`!e c. wp (c Seq IF e (DO c e)) q = wp (DO c e) q`,
  ("@binding:Examples/prog.ml:265:4:WP_DO:0", {miz|parameter q be ?143915->bool;
forall e c. wp (c Seq IF e (DO c e)) q = wp (DO c e) q by REWRITE_TAC [FUN_EQ_THM; wp; wlp; terminates; GSYM SEM_DO];
|miz}));;

let WP_ASSERT = Miz3_inline.prove
 (`!g q. wp (ASSERT g) q = g AND q`,
  ("@binding:Examples/prog.ml:269:4:WP_ASSERT:0", {miz|!(g:?143935->bool) q. (wp (ASSERT g) q = g AND q) by (REWRITE_TAC [wp; wlp; terminates; SEM_ASSERT; FUN_EQ_THM; AND] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Rules for total correctness.                                              *)
(* ------------------------------------------------------------------------- *)

let correct = new_definition
  `correct p c q <=> p IMPLIES (wp c q)`;;

let CORRECT_PRESTRENGTH = Miz3_inline.prove
 (`!p p' c q. p IMPLIES p' /\ correct p' c q ==> correct p c q`,
  ("@binding:Examples/prog.ml:281:4:CORRECT_PRESTRENGTH:0", {miz|!(p:?143971->bool) p' c q. (p IMPLIES p' /\ correct p' c q ==> correct p c q) by REWRITE_TAC [correct; IMPLIES_TRANS];
|miz}));;

let CORRECT_POSTWEAK = Miz3_inline.prove
 (`!p c q q'. correct p c q' /\ q' IMPLIES q ==> correct p c q`,
  ("@binding:Examples/prog.ml:285:4:CORRECT_POSTWEAK:0", {miz|!(p:?144004->bool) c q q'. (correct p c q' /\ q' IMPLIES q ==> correct p c q) by (REWRITE_TAC [correct] THEN MESON_TAC [WP_MONOTONIC; IMPLIES_TRANS]);
|miz}));;

let CORRECT_ASSIGN = Miz3_inline.prove
 (`!p f q. (p IMPLIES (\s. q(f s))) ==> correct p (Assign f) q`,
  ("@binding:Examples/prog.ml:289:4:CORRECT_ASSIGN:0", {miz|!(p:?144032->bool) f q. (p IMPLIES (\s. q (f s)) ==> correct p (Assign f) q) by REWRITE_TAC [correct; WP_ASSIGN; IMPLIES; o_THM];
|miz}));;

let CORRECT_SEQ = Miz3_inline.prove
 (`!p q r c1 c2.
        correct p c1 r /\ correct r c2 q ==> correct p (c1 Seq c2) q`,
  ("@binding:Examples/prog.ml:293:4:CORRECT_SEQ:0", {miz|!(p:?144079->bool) q r c1 c2. (correct p c1 r /\ correct r c2 q ==> correct p (c1 Seq c2) q) by (REWRITE_TAC [correct; WP_SEQ; o_THM] THEN MESON_TAC [WP_MONOTONIC; IMPLIES_TRANS]);
|miz}));;

let CORRECT_ITE = Miz3_inline.prove
 (`!p e c1 c2 q.
       correct (p AND e) c1 q /\ correct (p AND (NOT e)) c2 q
       ==> correct p (Ite e c1 c2) q`,
  ("@binding:Examples/prog.ml:299:4:CORRECT_ITE:0", {miz|!(p:?144128->bool) e c1 c2 q. (correct (p AND e) c1 q /\ correct (p AND NOT e) c2 q
==> correct p (Ite e c1 c2) q) by (REWRITE_TAC [correct; WP_ITE; AND; NOT; IMPLIES; OR] THEN MESON_TAC []);
|miz}));;

let CORRECT_WHILE = Miz3_inline.prove
 (`! (<<) p c q e invariant.
       WF(<<) /\
       p IMPLIES invariant /\
       (NOT e) AND invariant IMPLIES q /\
       (!X:S. correct
              (invariant AND e AND (\s. X = s)) c (invariant AND (\s. s << X)))
       ==> correct p (While e c) q`,
  ("@binding:Examples/prog.ml:305:4:CORRECT_WHILE:0", {miz|(!(v :S->S->bool).
 !p c q e invariant.
     WF v /\
     p IMPLIES invariant /\
     NOT e AND invariant IMPLIES q /\
     (!X.
          correct (invariant AND e AND (\s. X = s)) c
          (invariant AND (\s. v s X)))
     ==> correct p (While e c) q) [1]
proof
  (!(p :S->bool).
   !invariant e q v c x.
       p x
       ==> (!X x.
                invariant x /\ e x /\ X = x
                ==> wp c (\x. invariant x /\ v x X) x)
       ==> (!x. ~e x /\ invariant x ==> q x)
       ==> (!x. p x ==> invariant x)
       ==> WF v
       ==> wp (While e c) q x) [2]
  proof
    let p invariant e q be S->bool;
    let << be S->S->bool;
    let c be (S)command;
    let x be S;
    assume p x [3];
    assume !X x.
               invariant x /\ e x /\ X = x
               ==> wp c (\x. invariant x /\ x << X) x [4];
    assume !x. ~e x /\ invariant x ==> q x [5];
    assume !x. p x ==> invariant x [6];
    assume WF (<<) [7];
    !s.
    (!y. y << s ==> invariant y ==> wp (While e c) q y)
    ==> invariant s
    ==> wp (While e c) q s [8]
    proof
      let s be S;
      invariant s
      ==> (!y. y << s ==> invariant y ==> wp (While e c) q y)
      ==> wp (While e c) q s [9]
      proof
        assume invariant s [10];
        assume !y. y << s ==> invariant y ==> wp (While e c) q y [11];
        e s ==> e s /\ wp c (wp (While e c) q) s \/ ~e s /\ q s [12]
        proof
          assume e s [13];
          invariant s /\ e s /\ s = s [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,3,11,10,13;
          wp c (\x. invariant x /\ x << s) s [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,6,5,4,3,11,10,13,14;
          !x. invariant x /\ x << s ==> wp (While e c) q x [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,3,11,10,13;
          (\x. invariant x /\ x << s) IMPLIES wp (While e c) q [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMPLIES]),7,6,5,4,3,11,10,13,16;
          (\x. invariant x /\ x << s) IMPLIES wp (While e c) q
          ==> wp c (\x. invariant x /\ x << s) s
          ==> wp c (wp (While e c) q) s [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [WP_MONOTONIC; IMPLIES]),7,6,5,4,3,11,10,13;
          wp c (\x. invariant x /\ x << s) s
          ==> wp c (wp (While e c) q) s [19] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(\\x:S. invariant x /\\ x << (s:S)) IMPLIES wp (While e c) q")
  MP_TAC),7,6,5,4,3,11,10,13,17,18;
          wp c (wp (While e c) q) s [20] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "wp c (\\x:S. invariant x /\\ x << s) (s:S) :bool")
  MP_TAC),7,6,5,4,3,11,10,13,15,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,11,10,13,20;
        ~e s ==> e s /\ wp c (wp (While e c) q) s \/ ~e s /\ q s [21]
        proof
          assume ~e s [22];
          q s [23]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,3,11,10,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,11,10,22,23;
        e s /\ wp c (wp (While e c) q) s \/ ~e s /\ q s [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(e:S->bool) s")),7,6,5,4,3,11,10,12,21;
        wp (IF e (c Seq While e c)) q s [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [WP_IF; WP_SEQ; AND; OR; NOT; o_THM]),7,6,5,4,3,11,10,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM WP_WHILE]),7,6,5,4,3,11,10,25;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),7,6,5,4,3,9;
    !s. invariant s ==> wp (While e c) q s [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [WF_IND]))),7,6,5,4,3,8;
    (!s. invariant s ==> wp (While e c) q s) ==> wp (While e c) q x [27]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!s:S. invariant s ==> wp (While e c) q s") MP_TAC),7,6,5,4,3,26,27;
  (!(v :S->S->bool).
   !p c q e invariant.
       WF v /\
       (!x. p x ==> invariant x) /\
       (!x. ~e x /\ invariant x ==> q x) /\
       (!X x.
            invariant x /\ e x /\ X = x
            ==> wp c (\x. invariant x /\ v x X) x)
       ==> (!x. p x ==> wp (While e c) q x)) [28]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [correct; IMPLIES; IN; AND; NOT]),28;
|miz}));;

let CORRECT_SKIP = Miz3_inline.prove
 (`!p q. (p IMPLIES q) ==> correct p SKIP q`,
  ("@binding:Examples/prog.ml:328:4:CORRECT_SKIP:0", {miz|!(p:?144273->bool) q. (p IMPLIES q ==> correct p SKIP q) by REWRITE_TAC [correct; WP_SKIP];
|miz}));;

let CORRECT_ABORT = Miz3_inline.prove
 (`!p q. F ==> correct p ABORT q`,
  ("@binding:Examples/prog.ml:332:4:CORRECT_ABORT:0", {miz|!(p:?144289->bool) q. (false ==> correct p ABORT q) by REWRITE_TAC [];
|miz}));;

let CORRECT_IF = Miz3_inline.prove
 (`!p e c q.
        correct (p AND e) c q /\ (p AND (NOT e)) IMPLIES q
        ==> correct p (IF e c) q`,
  ("@binding:Examples/prog.ml:336:4:CORRECT_IF:0", {miz|!(p:?144332->bool) e c q. (correct (p AND e) c q /\ p AND NOT e IMPLIES q ==> correct p (IF e c) q) by (REWRITE_TAC [correct; WP_IF; AND; NOT; IMPLIES; OR] THEN MESON_TAC []);
|miz}));;

let CORRECT_DO = Miz3_inline.prove
 (`! (<<) p q c invariant.
        WF(<<) /\
        (e AND invariant) IMPLIES p /\
        ((NOT e) AND invariant) IMPLIES q /\
        (!X:S. correct
               (p AND (\s. X = s)) c (invariant AND (\s. s << X)))
        ==> correct p (DO c e) q`,
  ("@binding:Examples/prog.ml:342:4:CORRECT_DO:0", {miz|parameter e be S->bool;
!v p q c invariant.
    WF v /\
    e AND invariant IMPLIES p /\
    NOT e AND invariant IMPLIES q /\
    (!X. correct (p AND (\s. X = s)) c (invariant AND (\s. v s X)))
    ==> correct p (DO c e) q [1]
proof
  !invariant p q v c.
      (!X. correct (p AND (\s. X = s)) c (invariant AND (\s. v s X)))
      ==> NOT e AND invariant IMPLIES q
      ==> e AND invariant IMPLIES p
      ==> WF v
      ==> correct p (DO c e) q [2]
  proof
    let invariant p q be S->bool;
    let << be S->S->bool;
    let c be (S)command;
    assume !X.
               correct (p AND (\s. X = s)) c
               (invariant AND (\s. s << X)) [3];
    assume NOT e AND invariant IMPLIES q [4];
    assume e AND invariant IMPLIES p [5];
    assume WF (<<) [6];
    (!X x. p x /\ X = x ==> wp c invariant x /\ wp c (\s. s << X) x) /\
    (!x. NOT e x /\ invariant x ==> q x) /\
    (!x. e x /\ invariant x ==> p x) /\
    WF (<<)
    ==> (!x. p x ==> wp c invariant x) [7] from MESON_TAC [];
    (!X. p AND (\s. X = s) IMPLIES wp c invariant AND wp c (\s. s << X)) /\
    NOT e AND invariant IMPLIES q /\
    e AND invariant IMPLIES p /\
    WF (<<)
    ==> p IMPLIES wp c invariant [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND; IMPLIES]),7;
    (!X. correct (p AND (\s. X = s)) c (invariant AND (\s. s << X))) /\
    NOT e AND invariant IMPLIES q /\
    e AND invariant IMPLIES p /\
    WF (<<)
    ==> correct p c invariant [9]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [correct; GSYM WP_CONJUNCTIVE]),8;
    correct p c invariant [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),6,5,4,3,9;
    !X. correct (invariant AND e AND (\s. X = s)) c (invariant AND (\s. s << X)) [11]
    proof
      let X be S;
      (!x. e x /\ invariant x ==> p x)
      ==> (!x. invariant x /\ e x /\ X = x ==> p x /\ X = x) [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),6,4,3;
      e AND invariant IMPLIES p
      ==> invariant AND e AND (\s. X = s) IMPLIES p AND (\s. X = s) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [AND; IMPLIES]),6,4,3,12;
      invariant AND e AND (\s. X = s) IMPLIES p AND (\s. X = s) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(e:S->bool) AND invariant IMPLIES p")),6,5,4,3,13;
      invariant AND e AND (\s. X = s) IMPLIES p AND (\s. X = s) /\
      correct (p AND (\s. X = s)) c (invariant AND (\s. s << X)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,14;
      ?p'.
          invariant AND e AND (\s. X = s) IMPLIES p' /\
          correct p' c (invariant AND (\s. s << X)) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p AND (\\s:S. X = s)")),6,5,4,3,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CORRECT_PRESTRENGTH),6,5,4,3,16;
    WF (<<) /\
    invariant IMPLIES invariant /\
    NOT e AND invariant IMPLIES q /\
    (!X.
    correct (invariant AND e AND (\s. X = s)) c (invariant AND (\s. s << X))) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IMPLIES]),6,5,4,3,11;
    ?v invariant'.
    WF v /\
    invariant IMPLIES invariant' /\
    NOT e AND invariant' IMPLIES q /\
    (!X.
    correct (invariant' AND e AND (\s. X = s)) c
    (invariant' AND (\s. v s X))) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(<<) :S->S->bool"; parse_term "invariant:S->bool"]),6,5,4,3,17;
    correct invariant (While e c) q [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CORRECT_WHILE),6,5,4,3,18;
    correct p c invariant /\ correct invariant (While e c) q [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,19;
    ?r. correct p c r /\ correct r (While e c) q [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "invariant:S->bool")),6,5,4,3,20;
    correct p (c Seq While e c) q [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CORRECT_SEQ),6,5,4,3,21;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [DO]),6,5,4,3,22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CORRECT_ASSERT = Miz3_inline.prove
 (`!p g q. p IMPLIES (g AND q) ==> correct p (ASSERT g) q`,
  ("@binding:Examples/prog.ml:364:4:CORRECT_ASSERT:0", {miz|!(p:?144454->bool) g q. (p IMPLIES g AND q ==> correct p (ASSERT g) q) by REWRITE_TAC [correct; WP_ASSERT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* VCs for the basic commands (in fact only assign should be needed).        *)
(* ------------------------------------------------------------------------- *)

let VC_ASSIGN = Miz3_inline.prove
 (`p IMPLIES (q o f) ==> correct p (Assign f) q`,
  ("@binding:Examples/prog.ml:372:4:VC_ASSIGN:0", {miz|parameter p q be ?144463->bool;
parameter f be ?144463->?144463;
p IMPLIES q o f ==> correct p (Assign f) q by REWRITE_TAC [o_DEF; CORRECT_ASSIGN];
|miz}));;

let VC_SKIP = Miz3_inline.prove
 (`p IMPLIES q ==> correct p SKIP q`,
  ("@binding:Examples/prog.ml:376:4:VC_SKIP:0", {miz|parameter p q be ?144482->bool;
p IMPLIES q ==> correct p SKIP q by REWRITE_TAC [CORRECT_SKIP];
|miz}));;

let VC_ABORT = Miz3_inline.prove
 (`F ==> correct p ABORT q`,
  ("@binding:Examples/prog.ml:380:4:VC_ABORT:0", {miz|parameter p q be ?144490->bool;
false ==> correct p ABORT q by MATCH_ACCEPT_TAC CORRECT_ABORT;
|miz}));;

let VC_ASSERT = Miz3_inline.prove
 (`p IMPLIES (b AND q) ==> correct p (ASSERT b) q`,
  ("@binding:Examples/prog.ml:384:4:VC_ASSERT:0", {miz|parameter p b q be ?144505->bool;
p IMPLIES b AND q ==> correct p (ASSERT b) q by REWRITE_TAC [CORRECT_ASSERT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* VCs for composite commands other than sequences.                          *)
(* ------------------------------------------------------------------------- *)

let VC_ITE = Miz3_inline.prove
 (`correct (p AND e) c1 q /\ correct (p AND NOT e) c2 q
   ==> correct p (Ite e c1 c2) q`,
  ("@binding:Examples/prog.ml:392:4:VC_ITE:0", {miz|parameter p e q be ?144534->bool;
parameter c1 c2 be (?144534)command;
correct (p AND e) c1 q /\ correct (p AND NOT e) c2 q
==> correct p (Ite e c1 c2) q by REWRITE_TAC [CORRECT_ITE];
|miz}));;

let VC_IF = Miz3_inline.prove
 (`correct (p AND e) c q /\ p AND NOT e IMPLIES q
   ==> correct p (IF e c) q`,
  ("@binding:Examples/prog.ml:397:4:VC_IF:0", {miz|parameter p e q be ?144561->bool;
parameter c be (?144561)command;
correct (p AND e) c q /\ p AND NOT e IMPLIES q ==> correct p (IF e c) q by REWRITE_TAC [CORRECT_IF];
|miz}));;

let VC_AWHILE_VARIANT = Miz3_inline.prove
 (`WF(<<) /\
   p IMPLIES invariant /\
   (NOT e) AND invariant IMPLIES q /\
   (!X. correct
        (invariant AND e AND (\s. X = s)) c (invariant AND (\s. s << X)))
   ==> correct p (AWHILE invariant (<<) e c) q`,
  ("@binding:Examples/prog.ml:402:4:VC_AWHILE_VARIANT:0", {miz|parameter p invariant e q be ?144618->bool;
parameter << be ?144618->?144618->bool;
parameter c be (?144618)command;
WF (<<) /\
p IMPLIES invariant /\
NOT e AND invariant IMPLIES q /\
(forall X.
     correct (invariant AND e AND (\s. X = s)) c
     (invariant AND (\s. s << X)))
==> correct p (AWHILE invariant (<<) e c) q by REWRITE_TAC [AWHILE; CORRECT_WHILE];
|miz}));;

let VC_AWHILE_MEASURE = Miz3_inline.prove
 (`p IMPLIES invariant /\
   (NOT e) AND invariant IMPLIES q /\
   (!X. correct
          (invariant AND e AND (\s:S. X = m(s)))
          c
          (invariant AND (\s. m(s) < X)))
   ==> correct p (AWHILE invariant (MEASURE m) e c) q`,
  ("@binding:Examples/prog.ml:411:4:VC_AWHILE_MEASURE:0", {miz|parameter p invariant e q be S->bool;
parameter m be S->num;
parameter c be (S)command;
p IMPLIES invariant /\
NOT e AND invariant IMPLIES q /\
(forall X.
     correct (invariant AND e AND (\s. X = m s)) c
     (invariant AND (\s. m s < X)))
==> correct p (AWHILE invariant (MEASURE m) e c) q
proof
  assume p IMPLIES invariant /\
  NOT e AND invariant IMPLIES q /\
  (forall X.
       correct (invariant AND e AND (\s. X = m s)) c
       (invariant AND (\s. m s < X))) [hyp];
  p IMPLIES invariant [part] by MESON_TAC, hyp;
  NOT e AND invariant IMPLIES q [part2] by MESON_TAC, hyp;
  forall X.
      correct (invariant AND e AND (\s. X = m s)) c
      (invariant AND (\s. m s < X)) [part3] by MESON_TAC, hyp;
  forall X.
      correct (invariant AND e AND (\s. X = s)) c
      (invariant AND (\s. MEASURE m s X)) [sufficient2]
  proof
    let X be S;
    correct (invariant AND e AND (\s. m X = m s)) c
    (invariant AND (\s. m s < m X)) [fact] by SPEC `(m:S->num) X`, part3;
    correct (invariant AND e AND (\s. m X = m s)) c
    (invariant AND (\s. m s < m X))
    ==> correct (invariant AND e AND (\s. X = s)) c
        (invariant AND (\s. MEASURE m s X)) [sufficient3] by (REWRITE_TAC [correct; AND; IMPLIES; MEASURE] THEN MESON_TAC []), part, part2, part3;
  qed by MATCH_MP_TAC, sufficient3, fact;
  WF (MEASURE m) /\
  p IMPLIES invariant /\
  NOT e AND invariant IMPLIES q /\
  (forall X.
       correct (invariant AND e AND (\s. X = s)) c
       (invariant AND (\s. MEASURE m s X))) [sufficient] by ASM_REWRITE_TAC [WF_MEASURE], part, part2, part3, sufficient2;
qed by MATCH_MP_TAC VC_AWHILE_VARIANT, sufficient;
|miz}));;

let VC_ADO_VARIANT = Miz3_inline.prove
 (`WF(<<) /\
   (e AND invariant) IMPLIES p /\
   ((NOT e) AND invariant) IMPLIES q /\
   (!X. correct
          (p AND (\s. X = s)) c (invariant AND (\s. s << X)))
   ==> correct p (ADO invariant (<<) c e) q`,
  ("@binding:Examples/prog.ml:424:4:VC_ADO_VARIANT:0", {miz|parameter p invariant e q be ?144736->bool;
parameter << be ?144736->?144736->bool;
parameter c be (?144736)command;
WF (<<) /\
e AND invariant IMPLIES p /\
NOT e AND invariant IMPLIES q /\
(forall X. correct (p AND (\s. X = s)) c (invariant AND (\s. s << X)))
==> correct p (ADO invariant (<<) c e) q by REWRITE_TAC [ADO; CORRECT_DO];
|miz}));;

let VC_ADO_MEASURE = Miz3_inline.prove
 (`(e AND invariant) IMPLIES p /\
   ((NOT e) AND invariant) IMPLIES q /\
   (!X. correct
          (p AND (\s:S. X = m(s))) c (invariant AND (\s. m(s) < X)))
   ==> correct p (ADO invariant (MEASURE m) c e) q`,
  ("@binding:Examples/prog.ml:433:4:VC_ADO_MEASURE:0", {miz|parameter p invariant e q be S->bool;
parameter m be S->num;
parameter c be (S)command;
e AND invariant IMPLIES p /\
NOT e AND invariant IMPLIES q /\
(forall X.
     correct (p AND (\s. X = m s)) c (invariant AND (\s. m s < X)))
==> correct p (ADO invariant (MEASURE m) c e) q
proof
  assume e AND invariant IMPLIES p /\
  NOT e AND invariant IMPLIES q /\
  (forall X.
       correct (p AND (\s. X = m s)) c (invariant AND (\s. m s < X))) [hyp];
  e AND invariant IMPLIES p [part] by MESON_TAC, hyp;
  NOT e AND invariant IMPLIES q [part2] by MESON_TAC, hyp;
  forall X. correct (p AND (\s. X = m s)) c (invariant AND (\s. m s < X)) [part3] by MESON_TAC, hyp;
  forall X.
      correct (p AND (\s. X = s)) c (invariant AND (\s. MEASURE m s X)) [sufficient2]
  proof
    let X be S;
    correct (p AND (\s. m X = m s)) c (invariant AND (\s. m s < m X)) [fact] by SPEC `(m:S->num) X`, part3;
    correct (p AND (\s. m X = m s)) c (invariant AND (\s. m s < m X))
    ==> correct (p AND (\s. X = s)) c (invariant AND (\s. MEASURE m s X)) [sufficient3] by (REWRITE_TAC [correct; AND; IMPLIES; MEASURE] THEN MESON_TAC []), part, part2, part3;
  qed by MATCH_MP_TAC, sufficient3, fact;
  WF (MEASURE m) /\
  e AND invariant IMPLIES p /\
  NOT e AND invariant IMPLIES q /\
  (forall X.
       correct (p AND (\s. X = s)) c (invariant AND (\s. MEASURE m s X))) [sufficient] by ASM_REWRITE_TAC [WF_MEASURE], part, part2, part3, sufficient2;
qed by MATCH_MP_TAC VC_ADO_VARIANT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* VCs for sequences of commands, using intelligence where possible.         *)
(* ------------------------------------------------------------------------- *)

let VC_SEQ_ASSERT_LEFT = Miz3_inline.prove
 (`p IMPLIES b /\ correct b c q ==> correct p (ASSERT b Seq c) q`,
  ("@binding:Examples/prog.ml:448:4:VC_SEQ_ASSERT_LEFT:0", {miz|parameter p b q be ?144830->bool;
parameter c be (?144830)command;
p IMPLIES b /\ correct b c q ==> correct p (ASSERT b Seq c) q by MESON_TAC
  [CORRECT_SEQ;
  CORRECT_ASSERT;
  CORRECT_PRESTRENGTH;
  PRED_TAUT `(p IMPLIES b) ==> (p IMPLIES b AND p)`];
|miz}));;

let VC_SEQ_ASSERT_RIGHT = Miz3_inline.prove
 (`correct p c b /\ b IMPLIES q ==> correct p (c Seq (ASSERT b)) q`,
  ("@binding:Examples/prog.ml:453:4:VC_SEQ_ASSERT_RIGHT:0", {miz|parameter p b q be ?144863->bool;
parameter c be (?144863)command;
correct p c b /\ b IMPLIES q ==> correct p (c Seq ASSERT b) q by MESON_TAC
  [CORRECT_SEQ;
  CORRECT_ASSERT;
  PRED_TAUT `(p IMPLIES b) ==> (p IMPLIES p AND b)`];
|miz}));;

let VC_SEQ_ASSERT_MIDDLE = Miz3_inline.prove
 (`correct p c b /\ correct b c' q
   ==> correct p (c Seq (ASSERT b) Seq c') q`,
  ("@binding:Examples/prog.ml:458:4:VC_SEQ_ASSERT_MIDDLE:0", {miz|parameter p b q be ?144895->bool;
parameter c c' be (?144895)command;
correct p c b /\ correct b c' q ==> correct p (c Seq ASSERT b Seq c') q by MESON_TAC
  [CORRECT_SEQ; CORRECT_ASSERT; PRED_TAUT `b IMPLIES b AND b`];
|miz}));;

let VC_SEQ_ASSIGN_LEFT = Miz3_inline.prove
 (`(p o f = p) /\ (f o f = f) /\
   correct (p AND (\s:S. s = f s)) c q
   ==> correct p ((Assign f) Seq c) q`,
  ("@binding:Examples/prog.ml:463:4:VC_SEQ_ASSIGN_LEFT:0", {miz|parameter p q be S->bool;
parameter f be S->S;
parameter c be (S)command;
p o f = p /\ f o f = f /\ correct (p AND (\s. s = f s)) c q
==> correct p (Assign f Seq c) q
proof
  (forall x. p (f x) <=> p x) /\
  (forall x. f (f x) = f x) /\
  correct (p AND (\s. s = f s)) c q
  ==> correct p (Assign f Seq c) q [sufficient]
  proof
    assume (forall x. p (f x) <=> p x) /\
    (forall x. f (f x) = f x) /\
    correct (p AND (\s. s = f s)) c q [hyp];
    exists r. correct p (Assign f) r /\ correct r c q [sufficient2]
    proof
      take p AND (\s. s = f s);
      p IMPLIES (p AND (\s. s = f s)) o f [sufficient4] by ASM_REWRITE_TAC [IMPLIES; AND; o_THM], hyp;
      correct p (Assign f) (p AND (\s. s = f s)) [sufficient3] by MATCH_MP_TAC VC_ASSIGN, sufficient4;
    qed by ASM_REWRITE_TAC [], hyp, sufficient3;
  qed by MATCH_MP_TAC CORRECT_SEQ, sufficient2;
qed by REWRITE_TAC [FUN_EQ_THM; o_THM], sufficient;
|miz}));;

let VC_SEQ_ASSIGN_RIGHT = Miz3_inline.prove
 (`correct p c (q o f) ==> correct p (c Seq (Assign f)) q`,
  ("@binding:Examples/prog.ml:472:4:VC_SEQ_ASSIGN_RIGHT:0", {miz|parameter p q be ?144964->bool;
parameter c be (?144964)command;
parameter f be ?144964->?144964;
correct p c (q o f) ==> correct p (c Seq Assign f) q by MESON_TAC
  [CORRECT_SEQ; VC_ASSIGN; PRED_TAUT `(p:S->bool) IMPLIES p`];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Parser for correctness assertions.                                        *)
(* ------------------------------------------------------------------------- *)

let rec dive_to_var ptm =
  match ptm with
    Varp(_,_) as vp -> vp | Typing(t,_) -> dive_to_var t | _ -> fail();;

let reserve_program_words,unreserve_program_words =
  let words = ["var"; "end"; "skip"; "abort";
               ":="; "if"; "then"; "else"; "while"; "do"] in
  (fun () -> reserve_words words),
  (fun () -> unreserve_words words);;

reserve_program_words();;

let parse_program,parse_program_assertion =
  let assign_ptm = Varp("Assign",dpty)
  and seq_ptm = Varp("Seq",dpty)
  and ite_ptm = Varp("Ite",dpty)
  and while_ptm = Varp("While",dpty)
  and skip_ptm = Varp("SKIP",dpty)
  and abort_ptm = Varp("ABORT",dpty)
  and if_ptm = Varp("IF",dpty)
  and do_ptm = Varp("DO",dpty)
  and assert_ptm = Varp("ASSERT",dpty)
  and awhile_ptm = Varp("AWHILE",dpty)
  and ado_ptm = Varp("ADO",dpty) in
  let pmk_pair(ptm1,ptm2) = Combp(Combp(Varp(",",dpty),ptm1),ptm2) in
  let varname ptm =
    match dive_to_var ptm with Varp(n,_) -> n | _ -> fail() in
  let rec assign s v e =
    match s with
      Combp(Combp(pop,lptm),rptm) ->
        if varname pop = "," then
          Combp(Combp(pop,assign lptm v e),assign rptm v e)
        else fail()
    | _ -> if varname s = v then e else s in
  let lmk_assign s v e = Combp(assign_ptm,Absp(s,assign s v e))
  and lmk_seq c cs =
    if cs = [] then c else Combp(Combp(seq_ptm,c),hd cs)
  and lmk_ite e c1 c2 = Combp(Combp(Combp(ite_ptm,e),c1),c2)
  and lmk_while e c = Combp(Combp(while_ptm,e),c)
  and lmk_skip _ = skip_ptm
  and lmk_abort _ = abort_ptm
  and lmk_if e c = Combp(Combp(if_ptm,e),c)
  and lmk_do c e = Combp(Combp(do_ptm,c),e)
  and lmk_assert e = Combp(assert_ptm,e)
  and lmk_awhile i v e c = Combp(Combp(Combp(Combp(awhile_ptm,i),v),e),c)
  and lmk_ado i v c e = Combp(Combp(Combp(Combp(ado_ptm,i),v),c),e) in
  let lmk_gwhile al e c =
    if al = [] then lmk_while e c
    else lmk_awhile (fst(hd al)) (snd(hd al)) e c
  and lmk_gdo al c e =
    if al = [] then lmk_do c e
    else lmk_ado (fst(hd al)) (snd(hd al)) c e in
  let expression s = parse_preterm >> (fun p -> Absp(s,p)) in
  let identifier =
      function ((Ident n)::rest) -> n,rest
        | _ -> raise Noparse in
  let variant s =
     (a (Ident "variant") ++ parse_preterm
      >> snd)
  ||| (a (Ident "measure") ++ expression s
       >> fun (_,m) -> Combp(Varp("MEASURE",dpty),m)) in
  let annotation s =
      a (Resword "[") ++ a (Ident "invariant") ++ expression s ++
      a (Resword ";") ++ variant s ++ a (Resword "]")
  >> fun (((((_,_),i),_),v),_) -> (i,v) in
  let rec command s i =
   (   (a (Resword "(") ++ commands s ++ a (Resword ")")
       >> (fun ((_,c),_) -> c))
    ||| (a (Resword "skip")
         >> lmk_skip)
    ||| (a (Resword "abort")
         >> lmk_abort)
    ||| (a (Resword "if") ++ expression s ++ a (Resword "then") ++ command s ++
         possibly (a (Resword "else") ++ command s >> snd)
         >> (fun ((((_,e),_),c),cs) -> if cs = [] then lmk_if e c
                                       else lmk_ite e c (hd cs)))
    ||| (a (Resword "while") ++ expression s ++ a (Resword "do") ++
                                possibly (annotation s) ++ command s
         >> (fun ((((_,e),_),al),c) -> lmk_gwhile al e c))
    ||| (a (Resword "do") ++ possibly (annotation s) ++
                             command s ++ a (Resword "while") ++ expression s
         >> (fun ((((_,al),c),_),e) -> lmk_gdo al c e))
    ||| (a (Resword "{") ++ expression s ++ a (Resword "}")
         >> (fun ((_,e),_) -> lmk_assert e))
    ||| (identifier ++ a (Resword ":=") ++ parse_preterm
         >> (fun ((v,_),e) -> lmk_assign s v e))) i
  and commands s i =
      (command s ++ possibly (a (Resword ";") ++ commands s >> snd)
       >> (fun (c,cs) -> lmk_seq c cs)) i in
  let program i =
    let ((_,s),_),r =
      (a (Resword "var") ++ parse_preterm ++ a (Resword ";")) i in
    let c,r' = (commands s ++ a (Resword "end") >> fst) r in
    (s,c),r' in
  let assertion =
    a (Ident "correct") ++ parse_preterm ++ program ++ parse_preterm
    >> fun (((_,p),(s,c)),q) ->
        Combp(Combp(Combp(Varp("correct",dpty),Absp(s,p)),c),Absp(s,q)) in
  (program >> snd),assertion;;

(* ------------------------------------------------------------------------- *)
(* Introduce the variables in the VCs.                                       *)
(* ------------------------------------------------------------------------- *)

let STATE_GEN_TAC =
  let PAIR_CONV = REWR_CONV(GSYM PAIR) in
  let rec repair vs v acc =
    try let l,r = dest_pair vs in
        let th = PAIR_CONV v in
        let tm = rand(concl th) in
        let rtm = rator tm in
        let lth,acc1 = repair l (rand rtm) acc in
        let rth,acc2 = repair r (rand tm) acc1 in
        TRANS th (MK_COMB(AP_TERM (rator rtm) lth,rth)),acc2
    with Failure _ -> REFL v,((v,vs)::acc) in
  fun (asl,w) ->
    let abstm = find_term (fun t -> not (is_abs t) && is_gabs t) w in
    let vs = fst(dest_gabs abstm) in
    let v = genvar(type_of(fst(dest_forall w))) in
    let th,gens = repair vs v [] in
    (X_GEN_TAC v THEN SUBST1_TAC th THEN
     MAP_EVERY SPEC_TAC gens THEN REPEAT GEN_TAC) (asl,w);;

let STATE_GEN_TAC' =
  let PAIR_CONV = REWR_CONV(GSYM PAIR) in
  let rec repair vs v acc =
    try let l,r = dest_pair vs in
        let th = PAIR_CONV v in
        let tm = rand(concl th) in
        let rtm = rator tm in
        let lth,acc1 = repair l (rand rtm) acc in
        let rth,acc2 = repair r (rand tm) acc1 in
        TRANS th (MK_COMB(AP_TERM (rator rtm) lth,rth)),acc2
    with Failure _ -> REFL v,((v,vs)::acc) in
  fun (asl,w) ->
    let abstm = find_term (fun t -> not (is_abs t) && is_gabs t) w in
    let vs0 = fst(dest_gabs abstm) in
    let vl0 = striplist dest_pair vs0 in
    let vl = map (variant (variables (list_mk_conj(w::map (concl o snd) asl))))
                 vl0 in
    let vs = end_itlist (curry mk_pair) vl in
    let v = genvar(type_of(fst(dest_forall w))) in
    let th,gens = repair vs v [] in
    (X_GEN_TAC v THEN SUBST1_TAC th THEN
     MAP_EVERY SPEC_TAC gens THEN REPEAT GEN_TAC) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Tidy up a verification condition.                                         *)
(* ------------------------------------------------------------------------- *)

let VC_UNPACK_TAC =
  REWRITE_TAC[IMPLIES; o_THM; FALSE; TRUE; AND; OR; NOT; IMP] THEN
  STATE_GEN_TAC THEN CONV_TAC(REDEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[PAIR_EQ; GSYM CONJ_ASSOC];;

(* ------------------------------------------------------------------------- *)
(* Calculate a (pseudo-) weakest precondition for command.                   *)
(* ------------------------------------------------------------------------- *)

let find_pwp =
  let wptms =
    (map (snd o strip_forall o concl)
         [WP_ASSIGN; WP_ITE; WP_SKIP; WP_ABORT; WP_IF; WP_ASSERT]) @
    [`wp (AWHILE i v e c) q = i`; `wp (ADO i v c e) q = i`] in
  let conv tm =
    tryfind (fun t -> rand (instantiate (term_match [] (lhand t) tm) t))
            wptms in
  fun tm q -> conv(mk_comb(list_mk_icomb "wp" [tm],q));;

(* ------------------------------------------------------------------------- *)
(* Tools for automatic VC generation from annotated program.                 *)
(* ------------------------------------------------------------------------- *)

let VC_SEQ_TAC =
  let is_seq = is_binary "Seq"
  and strip_seq = striplist (dest_binary "Seq")
  and is_assert tm =
    try fst(dest_const(rator tm)) = "ASSERT" with Failure _ -> false
  and is_assign tm =
     try fst(dest_const(rator tm)) = "Assign" with Failure _ -> false
  and SIDE_TAC =
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN STATE_GEN_TAC THEN
    PURE_REWRITE_TAC[IMPLIES; o_THM; FALSE; TRUE; AND; OR; NOT; IMP] THEN
    CONV_TAC(REDEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[PAIR_EQ] THEN NO_TAC in
  let ADJUST_TAC ptm ptm' ((_,w) as gl) =
    let w' = subst [ptm',ptm] w in
    let th = EQT_ELIM(REWRITE_CONV[correct; WP_SEQ] (mk_eq(w,w'))) in
    GEN_REWRITE_TAC I [th] gl in
  fun (asl,w) ->
    let cptm,q = dest_comb w in
    let cpt,ptm = dest_comb cptm in
    let ctm,p = dest_comb cpt in
    let ptms = strip_seq ptm in
    let seq = rator(rator ptm) in
    try let atm = find is_assert ptms in
        let i = index atm ptms in
        if i = 0 then
          let ptm' = mk_binop seq (hd ptms) (list_mk_binop seq (tl ptms)) in
          (ADJUST_TAC ptm ptm' THEN
           MATCH_MP_TAC VC_SEQ_ASSERT_LEFT THEN CONJ_TAC THENL
            [VC_UNPACK_TAC; ALL_TAC]) (asl,w)
        else if i = length ptms - 1 then
          let ptm' = mk_binop seq (list_mk_binop seq (butlast ptms))
                                  (last ptms) in
          (ADJUST_TAC ptm ptm' THEN
           MATCH_MP_TAC VC_SEQ_ASSERT_RIGHT THEN CONJ_TAC THENL
            [ALL_TAC; VC_UNPACK_TAC]) (asl,w)
        else
          let l,mr = chop_list (index atm ptms) ptms in
          let ptm' = mk_binop seq (list_mk_binop seq l)
                       (mk_binop seq (hd mr) (list_mk_binop seq (tl mr))) in
          (ADJUST_TAC ptm ptm' THEN
           MATCH_MP_TAC VC_SEQ_ASSERT_MIDDLE THEN CONJ_TAC) (asl,w)
    with Failure "find" -> try
        if is_assign (hd ptms) then
          let ptm' = mk_binop seq (hd ptms) (list_mk_binop seq (tl ptms)) in
          (ADJUST_TAC ptm ptm' THEN
           MATCH_MP_TAC VC_SEQ_ASSIGN_LEFT THEN REPEAT CONJ_TAC THENL
            [SIDE_TAC; SIDE_TAC; ALL_TAC]) (asl,w)
        else fail()
    with Failure _ ->
        let ptm' = mk_binop seq
          (list_mk_binop seq (butlast ptms)) (last ptms) in
        let pwp = find_pwp (rand ptm') q in
        (ADJUST_TAC ptm ptm' THEN MATCH_MP_TAC CORRECT_SEQ THEN
         EXISTS_TAC pwp THEN CONJ_TAC)
        (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Tactic to apply a 1-step VC generation.                                   *)
(* ------------------------------------------------------------------------- *)

let VC_STEP_TAC =
  let tacnet =
  itlist (enter [])
   [`correct p SKIP q`,
    MATCH_MP_TAC VC_SKIP THEN VC_UNPACK_TAC;
    `correct p (ASSERT b) q`,
    MATCH_MP_TAC VC_ASSERT THEN VC_UNPACK_TAC;
    `correct p (Assign f) q`,
    MATCH_MP_TAC VC_ASSIGN THEN VC_UNPACK_TAC;
    `correct p (Ite e c1 c2) q`,
    MATCH_MP_TAC VC_ITE THEN CONJ_TAC;
    `correct p (IF e c) q`,
    MATCH_MP_TAC VC_IF THEN CONJ_TAC THENL [ALL_TAC; VC_UNPACK_TAC];
    `correct p (AWHILE i (MEASURE m) e c) q`,
    MATCH_MP_TAC VC_AWHILE_MEASURE THEN REPEAT CONJ_TAC THENL
       [VC_UNPACK_TAC; VC_UNPACK_TAC; GEN_TAC];
    `correct p (AWHILE i v e c) q`,
    MATCH_MP_TAC VC_AWHILE_VARIANT THEN REPEAT CONJ_TAC THENL
       [ALL_TAC; VC_UNPACK_TAC; VC_UNPACK_TAC; STATE_GEN_TAC'];
    `correct p (ADO i (MEASURE m) c e) q`,
    MATCH_MP_TAC VC_ADO_MEASURE THEN REPEAT CONJ_TAC THENL
       [VC_UNPACK_TAC; VC_UNPACK_TAC; STATE_GEN_TAC'];
    `correct p (ADO i v c e) q`,
    MATCH_MP_TAC VC_ADO_VARIANT THEN REPEAT CONJ_TAC THENL
       [ALL_TAC; VC_UNPACK_TAC; VC_UNPACK_TAC; STATE_GEN_TAC'];
    `correct p (c1 Seq c2) q`,
    VC_SEQ_TAC] empty_net in
  fun (asl,w) -> FIRST(lookup w tacnet) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Final packaging to strip away the program completely.                     *)
(* ------------------------------------------------------------------------- *)

let VC_TAC = REPEAT VC_STEP_TAC;;

(* ------------------------------------------------------------------------- *)
(* Some examples.                                                            *)
(* ------------------------------------------------------------------------- *)

install_parser ("correct",parse_program_assertion);;

let EXAMPLE_FACTORIAL = Miz3_inline.prove
 (`correct
   T
     var x,y,n;
       x := 0;
       y := 1;
       while x < n do [invariant x <= n /\ (y = FACT x); measure n - x]
        (x := x + 1;
         y := y * x)
     end
   y = FACT n`,
  ("@binding:Examples/prog.ml:754:4:EXAMPLE_FACTORIAL:0", {miz|correct (\(x,y,n). true)
(Assign (\(x,y,n). 0,y,n) Seq
 Assign (\(x,y,n). x,1,n) Seq
 AWHILE (\(x,y,n). x <= n /\ y = FACT x) (MEASURE (\(x,y,n). n - x))
 (\(x,y,n). x < n)
 (Assign (\(x,y,n). x + 1,y,n) Seq Assign (\(x,y,n). x,y * x,n)))
(\(x,y,n). y = FACT n)
proof
  now [branch]
    let n y x be num;
    thus x = 0 /\ y = 1 ==> x <= n /\ y = FACT x
    proof
      assume x = 0 /\ y = 1 [hyp];
    qed by ASM_REWRITE_TAC [FACT; LE_0], hyp;
  end;
  now [branch2]
    let x y n be num;
    thus ~(x < n) /\ x <= n /\ y = FACT x ==> y = FACT n by (REWRITE_TAC [CONJ_ASSOC; NOT_LT; LE_ANTISYM] THEN MESON_TAC []);
  end;
  now [branch3]
    let y n x X be num;
    thus x <= n /\ y = FACT x /\ x < n /\ X = n - x
    ==> x + 1 <= n /\ y * (x + 1) = FACT (x + 1) /\ n - (x + 1) < X
    proof
      x <= n /\ y = FACT x /\ x < n /\ X = n - x
      ==> SUC x <= n /\ y * SUC x = SUC x * FACT x /\ n - SUC x < X [sufficient]
      proof
        assume x <= n /\ y = FACT x /\ x < n /\ X = n - x [hyp2];
        x < n ==> SUC x <= n /\ n - SUC x < n - x [sufficient3] by ARITH_TAC, hyp2;
        SUC x <= n /\ n - SUC x < n - x [sufficient2] by MATCH_MP_TAC, sufficient3, hyp2;
      qed by ASM_REWRITE_TAC [MULT_AC], hyp2, sufficient2;
    qed by REWRITE_TAC [GSYM ADD1; FACT], sufficient;
  end;
qed by VC_TAC, branch, branch2, branch3;
|miz}));;

delete_parser "correct";;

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

let IMPLIES_TRANS = (Miz3_inline.theorem "@binding:Examples/prog.ml:63:4:IMPLIES_TRANS:0" {miz|!(p:?143051->bool) (q:?143051->bool) (r:?143051->bool).
    (p:?143051->bool) IMPLIES (q:?143051->bool) /\
    (q:?143051->bool) IMPLIES (r:?143051->bool)
    ==> (p:?143051->bool) IMPLIES (r:?143051->bool) [1] by MIZ3_HOL_RULE (PRED_TAUT (parse_term "!p q r. p IMPLIES q /\\ q IMPLIES r ==> p IMPLIES r"));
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
  (Miz3_inline.theorem "@binding:Examples/prog.ml:107:4:command_DISTINCT:0" {miz|(!(a:S->S) (a0':(S)command) (a1':(S)command).
     ~((Assign:(S->S)->(S)command) (a:S->S) =
       (a0':(S)command) Seq (a1':(S)command))) /\
(!(a:S->S) (a0':S->bool) (a1':(S)command) (a2':(S)command).
     ~((Assign:(S->S)->(S)command) (a:S->S) =
       (Ite:(S->bool)->(S)command->(S)command->(S)command)
       (a0':S->bool)
       (a1':(S)command)
       (a2':(S)command))) /\
(!(a:S->S) (a0':S->bool) (a1':(S)command).
     ~((Assign:(S->S)->(S)command) (a:S->S) =
       (While:(S->bool)->(S)command->(S)command) (a0':S->bool)
       (a1':(S)command))) /\
(!(a0:(S)command) (a1:(S)command) (a0':S->bool) (a1':(S)command) (a2':(S)command).
     ~((a0:(S)command) Seq (a1:(S)command) =
       (Ite:(S->bool)->(S)command->(S)command->(S)command)
       (a0':S->bool)
       (a1':(S)command)
       (a2':(S)command))) /\
(!(a0:(S)command) (a1:(S)command) (a0':S->bool) (a1':(S)command).
     ~((a0:(S)command) Seq (a1:(S)command) =
       (While:(S->bool)->(S)command->(S)command) (a0':S->bool)
       (a1':(S)command))) /\
(!(a0:S->bool) (a1:(S)command) (a2:(S)command) (a0':S->bool) (a1':(S)command).
     ~((Ite:(S->bool)->(S)command->(S)command->(S)command) (a0:S->bool)
       (a1:(S)command)
       (a2:(S)command) =
       (While:(S->bool)->(S)command->(S)command) (a0':S->bool)
       (a1':(S)command))) [1] by ACCEPT_TAC (distinctness "command");
|miz});;

let command_INJECTIVE =
  (Miz3_inline.theorem "@binding:Examples/prog.ml:110:4:command_INJECTIVE:0" {miz|(!(a:S->S) (a':S->S).
     ((Assign:(S->S)->(S)command) (a:S->S) =
      (Assign:(S->S)->(S)command) (a':S->S)) =
     (a:S->S) =
     (a':S->S)) /\
(!(a0:(S)command) (a1:(S)command) (a0':(S)command) (a1':(S)command).
     ((a0:(S)command) Seq (a1:(S)command) =
      (a0':(S)command) Seq (a1':(S)command)) =
     ((a0:(S)command) = (a0':(S)command) /\
      (a1:(S)command) = (a1':(S)command))) /\
(!(a0:S->bool) (a1:(S)command) (a2:(S)command) (a0':S->bool) (a1':(S)command) 
     (a2':(S)command).
     ((Ite:(S->bool)->(S)command->(S)command->(S)command) (a0:S->bool)
      (a1:(S)command)
      (a2:(S)command) =
      (Ite:(S->bool)->(S)command->(S)command->(S)command) (a0':S->bool)
      (a1':(S)command)
      (a2':(S)command)) =
     ((a0:S->bool) = (a0':S->bool) /\
      (a1:(S)command) = (a1':(S)command) /\
      (a2:(S)command) = (a2':(S)command))) /\
(!(a0:S->bool) (a1:(S)command) (a0':S->bool) (a1':(S)command).
     ((While:(S->bool)->(S)command->(S)command) (a0:S->bool)
      (a1:(S)command) =
      (While:(S->bool)->(S)command->(S)command) (a0':S->bool)
      (a1':(S)command)) =
     ((a0:S->bool) = (a0':S->bool) /\
      (a1:(S)command) = (a1':(S)command))) [1] by ACCEPT_TAC (injectivity "command");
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
(sem:(?143338)command->?143338->?143338->bool)
((Assign:(?143338->?143338)->(?143338)command) (f:?143338->?143338))
(s:?143338)
(s':?143338) =
(s':?143338) =
(f:?143338->?143338) (s:?143338) [1]
proof
  (?(f':?143338->?143338).
       (f:?143338->?143338) = (f':?143338->?143338) /\
       (s':?143338) = (f':?143338->?143338) (s:?143338)) =
  (s':?143338) =
  (f:?143338->?143338) (s:?143338) [2] by MESON_TAC [];
  ((?(f':?143338->?143338).
        (Assign:(?143338->?143338)->(?143338)command)
        (f:?143338->?143338) =
        (Assign:(?143338->?143338)->(?143338)command)
        (f':?143338->?143338) /\
        (s':?143338) = (f':?143338->?143338) (s:?143338)) \/
   (?(c1:(?143338)command) (c2:(?143338)command) (s'':?143338).
        (Assign:(?143338->?143338)->(?143338)command)
        (f:?143338->?143338) =
        (c1:(?143338)command) Seq (c2:(?143338)command) /\
        (sem:(?143338)command->?143338->?143338->bool)
        (c1:(?143338)command)
        (s:?143338)
        (s'':?143338) /\
        (sem:(?143338)command->?143338->?143338->bool)
        (c2:(?143338)command)
        (s'':?143338)
        (s':?143338)) \/
   (?(e:?143338->bool) (c1:(?143338)command) (c2:(?143338)command).
        (Assign:(?143338->?143338)->(?143338)command)
        (f:?143338->?143338) =
        (Ite:(?143338->bool)->(?143338)command->(?143338)command->(?143338)command)
        (e:?143338->bool)
        (c1:(?143338)command)
        (c2:(?143338)command) /\
        (e:?143338->bool) (s:?143338) /\
        (sem:(?143338)command->?143338->?143338->bool)
        (c1:(?143338)command)
        (s:?143338)
        (s':?143338)) \/
   (?(e:?143338->bool) (c1:(?143338)command) (c2:(?143338)command).
        (Assign:(?143338->?143338)->(?143338)command)
        (f:?143338->?143338) =
        (Ite:(?143338->bool)->(?143338)command->(?143338)command->(?143338)command)
        (e:?143338->bool)
        (c1:(?143338)command)
        (c2:(?143338)command) /\
        ~(e:?143338->bool) (s:?143338) /\
        (sem:(?143338)command->?143338->?143338->bool)
        (c2:(?143338)command)
        (s:?143338)
        (s':?143338)) \/
   (?(e:?143338->bool) (c:(?143338)command).
        (Assign:(?143338->?143338)->(?143338)command)
        (f:?143338->?143338) =
        (While:(?143338->bool)->(?143338)command->(?143338)command)
        (e:?143338->bool)
        (c:(?143338)command) /\
        (s':?143338) = (s:?143338) /\
        ~(e:?143338->bool) (s:?143338)) \/
   (?(e:?143338->bool) (c:(?143338)command) (s'':?143338).
        (Assign:(?143338->?143338)->(?143338)command)
        (f:?143338->?143338) =
        (While:(?143338->bool)->(?143338)command->(?143338)command)
        (e:?143338->bool)
        (c:(?143338)command) /\
        (e:?143338->bool) (s:?143338) /\
        (sem:(?143338)command->?143338->?143338->bool)
        (c:(?143338)command)
        (s:?143338)
        (s'':?143338) /\
        (sem:(?143338)command->?143338->?143338->bool)
        ((While:(?143338->bool)->(?143338)command->(?143338)command)
         (e:?143338->bool)
        (c:(?143338)command))
        (s'':?143338)
        (s':?143338))) =
  (s':?143338) =
  (f:?143338->?143338) (s:?143338) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [command_DISTINCT; command_INJECTIVE]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [sem_CASES]),3;
|miz}));;

let SEM_SEQ = Miz3_inline.prove
 (`sem(c1 Seq c2) s s' <=> ?s''. sem c1 s s'' /\ sem c2 s'' s'`,
  ("@binding:Examples/prog.ml:136:4:SEM_SEQ:0", {miz|parameter c1 c2 be (?143348)command;
parameter s s' be ?143348;
(sem:(?143348)command->?143348->?143348->bool)
((c1:(?143348)command) Seq (c2:(?143348)command))
(s:?143348)
(s':?143348) =
(?(s'':?143348).
     (sem:(?143348)command->?143348->?143348->bool)
     (c1:(?143348)command)
     (s:?143348)
     (s'':?143348) /\
     (sem:(?143348)command->?143348->?143348->bool)
     (c2:(?143348)command)
     (s'':?143348)
     (s':?143348)) [1]
proof
  (?(c1':(?143348)command) (c2':(?143348)command) (s'':?143348).
       ((c1:(?143348)command) = (c1':(?143348)command) /\
        (c2:(?143348)command) = (c2':(?143348)command)) /\
       (sem:(?143348)command->?143348->?143348->bool)
       (c1':(?143348)command)
       (s:?143348)
       (s'':?143348) /\
       (sem:(?143348)command->?143348->?143348->bool)
       (c2':(?143348)command)
       (s'':?143348)
       (s':?143348)) =
  (?(s'':?143348).
       (sem:(?143348)command->?143348->?143348->bool)
       (c1:(?143348)command)
       (s:?143348)
       (s'':?143348) /\
       (sem:(?143348)command->?143348->?143348->bool)
       (c2:(?143348)command)
       (s'':?143348)
       (s':?143348)) [2] by MESON_TAC [];
  ((?(f:?143348->?143348).
        (c1:(?143348)command) Seq (c2:(?143348)command) =
        (Assign:(?143348->?143348)->(?143348)command)
        (f:?143348->?143348) /\
        (s':?143348) = (f:?143348->?143348) (s:?143348)) \/
   (?(c1':(?143348)command) (c2':(?143348)command) (s'':?143348).
        (c1:(?143348)command) Seq (c2:(?143348)command) =
        (c1':(?143348)command) Seq (c2':(?143348)command) /\
        (sem:(?143348)command->?143348->?143348->bool)
        (c1':(?143348)command)
        (s:?143348)
        (s'':?143348) /\
        (sem:(?143348)command->?143348->?143348->bool)
        (c2':(?143348)command)
        (s'':?143348)
        (s':?143348)) \/
   (?(e:?143348->bool) (c1':(?143348)command) (c2':(?143348)command).
        (c1:(?143348)command) Seq (c2:(?143348)command) =
        (Ite:(?143348->bool)->(?143348)command->(?143348)command->(?143348)command)
        (e:?143348->bool)
        (c1':(?143348)command)
        (c2':(?143348)command) /\
        (e:?143348->bool) (s:?143348) /\
        (sem:(?143348)command->?143348->?143348->bool)
        (c1':(?143348)command)
        (s:?143348)
        (s':?143348)) \/
   (?(e:?143348->bool) (c1':(?143348)command) (c2':(?143348)command).
        (c1:(?143348)command) Seq (c2:(?143348)command) =
        (Ite:(?143348->bool)->(?143348)command->(?143348)command->(?143348)command)
        (e:?143348->bool)
        (c1':(?143348)command)
        (c2':(?143348)command) /\
        ~(e:?143348->bool) (s:?143348) /\
        (sem:(?143348)command->?143348->?143348->bool)
        (c2':(?143348)command)
        (s:?143348)
        (s':?143348)) \/
   (?(e:?143348->bool) (c:(?143348)command).
        (c1:(?143348)command) Seq (c2:(?143348)command) =
        (While:(?143348->bool)->(?143348)command->(?143348)command)
        (e:?143348->bool)
        (c:(?143348)command) /\
        (s':?143348) = (s:?143348) /\
        ~(e:?143348->bool) (s:?143348)) \/
   (?(e:?143348->bool) (c:(?143348)command) (s'':?143348).
        (c1:(?143348)command) Seq (c2:(?143348)command) =
        (While:(?143348->bool)->(?143348)command->(?143348)command)
        (e:?143348->bool)
        (c:(?143348)command) /\
        (e:?143348->bool) (s:?143348) /\
        (sem:(?143348)command->?143348->?143348->bool)
        (c:(?143348)command)
        (s:?143348)
        (s'':?143348) /\
        (sem:(?143348)command->?143348->?143348->bool)
        ((While:(?143348->bool)->(?143348)command->(?143348)command)
         (e:?143348->bool)
        (c:(?143348)command))
        (s'':?143348)
        (s':?143348))) =
  (?(s'':?143348).
       (sem:(?143348)command->?143348->?143348->bool)
       (c1:(?143348)command)
       (s:?143348)
       (s'':?143348) /\
       (sem:(?143348)command->?143348->?143348->bool)
       (c2:(?143348)command)
       (s'':?143348)
       (s':?143348)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [command_DISTINCT; command_INJECTIVE]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [sem_CASES]),3;
|miz}));;

let SEM_ITE = Miz3_inline.prove
 (`sem(Ite e c1 c2) s s' <=> e s /\ sem c1 s s' \/
                             ~(e s) /\ sem c2 s s'`,
  ("@binding:Examples/prog.ml:141:4:SEM_ITE:0", {miz|parameter c1 c2 be (?143386)command;
parameter e be ?143386->bool;
parameter s s' be ?143386;
(sem:(?143386)command->?143386->?143386->bool)
((Ite:(?143386->bool)->(?143386)command->(?143386)command->(?143386)command)
 (e:?143386->bool)
 (c1:(?143386)command)
(c2:(?143386)command))
(s:?143386)
(s':?143386) =
((e:?143386->bool) (s:?143386) /\
 (sem:(?143386)command->?143386->?143386->bool) (c1:(?143386)command)
 (s:?143386)
 (s':?143386) \/
 ~(e:?143386->bool) (s:?143386) /\
 (sem:(?143386)command->?143386->?143386->bool) (c2:(?143386)command)
 (s:?143386)
 (s':?143386)) [1]
proof
  ((?(e':?143386->bool) (c1':(?143386)command) (c2':(?143386)command).
        ((e:?143386->bool) = (e':?143386->bool) /\
         (c1:(?143386)command) = (c1':(?143386)command) /\
         (c2:(?143386)command) = (c2':(?143386)command)) /\
        (e':?143386->bool) (s:?143386) /\
        (sem:(?143386)command->?143386->?143386->bool)
        (c1':(?143386)command)
        (s:?143386)
        (s':?143386)) \/
   (?(e':?143386->bool) (c1':(?143386)command) (c2':(?143386)command).
        ((e:?143386->bool) = (e':?143386->bool) /\
         (c1:(?143386)command) = (c1':(?143386)command) /\
         (c2:(?143386)command) = (c2':(?143386)command)) /\
        ~(e':?143386->bool) (s:?143386) /\
        (sem:(?143386)command->?143386->?143386->bool)
        (c2':(?143386)command)
        (s:?143386)
        (s':?143386))) =
  ((e:?143386->bool) (s:?143386) /\
   (sem:(?143386)command->?143386->?143386->bool) (c1:(?143386)command)
   (s:?143386)
   (s':?143386) \/
   ~(e:?143386->bool) (s:?143386) /\
   (sem:(?143386)command->?143386->?143386->bool) (c2:(?143386)command)
   (s:?143386)
   (s':?143386)) [2] by MESON_TAC [];
  ((?(f:?143386->?143386).
        (Ite:(?143386->bool)->(?143386)command->(?143386)command->(?143386)command)
        (e:?143386->bool)
        (c1:(?143386)command)
        (c2:(?143386)command) =
        (Assign:(?143386->?143386)->(?143386)command)
        (f:?143386->?143386) /\
        (s':?143386) = (f:?143386->?143386) (s:?143386)) \/
   (?(c1':(?143386)command) (c2':(?143386)command) (s'':?143386).
        (Ite:(?143386->bool)->(?143386)command->(?143386)command->(?143386)command)
        (e:?143386->bool)
        (c1:(?143386)command)
        (c2:(?143386)command) =
        (c1':(?143386)command) Seq (c2':(?143386)command) /\
        (sem:(?143386)command->?143386->?143386->bool)
        (c1':(?143386)command)
        (s:?143386)
        (s'':?143386) /\
        (sem:(?143386)command->?143386->?143386->bool)
        (c2':(?143386)command)
        (s'':?143386)
        (s':?143386)) \/
   (?(e':?143386->bool) (c1':(?143386)command) (c2':(?143386)command).
        (Ite:(?143386->bool)->(?143386)command->(?143386)command->(?143386)command)
        (e:?143386->bool)
        (c1:(?143386)command)
        (c2:(?143386)command) =
        (Ite:(?143386->bool)->(?143386)command->(?143386)command->(?143386)command)
        (e':?143386->bool)
        (c1':(?143386)command)
        (c2':(?143386)command) /\
        (e':?143386->bool) (s:?143386) /\
        (sem:(?143386)command->?143386->?143386->bool)
        (c1':(?143386)command)
        (s:?143386)
        (s':?143386)) \/
   (?(e':?143386->bool) (c1':(?143386)command) (c2':(?143386)command).
        (Ite:(?143386->bool)->(?143386)command->(?143386)command->(?143386)command)
        (e:?143386->bool)
        (c1:(?143386)command)
        (c2:(?143386)command) =
        (Ite:(?143386->bool)->(?143386)command->(?143386)command->(?143386)command)
        (e':?143386->bool)
        (c1':(?143386)command)
        (c2':(?143386)command) /\
        ~(e':?143386->bool) (s:?143386) /\
        (sem:(?143386)command->?143386->?143386->bool)
        (c2':(?143386)command)
        (s:?143386)
        (s':?143386)) \/
   (?(e':?143386->bool) (c:(?143386)command).
        (Ite:(?143386->bool)->(?143386)command->(?143386)command->(?143386)command)
        (e:?143386->bool)
        (c1:(?143386)command)
        (c2:(?143386)command) =
        (While:(?143386->bool)->(?143386)command->(?143386)command)
        (e':?143386->bool)
        (c:(?143386)command) /\
        (s':?143386) = (s:?143386) /\
        ~(e':?143386->bool) (s:?143386)) \/
   (?(e':?143386->bool) (c:(?143386)command) (s'':?143386).
        (Ite:(?143386->bool)->(?143386)command->(?143386)command->(?143386)command)
        (e:?143386->bool)
        (c1:(?143386)command)
        (c2:(?143386)command) =
        (While:(?143386->bool)->(?143386)command->(?143386)command)
        (e':?143386->bool)
        (c:(?143386)command) /\
        (e':?143386->bool) (s:?143386) /\
        (sem:(?143386)command->?143386->?143386->bool)
        (c:(?143386)command)
        (s:?143386)
        (s'':?143386) /\
        (sem:(?143386)command->?143386->?143386->bool)
        ((While:(?143386->bool)->(?143386)command->(?143386)command)
         (e':?143386->bool)
        (c:(?143386)command))
        (s'':?143386)
        (s':?143386))) =
  ((e:?143386->bool) (s:?143386) /\
   (sem:(?143386)command->?143386->?143386->bool) (c1:(?143386)command)
   (s:?143386)
   (s':?143386) \/
   ~(e:?143386->bool) (s:?143386) /\
   (sem:(?143386)command->?143386->?143386->bool) (c2:(?143386)command)
   (s:?143386)
   (s':?143386)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [command_DISTINCT; command_INJECTIVE]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [sem_CASES]),3;
|miz}));;

let SEM_SKIP = Miz3_inline.prove
 (`sem(SKIP) s s' <=> (s' = s)`,
  ("@binding:Examples/prog.ml:147:4:SEM_SKIP:0", {miz|parameter s' s be ?143399;
(sem:(?143399)command->?143399->?143399->bool) (SKIP:(?143399)command)
(s:?143399)
(s':?143399) =
(s':?143399) =
(s:?143399) [1] by REWRITE_TAC [SKIP; SEM_ASSIGN; I_THM];
|miz}));;

let SEM_IF = Miz3_inline.prove
 (`sem(IF e c) s s' <=> e s /\ sem c s s' \/ ~(e s) /\ (s = s')`,
  ("@binding:Examples/prog.ml:151:4:SEM_IF:0", {miz|parameter c be (?143425)command;
parameter e be ?143425->bool;
parameter s s' be ?143425;
(sem:(?143425)command->?143425->?143425->bool)
((IF:(?143425->bool)->(?143425)command->(?143425)command)
 (e:?143425->bool)
(c:(?143425)command))
(s:?143425)
(s':?143425) =
((e:?143425->bool) (s:?143425) /\
 (sem:(?143425)command->?143425->?143425->bool) (c:(?143425)command)
 (s:?143425)
 (s':?143425) \/
 ~(e:?143425->bool) (s:?143425) /\ (s:?143425) = (s':?143425)) [1] by REWRITE_TAC [IF; SEM_ITE; SEM_SKIP; EQ_SYM_EQ];
|miz}));;

let SEM_WHILE = Miz3_inline.prove
 (`sem(While e c) s s' <=> sem(IF e (c Seq While e c)) s s'`,
  ("@binding:Examples/prog.ml:155:4:SEM_WHILE:0", {miz|parameter e be ?143450->bool;
parameter c be (?143450)command;
parameter s s' be ?143450;
(sem:(?143450)command->?143450->?143450->bool)
((While:(?143450->bool)->(?143450)command->(?143450)command)
 (e:?143450->bool)
(c:(?143450)command))
(s:?143450)
(s':?143450) =
(sem:(?143450)command->?143450->?143450->bool)
((IF:(?143450->bool)->(?143450)command->(?143450)command)
 (e:?143450->bool)
((c:(?143450)command) Seq
 (While:(?143450->bool)->(?143450)command->(?143450)command)
 (e:?143450->bool)
 (c:(?143450)command)))
(s:?143450)
(s':?143450) [1]
proof
  ((?(e':?143450->bool) (c':(?143450)command).
        ((e:?143450->bool) = (e':?143450->bool) /\
         (c:(?143450)command) = (c':(?143450)command)) /\
        (s':?143450) = (s:?143450) /\
        ~(e':?143450->bool) (s:?143450)) \/
   (?(e':?143450->bool) (c':(?143450)command) (s'':?143450).
        ((e:?143450->bool) = (e':?143450->bool) /\
         (c:(?143450)command) = (c':(?143450)command)) /\
        (e':?143450->bool) (s:?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        (c':(?143450)command)
        (s:?143450)
        (s'':?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        ((While:(?143450->bool)->(?143450)command->(?143450)command)
         (e':?143450->bool)
        (c':(?143450)command))
        (s'':?143450)
        (s':?143450))) =
  ((e:?143450->bool) (s:?143450) /\
   (?(s'':?143450).
        (sem:(?143450)command->?143450->?143450->bool)
        (c:(?143450)command)
        (s:?143450)
        (s'':?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        ((While:(?143450->bool)->(?143450)command->(?143450)command)
         (e:?143450->bool)
        (c:(?143450)command))
        (s'':?143450)
        (s':?143450)) \/
   ~(e:?143450->bool) (s:?143450) /\ (s:?143450) = (s':?143450)) [2]
    by MESON_TAC [];
  ((?(f:?143450->?143450).
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e:?143450->bool)
        (c:(?143450)command) =
        (Assign:(?143450->?143450)->(?143450)command)
        (f:?143450->?143450) /\
        (s':?143450) = (f:?143450->?143450) (s:?143450)) \/
   (?(c1:(?143450)command) (c2:(?143450)command) (s'':?143450).
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e:?143450->bool)
        (c:(?143450)command) =
        (c1:(?143450)command) Seq (c2:(?143450)command) /\
        (sem:(?143450)command->?143450->?143450->bool)
        (c1:(?143450)command)
        (s:?143450)
        (s'':?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        (c2:(?143450)command)
        (s'':?143450)
        (s':?143450)) \/
   (?(e':?143450->bool) (c1:(?143450)command) (c2:(?143450)command).
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e:?143450->bool)
        (c:(?143450)command) =
        (Ite:(?143450->bool)->(?143450)command->(?143450)command->(?143450)command)
        (e':?143450->bool)
        (c1:(?143450)command)
        (c2:(?143450)command) /\
        (e':?143450->bool) (s:?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        (c1:(?143450)command)
        (s:?143450)
        (s':?143450)) \/
   (?(e':?143450->bool) (c1:(?143450)command) (c2:(?143450)command).
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e:?143450->bool)
        (c:(?143450)command) =
        (Ite:(?143450->bool)->(?143450)command->(?143450)command->(?143450)command)
        (e':?143450->bool)
        (c1:(?143450)command)
        (c2:(?143450)command) /\
        ~(e':?143450->bool) (s:?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        (c2:(?143450)command)
        (s:?143450)
        (s':?143450)) \/
   (?(e':?143450->bool) (c':(?143450)command).
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e:?143450->bool)
        (c:(?143450)command) =
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e':?143450->bool)
        (c':(?143450)command) /\
        (s':?143450) = (s:?143450) /\
        ~(e':?143450->bool) (s:?143450)) \/
   (?(e':?143450->bool) (c':(?143450)command) (s'':?143450).
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e:?143450->bool)
        (c:(?143450)command) =
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e':?143450->bool)
        (c':(?143450)command) /\
        (e':?143450->bool) (s:?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        (c':(?143450)command)
        (s:?143450)
        (s'':?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        ((While:(?143450->bool)->(?143450)command->(?143450)command)
         (e':?143450->bool)
        (c':(?143450)command))
        (s'':?143450)
        (s':?143450))) =
  ((e:?143450->bool) (s:?143450) /\
   (?(s'':?143450).
        (sem:(?143450)command->?143450->?143450->bool)
        (c:(?143450)command)
        (s:?143450)
        (s'':?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        ((While:(?143450->bool)->(?143450)command->(?143450)command)
         (e:?143450->bool)
        (c:(?143450)command))
        (s'':?143450)
        (s':?143450)) \/
   ~(e:?143450->bool) (s:?143450) /\ (s:?143450) = (s':?143450)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [command_DISTINCT; command_INJECTIVE]),2;
  ((?(f:?143450->?143450).
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e:?143450->bool)
        (c:(?143450)command) =
        (Assign:(?143450->?143450)->(?143450)command)
        (f:?143450->?143450) /\
        (s':?143450) = (f:?143450->?143450) (s:?143450)) \/
   (?(c1:(?143450)command) (c2:(?143450)command) (s'':?143450).
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e:?143450->bool)
        (c:(?143450)command) =
        (c1:(?143450)command) Seq (c2:(?143450)command) /\
        (sem:(?143450)command->?143450->?143450->bool)
        (c1:(?143450)command)
        (s:?143450)
        (s'':?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        (c2:(?143450)command)
        (s'':?143450)
        (s':?143450)) \/
   (?(e':?143450->bool) (c1:(?143450)command) (c2:(?143450)command).
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e:?143450->bool)
        (c:(?143450)command) =
        (Ite:(?143450->bool)->(?143450)command->(?143450)command->(?143450)command)
        (e':?143450->bool)
        (c1:(?143450)command)
        (c2:(?143450)command) /\
        (e':?143450->bool) (s:?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        (c1:(?143450)command)
        (s:?143450)
        (s':?143450)) \/
   (?(e':?143450->bool) (c1:(?143450)command) (c2:(?143450)command).
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e:?143450->bool)
        (c:(?143450)command) =
        (Ite:(?143450->bool)->(?143450)command->(?143450)command->(?143450)command)
        (e':?143450->bool)
        (c1:(?143450)command)
        (c2:(?143450)command) /\
        ~(e':?143450->bool) (s:?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        (c2:(?143450)command)
        (s:?143450)
        (s':?143450)) \/
   (?(e':?143450->bool) (c':(?143450)command).
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e:?143450->bool)
        (c:(?143450)command) =
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e':?143450->bool)
        (c':(?143450)command) /\
        (s':?143450) = (s:?143450) /\
        ~(e':?143450->bool) (s:?143450)) \/
   (?(e':?143450->bool) (c':(?143450)command) (s'':?143450).
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e:?143450->bool)
        (c:(?143450)command) =
        (While:(?143450->bool)->(?143450)command->(?143450)command)
        (e':?143450->bool)
        (c':(?143450)command) /\
        (e':?143450->bool) (s:?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        (c':(?143450)command)
        (s:?143450)
        (s'':?143450) /\
        (sem:(?143450)command->?143450->?143450->bool)
        ((While:(?143450->bool)->(?143450)command->(?143450)command)
         (e':?143450->bool)
        (c':(?143450)command))
        (s'':?143450)
        (s':?143450))) =
  (sem:(?143450)command->?143450->?143450->bool)
  ((IF:(?143450->bool)->(?143450)command->(?143450)command)
   (e:?143450->bool)
  ((c:(?143450)command) Seq
   (While:(?143450->bool)->(?143450)command->(?143450)command)
   (e:?143450->bool)
   (c:(?143450)command)))
  (s:?143450)
  (s':?143450) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; SEM_IF; SEM_SEQ]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [sem_CASES]),4;
|miz}));;

let SEM_ABORT = Miz3_inline.prove
 (`sem(ABORT) s s' <=> F`,
  ("@binding:Examples/prog.ml:161:4:SEM_ABORT:0", {miz|parameter s s' be ?143482;
(sem:(?143482)command->?143482->?143482->bool) (ABORT:(?143482)command)
(s:?143482)
(s':?143482) =
(F:bool) [1] by exec_tactic "let lemma =\n  prove\n    ((parse_term \"!c s s'. sem c s s' ==> ~(c = ABORT)\"),\n      (then_\n         (then_\n            (then_ (MATCH_MP_TAC sem_INDUCT)\n               (REWRITE_TAC [command_DISTINCT; command_INJECTIVE; ABORT]))\n            (REWRITE_TAC [FUN_EQ_THM; TRUE])) (MESON_TAC []))) in\nMESON_TAC [lemma]";
|miz}));;

let SEM_DO = Miz3_inline.prove
 (`sem(DO c e) s s' <=> sem(c Seq IF e (DO c e)) s s'`,
  ("@binding:Examples/prog.ml:170:4:SEM_DO:0", {miz|parameter c be (?143505)command;
parameter e be ?143505->bool;
parameter s s' be ?143505;
(sem:(?143505)command->?143505->?143505->bool)
((DO:(?143505)command->(?143505->bool)->(?143505)command)
 (c:(?143505)command)
(e:?143505->bool))
(s:?143505)
(s':?143505) =
(sem:(?143505)command->?143505->?143505->bool)
((c:(?143505)command) Seq
 (IF:(?143505->bool)->(?143505)command->(?143505)command)
 (e:?143505->bool)
 ((DO:(?143505)command->(?143505->bool)->(?143505)command)
  (c:(?143505)command)
 (e:?143505->bool)))
(s:?143505)
(s':?143505) [1] by REWRITE_TAC [DO; SEM_SEQ; GSYM SEM_WHILE];
|miz}));;

let SEM_ASSERT = Miz3_inline.prove
 (`sem(ASSERT g) s s' <=> g s /\ (s' = s)`,
  ("@binding:Examples/prog.ml:174:4:SEM_ASSERT:0", {miz|parameter g be ?143518->bool;
parameter s' s be ?143518;
(sem:(?143518)command->?143518->?143518->bool)
((ASSERT:(?143518->bool)->(?143518)command) (g:?143518->bool))
(s:?143518)
(s':?143518) =
((g:?143518->bool) (s:?143518) /\ (s':?143518) = (s:?143518)) [1] by REWRITE_TAC [ASSERT; SEM_ITE; SEM_SKIP; SEM_ABORT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proofs that all commands are deterministic.                               *)
(* ------------------------------------------------------------------------- *)

let deterministic = new_definition
  `deterministic r <=> !s s1 s2. r s s1 /\ r s s2 ==> (s1 = s2)`;;

let DETERMINISM = Miz3_inline.prove
 (`!c:(S)command. deterministic(sem c)`,
  ("@binding:Examples/prog.ml:185:4:DETERMINISM:0", {miz|!(c:(S)command).
    (deterministic:(S->S->bool)->bool)
    ((sem:(S)command->S->S->bool) (c:(S)command)) [1]
proof
  !(f:S->S) (s:S) (s2:S).
      (sem:(S)command->S->S->bool)
      ((Assign:(S->S)->(S)command) (f:S->S))
      (s:S)
      (s2:S)
      ==> (f:S->S) (s:S) = (s2:S) [2]
  proof
    let f be S->S;
    let s s2 be S;
    (?(f':S->S). (f:S->S) = (f':S->S) /\ (s2:S) = (f':S->S) (s:S))
    ==> (f:S->S) (s:S) = (s2:S) [3] by ASM_MESON_TAC [];
    (?(f':S->S).
         (Assign:(S->S)->(S)command) (f:S->S) =
         (Assign:(S->S)->(S)command) (f':S->S) /\
         (s2:S) = (f':S->S) (s:S)) \/
    (?(c1:(S)command) (c2:(S)command) (s':S).
         (Assign:(S->S)->(S)command) (f:S->S) =
         (c1:(S)command) Seq (c2:(S)command) /\
         (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s':S) /\
         (sem:(S)command->S->S->bool) (c2:(S)command) (s':S) (s2:S)) \/
    (?(e:S->bool) (c1:(S)command) (c2:(S)command).
         (Assign:(S->S)->(S)command) (f:S->S) =
         (Ite:(S->bool)->(S)command->(S)command->(S)command)
         (e:S->bool)
         (c1:(S)command)
         (c2:(S)command) /\
         (e:S->bool) (s:S) /\
         (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s2:S)) \/
    (?(e:S->bool) (c1:(S)command) (c2:(S)command).
         (Assign:(S->S)->(S)command) (f:S->S) =
         (Ite:(S->bool)->(S)command->(S)command->(S)command)
         (e:S->bool)
         (c1:(S)command)
         (c2:(S)command) /\
         ~(e:S->bool) (s:S) /\
         (sem:(S)command->S->S->bool) (c2:(S)command) (s:S) (s2:S)) \/
    (?(e:S->bool) (c:(S)command).
         (Assign:(S->S)->(S)command) (f:S->S) =
         (While:(S->bool)->(S)command->(S)command) (e:S->bool)
         (c:(S)command) /\
         (s2:S) = (s:S) /\
         ~(e:S->bool) (s:S)) \/
    (?(e:S->bool) (c:(S)command) (s':S).
         (Assign:(S->S)->(S)command) (f:S->S) =
         (While:(S->bool)->(S)command->(S)command) (e:S->bool)
         (c:(S)command) /\
         (e:S->bool) (s:S) /\
         (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s':S) /\
         (sem:(S)command->S->S->bool)
         ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
         (c:(S)command))
         (s':S)
         (s2:S))
    ==> (f:S->S) (s:S) = (s2:S) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [command_DISTINCT; command_INJECTIVE]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [sem_CASES]),4;
  !(s':S) (s:S) (s'':S) (c1:(S)command) (c2:(S)command).
      (!(s2:S).
           (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s2:S)
           ==> (s':S) = (s2:S)) /\
      (!(s2:S).
           (sem:(S)command->S->S->bool) (c2:(S)command) (s':S) (s2:S)
           ==> (s'':S) = (s2:S))
      ==> (!(s2:S).
               (sem:(S)command->S->S->bool)
               ((c1:(S)command) Seq (c2:(S)command))
               (s:S)
               (s2:S)
               ==> (s'':S) = (s2:S)) [5]
  proof
    let s' s s'' be S;
    let c1 c2 be (S)command;
    (!(s2:S).
         (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s2:S)
         ==> (s':S) = (s2:S)) /\
    (!(s2:S).
         (sem:(S)command->S->S->bool) (c2:(S)command) (s':S) (s2:S)
         ==> (s'':S) = (s2:S))
    ==> (!(s2:S).
             (sem:(S)command->S->S->bool)
             ((c1:(S)command) Seq (c2:(S)command))
             (s:S)
             (s2:S)
             ==> (s'':S) = (s2:S)) [6]
    proof
      assume (!(s2:S).
                  (sem:(S)command->S->S->bool) (c1:(S)command) (s:S)
                  (s2:S)
                  ==> (s':S) = (s2:S)) /\
             (!(s2:S).
                  (sem:(S)command->S->S->bool) (c2:(S)command) (s':S)
                  (s2:S)
                  ==> (s'':S) = (s2:S)) [7];
      !(s2:S).
          (sem:(S)command->S->S->bool)
          ((c1:(S)command) Seq (c2:(S)command))
          (s:S)
          (s2:S)
          ==> (s'':S) = (s2:S) [8]
      proof
        let s2 be S;
        (?(c1':(S)command) (c2':(S)command) (s':S).
             ((c1:(S)command) = (c1':(S)command) /\
              (c2:(S)command) = (c2':(S)command)) /\
             (sem:(S)command->S->S->bool) (c1':(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool) (c2':(S)command) (s':S)
             (s2:S))
        ==> (s'':S) = (s2:S) [9]
          by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),7;
        (?(f:S->S).
             (c1:(S)command) Seq (c2:(S)command) =
             (Assign:(S->S)->(S)command) (f:S->S) /\
             (s2:S) = (f:S->S) (s:S)) \/
        (?(c1':(S)command) (c2':(S)command) (s':S).
             (c1:(S)command) Seq (c2:(S)command) =
             (c1':(S)command) Seq (c2':(S)command) /\
             (sem:(S)command->S->S->bool) (c1':(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool) (c2':(S)command) (s':S)
             (s2:S)) \/
        (?(e:S->bool) (c1':(S)command) (c2':(S)command).
             (c1:(S)command) Seq (c2:(S)command) =
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1':(S)command)
             (c2':(S)command) /\
             (e:S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c1':(S)command) (s:S) (s2:S)) \/
        (?(e:S->bool) (c1':(S)command) (c2':(S)command).
             (c1:(S)command) Seq (c2:(S)command) =
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1':(S)command)
             (c2':(S)command) /\
             ~(e:S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c2':(S)command) (s:S) (s2:S)) \/
        (?(e:S->bool) (c:(S)command).
             (c1:(S)command) Seq (c2:(S)command) =
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) /\
             (s2:S) = (s:S) /\
             ~(e:S->bool) (s:S)) \/
        (?(e:S->bool) (c:(S)command) (s':S).
             (c1:(S)command) Seq (c2:(S)command) =
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) /\
             (e:S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool)
             ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command))
             (s':S)
             (s2:S))
        ==> (s'':S) = (s2:S) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [command_DISTINCT; command_INJECTIVE]),7,9;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [sem_CASES]),7,10;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),7,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),6;
  !(c1:(S)command) (c2:(S)command) (s:S) (s':S) (s'':S).
      (!(s2:S).
           (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s2:S)
           ==> (s':S) = (s2:S)) /\
      (!(s2:S).
           (sem:(S)command->S->S->bool) (c2:(S)command) (s':S) (s2:S)
           ==> (s'':S) = (s2:S))
      ==> (!(s2:S).
               (sem:(S)command->S->S->bool)
               ((c1:(S)command) Seq (c2:(S)command))
               (s:S)
               (s2:S)
               ==> (s'':S) = (s2:S)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),5;
  !(e:S->bool) (c1:(S)command) (c2:(S)command) (s:S) (s':S).
      (e:S->bool) (s:S) /\
      (!(s2:S).
           (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s2:S)
           ==> (s':S) = (s2:S))
      ==> (!(s2:S).
               (sem:(S)command->S->S->bool)
               ((Ite:(S->bool)->(S)command->(S)command->(S)command)
                (e:S->bool)
                (c1:(S)command)
               (c2:(S)command))
               (s:S)
               (s2:S)
               ==> (s':S) = (s2:S)) [12]
  proof
    let e be S->bool;
    let c1 c2 be (S)command;
    let s s' be S;
    (e:S->bool) (s:S) /\
    (!(s2:S).
         (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s2:S)
         ==> (s':S) = (s2:S))
    ==> (!(s2:S).
             (sem:(S)command->S->S->bool)
             ((Ite:(S->bool)->(S)command->(S)command->(S)command)
              (e:S->bool)
              (c1:(S)command)
             (c2:(S)command))
             (s:S)
             (s2:S)
             ==> (s':S) = (s2:S)) [13]
    proof
      assume (e:S->bool) (s:S) /\
             (!(s2:S).
                  (sem:(S)command->S->S->bool) (c1:(S)command) (s:S)
                  (s2:S)
                  ==> (s':S) = (s2:S)) [14];
      !(s2:S).
          (sem:(S)command->S->S->bool)
          ((Ite:(S->bool)->(S)command->(S)command->(S)command)
           (e:S->bool)
           (c1:(S)command)
          (c2:(S)command))
          (s:S)
          (s2:S)
          ==> (s':S) = (s2:S) [15]
      proof
        let s2 be S;
        (?(e':S->bool) (c1':(S)command) (c2':(S)command).
             ((e:S->bool) = (e':S->bool) /\
              (c1:(S)command) = (c1':(S)command) /\
              (c2:(S)command) = (c2':(S)command)) /\
             (e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c1':(S)command) (s:S) (s2:S)) \/
        (?(e':S->bool) (c1':(S)command) (c2':(S)command).
             ((e:S->bool) = (e':S->bool) /\
              (c1:(S)command) = (c1':(S)command) /\
              (c2:(S)command) = (c2':(S)command)) /\
             ~(e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c2':(S)command) (s:S) (s2:S))
        ==> (s':S) = (s2:S) [16]
          by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),14;
        (?(f:S->S).
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1:(S)command)
             (c2:(S)command) =
             (Assign:(S->S)->(S)command) (f:S->S) /\
             (s2:S) = (f:S->S) (s:S)) \/
        (?(c1':(S)command) (c2':(S)command) (s':S).
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1:(S)command)
             (c2:(S)command) =
             (c1':(S)command) Seq (c2':(S)command) /\
             (sem:(S)command->S->S->bool) (c1':(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool) (c2':(S)command) (s':S)
             (s2:S)) \/
        (?(e':S->bool) (c1':(S)command) (c2':(S)command).
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1:(S)command)
             (c2:(S)command) =
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e':S->bool)
             (c1':(S)command)
             (c2':(S)command) /\
             (e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c1':(S)command) (s:S) (s2:S)) \/
        (?(e':S->bool) (c1':(S)command) (c2':(S)command).
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1:(S)command)
             (c2:(S)command) =
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e':S->bool)
             (c1':(S)command)
             (c2':(S)command) /\
             ~(e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c2':(S)command) (s:S) (s2:S)) \/
        (?(e':S->bool) (c:(S)command).
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1:(S)command)
             (c2:(S)command) =
             (While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c:(S)command) /\
             (s2:S) = (s:S) /\
             ~(e':S->bool) (s:S)) \/
        (?(e':S->bool) (c:(S)command) (s':S).
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1:(S)command)
             (c2:(S)command) =
             (While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c:(S)command) /\
             (e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool)
             ((While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c:(S)command))
             (s':S)
             (s2:S))
        ==> (s':S) = (s2:S) [17]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [command_DISTINCT; command_INJECTIVE]),14,16;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [sem_CASES]),14,17;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),14,15;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),13;
  !(e:S->bool) (c1:(S)command) (c2:(S)command) (s:S) (s':S).
      ~(e:S->bool) (s:S) /\
      (!(s2:S).
           (sem:(S)command->S->S->bool) (c2:(S)command) (s:S) (s2:S)
           ==> (s':S) = (s2:S))
      ==> (!(s2:S).
               (sem:(S)command->S->S->bool)
               ((Ite:(S->bool)->(S)command->(S)command->(S)command)
                (e:S->bool)
                (c1:(S)command)
               (c2:(S)command))
               (s:S)
               (s2:S)
               ==> (s':S) = (s2:S)) [18]
  proof
    let e be S->bool;
    let c1 c2 be (S)command;
    let s s' be S;
    ~(e:S->bool) (s:S) /\
    (!(s2:S).
         (sem:(S)command->S->S->bool) (c2:(S)command) (s:S) (s2:S)
         ==> (s':S) = (s2:S))
    ==> (!(s2:S).
             (sem:(S)command->S->S->bool)
             ((Ite:(S->bool)->(S)command->(S)command->(S)command)
              (e:S->bool)
              (c1:(S)command)
             (c2:(S)command))
             (s:S)
             (s2:S)
             ==> (s':S) = (s2:S)) [19]
    proof
      assume ~(e:S->bool) (s:S) /\
             (!(s2:S).
                  (sem:(S)command->S->S->bool) (c2:(S)command) (s:S)
                  (s2:S)
                  ==> (s':S) = (s2:S)) [20];
      !(s2:S).
          (sem:(S)command->S->S->bool)
          ((Ite:(S->bool)->(S)command->(S)command->(S)command)
           (e:S->bool)
           (c1:(S)command)
          (c2:(S)command))
          (s:S)
          (s2:S)
          ==> (s':S) = (s2:S) [21]
      proof
        let s2 be S;
        (?(e':S->bool) (c1':(S)command) (c2':(S)command).
             ((e:S->bool) = (e':S->bool) /\
              (c1:(S)command) = (c1':(S)command) /\
              (c2:(S)command) = (c2':(S)command)) /\
             (e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c1':(S)command) (s:S) (s2:S)) \/
        (?(e':S->bool) (c1':(S)command) (c2':(S)command).
             ((e:S->bool) = (e':S->bool) /\
              (c1:(S)command) = (c1':(S)command) /\
              (c2:(S)command) = (c2':(S)command)) /\
             ~(e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c2':(S)command) (s:S) (s2:S))
        ==> (s':S) = (s2:S) [22]
          by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),20;
        (?(f:S->S).
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1:(S)command)
             (c2:(S)command) =
             (Assign:(S->S)->(S)command) (f:S->S) /\
             (s2:S) = (f:S->S) (s:S)) \/
        (?(c1':(S)command) (c2':(S)command) (s':S).
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1:(S)command)
             (c2:(S)command) =
             (c1':(S)command) Seq (c2':(S)command) /\
             (sem:(S)command->S->S->bool) (c1':(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool) (c2':(S)command) (s':S)
             (s2:S)) \/
        (?(e':S->bool) (c1':(S)command) (c2':(S)command).
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1:(S)command)
             (c2:(S)command) =
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e':S->bool)
             (c1':(S)command)
             (c2':(S)command) /\
             (e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c1':(S)command) (s:S) (s2:S)) \/
        (?(e':S->bool) (c1':(S)command) (c2':(S)command).
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1:(S)command)
             (c2:(S)command) =
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e':S->bool)
             (c1':(S)command)
             (c2':(S)command) /\
             ~(e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c2':(S)command) (s:S) (s2:S)) \/
        (?(e':S->bool) (c:(S)command).
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1:(S)command)
             (c2:(S)command) =
             (While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c:(S)command) /\
             (s2:S) = (s:S) /\
             ~(e':S->bool) (s:S)) \/
        (?(e':S->bool) (c:(S)command) (s':S).
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e:S->bool)
             (c1:(S)command)
             (c2:(S)command) =
             (While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c:(S)command) /\
             (e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool)
             ((While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c:(S)command))
             (s':S)
             (s2:S))
        ==> (s':S) = (s2:S) [23]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [command_DISTINCT; command_INJECTIVE]),20,22;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [sem_CASES]),20,23;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),20,21;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),19;
  !(e:S->bool) (c:(S)command) (s:S).
      ~(e:S->bool) (s:S)
      ==> (!(s2:S).
               (sem:(S)command->S->S->bool)
               ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
               (c:(S)command))
               (s:S)
               (s2:S)
               ==> (s:S) = (s2:S)) [24]
  proof
    let e be S->bool;
    let c be (S)command;
    let s be S;
    ~(e:S->bool) (s:S)
    ==> (!(s2:S).
             (sem:(S)command->S->S->bool)
             ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command))
             (s:S)
             (s2:S)
             ==> (s:S) = (s2:S)) [25]
    proof
      assume ~(e:S->bool) (s:S) [26];
      !(s2:S).
          (sem:(S)command->S->S->bool)
          ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
          (c:(S)command))
          (s:S)
          (s2:S)
          ==> (s:S) = (s2:S) [27]
      proof
        let s2 be S;
        (?(e':S->bool) (c':(S)command).
             ((e:S->bool) = (e':S->bool) /\
              (c:(S)command) = (c':(S)command)) /\
             (s2:S) = (s:S) /\
             ~(e':S->bool) (s:S)) \/
        (?(e':S->bool) (c':(S)command) (s':S).
             ((e:S->bool) = (e':S->bool) /\
              (c:(S)command) = (c':(S)command)) /\
             (e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c':(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool)
             ((While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c':(S)command))
             (s':S)
             (s2:S))
        ==> (s:S) = (s2:S) [28]
          by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),26;
        (?(f:S->S).
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) =
             (Assign:(S->S)->(S)command) (f:S->S) /\
             (s2:S) = (f:S->S) (s:S)) \/
        (?(c1:(S)command) (c2:(S)command) (s':S).
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) =
             (c1:(S)command) Seq (c2:(S)command) /\
             (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool) (c2:(S)command) (s':S) (s2:S)) \/
        (?(e':S->bool) (c1:(S)command) (c2:(S)command).
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) =
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e':S->bool)
             (c1:(S)command)
             (c2:(S)command) /\
             (e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s2:S)) \/
        (?(e':S->bool) (c1:(S)command) (c2:(S)command).
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) =
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e':S->bool)
             (c1:(S)command)
             (c2:(S)command) /\
             ~(e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c2:(S)command) (s:S) (s2:S)) \/
        (?(e':S->bool) (c':(S)command).
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) =
             (While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c':(S)command) /\
             (s2:S) = (s:S) /\
             ~(e':S->bool) (s:S)) \/
        (?(e':S->bool) (c':(S)command) (s':S).
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) =
             (While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c':(S)command) /\
             (e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c':(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool)
             ((While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c':(S)command))
             (s':S)
             (s2:S))
        ==> (s:S) = (s2:S) [29]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [command_DISTINCT; command_INJECTIVE]),26,28;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [sem_CASES]),26,29;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),26,27;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),25;
  !(s':S) (s:S) (s'':S) (e:S->bool) (c:(S)command).
      (e:S->bool) (s:S) /\
      (!(s2:S).
           (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s2:S)
           ==> (s':S) = (s2:S)) /\
      (!(s2:S).
           (sem:(S)command->S->S->bool)
           ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
           (c:(S)command))
           (s':S)
           (s2:S)
           ==> (s'':S) = (s2:S))
      ==> (!(s2:S).
               (sem:(S)command->S->S->bool)
               ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
               (c:(S)command))
               (s:S)
               (s2:S)
               ==> (s'':S) = (s2:S)) [30]
  proof
    let s' s s'' be S;
    let e be S->bool;
    let c be (S)command;
    (e:S->bool) (s:S) /\
    (!(s2:S).
         (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s2:S)
         ==> (s':S) = (s2:S)) /\
    (!(s2:S).
         (sem:(S)command->S->S->bool)
         ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
         (c:(S)command))
         (s':S)
         (s2:S)
         ==> (s'':S) = (s2:S))
    ==> (!(s2:S).
             (sem:(S)command->S->S->bool)
             ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command))
             (s:S)
             (s2:S)
             ==> (s'':S) = (s2:S)) [31]
    proof
      assume (e:S->bool) (s:S) /\
             (!(s2:S).
                  (sem:(S)command->S->S->bool) (c:(S)command) (s:S)
                  (s2:S)
                  ==> (s':S) = (s2:S)) /\
             (!(s2:S).
                  (sem:(S)command->S->S->bool)
                  ((While:(S->bool)->(S)command->(S)command)
                   (e:S->bool)
                  (c:(S)command))
                  (s':S)
                  (s2:S)
                  ==> (s'':S) = (s2:S)) [32];
      !(s2:S).
          (sem:(S)command->S->S->bool)
          ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
          (c:(S)command))
          (s:S)
          (s2:S)
          ==> (s'':S) = (s2:S) [33]
      proof
        let s2 be S;
        (?(e':S->bool) (c':(S)command).
             ((e:S->bool) = (e':S->bool) /\
              (c:(S)command) = (c':(S)command)) /\
             (s2:S) = (s:S) /\
             ~(e':S->bool) (s:S)) \/
        (?(e':S->bool) (c':(S)command) (s':S).
             ((e:S->bool) = (e':S->bool) /\
              (c:(S)command) = (c':(S)command)) /\
             (e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c':(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool)
             ((While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c':(S)command))
             (s':S)
             (s2:S))
        ==> (s'':S) = (s2:S) [34]
          by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),32;
        (?(f:S->S).
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) =
             (Assign:(S->S)->(S)command) (f:S->S) /\
             (s2:S) = (f:S->S) (s:S)) \/
        (?(c1:(S)command) (c2:(S)command) (s':S).
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) =
             (c1:(S)command) Seq (c2:(S)command) /\
             (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool) (c2:(S)command) (s':S) (s2:S)) \/
        (?(e':S->bool) (c1:(S)command) (c2:(S)command).
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) =
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e':S->bool)
             (c1:(S)command)
             (c2:(S)command) /\
             (e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s2:S)) \/
        (?(e':S->bool) (c1:(S)command) (c2:(S)command).
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) =
             (Ite:(S->bool)->(S)command->(S)command->(S)command)
             (e':S->bool)
             (c1:(S)command)
             (c2:(S)command) /\
             ~(e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c2:(S)command) (s:S) (s2:S)) \/
        (?(e':S->bool) (c':(S)command).
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) =
             (While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c':(S)command) /\
             (s2:S) = (s:S) /\
             ~(e':S->bool) (s:S)) \/
        (?(e':S->bool) (c':(S)command) (s':S).
             (While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command) =
             (While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c':(S)command) /\
             (e':S->bool) (s:S) /\
             (sem:(S)command->S->S->bool) (c':(S)command) (s:S) (s':S) /\
             (sem:(S)command->S->S->bool)
             ((While:(S->bool)->(S)command->(S)command) (e':S->bool)
             (c':(S)command))
             (s':S)
             (s2:S))
        ==> (s'':S) = (s2:S) [35]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [command_DISTINCT; command_INJECTIVE]),32,34;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [sem_CASES]),32,35;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),32,33;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),31;
  !(e:S->bool) (c:(S)command) (s:S) (s':S) (s'':S).
      (e:S->bool) (s:S) /\
      (!(s2:S).
           (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s2:S)
           ==> (s':S) = (s2:S)) /\
      (!(s2:S).
           (sem:(S)command->S->S->bool)
           ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
           (c:(S)command))
           (s':S)
           (s2:S)
           ==> (s'':S) = (s2:S))
      ==> (!(s2:S).
               (sem:(S)command->S->S->bool)
               ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
               (c:(S)command))
               (s:S)
               (s2:S)
               ==> (s'':S) = (s2:S)) [36]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),30;
  (!(c1:(S)command) (c2:(S)command) (s:S) (s':S) (s'':S).
       (!(s2:S).
            (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s2:S)
            ==> (s':S) = (s2:S)) /\
       (!(s2:S).
            (sem:(S)command->S->S->bool) (c2:(S)command) (s':S) (s2:S)
            ==> (s'':S) = (s2:S))
       ==> (!(s2:S).
                (sem:(S)command->S->S->bool)
                ((c1:(S)command) Seq (c2:(S)command))
                (s:S)
                (s2:S)
                ==> (s'':S) = (s2:S))) /\
  (!(e:S->bool) (c1:(S)command) (c2:(S)command) (s:S) (s':S).
       (e:S->bool) (s:S) /\
       (!(s2:S).
            (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s2:S)
            ==> (s':S) = (s2:S))
       ==> (!(s2:S).
                (sem:(S)command->S->S->bool)
                ((Ite:(S->bool)->(S)command->(S)command->(S)command)
                 (e:S->bool)
                 (c1:(S)command)
                (c2:(S)command))
                (s:S)
                (s2:S)
                ==> (s':S) = (s2:S))) /\
  (!(e:S->bool) (c1:(S)command) (c2:(S)command) (s:S) (s':S).
       ~(e:S->bool) (s:S) /\
       (!(s2:S).
            (sem:(S)command->S->S->bool) (c2:(S)command) (s:S) (s2:S)
            ==> (s':S) = (s2:S))
       ==> (!(s2:S).
                (sem:(S)command->S->S->bool)
                ((Ite:(S->bool)->(S)command->(S)command->(S)command)
                 (e:S->bool)
                 (c1:(S)command)
                (c2:(S)command))
                (s:S)
                (s2:S)
                ==> (s':S) = (s2:S))) /\
  (!(e:S->bool) (c:(S)command) (s:S).
       ~(e:S->bool) (s:S)
       ==> (!(s2:S).
                (sem:(S)command->S->S->bool)
                ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
                (c:(S)command))
                (s:S)
                (s2:S)
                ==> (s:S) = (s2:S))) /\
  (!(e:S->bool) (c:(S)command) (s:S) (s':S) (s'':S).
       (e:S->bool) (s:S) /\
       (!(s2:S).
            (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s2:S)
            ==> (s':S) = (s2:S)) /\
       (!(s2:S).
            (sem:(S)command->S->S->bool)
            ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
            (c:(S)command))
            (s':S)
            (s2:S)
            ==> (s'':S) = (s2:S))
       ==> (!(s2:S).
                (sem:(S)command->S->S->bool)
                ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
                (c:(S)command))
                (s:S)
                (s2:S)
                ==> (s'':S) = (s2:S))) [37]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT CONJ_TAC),11,12,18,24,36;
  (!(f:S->S) (s:S) (s2:S).
       (sem:(S)command->S->S->bool)
       ((Assign:(S->S)->(S)command) (f:S->S))
       (s:S)
       (s2:S)
       ==> (f:S->S) (s:S) = (s2:S)) /\
  (!(c1:(S)command) (c2:(S)command) (s:S) (s':S) (s'':S).
       (!(s2:S).
            (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s2:S)
            ==> (s':S) = (s2:S)) /\
       (!(s2:S).
            (sem:(S)command->S->S->bool) (c2:(S)command) (s':S) (s2:S)
            ==> (s'':S) = (s2:S))
       ==> (!(s2:S).
                (sem:(S)command->S->S->bool)
                ((c1:(S)command) Seq (c2:(S)command))
                (s:S)
                (s2:S)
                ==> (s'':S) = (s2:S))) /\
  (!(e:S->bool) (c1:(S)command) (c2:(S)command) (s:S) (s':S).
       (e:S->bool) (s:S) /\
       (!(s2:S).
            (sem:(S)command->S->S->bool) (c1:(S)command) (s:S) (s2:S)
            ==> (s':S) = (s2:S))
       ==> (!(s2:S).
                (sem:(S)command->S->S->bool)
                ((Ite:(S->bool)->(S)command->(S)command->(S)command)
                 (e:S->bool)
                 (c1:(S)command)
                (c2:(S)command))
                (s:S)
                (s2:S)
                ==> (s':S) = (s2:S))) /\
  (!(e:S->bool) (c1:(S)command) (c2:(S)command) (s:S) (s':S).
       ~(e:S->bool) (s:S) /\
       (!(s2:S).
            (sem:(S)command->S->S->bool) (c2:(S)command) (s:S) (s2:S)
            ==> (s':S) = (s2:S))
       ==> (!(s2:S).
                (sem:(S)command->S->S->bool)
                ((Ite:(S->bool)->(S)command->(S)command->(S)command)
                 (e:S->bool)
                 (c1:(S)command)
                (c2:(S)command))
                (s:S)
                (s2:S)
                ==> (s':S) = (s2:S))) /\
  (!(e:S->bool) (c:(S)command) (s:S).
       ~(e:S->bool) (s:S)
       ==> (!(s2:S).
                (sem:(S)command->S->S->bool)
                ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
                (c:(S)command))
                (s:S)
                (s2:S)
                ==> (s:S) = (s2:S))) /\
  (!(e:S->bool) (c:(S)command) (s:S) (s':S) (s'':S).
       (e:S->bool) (s:S) /\
       (!(s2:S).
            (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s2:S)
            ==> (s':S) = (s2:S)) /\
       (!(s2:S).
            (sem:(S)command->S->S->bool)
            ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
            (c:(S)command))
            (s':S)
            (s2:S)
            ==> (s'':S) = (s2:S))
       ==> (!(s2:S).
                (sem:(S)command->S->S->bool)
                ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
                (c:(S)command))
                (s:S)
                (s2:S)
                ==> (s'':S) = (s2:S))) [38]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,37;
  !(c:(S)command) (s:S) (s1:S).
      (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s1:S)
      ==> (!(s2:S).
               (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s2:S)
               ==> (s1:S) = (s2:S)) [39]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC sem_INDUCT),38;
  !(c:(S)command) (s:S) (s1:S) (s2:S).
      (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s1:S) /\
      (sem:(S)command->S->S->bool) (c:(S)command) (s:S) (s2:S)
      ==> (s1:S) = (s2:S) [40] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term "!c s s1. sem c s s1 ==> !s2:S. sem c s s2 ==> (s1 = s2)")
  (fun th -> MESON_TAC [th])),39;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [deterministic]),40;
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
  ("@binding:Examples/prog.ml:213:4:WP_TOTAL:0", {miz|!(c:(?143647)command).
    (wp:(?143647)command->(?143647->bool)->?143647->bool)
    (c:(?143647)command)
    (FALSE:?143647->bool) =
    (FALSE:?143647->bool) [1]
proof
  !(c:(?143647)command) (x:?143647).
      ~((?(s':?143647).
             (sem:(?143647)command->?143647->?143647->bool)
             (c:(?143647)command)
             (x:?143647)
             (s':?143647)) /\
        (!(s':?143647).
             ~(sem:(?143647)command->?143647->?143647->bool)
              (c:(?143647)command)
              (x:?143647)
              (s':?143647))) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; wp; wlp; terminates; FALSE]),2;
|miz}));;

let WP_MONOTONIC = Miz3_inline.prove
 (`q IMPLIES r ==> wp c q IMPLIES wp c r`,
  ("@binding:Examples/prog.ml:217:4:WP_MONOTONIC:0", {miz|parameter q r be ?143662->bool;
parameter c be (?143662)command;
(q:?143662->bool) IMPLIES (r:?143662->bool)
==> (wp:(?143662)command->(?143662->bool)->?143662->bool)
    (c:(?143662)command)
    (q:?143662->bool) IMPLIES
    (wp:(?143662)command->(?143662->bool)->?143662->bool)
    (c:(?143662)command)
    (r:?143662->bool) [1]
proof
  (!(x:?143662).
       (q:?143662->bool) (x:?143662) ==> (r:?143662->bool) (x:?143662))
  ==> (!(x:?143662).
           (?(s':?143662).
                (sem:(?143662)command->?143662->?143662->bool)
                (c:(?143662)command)
                (x:?143662)
                (s':?143662)) /\
           (!(s':?143662).
                (sem:(?143662)command->?143662->?143662->bool)
                (c:(?143662)command)
                (x:?143662)
                (s':?143662)
                ==> (q:?143662->bool) (s':?143662))
           ==> (?(s':?143662).
                    (sem:(?143662)command->?143662->?143662->bool)
                    (c:(?143662)command)
                    (x:?143662)
                    (s':?143662)) /\
               (!(s':?143662).
                    (sem:(?143662)command->?143662->?143662->bool)
                    (c:(?143662)command)
                    (x:?143662)
                    (s':?143662)
                    ==> (r:?143662->bool) (s':?143662))) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMPLIES; wp; wlp; terminates]),2;
|miz}));;

let WP_CONJUNCTIVE = Miz3_inline.prove
 (`(wp c q) AND (wp c r) = wp c (q AND r)`,
  ("@binding:Examples/prog.ml:221:4:WP_CONJUNCTIVE:0", {miz|parameter c be (?143681)command;
parameter q r be ?143681->bool;
(wp:(?143681)command->(?143681->bool)->?143681->bool)
(c:(?143681)command)
(q:?143681->bool) AND
(wp:(?143681)command->(?143681->bool)->?143681->bool)
(c:(?143681)command)
(r:?143681->bool) =
(wp:(?143681)command->(?143681->bool)->?143681->bool)
(c:(?143681)command)
((q:?143681->bool) AND (r:?143681->bool)) [1]
proof
  !(x:?143681).
      (((?(s':?143681).
             (sem:(?143681)command->?143681->?143681->bool)
             (c:(?143681)command)
             (x:?143681)
             (s':?143681)) /\
        (!(s':?143681).
             (sem:(?143681)command->?143681->?143681->bool)
             (c:(?143681)command)
             (x:?143681)
             (s':?143681)
             ==> (q:?143681->bool) (s':?143681))) /\
       (?(s':?143681).
            (sem:(?143681)command->?143681->?143681->bool)
            (c:(?143681)command)
            (x:?143681)
            (s':?143681)) /\
       (!(s':?143681).
            (sem:(?143681)command->?143681->?143681->bool)
            (c:(?143681)command)
            (x:?143681)
            (s':?143681)
            ==> (r:?143681->bool) (s':?143681))) =
      ((?(s':?143681).
            (sem:(?143681)command->?143681->?143681->bool)
            (c:(?143681)command)
            (x:?143681)
            (s':?143681)) /\
       (!(s':?143681).
            (sem:(?143681)command->?143681->?143681->bool)
            (c:(?143681)command)
            (x:?143681)
            (s':?143681)
            ==> (q:?143681->bool) (s':?143681) /\
                (r:?143681->bool) (s':?143681))) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; wp; wlp; terminates; AND]),2;
|miz}));;

let WP_DISJUNCTIVE = Miz3_inline.prove
 (`(wp c p) OR (wp c q) = wp c (p OR q)`,
  ("@binding:Examples/prog.ml:225:4:WP_DISJUNCTIVE:0", {miz|parameter c be (?143700)command;
parameter p q be ?143700->bool;
(wp:(?143700)command->(?143700->bool)->?143700->bool)
(c:(?143700)command)
(p:?143700->bool) OR
(wp:(?143700)command->(?143700->bool)->?143700->bool)
(c:(?143700)command)
(q:?143700->bool) =
(wp:(?143700)command->(?143700->bool)->?143700->bool)
(c:(?143700)command)
((p:?143700->bool) OR (q:?143700->bool)) [1]
proof
  !(x:?143700).
      ((?(s':?143700).
            (sem:(?143700)command->?143700->?143700->bool)
            (c:(?143700)command)
            (x:?143700)
            (s':?143700)) /\
       (!(s':?143700).
            (sem:(?143700)command->?143700->?143700->bool)
            (c:(?143700)command)
            (x:?143700)
            (s':?143700)
            ==> (p:?143700->bool) (s':?143700)) \/
       (?(s':?143700).
            (sem:(?143700)command->?143700->?143700->bool)
            (c:(?143700)command)
            (x:?143700)
            (s':?143700)) /\
       (!(s':?143700).
            (sem:(?143700)command->?143700->?143700->bool)
            (c:(?143700)command)
            (x:?143700)
            (s':?143700)
            ==> (q:?143700->bool) (s':?143700))) =
      ((?(s':?143700).
            (sem:(?143700)command->?143700->?143700->bool)
            (c:(?143700)command)
            (x:?143700)
            (s':?143700)) /\
       (!(s':?143700).
            (sem:(?143700)command->?143700->?143700->bool)
            (c:(?143700)command)
            (x:?143700)
            (s':?143700)
            ==> (p:?143700->bool) (s':?143700) \/
                (q:?143700->bool) (s':?143700))) [2]
    by MESON_TAC [REWRITE_RULE [deterministic] DETERMINISM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; wp; wlp; OR; terminates]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Weakest preconditions for the primitive and derived commands.             *)
(* ------------------------------------------------------------------------- *)

let WP_ASSIGN = Miz3_inline.prove
 (`!f q. wp (Assign f) q = q o f`,
  ("@binding:Examples/prog.ml:234:4:WP_ASSIGN:0", {miz|!(f:?143721->?143721) (q:?143721->bool).
    (wp:(?143721)command->(?143721->bool)->?143721->bool)
    ((Assign:(?143721->?143721)->(?143721)command)
    (f:?143721->?143721))
    (q:?143721->bool) =
    (q:?143721->bool) o (f:?143721->?143721) [1]
proof
  !(f:?143721->?143721) (q:?143721->bool) (x:?143721).
      ((?(s':?143721). (s':?143721) = (f:?143721->?143721) (x:?143721)) /\
       (!(s':?143721).
            (s':?143721) = (f:?143721->?143721) (x:?143721)
            ==> (q:?143721->bool) (s':?143721))) =
      (q:?143721->bool) ((f:?143721->?143721) (x:?143721)) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [wp; wlp; terminates; o_THM; FUN_EQ_THM; SEM_ASSIGN]),2;
|miz}));;

let WP_SEQ = Miz3_inline.prove
 (`!c1 c2 q. wp (c1 Seq c2) q = wp c1 (wp c2 q)`,
  ("@binding:Examples/prog.ml:239:4:WP_SEQ:0", {miz|!(c1:(?143750)command) (c2:(?143750)command) (q:?143750->bool).
    (wp:(?143750)command->(?143750->bool)->?143750->bool)
    ((c1:(?143750)command) Seq (c2:(?143750)command))
    (q:?143750->bool) =
    (wp:(?143750)command->(?143750->bool)->?143750->bool)
    (c1:(?143750)command)
    ((wp:(?143750)command->(?143750->bool)->?143750->bool)
     (c2:(?143750)command)
    (q:?143750->bool)) [1]
proof
  !(c1:(?143750)command) (c2:(?143750)command) (q:?143750->bool) (x:?143750).
      ((?(s':?143750) (s'':?143750).
            (sem:(?143750)command->?143750->?143750->bool)
            (c1:(?143750)command)
            (x:?143750)
            (s'':?143750) /\
            (sem:(?143750)command->?143750->?143750->bool)
            (c2:(?143750)command)
            (s'':?143750)
            (s':?143750)) /\
       (!(s':?143750).
            (?(s'':?143750).
                 (sem:(?143750)command->?143750->?143750->bool)
                 (c1:(?143750)command)
                 (x:?143750)
                 (s'':?143750) /\
                 (sem:(?143750)command->?143750->?143750->bool)
                 (c2:(?143750)command)
                 (s'':?143750)
                 (s':?143750))
            ==> (q:?143750->bool) (s':?143750))) =
      ((?(s':?143750).
            (sem:(?143750)command->?143750->?143750->bool)
            (c1:(?143750)command)
            (x:?143750)
            (s':?143750)) /\
       (!(s':?143750).
            (sem:(?143750)command->?143750->?143750->bool)
            (c1:(?143750)command)
            (x:?143750)
            (s':?143750)
            ==> (?(s'':?143750).
                     (sem:(?143750)command->?143750->?143750->bool)
                     (c2:(?143750)command)
                     (s':?143750)
                     (s'':?143750)) /\
                (!(s'':?143750).
                     (sem:(?143750)command->?143750->?143750->bool)
                     (c2:(?143750)command)
                     (s':?143750)
                     (s'':?143750)
                     ==> (q:?143750->bool) (s'':?143750)))) [2]
    by MESON_TAC [REWRITE_RULE [deterministic] DETERMINISM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [wp; wlp; terminates; SEM_SEQ; FUN_EQ_THM]),2;
|miz}));;

let WP_ITE = Miz3_inline.prove
 (`!e c1 c2 q. wp (Ite e c1 c2) q = (e AND wp c1 q) OR (NOT e AND wp c2 q)`,
  ("@binding:Examples/prog.ml:244:4:WP_ITE:0", {miz|!(e:?143794->bool) (c1:(?143794)command) (c2:(?143794)command) (q:?143794->bool).
    (wp:(?143794)command->(?143794->bool)->?143794->bool)
    ((Ite:(?143794->bool)->(?143794)command->(?143794)command->(?143794)command)
     (e:?143794->bool)
     (c1:(?143794)command)
    (c2:(?143794)command))
    (q:?143794->bool) =
    (e:?143794->bool) AND
    (wp:(?143794)command->(?143794->bool)->?143794->bool)
    (c1:(?143794)command)
    (q:?143794->bool) OR
    (NOT:(?143794->bool)->?143794->bool) (e:?143794->bool) AND
    (wp:(?143794)command->(?143794->bool)->?143794->bool)
    (c2:(?143794)command)
    (q:?143794->bool) [1]
proof
  !(e:?143794->bool) (c1:(?143794)command) (c2:(?143794)command) (q:?143794->bool) 
      (x:?143794).
      ((?(s':?143794).
            (e:?143794->bool) (x:?143794) /\
            (sem:(?143794)command->?143794->?143794->bool)
            (c1:(?143794)command)
            (x:?143794)
            (s':?143794) \/
            ~(e:?143794->bool) (x:?143794) /\
            (sem:(?143794)command->?143794->?143794->bool)
            (c2:(?143794)command)
            (x:?143794)
            (s':?143794)) /\
       (!(s':?143794).
            (e:?143794->bool) (x:?143794) /\
            (sem:(?143794)command->?143794->?143794->bool)
            (c1:(?143794)command)
            (x:?143794)
            (s':?143794) \/
            ~(e:?143794->bool) (x:?143794) /\
            (sem:(?143794)command->?143794->?143794->bool)
            (c2:(?143794)command)
            (x:?143794)
            (s':?143794)
            ==> (q:?143794->bool) (s':?143794))) =
      ((e:?143794->bool) (x:?143794) /\
       (?(s':?143794).
            (sem:(?143794)command->?143794->?143794->bool)
            (c1:(?143794)command)
            (x:?143794)
            (s':?143794)) /\
       (!(s':?143794).
            (sem:(?143794)command->?143794->?143794->bool)
            (c1:(?143794)command)
            (x:?143794)
            (s':?143794)
            ==> (q:?143794->bool) (s':?143794)) \/
       ~(e:?143794->bool) (x:?143794) /\
       (?(s':?143794).
            (sem:(?143794)command->?143794->?143794->bool)
            (c2:(?143794)command)
            (x:?143794)
            (s':?143794)) /\
       (!(s':?143794).
            (sem:(?143794)command->?143794->?143794->bool)
            (c2:(?143794)command)
            (x:?143794)
            (s':?143794)
            ==> (q:?143794->bool) (s':?143794))) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [wp; wlp; terminates; SEM_ITE; FUN_EQ_THM; AND; OR; NOT]),2;
|miz}));;

let WP_WHILE = Miz3_inline.prove
 (`!e c. wp (IF e (c Seq While e c)) q = wp (While e c) q`,
  ("@binding:Examples/prog.ml:249:4:WP_WHILE:0", {miz|parameter q be ?143824->bool;
!(e:?143824->bool) (c:(?143824)command).
    (wp:(?143824)command->(?143824->bool)->?143824->bool)
    ((IF:(?143824->bool)->(?143824)command->(?143824)command)
     (e:?143824->bool)
    ((c:(?143824)command) Seq
     (While:(?143824->bool)->(?143824)command->(?143824)command)
     (e:?143824->bool)
     (c:(?143824)command)))
    (q:?143824->bool) =
    (wp:(?143824)command->(?143824->bool)->?143824->bool)
    ((While:(?143824->bool)->(?143824)command->(?143824)command)
     (e:?143824->bool)
    (c:(?143824)command))
    (q:?143824->bool) [1] by REWRITE_TAC [FUN_EQ_THM; wp; wlp; terminates; GSYM SEM_WHILE];
|miz}));;

let WP_SKIP = Miz3_inline.prove
 (`!q. wp SKIP q = q`,
  ("@binding:Examples/prog.ml:253:4:WP_SKIP:0", {miz|!(q:?143836->bool).
    (wp:(?143836)command->(?143836->bool)->?143836->bool)
    (SKIP:(?143836)command)
    (q:?143836->bool) =
    (q:?143836->bool) [1] by REWRITE_TAC [FUN_EQ_THM; SKIP; WP_ASSIGN; I_THM; o_THM];
|miz}));;

let WP_ABORT = Miz3_inline.prove
 (`!q. wp ABORT q = FALSE`,
  ("@binding:Examples/prog.ml:257:4:WP_ABORT:0", {miz|!(q:?143849->bool).
    (wp:(?143849)command->(?143849->bool)->?143849->bool)
    (ABORT:(?143849)command)
    (q:?143849->bool) =
    (FALSE:?143849->bool) [1] by REWRITE_TAC [FUN_EQ_THM; wp; wlp; terminates; SEM_ABORT; FALSE];
|miz}));;

let WP_IF = Miz3_inline.prove
 (`!e c q. wp (IF e c) q = (e AND wp c q) OR (NOT e AND q)`,
  ("@binding:Examples/prog.ml:261:4:WP_IF:0", {miz|!(e:?143885->bool) (c:(?143885)command) (q:?143885->bool).
    (wp:(?143885)command->(?143885->bool)->?143885->bool)
    ((IF:(?143885->bool)->(?143885)command->(?143885)command)
     (e:?143885->bool)
    (c:(?143885)command))
    (q:?143885->bool) =
    (e:?143885->bool) AND
    (wp:(?143885)command->(?143885->bool)->?143885->bool)
    (c:(?143885)command)
    (q:?143885->bool) OR
    (NOT:(?143885->bool)->?143885->bool) (e:?143885->bool) AND
    (q:?143885->bool) [1] by REWRITE_TAC [IF; WP_ITE; WP_SKIP];
|miz}));;

let WP_DO = Miz3_inline.prove
 (`!e c. wp (c Seq IF e (DO c e)) q = wp (DO c e) q`,
  ("@binding:Examples/prog.ml:265:4:WP_DO:0", {miz|parameter q be ?143915->bool;
!(e:?143915->bool) (c:(?143915)command).
    (wp:(?143915)command->(?143915->bool)->?143915->bool)
    ((c:(?143915)command) Seq
     (IF:(?143915->bool)->(?143915)command->(?143915)command)
     (e:?143915->bool)
     ((DO:(?143915)command->(?143915->bool)->(?143915)command)
      (c:(?143915)command)
     (e:?143915->bool)))
    (q:?143915->bool) =
    (wp:(?143915)command->(?143915->bool)->?143915->bool)
    ((DO:(?143915)command->(?143915->bool)->(?143915)command)
     (c:(?143915)command)
    (e:?143915->bool))
    (q:?143915->bool) [1] by REWRITE_TAC [FUN_EQ_THM; wp; wlp; terminates; GSYM SEM_DO];
|miz}));;

let WP_ASSERT = Miz3_inline.prove
 (`!g q. wp (ASSERT g) q = g AND q`,
  ("@binding:Examples/prog.ml:269:4:WP_ASSERT:0", {miz|!(g:?143935->bool) (q:?143935->bool).
    (wp:(?143935)command->(?143935->bool)->?143935->bool)
    ((ASSERT:(?143935->bool)->(?143935)command) (g:?143935->bool))
    (q:?143935->bool) =
    (g:?143935->bool) AND (q:?143935->bool) [1]
proof
  !(g:?143935->bool) (q:?143935->bool) (x:?143935).
      ((?(s':?143935).
            (g:?143935->bool) (x:?143935) /\ (s':?143935) = (x:?143935)) /\
       (!(s':?143935).
            (g:?143935->bool) (x:?143935) /\ (s':?143935) = (x:?143935)
            ==> (q:?143935->bool) (s':?143935))) =
      ((g:?143935->bool) (x:?143935) /\ (q:?143935->bool) (x:?143935)) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [wp; wlp; terminates; SEM_ASSERT; FUN_EQ_THM; AND]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Rules for total correctness.                                              *)
(* ------------------------------------------------------------------------- *)

let correct = new_definition
  `correct p c q <=> p IMPLIES (wp c q)`;;

let CORRECT_PRESTRENGTH = Miz3_inline.prove
 (`!p p' c q. p IMPLIES p' /\ correct p' c q ==> correct p c q`,
  ("@binding:Examples/prog.ml:281:4:CORRECT_PRESTRENGTH:0", {miz|!(p:?143971->bool) (p':?143971->bool) (c:(?143971)command) (q:?143971->bool).
    (p:?143971->bool) IMPLIES (p':?143971->bool) /\
    (correct:(?143971->bool)->(?143971)command->(?143971->bool)->bool)
    (p':?143971->bool)
    (c:(?143971)command)
    (q:?143971->bool)
    ==> (correct:(?143971->bool)->(?143971)command->(?143971->bool)->bool)
        (p:?143971->bool)
        (c:(?143971)command)
        (q:?143971->bool) [1] by REWRITE_TAC [correct; IMPLIES_TRANS];
|miz}));;

let CORRECT_POSTWEAK = Miz3_inline.prove
 (`!p c q q'. correct p c q' /\ q' IMPLIES q ==> correct p c q`,
  ("@binding:Examples/prog.ml:285:4:CORRECT_POSTWEAK:0", {miz|!(p:?144004->bool) (c:(?144004)command) (q:?144004->bool) (q':?144004->bool).
    (correct:(?144004->bool)->(?144004)command->(?144004->bool)->bool)
    (p:?144004->bool)
    (c:(?144004)command)
    (q':?144004->bool) /\
    (q':?144004->bool) IMPLIES (q:?144004->bool)
    ==> (correct:(?144004->bool)->(?144004)command->(?144004->bool)->bool)
        (p:?144004->bool)
        (c:(?144004)command)
        (q:?144004->bool) [1]
proof
  !(p:?144004->bool) (c:(?144004)command) (q:?144004->bool) (q':?144004->bool).
      (p:?144004->bool) IMPLIES
      (wp:(?144004)command->(?144004->bool)->?144004->bool)
      (c:(?144004)command)
      (q':?144004->bool) /\
      (q':?144004->bool) IMPLIES (q:?144004->bool)
      ==> (p:?144004->bool) IMPLIES
          (wp:(?144004)command->(?144004->bool)->?144004->bool)
          (c:(?144004)command)
          (q:?144004->bool) [2]
    by MESON_TAC [WP_MONOTONIC; IMPLIES_TRANS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [correct]),2;
|miz}));;

let CORRECT_ASSIGN = Miz3_inline.prove
 (`!p f q. (p IMPLIES (\s. q(f s))) ==> correct p (Assign f) q`,
  ("@binding:Examples/prog.ml:289:4:CORRECT_ASSIGN:0", {miz|!(p:?144032->bool) (f:?144032->?144032) (q:?144032->bool).
    (p:?144032->bool) IMPLIES
    (\(s:?144032).
         (q:?144032->bool) ((f:?144032->?144032) (s:?144032)))
    ==> (correct:(?144032->bool)->(?144032)command->(?144032->bool)->bool)
        (p:?144032->bool)
        ((Assign:(?144032->?144032)->(?144032)command)
        (f:?144032->?144032))
        (q:?144032->bool) [1] by REWRITE_TAC [correct; WP_ASSIGN; IMPLIES; o_THM];
|miz}));;

let CORRECT_SEQ = Miz3_inline.prove
 (`!p q r c1 c2.
        correct p c1 r /\ correct r c2 q ==> correct p (c1 Seq c2) q`,
  ("@binding:Examples/prog.ml:293:4:CORRECT_SEQ:0", {miz|!(p:?144079->bool) (q:?144079->bool) (r:?144079->bool) (c1:(?144079)command) 
    (c2:(?144079)command).
    (correct:(?144079->bool)->(?144079)command->(?144079->bool)->bool)
    (p:?144079->bool)
    (c1:(?144079)command)
    (r:?144079->bool) /\
    (correct:(?144079->bool)->(?144079)command->(?144079->bool)->bool)
    (r:?144079->bool)
    (c2:(?144079)command)
    (q:?144079->bool)
    ==> (correct:(?144079->bool)->(?144079)command->(?144079->bool)->bool)
        (p:?144079->bool)
        ((c1:(?144079)command) Seq (c2:(?144079)command))
        (q:?144079->bool) [1]
proof
  !(p:?144079->bool) (q:?144079->bool) (r:?144079->bool) (c1:(?144079)command) 
      (c2:(?144079)command).
      (p:?144079->bool) IMPLIES
      (wp:(?144079)command->(?144079->bool)->?144079->bool)
      (c1:(?144079)command)
      (r:?144079->bool) /\
      (r:?144079->bool) IMPLIES
      (wp:(?144079)command->(?144079->bool)->?144079->bool)
      (c2:(?144079)command)
      (q:?144079->bool)
      ==> (p:?144079->bool) IMPLIES
          (wp:(?144079)command->(?144079->bool)->?144079->bool)
          (c1:(?144079)command)
          ((wp:(?144079)command->(?144079->bool)->?144079->bool)
           (c2:(?144079)command)
          (q:?144079->bool)) [2]
    by MESON_TAC [WP_MONOTONIC; IMPLIES_TRANS];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [correct; WP_SEQ; o_THM]),2;
|miz}));;

let CORRECT_ITE = Miz3_inline.prove
 (`!p e c1 c2 q.
       correct (p AND e) c1 q /\ correct (p AND (NOT e)) c2 q
       ==> correct p (Ite e c1 c2) q`,
  ("@binding:Examples/prog.ml:299:4:CORRECT_ITE:0", {miz|!(p:?144128->bool) (e:?144128->bool) (c1:(?144128)command) (c2:(?144128)command) 
    (q:?144128->bool).
    (correct:(?144128->bool)->(?144128)command->(?144128->bool)->bool)
    ((p:?144128->bool) AND (e:?144128->bool))
    (c1:(?144128)command)
    (q:?144128->bool) /\
    (correct:(?144128->bool)->(?144128)command->(?144128->bool)->bool)
    ((p:?144128->bool) AND
     (NOT:(?144128->bool)->?144128->bool) (e:?144128->bool))
    (c2:(?144128)command)
    (q:?144128->bool)
    ==> (correct:(?144128->bool)->(?144128)command->(?144128->bool)->bool)
        (p:?144128->bool)
        ((Ite:(?144128->bool)->(?144128)command->(?144128)command->(?144128)command)
         (e:?144128->bool)
         (c1:(?144128)command)
        (c2:(?144128)command))
        (q:?144128->bool) [1]
proof
  !(p:?144128->bool) (e:?144128->bool) (c1:(?144128)command) (c2:(?144128)command) 
      (q:?144128->bool).
      (!(x:?144128).
           (p:?144128->bool) (x:?144128) /\
           (e:?144128->bool) (x:?144128)
           ==> (wp:(?144128)command->(?144128->bool)->?144128->bool)
               (c1:(?144128)command)
               (q:?144128->bool)
               (x:?144128)) /\
      (!(x:?144128).
           (p:?144128->bool) (x:?144128) /\
           ~(e:?144128->bool) (x:?144128)
           ==> (wp:(?144128)command->(?144128->bool)->?144128->bool)
               (c2:(?144128)command)
               (q:?144128->bool)
               (x:?144128))
      ==> (!(x:?144128).
               (p:?144128->bool) (x:?144128)
               ==> (e:?144128->bool) (x:?144128) /\
                   (wp:(?144128)command->(?144128->bool)->?144128->bool)
                   (c1:(?144128)command)
                   (q:?144128->bool)
                   (x:?144128) \/
                   ~(e:?144128->bool) (x:?144128) /\
                   (wp:(?144128)command->(?144128->bool)->?144128->bool)
                   (c2:(?144128)command)
                   (q:?144128->bool)
                   (x:?144128)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [correct; WP_ITE; AND; NOT; IMPLIES; OR]),2;
|miz}));;

let CORRECT_WHILE = Miz3_inline.prove
 (`! (<<) p c q e invariant.
       WF(<<) /\
       p IMPLIES invariant /\
       (NOT e) AND invariant IMPLIES q /\
       (!X:S. correct
              (invariant AND e AND (\s. X = s)) c (invariant AND (\s. s << X)))
       ==> correct p (While e c) q`,
  ("@binding:Examples/prog.ml:305:4:CORRECT_WHILE:0", {miz|!(v:S->S->bool) (p:S->bool) (c:(S)command) (q:S->bool) 
    (e:S->bool) (invariant:S->bool).
    (WF:(S->S->bool)->bool) (v:S->S->bool) /\
    (p:S->bool) IMPLIES (invariant:S->bool) /\
    (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
    (q:S->bool) /\
    (!(X:S).
         (correct:(S->bool)->(S)command->(S->bool)->bool)
         ((invariant:S->bool) AND
          (e:S->bool) AND
          (\(s:S). (X:S) = (s:S)))
         (c:(S)command)
         ((invariant:S->bool) AND (\(s:S). (v:S->S->bool) (s:S) (X:S))))
    ==> (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
        ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
        (c:(S)command))
        (q:S->bool) [1]
proof
  !(p:S->bool) (invariant:S->bool) (e:S->bool) (q:S->bool) 
      (v:S->S->bool) (c:(S)command) (x:S).
      (p:S->bool) (x:S)
      ==> (!(X:S) (x:S).
               (invariant:S->bool) (x:S) /\
               (e:S->bool) (x:S) /\
               (X:S) = (x:S)
               ==> (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
                   (\(x:S).
                        (invariant:S->bool) (x:S) /\
                        (v:S->S->bool) (x:S) (X:S))
                   (x:S))
      ==> (!(x:S).
               ~(e:S->bool) (x:S) /\ (invariant:S->bool) (x:S)
               ==> (q:S->bool) (x:S))
      ==> (!(x:S). (p:S->bool) (x:S) ==> (invariant:S->bool) (x:S))
      ==> (WF:(S->S->bool)->bool) (v:S->S->bool)
      ==> (wp:(S)command->(S->bool)->S->bool)
          ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
          (c:(S)command))
          (q:S->bool)
          (x:S) [2]
  proof
    let p invariant e q be S->bool;
    let << be S->S->bool;
    let c be (S)command;
    let x be S;
    assume (p:S->bool) (x:S) [3];
    assume !(X:S) (x:S).
               (invariant:S->bool) (x:S) /\
               (e:S->bool) (x:S) /\
               (X:S) = (x:S)
               ==> (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
                   (\(x:S).
                        (invariant:S->bool) (x:S) /\ (x:S) << (X:S))
                   (x:S) [4];
    assume !(x:S).
               ~(e:S->bool) (x:S) /\ (invariant:S->bool) (x:S)
               ==> (q:S->bool) (x:S) [5];
    assume !(x:S). (p:S->bool) (x:S) ==> (invariant:S->bool) (x:S) [6];
    assume (WF:(S->S->bool)->bool) ((<<):S->S->bool) [7];
    !(s:S).
        (!(y:S).
             (y:S) << (s:S)
             ==> (invariant:S->bool) (y:S)
             ==> (wp:(S)command->(S->bool)->S->bool)
                 ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
                 (c:(S)command))
                 (q:S->bool)
                 (y:S))
        ==> (invariant:S->bool) (s:S)
        ==> (wp:(S)command->(S->bool)->S->bool)
            ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
            (c:(S)command))
            (q:S->bool)
            (s:S) [8]
    proof
      let s be S;
      (invariant:S->bool) (s:S)
      ==> (!(y:S).
               (y:S) << (s:S)
               ==> (invariant:S->bool) (y:S)
               ==> (wp:(S)command->(S->bool)->S->bool)
                   ((While:(S->bool)->(S)command->(S)command)
                    (e:S->bool)
                   (c:(S)command))
                   (q:S->bool)
                   (y:S))
      ==> (wp:(S)command->(S->bool)->S->bool)
          ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
          (c:(S)command))
          (q:S->bool)
          (s:S) [9]
      proof
        assume (invariant:S->bool) (s:S) [10];
        assume !(y:S).
                   (y:S) << (s:S)
                   ==> (invariant:S->bool) (y:S)
                   ==> (wp:(S)command->(S->bool)->S->bool)
                       ((While:(S->bool)->(S)command->(S)command)
                        (e:S->bool)
                       (c:(S)command))
                       (q:S->bool)
                       (y:S) [11];
        (e:S->bool) (s:S)
        ==> (e:S->bool) (s:S) /\
            (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
            ((wp:(S)command->(S->bool)->S->bool)
             ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command))
            (q:S->bool))
            (s:S) \/
            ~(e:S->bool) (s:S) /\ (q:S->bool) (s:S) [12]
        proof
          assume (e:S->bool) (s:S) [13];
          (invariant:S->bool) (s:S) /\
          (e:S->bool) (s:S) /\
          (s:S) = (s:S) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,3,11,10,13;
          (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
          (\(x:S). (invariant:S->bool) (x:S) /\ (x:S) << (s:S))
          (s:S) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,6,5,4,3,11,10,13,14;
          !(x:S).
              (invariant:S->bool) (x:S) /\ (x:S) << (s:S)
              ==> (wp:(S)command->(S->bool)->S->bool)
                  ((While:(S->bool)->(S)command->(S)command)
                   (e:S->bool)
                  (c:(S)command))
                  (q:S->bool)
                  (x:S) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,3,11,10,13;
          (\(x:S). (invariant:S->bool) (x:S) /\ (x:S) << (s:S)) IMPLIES
          (wp:(S)command->(S->bool)->S->bool)
          ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
          (c:(S)command))
          (q:S->bool) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMPLIES]),7,6,5,4,3,11,10,13,16;
          (\(x:S). (invariant:S->bool) (x:S) /\ (x:S) << (s:S)) IMPLIES
          (wp:(S)command->(S->bool)->S->bool)
          ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
          (c:(S)command))
          (q:S->bool)
          ==> (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
              (\(x:S). (invariant:S->bool) (x:S) /\ (x:S) << (s:S))
              (s:S)
          ==> (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
              ((wp:(S)command->(S->bool)->S->bool)
               ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
               (c:(S)command))
              (q:S->bool))
              (s:S) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [WP_MONOTONIC; IMPLIES]),7,6,5,4,3,11,10,13;
          (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
          (\(x:S). (invariant:S->bool) (x:S) /\ (x:S) << (s:S))
          (s:S)
          ==> (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
              ((wp:(S)command->(S->bool)->S->bool)
               ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
               (c:(S)command))
              (q:S->bool))
              (s:S) [19] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(\\x:S. invariant x /\\ x << (s:S)) IMPLIES wp (While e c) q")
  MP_TAC),7,6,5,4,3,11,10,13,17,18;
          (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
          ((wp:(S)command->(S->bool)->S->bool)
           ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
           (c:(S)command))
          (q:S->bool))
          (s:S) [20] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "wp c (\\x:S. invariant x /\\ x << s) (s:S) :bool")
  MP_TAC),7,6,5,4,3,11,10,13,15,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,11,10,13,20;
        ~(e:S->bool) (s:S)
        ==> (e:S->bool) (s:S) /\
            (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
            ((wp:(S)command->(S->bool)->S->bool)
             ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command))
            (q:S->bool))
            (s:S) \/
            ~(e:S->bool) (s:S) /\ (q:S->bool) (s:S) [21]
        proof
          assume ~(e:S->bool) (s:S) [22];
          (q:S->bool) (s:S) [23]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,3,11,10,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,11,10,22,23;
        (e:S->bool) (s:S) /\
        (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
        ((wp:(S)command->(S->bool)->S->bool)
         ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
         (c:(S)command))
        (q:S->bool))
        (s:S) \/
        ~(e:S->bool) (s:S) /\ (q:S->bool) (s:S) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(e:S->bool) s")),7,6,5,4,3,11,10,12,21;
        (wp:(S)command->(S->bool)->S->bool)
        ((IF:(S->bool)->(S)command->(S)command) (e:S->bool)
        ((c:(S)command) Seq
         (While:(S->bool)->(S)command->(S)command) (e:S->bool)
         (c:(S)command)))
        (q:S->bool)
        (s:S) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [WP_IF; WP_SEQ; AND; OR; NOT; o_THM]),7,6,5,4,3,11,10,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM WP_WHILE]),7,6,5,4,3,11,10,25;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),7,6,5,4,3,9;
    !(s:S).
        (invariant:S->bool) (s:S)
        ==> (wp:(S)command->(S->bool)->S->bool)
            ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
            (c:(S)command))
            (q:S->bool)
            (s:S) [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [WF_IND]))),7,6,5,4,3,8;
    (!(s:S).
         (invariant:S->bool) (s:S)
         ==> (wp:(S)command->(S->bool)->S->bool)
             ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
             (c:(S)command))
             (q:S->bool)
             (s:S))
    ==> (wp:(S)command->(S->bool)->S->bool)
        ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
        (c:(S)command))
        (q:S->bool)
        (x:S) [27]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!s:S. invariant s ==> wp (While e c) q s") MP_TAC),7,6,5,4,3,26,27;
  !(v:S->S->bool) (p:S->bool) (c:(S)command) (q:S->bool) 
      (e:S->bool) (invariant:S->bool).
      (WF:(S->S->bool)->bool) (v:S->S->bool) /\
      (!(x:S). (p:S->bool) (x:S) ==> (invariant:S->bool) (x:S)) /\
      (!(x:S).
           ~(e:S->bool) (x:S) /\ (invariant:S->bool) (x:S)
           ==> (q:S->bool) (x:S)) /\
      (!(X:S) (x:S).
           (invariant:S->bool) (x:S) /\
           (e:S->bool) (x:S) /\
           (X:S) = (x:S)
           ==> (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
               (\(x:S).
                    (invariant:S->bool) (x:S) /\
                    (v:S->S->bool) (x:S) (X:S))
               (x:S))
      ==> (!(x:S).
               (p:S->bool) (x:S)
               ==> (wp:(S)command->(S->bool)->S->bool)
                   ((While:(S->bool)->(S)command->(S)command)
                    (e:S->bool)
                   (c:(S)command))
                   (q:S->bool)
                   (x:S)) [28]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [correct; IMPLIES; IN; AND; NOT]),28;
|miz}));;

let CORRECT_SKIP = Miz3_inline.prove
 (`!p q. (p IMPLIES q) ==> correct p SKIP q`,
  ("@binding:Examples/prog.ml:328:4:CORRECT_SKIP:0", {miz|!(p:?144273->bool) (q:?144273->bool).
    (p:?144273->bool) IMPLIES (q:?144273->bool)
    ==> (correct:(?144273->bool)->(?144273)command->(?144273->bool)->bool)
        (p:?144273->bool)
        (SKIP:(?144273)command)
        (q:?144273->bool) [1] by REWRITE_TAC [correct; WP_SKIP];
|miz}));;

let CORRECT_ABORT = Miz3_inline.prove
 (`!p q. F ==> correct p ABORT q`,
  ("@binding:Examples/prog.ml:332:4:CORRECT_ABORT:0", {miz|!(p:?144289->bool) (q:?144289->bool).
    (F:bool)
    ==> (correct:(?144289->bool)->(?144289)command->(?144289->bool)->bool)
        (p:?144289->bool)
        (ABORT:(?144289)command)
        (q:?144289->bool) [1] by REWRITE_TAC [];
|miz}));;

let CORRECT_IF = Miz3_inline.prove
 (`!p e c q.
        correct (p AND e) c q /\ (p AND (NOT e)) IMPLIES q
        ==> correct p (IF e c) q`,
  ("@binding:Examples/prog.ml:336:4:CORRECT_IF:0", {miz|!(p:?144332->bool) (e:?144332->bool) (c:(?144332)command) (q:?144332->bool).
    (correct:(?144332->bool)->(?144332)command->(?144332->bool)->bool)
    ((p:?144332->bool) AND (e:?144332->bool))
    (c:(?144332)command)
    (q:?144332->bool) /\
    (p:?144332->bool) AND
    (NOT:(?144332->bool)->?144332->bool) (e:?144332->bool) IMPLIES
    (q:?144332->bool)
    ==> (correct:(?144332->bool)->(?144332)command->(?144332->bool)->bool)
        (p:?144332->bool)
        ((IF:(?144332->bool)->(?144332)command->(?144332)command)
         (e:?144332->bool)
        (c:(?144332)command))
        (q:?144332->bool) [1]
proof
  !(p:?144332->bool) (e:?144332->bool) (c:(?144332)command) (q:?144332->bool).
      (!(x:?144332).
           (p:?144332->bool) (x:?144332) /\
           (e:?144332->bool) (x:?144332)
           ==> (wp:(?144332)command->(?144332->bool)->?144332->bool)
               (c:(?144332)command)
               (q:?144332->bool)
               (x:?144332)) /\
      (!(x:?144332).
           (p:?144332->bool) (x:?144332) /\
           ~(e:?144332->bool) (x:?144332)
           ==> (q:?144332->bool) (x:?144332))
      ==> (!(x:?144332).
               (p:?144332->bool) (x:?144332)
               ==> (e:?144332->bool) (x:?144332) /\
                   (wp:(?144332)command->(?144332->bool)->?144332->bool)
                   (c:(?144332)command)
                   (q:?144332->bool)
                   (x:?144332) \/
                   ~(e:?144332->bool) (x:?144332) /\
                   (q:?144332->bool) (x:?144332)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [correct; WP_IF; AND; NOT; IMPLIES; OR]),2;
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
!(v:S->S->bool) (p:S->bool) (q:S->bool) (c:(S)command) 
    (invariant:S->bool).
    (WF:(S->S->bool)->bool) (v:S->S->bool) /\
    (e:S->bool) AND (invariant:S->bool) IMPLIES (p:S->bool) /\
    (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
    (q:S->bool) /\
    (!(X:S).
         (correct:(S->bool)->(S)command->(S->bool)->bool)
         ((p:S->bool) AND (\(s:S). (X:S) = (s:S)))
         (c:(S)command)
         ((invariant:S->bool) AND (\(s:S). (v:S->S->bool) (s:S) (X:S))))
    ==> (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
        ((DO:(S)command->(S->bool)->(S)command) (c:(S)command)
        (e:S->bool))
        (q:S->bool) [1]
proof
  !(invariant:S->bool) (p:S->bool) (q:S->bool) (v:S->S->bool) 
      (c:(S)command).
      (!(X:S).
           (correct:(S->bool)->(S)command->(S->bool)->bool)
           ((p:S->bool) AND (\(s:S). (X:S) = (s:S)))
           (c:(S)command)
           ((invariant:S->bool) AND
            (\(s:S). (v:S->S->bool) (s:S) (X:S))))
      ==> (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
          (q:S->bool)
      ==> (e:S->bool) AND (invariant:S->bool) IMPLIES (p:S->bool)
      ==> (WF:(S->S->bool)->bool) (v:S->S->bool)
      ==> (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
          ((DO:(S)command->(S->bool)->(S)command) (c:(S)command)
          (e:S->bool))
          (q:S->bool) [2]
  proof
    let invariant p q be S->bool;
    let << be S->S->bool;
    let c be (S)command;
    assume !(X:S).
               (correct:(S->bool)->(S)command->(S->bool)->bool)
               ((p:S->bool) AND (\(s:S). (X:S) = (s:S)))
               (c:(S)command)
               ((invariant:S->bool) AND (\(s:S). (s:S) << (X:S))) [3];
    assume (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
           (q:S->bool) [4];
    assume (e:S->bool) AND (invariant:S->bool) IMPLIES (p:S->bool) [5];
    assume (WF:(S->S->bool)->bool) ((<<):S->S->bool) [6];
    (!(X:S) (x:S).
         (p:S->bool) (x:S) /\ (X:S) = (x:S)
         ==> (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
             (invariant:S->bool)
             (x:S) /\
             (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
             (\(s:S). (s:S) << (X:S))
             (x:S)) /\
    (!(x:S).
         (NOT:(S->bool)->S->bool) (e:S->bool) (x:S) /\
         (invariant:S->bool) (x:S)
         ==> (q:S->bool) (x:S)) /\
    (!(x:S).
         (e:S->bool) (x:S) /\ (invariant:S->bool) (x:S)
         ==> (p:S->bool) (x:S)) /\
    (WF:(S->S->bool)->bool) ((<<):S->S->bool)
    ==> (!(x:S).
             (p:S->bool) (x:S)
             ==> (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
                 (invariant:S->bool)
                 (x:S)) [7] by MESON_TAC [];
    (!(X:S).
         (p:S->bool) AND (\(s:S). (X:S) = (s:S)) IMPLIES
         (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
         (invariant:S->bool) AND
         (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
         (\(s:S). (s:S) << (X:S))) /\
    (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
    (q:S->bool) /\
    (e:S->bool) AND (invariant:S->bool) IMPLIES (p:S->bool) /\
    (WF:(S->S->bool)->bool) ((<<):S->S->bool)
    ==> (p:S->bool) IMPLIES
        (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
        (invariant:S->bool) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND; IMPLIES]),7;
    (!(X:S).
         (correct:(S->bool)->(S)command->(S->bool)->bool)
         ((p:S->bool) AND (\(s:S). (X:S) = (s:S)))
         (c:(S)command)
         ((invariant:S->bool) AND (\(s:S). (s:S) << (X:S)))) /\
    (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
    (q:S->bool) /\
    (e:S->bool) AND (invariant:S->bool) IMPLIES (p:S->bool) /\
    (WF:(S->S->bool)->bool) ((<<):S->S->bool)
    ==> (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
        (c:(S)command)
        (invariant:S->bool) [9]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [correct; GSYM WP_CONJUNCTIVE]),8;
    (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
    (c:(S)command)
    (invariant:S->bool) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),6,5,4,3,9;
    !(X:S).
        (correct:(S->bool)->(S)command->(S->bool)->bool)
        ((invariant:S->bool) AND
         (e:S->bool) AND
         (\(s:S). (X:S) = (s:S)))
        (c:(S)command)
        ((invariant:S->bool) AND (\(s:S). (s:S) << (X:S))) [11]
    proof
      let X be S;
      (!(x:S).
           (e:S->bool) (x:S) /\ (invariant:S->bool) (x:S)
           ==> (p:S->bool) (x:S))
      ==> (!(x:S).
               (invariant:S->bool) (x:S) /\
               (e:S->bool) (x:S) /\
               (X:S) = (x:S)
               ==> (p:S->bool) (x:S) /\ (X:S) = (x:S)) [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),6,4,3;
      (e:S->bool) AND (invariant:S->bool) IMPLIES (p:S->bool)
      ==> (invariant:S->bool) AND
          (e:S->bool) AND
          (\(s:S). (X:S) = (s:S)) IMPLIES
          (p:S->bool) AND (\(s:S). (X:S) = (s:S)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [AND; IMPLIES]),6,4,3,12;
      (invariant:S->bool) AND (e:S->bool) AND (\(s:S). (X:S) = (s:S)) IMPLIES
      (p:S->bool) AND (\(s:S). (X:S) = (s:S)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(e:S->bool) AND invariant IMPLIES p")),6,5,4,3,13;
      (invariant:S->bool) AND (e:S->bool) AND (\(s:S). (X:S) = (s:S)) IMPLIES
      (p:S->bool) AND (\(s:S). (X:S) = (s:S)) /\
      (correct:(S->bool)->(S)command->(S->bool)->bool)
      ((p:S->bool) AND (\(s:S). (X:S) = (s:S)))
      (c:(S)command)
      ((invariant:S->bool) AND (\(s:S). (s:S) << (X:S))) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,14;
      ?(p':S->bool).
          (invariant:S->bool) AND
          (e:S->bool) AND
          (\(s:S). (X:S) = (s:S)) IMPLIES
          (p':S->bool) /\
          (correct:(S->bool)->(S)command->(S->bool)->bool) (p':S->bool)
          (c:(S)command)
          ((invariant:S->bool) AND (\(s:S). (s:S) << (X:S))) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p AND (\\s:S. X = s)")),6,5,4,3,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CORRECT_PRESTRENGTH),6,5,4,3,16;
    (WF:(S->S->bool)->bool) ((<<):S->S->bool) /\
    (invariant:S->bool) IMPLIES (invariant:S->bool) /\
    (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
    (q:S->bool) /\
    (!(X:S).
         (correct:(S->bool)->(S)command->(S->bool)->bool)
         ((invariant:S->bool) AND
          (e:S->bool) AND
          (\(s:S). (X:S) = (s:S)))
         (c:(S)command)
         ((invariant:S->bool) AND (\(s:S). (s:S) << (X:S)))) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IMPLIES]),6,5,4,3,11;
    ?(v:S->S->bool) (invariant':S->bool).
        (WF:(S->S->bool)->bool) (v:S->S->bool) /\
        (invariant:S->bool) IMPLIES (invariant':S->bool) /\
        (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant':S->bool) IMPLIES
        (q:S->bool) /\
        (!(X:S).
             (correct:(S->bool)->(S)command->(S->bool)->bool)
             ((invariant':S->bool) AND
              (e:S->bool) AND
              (\(s:S). (X:S) = (s:S)))
             (c:(S)command)
             ((invariant':S->bool) AND
              (\(s:S). (v:S->S->bool) (s:S) (X:S)))) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(<<) :S->S->bool"; parse_term "invariant:S->bool"]),6,5,4,3,17;
    (correct:(S->bool)->(S)command->(S->bool)->bool)
    (invariant:S->bool)
    ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
    (c:(S)command))
    (q:S->bool) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CORRECT_WHILE),6,5,4,3,18;
    (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
    (c:(S)command)
    (invariant:S->bool) /\
    (correct:(S->bool)->(S)command->(S->bool)->bool)
    (invariant:S->bool)
    ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
    (c:(S)command))
    (q:S->bool) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,19;
    ?(r:S->bool).
        (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
        (c:(S)command)
        (r:S->bool) /\
        (correct:(S->bool)->(S)command->(S->bool)->bool) (r:S->bool)
        ((While:(S->bool)->(S)command->(S)command) (e:S->bool)
        (c:(S)command))
        (q:S->bool) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "invariant:S->bool")),6,5,4,3,20;
    (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
    ((c:(S)command) Seq
     (While:(S->bool)->(S)command->(S)command) (e:S->bool)
     (c:(S)command))
    (q:S->bool) [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CORRECT_SEQ),6,5,4,3,21;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [DO]),6,5,4,3,22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CORRECT_ASSERT = Miz3_inline.prove
 (`!p g q. p IMPLIES (g AND q) ==> correct p (ASSERT g) q`,
  ("@binding:Examples/prog.ml:364:4:CORRECT_ASSERT:0", {miz|!(p:?144454->bool) (g:?144454->bool) (q:?144454->bool).
    (p:?144454->bool) IMPLIES (g:?144454->bool) AND (q:?144454->bool)
    ==> (correct:(?144454->bool)->(?144454)command->(?144454->bool)->bool)
        (p:?144454->bool)
        ((ASSERT:(?144454->bool)->(?144454)command) (g:?144454->bool))
        (q:?144454->bool) [1] by REWRITE_TAC [correct; WP_ASSERT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* VCs for the basic commands (in fact only assign should be needed).        *)
(* ------------------------------------------------------------------------- *)

let VC_ASSIGN = Miz3_inline.prove
 (`p IMPLIES (q o f) ==> correct p (Assign f) q`,
  ("@binding:Examples/prog.ml:372:4:VC_ASSIGN:0", {miz|parameter p q be ?144463->bool;
parameter f be ?144463->?144463;
(p:?144463->bool) IMPLIES (q:?144463->bool) o (f:?144463->?144463)
==> (correct:(?144463->bool)->(?144463)command->(?144463->bool)->bool)
    (p:?144463->bool)
    ((Assign:(?144463->?144463)->(?144463)command)
    (f:?144463->?144463))
    (q:?144463->bool) [1] by REWRITE_TAC [o_DEF; CORRECT_ASSIGN];
|miz}));;

let VC_SKIP = Miz3_inline.prove
 (`p IMPLIES q ==> correct p SKIP q`,
  ("@binding:Examples/prog.ml:376:4:VC_SKIP:0", {miz|parameter p q be ?144482->bool;
(p:?144482->bool) IMPLIES (q:?144482->bool)
==> (correct:(?144482->bool)->(?144482)command->(?144482->bool)->bool)
    (p:?144482->bool)
    (SKIP:(?144482)command)
    (q:?144482->bool) [1] by REWRITE_TAC [CORRECT_SKIP];
|miz}));;

let VC_ABORT = Miz3_inline.prove
 (`F ==> correct p ABORT q`,
  ("@binding:Examples/prog.ml:380:4:VC_ABORT:0", {miz|parameter p q be ?144490->bool;
(F:bool)
==> (correct:(?144490->bool)->(?144490)command->(?144490->bool)->bool)
    (p:?144490->bool)
    (ABORT:(?144490)command)
    (q:?144490->bool) [1] by MATCH_ACCEPT_TAC CORRECT_ABORT;
|miz}));;

let VC_ASSERT = Miz3_inline.prove
 (`p IMPLIES (b AND q) ==> correct p (ASSERT b) q`,
  ("@binding:Examples/prog.ml:384:4:VC_ASSERT:0", {miz|parameter p b q be ?144505->bool;
(p:?144505->bool) IMPLIES (b:?144505->bool) AND (q:?144505->bool)
==> (correct:(?144505->bool)->(?144505)command->(?144505->bool)->bool)
    (p:?144505->bool)
    ((ASSERT:(?144505->bool)->(?144505)command) (b:?144505->bool))
    (q:?144505->bool) [1] by REWRITE_TAC [CORRECT_ASSERT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* VCs for composite commands other than sequences.                          *)
(* ------------------------------------------------------------------------- *)

let VC_ITE = Miz3_inline.prove
 (`correct (p AND e) c1 q /\ correct (p AND NOT e) c2 q
   ==> correct p (Ite e c1 c2) q`,
  ("@binding:Examples/prog.ml:392:4:VC_ITE:0", {miz|parameter p e q be ?144534->bool;
parameter c1 c2 be (?144534)command;
(correct:(?144534->bool)->(?144534)command->(?144534->bool)->bool)
((p:?144534->bool) AND (e:?144534->bool))
(c1:(?144534)command)
(q:?144534->bool) /\
(correct:(?144534->bool)->(?144534)command->(?144534->bool)->bool)
((p:?144534->bool) AND
 (NOT:(?144534->bool)->?144534->bool) (e:?144534->bool))
(c2:(?144534)command)
(q:?144534->bool)
==> (correct:(?144534->bool)->(?144534)command->(?144534->bool)->bool)
    (p:?144534->bool)
    ((Ite:(?144534->bool)->(?144534)command->(?144534)command->(?144534)command)
     (e:?144534->bool)
     (c1:(?144534)command)
    (c2:(?144534)command))
    (q:?144534->bool) [1] by REWRITE_TAC [CORRECT_ITE];
|miz}));;

let VC_IF = Miz3_inline.prove
 (`correct (p AND e) c q /\ p AND NOT e IMPLIES q
   ==> correct p (IF e c) q`,
  ("@binding:Examples/prog.ml:397:4:VC_IF:0", {miz|parameter p e q be ?144561->bool;
parameter c be (?144561)command;
(correct:(?144561->bool)->(?144561)command->(?144561->bool)->bool)
((p:?144561->bool) AND (e:?144561->bool))
(c:(?144561)command)
(q:?144561->bool) /\
(p:?144561->bool) AND
(NOT:(?144561->bool)->?144561->bool) (e:?144561->bool) IMPLIES
(q:?144561->bool)
==> (correct:(?144561->bool)->(?144561)command->(?144561->bool)->bool)
    (p:?144561->bool)
    ((IF:(?144561->bool)->(?144561)command->(?144561)command)
     (e:?144561->bool)
    (c:(?144561)command))
    (q:?144561->bool) [1] by REWRITE_TAC [CORRECT_IF];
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
(WF:(?144618->?144618->bool)->bool) ((<<):?144618->?144618->bool) /\
(p:?144618->bool) IMPLIES (invariant:?144618->bool) /\
(NOT:(?144618->bool)->?144618->bool) (e:?144618->bool) AND
(invariant:?144618->bool) IMPLIES
(q:?144618->bool) /\
(!(X:?144618).
     (correct:(?144618->bool)->(?144618)command->(?144618->bool)->bool)
     ((invariant:?144618->bool) AND
      (e:?144618->bool) AND
      (\(s:?144618). (X:?144618) = (s:?144618)))
     (c:(?144618)command)
     ((invariant:?144618->bool) AND
      (\(s:?144618). (s:?144618) << (X:?144618))))
==> (correct:(?144618->bool)->(?144618)command->(?144618->bool)->bool)
    (p:?144618->bool)
    ((AWHILE:(?144618->bool)->(?144618->?144618->bool)->(?144618->bool)->(?144618)command->(?144618)command)
     (invariant:?144618->bool)
     ((<<):?144618->?144618->bool)
     (e:?144618->bool)
    (c:(?144618)command))
    (q:?144618->bool) [1] by REWRITE_TAC [AWHILE; CORRECT_WHILE];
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
(p:S->bool) IMPLIES (invariant:S->bool) /\
(NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
(q:S->bool) /\
(!(X:num).
     (correct:(S->bool)->(S)command->(S->bool)->bool)
     ((invariant:S->bool) AND
      (e:S->bool) AND
      (\(s:S). (X:num) = (m:S->num) (s:S)))
     (c:(S)command)
     ((invariant:S->bool) AND (\(s:S). (m:S->num) (s:S) < (X:num))))
==> (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
    ((AWHILE:(S->bool)->(S->S->bool)->(S->bool)->(S)command->(S)command)
     (invariant:S->bool)
     ((MEASURE:(S->num)->S->S->bool) (m:S->num))
     (e:S->bool)
    (c:(S)command))
    (q:S->bool) [1]
proof
  (!(X:num).
       (correct:(S->bool)->(S)command->(S->bool)->bool)
       ((invariant:S->bool) AND
        (e:S->bool) AND
        (\(s:S). (X:num) = (m:S->num) (s:S)))
       (c:(S)command)
       ((invariant:S->bool) AND (\(s:S). (m:S->num) (s:S) < (X:num))))
  ==> (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
      (q:S->bool)
  ==> (p:S->bool) IMPLIES (invariant:S->bool)
  ==> (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
      ((AWHILE:(S->bool)->(S->S->bool)->(S->bool)->(S)command->(S)command)
       (invariant:S->bool)
       ((MEASURE:(S->num)->S->S->bool) (m:S->num))
       (e:S->bool)
      (c:(S)command))
      (q:S->bool) [2]
  proof
    assume !(X:num).
               (correct:(S->bool)->(S)command->(S->bool)->bool)
               ((invariant:S->bool) AND
                (e:S->bool) AND
                (\(s:S). (X:num) = (m:S->num) (s:S)))
               (c:(S)command)
               ((invariant:S->bool) AND
                (\(s:S). (m:S->num) (s:S) < (X:num))) [3];
    assume (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
           (q:S->bool) [4];
    assume (p:S->bool) IMPLIES (invariant:S->bool) [5];
    !(X:S).
        (correct:(S->bool)->(S)command->(S->bool)->bool)
        ((invariant:S->bool) AND
         (e:S->bool) AND
         (\(s:S). (X:S) = (s:S)))
        (c:(S)command)
        ((invariant:S->bool) AND
         (\(s:S).
              (MEASURE:(S->num)->S->S->bool) (m:S->num) (s:S) (X:S))) [6]
    proof
      let X be S;
      (!(x:S).
           (invariant:S->bool) (x:S) /\
           (e:S->bool) (x:S) /\
           (m:S->num) (X:S) = (m:S->num) (x:S)
           ==> (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
               (\(x:S).
                    (invariant:S->bool) (x:S) /\
                    (m:S->num) (x:S) < (m:S->num) (X:S))
               (x:S))
      ==> (!(x:S).
               (invariant:S->bool) (x:S) /\
               (e:S->bool) (x:S) /\
               (X:S) = (x:S)
               ==> (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
                   (\(x:S).
                        (invariant:S->bool) (x:S) /\
                        (m:S->num) (x:S) < (m:S->num) (X:S))
                   (x:S)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),5,4,3;
      (correct:(S->bool)->(S)command->(S->bool)->bool)
      ((invariant:S->bool) AND
       (e:S->bool) AND
       (\(s:S). (m:S->num) (X:S) = (m:S->num) (s:S)))
      (c:(S)command)
      ((invariant:S->bool) AND
       (\(s:S). (m:S->num) (s:S) < (m:S->num) (X:S)))
      ==> (correct:(S->bool)->(S)command->(S->bool)->bool)
          ((invariant:S->bool) AND
           (e:S->bool) AND
           (\(s:S). (X:S) = (s:S)))
          (c:(S)command)
          ((invariant:S->bool) AND
           (\(s:S).
                (MEASURE:(S->num)->S->S->bool) (m:S->num) (s:S) (X:S))) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [correct; AND; IMPLIES; MEASURE]),5,4,3,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "(m:S->num) X")))),5,4,3,8;
    (WF:(S->S->bool)->bool) ((MEASURE:(S->num)->S->S->bool) (m:S->num)) /\
    (p:S->bool) IMPLIES (invariant:S->bool) /\
    (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
    (q:S->bool) /\
    (!(X:S).
         (correct:(S->bool)->(S)command->(S->bool)->bool)
         ((invariant:S->bool) AND
          (e:S->bool) AND
          (\(s:S). (X:S) = (s:S)))
         (c:(S)command)
         ((invariant:S->bool) AND
          (\(s:S).
               (MEASURE:(S->num)->S->S->bool) (m:S->num) (s:S) (X:S)))) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [WF_MEASURE]),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC VC_AWHILE_VARIANT),5,4,3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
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
(WF:(?144736->?144736->bool)->bool) ((<<):?144736->?144736->bool) /\
(e:?144736->bool) AND (invariant:?144736->bool) IMPLIES
(p:?144736->bool) /\
(NOT:(?144736->bool)->?144736->bool) (e:?144736->bool) AND
(invariant:?144736->bool) IMPLIES
(q:?144736->bool) /\
(!(X:?144736).
     (correct:(?144736->bool)->(?144736)command->(?144736->bool)->bool)
     ((p:?144736->bool) AND (\(s:?144736). (X:?144736) = (s:?144736)))
     (c:(?144736)command)
     ((invariant:?144736->bool) AND
      (\(s:?144736). (s:?144736) << (X:?144736))))
==> (correct:(?144736->bool)->(?144736)command->(?144736->bool)->bool)
    (p:?144736->bool)
    ((ADO:(?144736->bool)->(?144736->?144736->bool)->(?144736)command->(?144736->bool)->(?144736)command)
     (invariant:?144736->bool)
     ((<<):?144736->?144736->bool)
     (c:(?144736)command)
    (e:?144736->bool))
    (q:?144736->bool) [1] by REWRITE_TAC [ADO; CORRECT_DO];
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
(e:S->bool) AND (invariant:S->bool) IMPLIES (p:S->bool) /\
(NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
(q:S->bool) /\
(!(X:num).
     (correct:(S->bool)->(S)command->(S->bool)->bool)
     ((p:S->bool) AND (\(s:S). (X:num) = (m:S->num) (s:S)))
     (c:(S)command)
     ((invariant:S->bool) AND (\(s:S). (m:S->num) (s:S) < (X:num))))
==> (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
    ((ADO:(S->bool)->(S->S->bool)->(S)command->(S->bool)->(S)command)
     (invariant:S->bool)
     ((MEASURE:(S->num)->S->S->bool) (m:S->num))
     (c:(S)command)
    (e:S->bool))
    (q:S->bool) [1]
proof
  (!(X:num).
       (correct:(S->bool)->(S)command->(S->bool)->bool)
       ((p:S->bool) AND (\(s:S). (X:num) = (m:S->num) (s:S)))
       (c:(S)command)
       ((invariant:S->bool) AND (\(s:S). (m:S->num) (s:S) < (X:num))))
  ==> (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
      (q:S->bool)
  ==> (e:S->bool) AND (invariant:S->bool) IMPLIES (p:S->bool)
  ==> (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
      ((ADO:(S->bool)->(S->S->bool)->(S)command->(S->bool)->(S)command)
       (invariant:S->bool)
       ((MEASURE:(S->num)->S->S->bool) (m:S->num))
       (c:(S)command)
      (e:S->bool))
      (q:S->bool) [2]
  proof
    assume !(X:num).
               (correct:(S->bool)->(S)command->(S->bool)->bool)
               ((p:S->bool) AND (\(s:S). (X:num) = (m:S->num) (s:S)))
               (c:(S)command)
               ((invariant:S->bool) AND
                (\(s:S). (m:S->num) (s:S) < (X:num))) [3];
    assume (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
           (q:S->bool) [4];
    assume (e:S->bool) AND (invariant:S->bool) IMPLIES (p:S->bool) [5];
    !(X:S).
        (correct:(S->bool)->(S)command->(S->bool)->bool)
        ((p:S->bool) AND (\(s:S). (X:S) = (s:S)))
        (c:(S)command)
        ((invariant:S->bool) AND
         (\(s:S).
              (MEASURE:(S->num)->S->S->bool) (m:S->num) (s:S) (X:S))) [6]
    proof
      let X be S;
      (!(x:S).
           (p:S->bool) (x:S) /\ (m:S->num) (X:S) = (m:S->num) (x:S)
           ==> (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
               (\(x:S).
                    (invariant:S->bool) (x:S) /\
                    (m:S->num) (x:S) < (m:S->num) (X:S))
               (x:S))
      ==> (!(x:S).
               (p:S->bool) (x:S) /\ (X:S) = (x:S)
               ==> (wp:(S)command->(S->bool)->S->bool) (c:(S)command)
                   (\(x:S).
                        (invariant:S->bool) (x:S) /\
                        (m:S->num) (x:S) < (m:S->num) (X:S))
                   (x:S)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),5,4,3;
      (correct:(S->bool)->(S)command->(S->bool)->bool)
      ((p:S->bool) AND (\(s:S). (m:S->num) (X:S) = (m:S->num) (s:S)))
      (c:(S)command)
      ((invariant:S->bool) AND
       (\(s:S). (m:S->num) (s:S) < (m:S->num) (X:S)))
      ==> (correct:(S->bool)->(S)command->(S->bool)->bool)
          ((p:S->bool) AND (\(s:S). (X:S) = (s:S)))
          (c:(S)command)
          ((invariant:S->bool) AND
           (\(s:S).
                (MEASURE:(S->num)->S->S->bool) (m:S->num) (s:S) (X:S))) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [correct; AND; IMPLIES; MEASURE]),5,4,3,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "(m:S->num) X")))),5,4,3,8;
    (WF:(S->S->bool)->bool) ((MEASURE:(S->num)->S->S->bool) (m:S->num)) /\
    (e:S->bool) AND (invariant:S->bool) IMPLIES (p:S->bool) /\
    (NOT:(S->bool)->S->bool) (e:S->bool) AND (invariant:S->bool) IMPLIES
    (q:S->bool) /\
    (!(X:S).
         (correct:(S->bool)->(S)command->(S->bool)->bool)
         ((p:S->bool) AND (\(s:S). (X:S) = (s:S)))
         (c:(S)command)
         ((invariant:S->bool) AND
          (\(s:S).
               (MEASURE:(S->num)->S->S->bool) (m:S->num) (s:S) (X:S)))) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [WF_MEASURE]),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC VC_ADO_VARIANT),5,4,3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* VCs for sequences of commands, using intelligence where possible.         *)
(* ------------------------------------------------------------------------- *)

let VC_SEQ_ASSERT_LEFT = Miz3_inline.prove
 (`p IMPLIES b /\ correct b c q ==> correct p (ASSERT b Seq c) q`,
  ("@binding:Examples/prog.ml:448:4:VC_SEQ_ASSERT_LEFT:0", {miz|parameter p b q be ?144830->bool;
parameter c be (?144830)command;
(p:?144830->bool) IMPLIES (b:?144830->bool) /\
(correct:(?144830->bool)->(?144830)command->(?144830->bool)->bool)
(b:?144830->bool)
(c:(?144830)command)
(q:?144830->bool)
==> (correct:(?144830->bool)->(?144830)command->(?144830->bool)->bool)
    (p:?144830->bool)
    ((ASSERT:(?144830->bool)->(?144830)command) (b:?144830->bool) Seq
     (c:(?144830)command))
    (q:?144830->bool) [1] by MESON_TAC
  [CORRECT_SEQ;
  CORRECT_ASSERT;
  CORRECT_PRESTRENGTH;
  PRED_TAUT (parse_term "(p IMPLIES b) ==> (p IMPLIES b AND p)")];
|miz}));;

let VC_SEQ_ASSERT_RIGHT = Miz3_inline.prove
 (`correct p c b /\ b IMPLIES q ==> correct p (c Seq (ASSERT b)) q`,
  ("@binding:Examples/prog.ml:453:4:VC_SEQ_ASSERT_RIGHT:0", {miz|parameter p b q be ?144863->bool;
parameter c be (?144863)command;
(correct:(?144863->bool)->(?144863)command->(?144863->bool)->bool)
(p:?144863->bool)
(c:(?144863)command)
(b:?144863->bool) /\
(b:?144863->bool) IMPLIES (q:?144863->bool)
==> (correct:(?144863->bool)->(?144863)command->(?144863->bool)->bool)
    (p:?144863->bool)
    ((c:(?144863)command) Seq
     (ASSERT:(?144863->bool)->(?144863)command) (b:?144863->bool))
    (q:?144863->bool) [1] by MESON_TAC
  [CORRECT_SEQ;
  CORRECT_ASSERT;
  PRED_TAUT (parse_term "(p IMPLIES b) ==> (p IMPLIES p AND b)")];
|miz}));;

let VC_SEQ_ASSERT_MIDDLE = Miz3_inline.prove
 (`correct p c b /\ correct b c' q
   ==> correct p (c Seq (ASSERT b) Seq c') q`,
  ("@binding:Examples/prog.ml:458:4:VC_SEQ_ASSERT_MIDDLE:0", {miz|parameter p b q be ?144895->bool;
parameter c c' be (?144895)command;
(correct:(?144895->bool)->(?144895)command->(?144895->bool)->bool)
(p:?144895->bool)
(c:(?144895)command)
(b:?144895->bool) /\
(correct:(?144895->bool)->(?144895)command->(?144895->bool)->bool)
(b:?144895->bool)
(c':(?144895)command)
(q:?144895->bool)
==> (correct:(?144895->bool)->(?144895)command->(?144895->bool)->bool)
    (p:?144895->bool)
    ((c:(?144895)command) Seq
     (ASSERT:(?144895->bool)->(?144895)command) (b:?144895->bool) Seq
     (c':(?144895)command))
    (q:?144895->bool) [1] by MESON_TAC
  [CORRECT_SEQ; CORRECT_ASSERT; PRED_TAUT (parse_term "b IMPLIES b AND b")];
|miz}));;

let VC_SEQ_ASSIGN_LEFT = Miz3_inline.prove
 (`(p o f = p) /\ (f o f = f) /\
   correct (p AND (\s:S. s = f s)) c q
   ==> correct p ((Assign f) Seq c) q`,
  ("@binding:Examples/prog.ml:463:4:VC_SEQ_ASSIGN_LEFT:0", {miz|parameter p q be S->bool;
parameter f be S->S;
parameter c be (S)command;
(p:S->bool) o (f:S->S) = (p:S->bool) /\
(f:S->S) o (f:S->S) = (f:S->S) /\
(correct:(S->bool)->(S)command->(S->bool)->bool)
((p:S->bool) AND (\(s:S). (s:S) = (f:S->S) (s:S)))
(c:(S)command)
(q:S->bool)
==> (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
    ((Assign:(S->S)->(S)command) (f:S->S) Seq (c:(S)command))
    (q:S->bool) [1]
proof
  (correct:(S->bool)->(S)command->(S->bool)->bool)
  ((p:S->bool) AND (\(s:S). (s:S) = (f:S->S) (s:S)))
  (c:(S)command)
  (q:S->bool)
  ==> (!(x:S). (f:S->S) ((f:S->S) (x:S)) = (f:S->S) (x:S))
  ==> (!(x:S). (p:S->bool) ((f:S->S) (x:S)) = (p:S->bool) (x:S))
  ==> (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
      ((Assign:(S->S)->(S)command) (f:S->S) Seq (c:(S)command))
      (q:S->bool) [2]
  proof
    assume (correct:(S->bool)->(S)command->(S->bool)->bool)
           ((p:S->bool) AND (\(s:S). (s:S) = (f:S->S) (s:S)))
           (c:(S)command)
           (q:S->bool) [3];
    assume !(x:S). (f:S->S) ((f:S->S) (x:S)) = (f:S->S) (x:S) [4];
    assume !(x:S). (p:S->bool) ((f:S->S) (x:S)) = (p:S->bool) (x:S) [5];
    (p:S->bool) IMPLIES
    ((p:S->bool) AND (\(s:S). (s:S) = (f:S->S) (s:S))) o (f:S->S) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [IMPLIES; AND; o_THM]),5,4,3;
    (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
    ((Assign:(S->S)->(S)command) (f:S->S))
    ((p:S->bool) AND (\(s:S). (s:S) = (f:S->S) (s:S))) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC VC_ASSIGN),5,4,3,6;
    (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
    ((Assign:(S->S)->(S)command) (f:S->S))
    ((p:S->bool) AND (\(s:S). (s:S) = (f:S->S) (s:S))) /\
    (correct:(S->bool)->(S)command->(S->bool)->bool)
    ((p:S->bool) AND (\(s:S). (s:S) = (f:S->S) (s:S)))
    (c:(S)command)
    (q:S->bool) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7;
    ?(r:S->bool).
        (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
        ((Assign:(S->S)->(S)command) (f:S->S))
        (r:S->bool) /\
        (correct:(S->bool)->(S)command->(S->bool)->bool) (r:S->bool)
        (c:(S)command)
        (q:S->bool) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "p AND (\\s:S. s = f s)")),5,4,3,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC CORRECT_SEQ),5,4,3,9;
  (!(x:S). (p:S->bool) ((f:S->S) (x:S)) = (p:S->bool) (x:S)) /\
  (!(x:S). (f:S->S) ((f:S->S) (x:S)) = (f:S->S) (x:S)) /\
  (correct:(S->bool)->(S)command->(S->bool)->bool)
  ((p:S->bool) AND (\(s:S). (s:S) = (f:S->S) (s:S)))
  (c:(S)command)
  (q:S->bool)
  ==> (correct:(S->bool)->(S)command->(S->bool)->bool) (p:S->bool)
      ((Assign:(S->S)->(S)command) (f:S->S) Seq (c:(S)command))
      (q:S->bool) [10] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),10;
|miz}));;

let VC_SEQ_ASSIGN_RIGHT = Miz3_inline.prove
 (`correct p c (q o f) ==> correct p (c Seq (Assign f)) q`,
  ("@binding:Examples/prog.ml:472:4:VC_SEQ_ASSIGN_RIGHT:0", {miz|parameter p q be ?144964->bool;
parameter c be (?144964)command;
parameter f be ?144964->?144964;
(correct:(?144964->bool)->(?144964)command->(?144964->bool)->bool)
(p:?144964->bool)
(c:(?144964)command)
((q:?144964->bool) o (f:?144964->?144964))
==> (correct:(?144964->bool)->(?144964)command->(?144964->bool)->bool)
    (p:?144964->bool)
    ((c:(?144964)command) Seq
     (Assign:(?144964->?144964)->(?144964)command) (f:?144964->?144964))
    (q:?144964->bool) [1] by MESON_TAC
  [CORRECT_SEQ; VC_ASSIGN; PRED_TAUT (parse_term "(p:S->bool) IMPLIES p")];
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
  ("@binding:Examples/prog.ml:754:4:EXAMPLE_FACTORIAL:0", {miz|(correct:(num#num#num->bool)->(num#num#num)command->(num#num#num->bool)->bool)
(\((x:num),(y:num),(n:num)). (T:bool))
((Assign:(num#num#num->num#num#num)->(num#num#num)command)
 (\((x:num),(y:num),(n:num)). 0,(y:num),(n:num)) Seq
 (Assign:(num#num#num->num#num#num)->(num#num#num)command)
 (\((x:num),(y:num),(n:num)). (x:num),1,(n:num)) Seq
 (AWHILE:(num#num#num->bool)->(num#num#num->num#num#num->bool)->(num#num#num->bool)->(num#num#num)command->(num#num#num)command)
 (\((x:num),(y:num),(n:num)).
      (x:num) <= (n:num) /\ (y:num) = (FACT:num->num) (x:num))
 ((MEASURE:(num#num#num->num)->num#num#num->num#num#num->bool)
 (\((x:num),(y:num),(n:num)). (n:num) - (x:num)))
 (\((x:num),(y:num),(n:num)). (x:num) < (n:num))
 ((Assign:(num#num#num->num#num#num)->(num#num#num)command)
  (\((x:num),(y:num),(n:num)). (x:num) + 1,(y:num),(n:num)) Seq
  (Assign:(num#num#num->num#num#num)->(num#num#num)command)
  (\((x:num),(y:num),(n:num)). (x:num),(y:num) * (x:num),(n:num))))
(\((x:num),(y:num),(n:num)). (y:num) = (FACT:num->num) (n:num)) [1]
proof
  !(n:num) (y:num) (x:num).
      (x:num) = 0 /\ (y:num) = 1
      ==> (x:num) <= (n:num) /\ (y:num) = (FACT:num->num) (x:num) [2]
  proof
    let n y x be num;
    (y:num) = 1
    ==> (x:num) = 0
    ==> (x:num) <= (n:num) /\ (y:num) = (FACT:num->num) (x:num) [3]
    proof
      assume (y:num) = 1 [4];
      assume (x:num) = 0 [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [FACT; LE_0]),5,4;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(x:num) (y:num) (n:num).
      ~((x:num) < (n:num)) /\
      (x:num) <= (n:num) /\
      (y:num) = (FACT:num->num) (x:num)
      ==> (y:num) = (FACT:num->num) (n:num) [6]
  proof
    let x y n be num;
    (n:num) = (x:num) /\ (y:num) = (FACT:num->num) (x:num)
    ==> (y:num) = (FACT:num->num) (n:num) [7] by MESON_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJ_ASSOC; NOT_LT; LE_ANTISYM]),7;
  !(y:num) (n:num) (x:num) (X:num).
      (x:num) <= (n:num) /\
      (y:num) = (FACT:num->num) (x:num) /\
      (x:num) < (n:num) /\
      (X:num) = (n:num) - (x:num)
      ==> (x:num) + 1 <= (n:num) /\
          (y:num) * ((x:num) + 1) = (FACT:num->num) ((x:num) + 1) /\
          (n:num) - ((x:num) + 1) < (X:num) [8]
  proof
    let y n x X be num;
    (X:num) = (n:num) - (x:num)
    ==> (x:num) < (n:num)
    ==> (y:num) = (FACT:num->num) (x:num)
    ==> (x:num) <= (n:num)
    ==> (SUC:num->num) (x:num) <= (n:num) /\
        (y:num) * (SUC:num->num) (x:num) =
        (SUC:num->num) (x:num) * (FACT:num->num) (x:num) /\
        (n:num) - (SUC:num->num) (x:num) < (X:num) [9]
    proof
      assume (X:num) = (n:num) - (x:num) [10];
      assume (x:num) < (n:num) [11];
      assume (y:num) = (FACT:num->num) (x:num) [12];
      assume (x:num) <= (n:num) [13];
      (x:num) < (n:num)
      ==> (SUC:num->num) (x:num) <= (n:num) /\
          (n:num) - (SUC:num->num) (x:num) < (n:num) - (x:num) [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),13,12,10;
      (SUC:num->num) (x:num) <= (n:num) /\
      (n:num) - (SUC:num->num) (x:num) < (n:num) - (x:num) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "x < n")),13,12,11,10,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_AC]),13,12,11,10,15;
    (x:num) <= (n:num) /\
    (y:num) = (FACT:num->num) (x:num) /\
    (x:num) < (n:num) /\
    (X:num) = (n:num) - (x:num)
    ==> (SUC:num->num) (x:num) <= (n:num) /\
        (y:num) * (SUC:num->num) (x:num) =
        (SUC:num->num) (x:num) * (FACT:num->num) (x:num) /\
        (n:num) - (SUC:num->num) (x:num) < (X:num) [16]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),9;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD1; FACT]),16;
qed by MIZ3_HOL_BRANCHES [] 3 (VC_TAC),2,6,8;
|miz}));;

delete_parser "correct";;

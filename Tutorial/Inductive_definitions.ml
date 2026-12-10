(* ------------------------------------------------------------------------- *)
(* Bug puzzle.                                                               *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

let move = new_definition
 `move ((ax,ay),(bx,by),(cx,cy)) ((ax',ay'),(bx',by'),(cx',cy')) <=>
        (?a. ax' = ax + a * (cx - bx) /\ ay' = ay + a * (cy - by) /\
             bx' = bx /\ by' = by /\ cx' = cx /\ cy' = cy) \/
        (?b. bx' = bx + b * (ax - cx) /\ by' = by + b * (ay - cy) /\
             ax' = ax /\ ay' = ay /\ cx' = cx /\ cy' = cy) \/
        (?c. ax' = ax /\ ay' = ay /\ bx' = bx /\ by' = by /\
             cx' = cx + c * (bx - ax) /\ cy' = cy + c * (by - ay))`;;

let reachable_RULES,reachable_INDUCT,reachable_CASES =
 new_inductive_definition
  `(!p. reachable p p) /\
   (!p q r. move p q /\ reachable q r ==> reachable p r)`;;

let oriented_area = new_definition
 `oriented_area ((ax,ay),(bx,by),(cx,cy)) =
      ((bx - ax) * (cy - ay) - (cx - ax) * (by - ay)) / &2`;;

let MOVE_INVARIANT = Miz3_inline.prove
 (`!p p'. move p p' ==> oriented_area p = oriented_area p'`,
  ("@binding:Tutorial/Inductive_definitions.ml:25:4:MOVE_INVARIANT:0", {miz|forall p p'. move p p' ==> oriented_area p = oriented_area p' by (REWRITE_TAC [FORALL_PAIR_THM; move; oriented_area] THEN CONV_TAC REAL_RING);
|miz}));;

let REACHABLE_INVARIANT = Miz3_inline.prove_block
 (`!p p'. reachable p p' ==> oriented_area p = oriented_area p'`,
  ("@binding:Tutorial/Inductive_definitions.ml:29:4:REACHABLE_INVARIANT:0", {miz|proof
  (forall p. oriented_area p = oriented_area p) /\
  (forall p q r.
       move p q /\ oriented_area q = oriented_area r
       ==> oriented_area p = oriented_area r) [sufficient] by MESON_TAC [MOVE_INVARIANT];
qed by MATCH_MP_TAC reachable_INDUCT, sufficient;
|miz}));;

let IMPOSSIBILITY_B = Miz3_inline.prove_block
 (`~(reachable ((&0,&0),(&3,&0),(&0,&3)) ((&1,&2),(&2,&5),(-- &2,&3)) \/
     reachable ((&0,&0),(&3,&0),(&0,&3)) ((&1,&2),(-- &2,&3),(&2,&5)) \/
     reachable ((&0,&0),(&3,&0),(&0,&3)) ((&2,&5),(&1,&2),(-- &2,&3)) \/
     reachable ((&0,&0),(&3,&0),(&0,&3)) ((&2,&5),(-- &2,&3),(&1,&2)) \/
     reachable ((&0,&0),(&3,&0),(&0,&3)) ((-- &2,&3),(&1,&2),(&2,&5)) \/
     reachable ((&0,&0),(&3,&0),(&0,&3)) ((-- &2,&3),(&2,&5),(&1,&2)))`,
  ("@binding:Tutorial/Inductive_definitions.ml:33:4:IMPOSSIBILITY_B:0", {miz|proof
  now [branch]
    assume reachable ((&0,&0),(&3,&0),&0,&3) ((&1,&2),(&2,&5),-- &2,&3) [hyp];
    thus false
    proof
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&1,&2),(&2,&5),-- &2,&3) [fact] by MATCH_MP REACHABLE_INVARIANT, hyp;
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&1,&2),(&2,&5),-- &2,&3)
      ==> false [sufficient] by (REWRITE_TAC [oriented_area] THEN REAL_ARITH_TAC), hyp;
    qed by MATCH_MP_TAC, sufficient, fact;
  end;
  now [branch2]
    assume reachable ((&0,&0),(&3,&0),&0,&3) ((&1,&2),(-- &2,&3),&2,&5) [hyp2];
    thus false
    proof
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&1,&2),(-- &2,&3),&2,&5) [fact2] by MATCH_MP REACHABLE_INVARIANT, hyp2;
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&1,&2),(-- &2,&3),&2,&5)
      ==> false [sufficient2] by (REWRITE_TAC [oriented_area] THEN REAL_ARITH_TAC), hyp2;
    qed by MATCH_MP_TAC, sufficient2, fact2;
  end;
  now [branch3]
    assume reachable ((&0,&0),(&3,&0),&0,&3) ((&2,&5),(&1,&2),-- &2,&3) [hyp3];
    thus false
    proof
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&2,&5),(&1,&2),-- &2,&3) [fact3] by MATCH_MP REACHABLE_INVARIANT, hyp3;
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&2,&5),(&1,&2),-- &2,&3)
      ==> false [sufficient3] by (REWRITE_TAC [oriented_area] THEN REAL_ARITH_TAC), hyp3;
    qed by MATCH_MP_TAC, sufficient3, fact3;
  end;
  now [branch4]
    assume reachable ((&0,&0),(&3,&0),&0,&3) ((&2,&5),(-- &2,&3),&1,&2) [hyp4];
    thus false
    proof
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&2,&5),(-- &2,&3),&1,&2) [fact4] by MATCH_MP REACHABLE_INVARIANT, hyp4;
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((&2,&5),(-- &2,&3),&1,&2)
      ==> false [sufficient4] by (REWRITE_TAC [oriented_area] THEN REAL_ARITH_TAC), hyp4;
    qed by MATCH_MP_TAC, sufficient4, fact4;
  end;
  now [branch5]
    assume reachable ((&0,&0),(&3,&0),&0,&3) ((-- &2,&3),(&1,&2),&2,&5) [hyp5];
    thus false
    proof
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((-- &2,&3),(&1,&2),&2,&5) [fact5] by MATCH_MP REACHABLE_INVARIANT, hyp5;
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((-- &2,&3),(&1,&2),&2,&5)
      ==> false [sufficient5] by (REWRITE_TAC [oriented_area] THEN REAL_ARITH_TAC), hyp5;
    qed by MATCH_MP_TAC, sufficient5, fact5;
  end;
  now [branch6]
    assume reachable ((&0,&0),(&3,&0),&0,&3) ((-- &2,&3),(&2,&5),&1,&2) [hyp6];
    thus false
    proof
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((-- &2,&3),(&2,&5),&1,&2) [fact6] by MATCH_MP REACHABLE_INVARIANT, hyp6;
      oriented_area ((&0,&0),(&3,&0),&0,&3) =
      oriented_area ((-- &2,&3),(&2,&5),&1,&2)
      ==> false [sufficient6] by (REWRITE_TAC [oriented_area] THEN REAL_ARITH_TAC), hyp6;
    qed by MATCH_MP_TAC, sufficient6, fact6;
  end;
qed by STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Verification of a simple concurrent program.                              *)
(* ------------------------------------------------------------------------- *)

let init = new_definition
 `init (x,y,pc1,pc2,sem) <=>
        pc1 = 10 /\ pc2 = 10 /\ x = 0 /\ y = 0 /\ sem = 1`;;

let trans = new_definition
 `trans (x,y,pc1,pc2,sem) (x',y',pc1',pc2',sem') <=>
        pc1 = 10 /\ sem > 0 /\ pc1' = 20 /\ sem' = sem - 1 /\
                   (x',y',pc2') = (x,y,pc2) \/
        pc2 = 10 /\ sem > 0 /\ pc2' = 20 /\ sem' = sem - 1 /\
                   (x',y',pc1') = (x,y,pc1) \/
        pc1 = 20 /\ pc1' = 30 /\ x' = x + 1 /\
                   (y',pc2',sem') = (y,pc2,sem) \/
        pc2 = 20 /\ pc2' = 30 /\ y' = y + 1 /\ x' = x /\
                   pc1' = pc1 /\ sem' = sem \/
        pc1 = 30 /\ pc1' = 10 /\ sem' = sem + 1 /\
                   (x',y',pc2') = (x,y,pc2) \/
        pc2 = 30 /\ pc2' = 10 /\ sem' = sem + 1 /\
                   (x',y',pc1') = (x,y,pc1)`;;

let mutex = new_definition
 `mutex (x,y,pc1,pc2,sem) <=> pc1 = 10 \/ pc2 = 10`;;

let indinv = new_definition
 `indinv (x:num,y:num,pc1,pc2,sem) <=>
        sem + (if pc1 = 10 then 0 else 1) + (if pc2 = 10 then 0 else 1) = 1`;;

needs "Library/rstc.ml";;

let INDUCTIVE_INVARIANT = Miz3_inline.prove
 (`!init invariant transition P.
        (!s. init s ==> invariant s) /\
        (!s s'. invariant s /\ transition s s' ==> invariant s') /\
        (!s. invariant s ==> P s)
        ==> !s s':A. init s /\ RTC transition s s' ==> P s'`,
  ("@binding:Tutorial/Inductive_definitions.ml:75:4:INDUCTIVE_INVARIANT:0", {miz|!(init':A->bool) (invariant:A->bool) (transition:A->A->bool) (P:A->bool).
    (!(s:A). (init':A->bool) (s:A) ==> (invariant:A->bool) (s:A)) /\
    (!(s:A) (s':A).
         (invariant:A->bool) (s:A) /\
         (transition:A->A->bool) (s:A) (s':A)
         ==> (invariant:A->bool) (s':A)) /\
    (!(s:A). (invariant:A->bool) (s:A) ==> (P:A->bool) (s:A))
    ==> (!(s:A) (s':A).
             (init':A->bool) (s:A) /\
             (RTC:(A->A->bool)->A->A->bool) (transition:A->A->bool)
             (s:A)
             (s':A)
             ==> (P:A->bool) (s':A)) [1]
proof
  !(invariant:A->bool) (init':A->bool) (P:A->bool) (transition:A->A->bool).
      (!(s:A). (init':A->bool) (s:A) ==> (invariant:A->bool) (s:A)) /\
      (!(s:A) (s':A).
           (invariant:A->bool) (s:A) /\
           (transition:A->A->bool) (s:A) (s':A)
           ==> (invariant:A->bool) (s':A)) /\
      (!(s:A). (invariant:A->bool) (s:A) ==> (P:A->bool) (s:A))
      ==> (!(s:A) (s':A).
               (init':A->bool) (s:A) /\
               (RTC:(A->A->bool)->A->A->bool) (transition:A->A->bool)
               (s:A)
               (s':A)
               ==> (P:A->bool) (s':A)) [2]
  proof
    let invariant init' P be A->bool;
    let transition be A->A->bool;
    ((!(x:A) (y:A).
      (transition:A->A->bool) (x:A) (y:A)
      ==> (\(s:A) (s':A).
               (invariant:A->bool) (s:A) ==> (invariant:A->bool) (s':A))
          (x:A)
          (y:A)) /\
    (!(x:A).
      (\(s:A) (s':A).
           (invariant:A->bool) (s:A) ==> (invariant:A->bool) (s':A))
      (x:A)
      (x:A)) /\
    (!(x:A) (y:A) (z:A).
      (\(s:A) (s':A).
           (invariant:A->bool) (s:A) ==> (invariant:A->bool) (s':A))
      (x:A)
      (y:A) /\
      (\(s:A) (s':A).
           (invariant:A->bool) (s:A) ==> (invariant:A->bool) (s':A))
      (y:A)
      (z:A)
      ==> (\(s:A) (s':A).
               (invariant:A->bool) (s:A) ==> (invariant:A->bool) (s':A))
          (x:A)
          (z:A))
    ==> (!(x:A) (y:A).
          (RTC:(A->A->bool)->A->A->bool) (transition:A->A->bool) (x:A)
          (y:A)
          ==> (\(s:A) (s':A).
                   (invariant:A->bool) (s:A)
                   ==> (invariant:A->bool) (s':A))
              (x:A)
              (y:A)))
    ==> (!(s:A). (init':A->bool) (s:A) ==> (invariant:A->bool) (s:A)) /\
    (!(s:A) (s':A).
         (invariant:A->bool) (s:A) /\
         (transition:A->A->bool) (s:A) (s':A)
         ==> (invariant:A->bool) (s':A)) /\
    (!(s:A). (invariant:A->bool) (s:A) ==> (P:A->bool) (s:A))
    ==> (!(s:A) (s':A).
         (init':A->bool) (s:A) /\
         (RTC:(A->A->bool)->A->A->bool) (transition:A->A->bool) (s:A)
         (s':A)
         ==> (P:A->bool) (s':A)) [3]
      by MIZ3_HOL_RAW (fun () -> (fun _ -> (MESON_TAC [])));
  qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPECL
     [parse_term "transition:A->A->bool";
     parse_term "\\s s':A. invariant s ==> invariant s'"] RTC_INDUCT)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MUTEX = Miz3_inline.prove
 (`!s s'. init s /\ RTC trans s s' ==> mutex s'`,
  ("@binding:Tutorial/Inductive_definitions.ml:86:4:MUTEX:0", {miz|!(s:num#num#num#num#num) (s':num#num#num#num#num).
    (init:num#num#num#num#num->bool) (s:num#num#num#num#num) /\
    (RTC:(num#num#num#num#num->num#num#num#num#num->bool)->num#num#num#num#num->num#num#num#num#num->bool)
    (trans:num#num#num#num#num->num#num#num#num#num->bool)
    (s:num#num#num#num#num)
    (s':num#num#num#num#num)
    ==> (mutex:num#num#num#num#num->bool) (s':num#num#num#num#num) [1]
proof
  (!(p1:num) (p1':num) (p1'':num) (p1''':num) (p2:num).
       (p1'':num) = 10 /\
       (p1''':num) = 10 /\
       (p1:num) = 0 /\
       (p1':num) = 0 /\
       (p2:num) = 1
       ==> (p2:num) +
           (if (p1'':num) = 10 then 0 else 1) +
           (if (p1''':num) = 10 then 0 else 1) =
           1) /\
  (!(p1:num) (p1':num) (p1'':num) (p1''':num) (p2:num) (p1'''':num) (p1''''':num) 
       (p1'''''':num) (p1''''''':num) (p2':num).
       (p2:num) +
       (if (p1'':num) = 10 then 0 else 1) +
       (if (p1''':num) = 10 then 0 else 1) =
       1 /\
       ((p1'':num) = 10 /\
        (p2:num) > 0 /\
        (p1'''''':num) = 20 /\
        (p2':num) = (p2:num) - 1 /\
        (p1'''':num) = (p1:num) /\
        (p1''''':num) = (p1':num) /\
        (p1''''''':num) = (p1''':num) \/
        (p1''':num) = 10 /\
        (p2:num) > 0 /\
        (p1''''''':num) = 20 /\
        (p2':num) = (p2:num) - 1 /\
        (p1'''':num) = (p1:num) /\
        (p1''''':num) = (p1':num) /\
        (p1'''''':num) = (p1'':num) \/
        (p1'':num) = 20 /\
        (p1'''''':num) = 30 /\
        (p1'''':num) = (p1:num) + 1 /\
        (p1''''':num) = (p1':num) /\
        (p1''''''':num) = (p1''':num) /\
        (p2':num) = (p2:num) \/
        (p1''':num) = 20 /\
        (p1''''''':num) = 30 /\
        (p1''''':num) = (p1':num) + 1 /\
        (p1'''':num) = (p1:num) /\
        (p1'''''':num) = (p1'':num) /\
        (p2':num) = (p2:num) \/
        (p1'':num) = 30 /\
        (p1'''''':num) = 10 /\
        (p2':num) = (p2:num) + 1 /\
        (p1'''':num) = (p1:num) /\
        (p1''''':num) = (p1':num) /\
        (p1''''''':num) = (p1''':num) \/
        (p1''':num) = 30 /\
        (p1''''''':num) = 10 /\
        (p2':num) = (p2:num) + 1 /\
        (p1'''':num) = (p1:num) /\
        (p1''''':num) = (p1':num) /\
        (p1'''''':num) = (p1'':num))
       ==> (p2':num) +
           (if (p1'''''':num) = 10 then 0 else 1) +
           (if (p1''''''':num) = 10 then 0 else 1) =
           1) /\
  (!(p1'':num) (p1''':num) (p2:num).
       (p2:num) +
       (if (p1'':num) = 10 then 0 else 1) +
       (if (p1''':num) = 10 then 0 else 1) =
       1
       ==> (p1'':num) = 10 \/ (p1''':num) = 10) [2] by ARITH_TAC;
  (!(s:num#num#num#num#num).
       (init:num#num#num#num#num->bool) (s:num#num#num#num#num)
       ==> (indinv:num#num#num#num#num->bool) (s:num#num#num#num#num)) /\
  (!(s:num#num#num#num#num) (s':num#num#num#num#num).
       (indinv:num#num#num#num#num->bool) (s:num#num#num#num#num) /\
       (trans:num#num#num#num#num->num#num#num#num#num->bool)
       (s:num#num#num#num#num)
       (s':num#num#num#num#num)
       ==> (indinv:num#num#num#num#num->bool) (s':num#num#num#num#num)) /\
  (!(s:num#num#num#num#num).
       (indinv:num#num#num#num#num->bool) (s:num#num#num#num#num)
       ==> (mutex:num#num#num#num#num->bool) (s:num#num#num#num#num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [init; trans; indinv; mutex; FORALL_PAIR_THM; PAIR_EQ]),2;
  ?(invariant:num#num#num#num#num->bool).
      (!(s:num#num#num#num#num).
           (init:num#num#num#num#num->bool) (s:num#num#num#num#num)
           ==> (invariant:num#num#num#num#num->bool)
               (s:num#num#num#num#num)) /\
      (!(s:num#num#num#num#num) (s':num#num#num#num#num).
           (invariant:num#num#num#num#num->bool)
           (s:num#num#num#num#num) /\
           (trans:num#num#num#num#num->num#num#num#num#num->bool)
           (s:num#num#num#num#num)
           (s':num#num#num#num#num)
           ==> (invariant:num#num#num#num#num->bool)
               (s':num#num#num#num#num)) /\
      (!(s:num#num#num#num#num).
           (invariant:num#num#num#num#num->bool)
           (s:num#num#num#num#num)
           ==> (mutex:num#num#num#num#num->bool)
               (s:num#num#num#num#num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "indinv")),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INDUCTIVE_INVARIANT),4;
|miz}));;

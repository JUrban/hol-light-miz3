(*---------------------------------------------------------------------------*)
(*
   File:         mk_comp_unity.ml

   Description:  This file proves the unity compositionality theorems and
                 corrollaries valid.

   Author:       (c) Copyright 1989-2008 by Flemming Andersen
   Date:         December 1, 1989
   Last Update:  December 30, 2007
*)
(*---------------------------------------------------------------------------*)

(*---------------------------------------------------------------------------*)
(*
  Theorems
*)
(*---------------------------------------------------------------------------*)

(*
   Prove:
   !p q FPr GPr.
      (p UNLESS q) (APPEND FPr GPr) ==> (p UNLESS q) FPr /\ (p UNLESS q) GPr
*)
let COMP_UNLESS_thm1_lemma_1 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q FPr GPr.
      (p UNLESS q) (APPEND FPr GPr) ==> (p UNLESS q) FPr /\ (p UNLESS q) GPr`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:25:4:COMP_UNLESS_thm1_lemma_1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         ((((/\) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))))))))) [1]
proof
  (((!) :(('a->'a)list->bool)->bool)
   (\(FPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))
           ((((/\) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))))))))) [2]
  proof
    let FPr GPr be ('a->'a)list;
    let p q be 'a->bool;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (NIL :('a->'a)list)) (GPr :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))) [3]
      by REWRITE_TAC [UNLESS; APPEND];
    (((!) :(('a->'a)->bool)->bool)
     (\(h :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(t :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (t :('a->'a)list)) (GPr :('a->'a)list))))
             ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))))
         (((!) :(('a->'a)list->bool)->bool)
          (\(GPr :('a->'a)list).
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (h :'a->'a)) (t :('a->'a)list))) (GPr :('a->'a)list))))
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))))))))) [4]
    proof
      let h be 'a->'a;
      let t be ('a->'a)list;
      assume (((!) :(('a->'a)list->bool)->bool)
              (\(GPr :('a->'a)list).
               ((((==>) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (t :('a->'a)list)) (GPr :('a->'a)list))))
                ((((/\) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))) [5];
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list))))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))))) [6]
      proof
        let GPr be ('a->'a)list;
        let s be 'a;
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (t :('a->'a)list)) (GPr :('a->'a)list))) [7];
        assume (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))) [8];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,8,7;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list)) (GPr :('a->'a)list))))
         ((((==>) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))) [9]
      proof
        let GPr be ('a->'a)list;
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (t :('a->'a)list)) (GPr :('a->'a)list))) [10];
        assume (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))) [11];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (RES_TAC),5,11,10;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list)) (GPr :('a->'a)list))))
         ((((==>) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))) [12]
      proof
        let GPr be ('a->'a)list;
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (t :('a->'a)list)) (GPr :('a->'a)list))) [13];
        assume (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))) [14];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (RES_TAC),5,14,13;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list)))))
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))) [15]
        by MIZ3_HOL_BRANCHES [""] 3 (REPEAT STRIP_TAC),5,6,9,12;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list)))))
         ((((/\) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
             (t :('a->'a)list))))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNLESS]),5,15;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [APPEND]),5,16;
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         ((((/\) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))))) [17]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (FPr :('a->'a)list)) (GPr :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))) [18]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "FPr:('a->'a)list"), (parse_term "FPr:('a->'a)list"))),17;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "GPr:('a->'a)list"), (parse_term "GPr:('a->'a)list"))),18;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

(*
   Prove:
     !p q FPr GPr.
     (p UNLESS q) FPr /\ (p UNLESS q) GPr ==> (p UNLESS q) (APPEND FPr GPr)
*)
let COMP_UNLESS_thm1_lemma_2 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q FPr GPr.
     (p UNLESS q) FPr /\ (p UNLESS q) GPr ==> (p UNLESS q) (APPEND FPr GPr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:51:4:COMP_UNLESS_thm1_lemma_2:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))))) [1]
proof
  let p q be 'a->bool;
  let FPr GPr be ('a->'a)list;
  (((!) :(('a->'a)list->bool)->bool)
   (\(GPr :('a->'a)list).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool))
      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
        (NIL :('a->'a)list)) (GPr :('a->'a)list)))))) [2]
    by REWRITE_TAC [UNLESS; APPEND];
  (((!) :(('a->'a)->bool)->bool)
   (\(h :'a->'a).
    (((!) :(('a->'a)list->bool)->bool)
     (\(t :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list)))))))
       (((!) :(('a->'a)list->bool)->bool)
        (\(GPr :('a->'a)list).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (h :'a->'a)) (t :('a->'a)list))) (GPr :('a->'a)list))))))))))) [3]
  proof
    let h be 'a->'a;
    let t be ('a->'a)list;
    assume (((!) :(('a->'a)list->bool)->bool)
            (\(GPr :('a->'a)list).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (t :('a->'a)list)) (GPr :('a->'a)list)))))) [4];
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a))))))))) [5]
    proof
      let GPr be ('a->'a)list;
      let s be 'a;
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [6];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [7];
      assume (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,8,7,6;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
       ((((==>) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (t :('a->'a)list)) (GPr :('a->'a)list)))))))) [9]
    proof
      let GPr be ('a->'a)list;
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [10];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [11];
      assume (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))) [12];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (RES_TAC),4,12,11,10;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (t :('a->'a)list)) (GPr :('a->'a)list))))))) [13]
      by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),4,5,9;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (t :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (t :('a->'a)list)) (GPr :('a->'a)list))))))) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNLESS]),4,13;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [APPEND]),4,14;
  (((!) :(('a->'a)list->bool)->bool)
   (\(FPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))) [15]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  (((!) :(('a->'a)list->bool)->bool)
   (\(GPr :('a->'a)list).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool))
      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
        (FPr :('a->'a)list)) (GPr :('a->'a)list)))))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "FPr:('a->'a)list"), (parse_term "FPr:('a->'a)list"))),15;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "GPr:('a->'a)list"), (parse_term "GPr:('a->'a)list"))),16;
|miz})));;


(*
   Prove:
     !p q FPr GPr.
      (p UNLESS q) (APPEND FPr GPr) = (p UNLESS q) FPr /\ (p UNLESS q) GPr
*)
let COMP_UNLESS_thm1 = prove_thm
  ("COMP_UNLESS_thm1",
   (`!(p:'a->bool) q FPr GPr.
      (p UNLESS q) (APPEND FPr GPr) <=> (p UNLESS q) FPr /\ (p UNLESS q) GPr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:77:4:COMP_UNLESS_thm1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((=) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         ((((/\) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))))))))) [1]
proof
  (((!) :(('a->'a)list->bool)->bool)
   (\(FPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          ((((=) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))
           ((((/\) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))))))))) [2]
  proof
    let FPr GPr be ('a->'a)list;
    let p q be 'a->bool;
  qed by STRIP_ASSUME_TAC
  (IMP_ANTISYM_RULE (SPEC_ALL COMP_UNLESS_thm1_lemma_1)
     (SPEC_ALL COMP_UNLESS_thm1_lemma_2));
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;


(*
   Prove:
   !p q FPr GPr.
    (p ENSURES q) (APPEND FPr GPr) ==> (p ENSURES q) FPr /\ (p UNLESS q) GPr \/
                                       (p ENSURES q) GPr /\ (p UNLESS q) FPr
*)
let COMP_ENSURES_thm1_lemma_1 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q FPr GPr.
    (p ENSURES q) (APPEND FPr GPr) ==> (p ENSURES q) FPr /\ (p UNLESS q) GPr \/
                                       (p ENSURES q) GPr /\ (p UNLESS q) FPr`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:93:4:COMP_ENSURES_thm1_lemma_1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
          ((((/\) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))))))))))) [1]
proof
  (((!) :(('a->'a)list->bool)->bool)
   (\(GPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          ((((==>) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))
           ((((\/) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
            ((((/\) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))))))))))) [2]
  proof
    let GPr FPr be ('a->'a)list;
    let p q be 'a->bool;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (NIL :('a->'a)list)) (GPr :('a->'a)list))))
       ((((\/) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
        ((((/\) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list))))))) [3]
      by REWRITE_TAC [ENSURES; EXIST_TRANSITION; UNLESS; APPEND];
    (((!) :(('a->'a)->bool)->bool)
     (\(h :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(t :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (t :('a->'a)list)) (GPr :('a->'a)list))))
             ((((\/) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
              ((((/\) :bool->bool->bool)
                (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))))))
         (((!) :(('a->'a)list->bool)->bool)
          (\(GPr :('a->'a)list).
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (h :'a->'a)) (t :('a->'a)list))) (GPr :('a->'a)list))))
            ((((\/) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (h :'a->'a)) (t :('a->'a)list))))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
             ((((/\) :bool->bool->bool)
               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list))))))))))))) [4]
    proof
      let h be 'a->'a;
      let t be ('a->'a)list;
      assume (((!) :(('a->'a)list->bool)->bool)
              (\(GPr :('a->'a)list).
               ((((==>) :bool->bool->bool)
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (t :('a->'a)list)) (GPr :('a->'a)list))))
                ((((\/) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (GPr :('a->'a)list))))
                 ((((/\) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (GPr :('a->'a)list)))
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))))) [5];
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (h :'a->'a)) (t :('a->'a)list))) (GPr :('a->'a)list))))
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
          ((((/\) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
             (t :('a->'a)list)))))))) [6]
      proof
        let GPr be ('a->'a)list;
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         ((((==>) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list))))
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
           ((((\/) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                      (s :'a)))))
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
                ((((\/) :bool->bool->bool)
                  (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((p :'a->bool) (s :'a)))
                       (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                     ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
             ((((/\) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))))) [7]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [8];
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (t :('a->'a)list)) (GPr :('a->'a)list))) [9];
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                    (s :'a)))) [10];
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [GEN_ALL (SYM (SPEC_ALL COMP_UNLESS_thm1))]),5,10,9,8;
          ((((\/) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
           ((((/\) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ1_TAC),5,10,9,8,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,10,9,8,12;
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list)) (GPr :('a->'a)list))))
         ((((==>) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list))))
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
           ((((\/) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                      (s :'a)))))
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
                ((((\/) :bool->bool->bool)
                  (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((p :'a->bool) (s :'a)))
                       (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                     ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
             ((((/\) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))))) [13]
        proof
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (t :('a->'a)list)) (GPr :('a->'a)list))) [14];
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (t :('a->'a)list)) (GPr :('a->'a)list))) [15];
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                    (s :'a)))) [16];
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (t :('a->'a)list)) (GPr :('a->'a)list))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))
           ((((\/) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                ((((\/) :bool->bool->bool)
                  (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((p :'a->bool) (s :'a)))
                       (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                     ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [17]
          proof
            assume ((((/\) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                        (t :('a->'a)list)) (GPr :('a->'a)list))))
                    (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                       (t :('a->'a)list)) (GPr :('a->'a)list)))) [18];
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (t :('a->'a)list)) (GPr :('a->'a)list))))
             ((((\/) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  ((((\/) :bool->bool->bool)
                    (((!) :('a->bool)->bool)
                     (\(s :'a).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((p :'a->bool) (s :'a)))
                         (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                       ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                   (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [19]
            proof
              assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                        (t :('a->'a)list)) (GPr :('a->'a)list))) [20];
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
               ((((==>) :bool->bool->bool)
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                ((((\/) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p :'a->bool)) (q :'a->bool))
                       (t :('a->'a)list)))
                     ((((\/) :bool->bool->bool)
                       (((!) :('a->bool)->bool)
                        (\(s :'a).
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((p :'a->bool) (s :'a)))
                            (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                          ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                      (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p :'a->bool)) (q :'a->bool))
                       (t :('a->'a)list)))))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (GPr :('a->'a)list))))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list)))
                    (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (GPr :('a->'a)list))))
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))) [21]
              proof
                assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (GPr :('a->'a)list)) [22];
                assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (t :('a->'a)list)) [23];
                ((((==>) :bool->bool->bool)
                  (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                 ((((==>) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  ((((\/) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p :'a->bool)) (q :'a->bool))
                         (t :('a->'a)list)))
                       ((((\/) :bool->bool->bool)
                         (((!) :('a->bool)->bool)
                          (\(s :'a).
                           ((((==>) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((p :'a->bool) (s :'a)))
                              (((~) :bool->bool)
                               ((q :'a->bool) (s :'a)))))
                            ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p :'a->bool)) (q :'a->bool))
                         (t :('a->'a)list)))))
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list))))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (GPr :('a->'a)list)))
                      (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p :'a->bool)) (q :'a->bool))
                       (GPr :('a->'a)list))))
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))) [24]
                proof
                  assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (p :'a->bool)) (q :'a->bool))
                          (t :('a->'a)list)) [25];
                  assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                         (t :('a->'a)list)) [26];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,16,15,14,20,22,26,25;
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                   (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
                 ((((\/) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (t :('a->'a)list)))
                      ((((\/) :bool->bool->bool)
                        (((!) :('a->bool)->bool)
                         (\(s :'a).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((p :'a->bool) (s :'a)))
                             (((~) :bool->bool)
                              ((q :'a->bool) (s :'a)))))
                           ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (t :('a->'a)list)))))
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (GPr :('a->'a)list))))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p :'a->bool)) (q :'a->bool))
                       (GPr :('a->'a)list)))
                     (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list))))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,16,15,14,20,22,24;
                ((((==>) :bool->bool->bool)
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                 ((((\/) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (t :('a->'a)list)))
                      ((((\/) :bool->bool->bool)
                        (((!) :('a->bool)->bool)
                         (\(s :'a).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((p :'a->bool) (s :'a)))
                             (((~) :bool->bool)
                              ((q :'a->bool) (s :'a)))))
                           ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (t :('a->'a)list)))))
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (GPr :('a->'a)list))))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p :'a->bool)) (q :'a->bool))
                       (GPr :('a->'a)list)))
                     (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list))))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ENSURES]),5,16,15,14,20,22,27;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "((p:'a->bool) ENSURES q) t")),5,16,15,14,20,23,22,28;
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
               ((((==>) :bool->bool->bool)
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
                ((((\/) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p :'a->bool)) (q :'a->bool))
                       (t :('a->'a)list)))
                     ((((\/) :bool->bool->bool)
                       (((!) :('a->bool)->bool)
                        (\(s :'a).
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((p :'a->bool) (s :'a)))
                            (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                          ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                      (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p :'a->bool)) (q :'a->bool))
                       (t :('a->'a)list)))))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (GPr :('a->'a)list))))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list)))
                    (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (GPr :('a->'a)list))))
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))) [29]
              proof
                assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (t :('a->'a)list)) [30];
                assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (GPr :('a->'a)list)) [31];
                ((((==>) :bool->bool->bool)
                  (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
                 ((((==>) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (GPr :('a->'a)list)))
                  ((((\/) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p :'a->bool)) (q :'a->bool))
                         (t :('a->'a)list)))
                       ((((\/) :bool->bool->bool)
                         (((!) :('a->bool)->bool)
                          (\(s :'a).
                           ((((==>) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((p :'a->bool) (s :'a)))
                              (((~) :bool->bool)
                               ((q :'a->bool) (s :'a)))))
                            ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p :'a->bool)) (q :'a->bool))
                         (t :('a->'a)list)))))
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list))))
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (GPr :('a->'a)list)))
                      (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p :'a->bool)) (q :'a->bool))
                       (GPr :('a->'a)list))))
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))) [32]
                proof
                  assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (p :'a->bool)) (q :'a->bool))
                          (GPr :('a->'a)list)) [33];
                  assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                         (GPr :('a->'a)list)) [34];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,16,15,14,20,30,34,33;
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (GPr :('a->'a)list)))
                   (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (GPr :('a->'a)list))))
                 ((((\/) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (t :('a->'a)list)))
                      ((((\/) :bool->bool->bool)
                        (((!) :('a->bool)->bool)
                         (\(s :'a).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((p :'a->bool) (s :'a)))
                             (((~) :bool->bool)
                              ((q :'a->bool) (s :'a)))))
                           ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (t :('a->'a)list)))))
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (GPr :('a->'a)list))))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p :'a->bool)) (q :'a->bool))
                       (GPr :('a->'a)list)))
                     (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list))))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,16,15,14,20,30,32;
                ((((==>) :bool->bool->bool)
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
                 ((((\/) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (t :('a->'a)list)))
                      ((((\/) :bool->bool->bool)
                        (((!) :('a->bool)->bool)
                         (\(s :'a).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((p :'a->bool) (s :'a)))
                             (((~) :bool->bool)
                              ((q :'a->bool) (s :'a)))))
                           ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (t :('a->'a)list)))))
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (GPr :('a->'a)list))))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p :'a->bool)) (q :'a->bool))
                       (GPr :('a->'a)list)))
                     (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list))))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ENSURES]),5,16,15,14,20,30,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "((p:'a->bool) ENSURES q) GPr")),5,16,15,14,20,31,30,36;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (RES_TAC),5,16,15,14,20,21,29;
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (t :('a->'a)list)) (GPr :('a->'a)list))))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (t :('a->'a)list)) (GPr :('a->'a)list)))))
             ((((\/) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  ((((\/) :bool->bool->bool)
                    (((!) :('a->bool)->bool)
                     (\(s :'a).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((p :'a->bool) (s :'a)))
                         (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                       ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                   (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [37] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [SPECL
     [parse_term "q:'a->bool";
     parse_term "p:'a->bool";
     parse_term "APPEND (t:('a->'a)list) GPr"]
     (GEN_ALL (SYM (SPEC_ALL ENSURES)))]),5,16,15,14,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "((p:'a->bool) UNLESS  q)(APPEND t GPr) /\\\n                       (p EXIST_TRANSITION q)(APPEND t GPr)")),5,16,15,14,18,37;
          ((((\/) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
               ((((\/) :bool->bool->bool)
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((p :'a->bool) (s :'a)))
                      (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                    ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
           ((((/\) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))) [38] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) UNLESS q)(APPEND t GPr)";
        parse_term "((p:'a->bool) EXIST_TRANSITION q)(APPEND t GPr)"]
        AND_INTRO_THM))),5,16,15,14,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,16,15,14,38;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list))))))
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                    (s :'a)))))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
              ((((\/) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                     (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                   ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
           ((((/\) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))) [39]
          by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),5,7,13;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ENSURES; EXIST_TRANSITION; UNLESS; APPEND]),5,39;
    qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),5,6;
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
          ((((/\) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))))))) [40]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (FPr :('a->'a)list)) (GPr :('a->'a)list))))
       ((((\/) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
        ((((/\) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))))) [41]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "FPr:('a->'a)list"), (parse_term "FPr:('a->'a)list"))),40;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "GPr:('a->'a)list"), (parse_term "GPr:('a->'a)list"))),41;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

(*
   Prove:
    !p q FPr GPr.
    (p ENSURES q) FPr /\ (p UNLESS q) GPr \/
    (p ENSURES q) GPr /\ (p UNLESS q) FPr ==> (p ENSURES q) (APPEND FPr GPr)
*)
let COMP_ENSURES_thm1_lemma_2 = TAC_PROOF
  (([],
    `!(p:'a->bool) q FPr GPr.
    ((p ENSURES q) FPr /\ (p UNLESS q) GPr \/
     (p ENSURES q) GPr /\ (p UNLESS q) FPr)
           ==> (p ENSURES q) (APPEND FPr GPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:143:4:COMP_ENSURES_thm1_lemma_2:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
           ((((/\) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
           ((((/\) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))) [2]
  proof
    let q be 'a->bool;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
         ((((/\) :bool->bool->bool)
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))))
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (NIL :('a->'a)list)) (GPr :('a->'a)list)))))) [3]
      by REWRITE_TAC [ENSURES; EXIST_TRANSITION; UNLESS; APPEND];
    (((!) :(('a->'a)->bool)->bool)
     (\(h :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(t :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
               ((((/\) :bool->bool->bool)
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))
         (((!) :(('a->'a)list->bool)->bool)
          (\(GPr :('a->'a)list).
           ((((==>) :bool->bool->bool)
             ((((\/) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (h :'a->'a)) (t :('a->'a)list))))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
              ((((/\) :bool->bool->bool)
                (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (h :'a->'a)) (t :('a->'a)list))))))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list))) (GPr :('a->'a)list))))))))))) [4]
    proof
      let h be 'a->'a;
      let t be ('a->'a)list;
      assume (((!) :(('a->'a)list->bool)->bool)
              (\(GPr :('a->'a)list).
               ((((==>) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (t :('a->'a)list)))
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (GPr :('a->'a)list))))
                  ((((/\) :bool->bool->bool)
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (GPr :('a->'a)list)))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
                (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (t :('a->'a)list)) (GPr :('a->'a)list)))))) [5];
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             ((((==>) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))))
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))))))) [6]
      proof
        let GPr be ('a->'a)list;
        let s be 'a;
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [7];
        assume !(s:'a).
                   (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                   ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [8];
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [9];
        assume (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))) [10];
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (t :('a->'a)list)))))
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a))))) [11]
        proof
          assume (((!) :(('a->'a)list->bool)->bool)
                  (\(GPr :('a->'a)list).
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list)))
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                       (t :('a->'a)list)) (GPr :('a->'a)list)))))) [12];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (t :('a->'a)list)))) [13];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (GPr :('a->'a)list)))) [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COMP_UNLESS_thm1; ENSURES; EXIST_TRANSITION; UNLESS; APPEND]),5,10,9,8,7,14,13,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),5,10,9,8,7,11;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list))))))))) [15]
      proof
        let GPr be ('a->'a)list;
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [16];
        assume !(s:'a).
                   (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                   ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [17];
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [18];
        assume (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))) [19];
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (t :('a->'a)list)))))
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list)))))) [20]
        proof
          assume (((!) :(('a->'a)list->bool)->bool)
                  (\(GPr :('a->'a)list).
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list)))
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                       (t :('a->'a)list)) (GPr :('a->'a)list)))))) [21];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (t :('a->'a)list)))) [22];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (GPr :('a->'a)list)))) [23];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COMP_UNLESS_thm1; ENSURES; EXIST_TRANSITION; UNLESS; APPEND]),5,19,18,17,16,23,22,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),5,19,18,17,16,20;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                 ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))))) [24]
      proof
        let GPr be ('a->'a)list;
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [25];
        assume !(s:'a).
                   (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                   ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [26];
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [27];
        assume (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))) [28];
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (t :('a->'a)list)))))
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list))))))) [29]
        proof
          assume (((!) :(('a->'a)list->bool)->bool)
                  (\(GPr :('a->'a)list).
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list)))
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                       (t :('a->'a)list)) (GPr :('a->'a)list)))))) [30];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (t :('a->'a)list)))) [31];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (GPr :('a->'a)list)))) [32];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COMP_UNLESS_thm1; ENSURES; EXIST_TRANSITION; UNLESS; APPEND]),5,28,27,26,25,32,31,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),5,28,27,26,25,29;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             ((((==>) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))))
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))))))) [33]
      proof
        let GPr be ('a->'a)list;
        let s be 'a;
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [34];
        assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [35];
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [36];
        assume (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))) [37];
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (t :('a->'a)list)))))
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a))))) [38]
        proof
          assume (((!) :(('a->'a)list->bool)->bool)
                  (\(GPr :('a->'a)list).
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list)))
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                       (t :('a->'a)list)) (GPr :('a->'a)list)))))) [39];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (t :('a->'a)list)))) [40];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (GPr :('a->'a)list)))) [41];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COMP_UNLESS_thm1; ENSURES; EXIST_TRANSITION; UNLESS; APPEND]),5,37,36,35,34,41,40,39;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),5,37,36,35,34,38;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list))))))))) [42]
      proof
        let GPr be ('a->'a)list;
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [43];
        assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [44];
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [45];
        assume (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))) [46];
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (t :('a->'a)list)))))
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list)))))) [47]
        proof
          assume (((!) :(('a->'a)list->bool)->bool)
                  (\(GPr :('a->'a)list).
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list)))
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                       (t :('a->'a)list)) (GPr :('a->'a)list)))))) [48];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (t :('a->'a)list)))) [49];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (GPr :('a->'a)list)))) [50];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COMP_UNLESS_thm1; ENSURES; EXIST_TRANSITION; UNLESS; APPEND]),5,46,45,44,43,50,49,48;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),5,46,45,44,43,47;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                 ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))))) [51]
      proof
        let GPr be ('a->'a)list;
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [52];
        assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [53];
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [54];
        assume (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))) [55];
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (t :('a->'a)list)))))
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list))))))) [56]
        proof
          assume (((!) :(('a->'a)list->bool)->bool)
                  (\(GPr :('a->'a)list).
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list)))
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                       (t :('a->'a)list)) (GPr :('a->'a)list)))))) [57];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (t :('a->'a)list)))) [58];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (GPr :('a->'a)list)))) [59];
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list)))) [60]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC
  [ONCE_REWRITE_RULE [EXIST_TRANSITION_thm12]
     (UNDISCH_ALL
        (SPECL
           [parse_term "p:'a->bool";
           parse_term "q:'a->bool";
           parse_term "t:('a->'a)list";
           parse_term "GPr:('a->'a)list"] EXIST_TRANSITION_thm8))]),5,55,54,53,52,59,58,57;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COMP_UNLESS_thm1; ENSURES; EXIST_TRANSITION; UNLESS; APPEND]),5,55,54,53,52,59,58,57,60;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),5,55,54,53,52,56;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))))))) [61]
      proof
        let GPr be ('a->'a)list;
        let s be 'a;
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [62];
        assume (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))) [63];
        assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [64];
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [65];
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list)))))
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (t :('a->'a)list)))))
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a))))) [66]
        proof
          assume (((!) :(('a->'a)list->bool)->bool)
                  (\(GPr :('a->'a)list).
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list)))
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                       (t :('a->'a)list)) (GPr :('a->'a)list)))))) [67];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (GPr :('a->'a)list)))) [68];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (t :('a->'a)list)))) [69];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COMP_UNLESS_thm1; ENSURES; EXIST_TRANSITION; UNLESS; APPEND]),5,65,64,63,62,69,68,67;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),5,65,64,63,62,66;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list))))))))) [70]
      proof
        let GPr be ('a->'a)list;
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [71];
        assume (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))) [72];
        assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [73];
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [74];
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list)))))
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (t :('a->'a)list)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list)))))) [75]
        proof
          assume (((!) :(('a->'a)list->bool)->bool)
                  (\(GPr :('a->'a)list).
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list)))
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                       (t :('a->'a)list)) (GPr :('a->'a)list)))))) [76];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (GPr :('a->'a)list)))) [77];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (t :('a->'a)list)))) [78];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COMP_UNLESS_thm1; ENSURES; EXIST_TRANSITION; UNLESS; APPEND]),5,74,73,72,71,78,77,76;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),5,74,73,72,71,75;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                 ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))))) [79]
      proof
        let GPr be ('a->'a)list;
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [80];
        assume (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                  (s :'a)))) [81];
        assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [82];
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [83];
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list)))))
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (t :('a->'a)list)))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list))))))) [84]
        proof
          assume (((!) :(('a->'a)list->bool)->bool)
                  (\(GPr :('a->'a)list).
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (GPr :('a->'a)list)))
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool))
                     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                       (t :('a->'a)list)) (GPr :('a->'a)list)))))) [85];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (GPr :('a->'a)list)))) [86];
          assume ((((==>) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (t :('a->'a)list)))) [87];
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list)))) [88]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC
  [UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "GPr:('a->'a)list";
        parse_term "t:('a->'a)list"] EXIST_TRANSITION_thm8)]),5,83,82,81,80,87,86,85;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COMP_UNLESS_thm1; ENSURES; EXIST_TRANSITION; UNLESS; APPEND]),5,83,82,81,80,87,86,85,88;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),5,83,82,81,80,84;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                        (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                     (s :'a)))))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
               ((((\/) :bool->bool->bool)
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((p :'a->bool) (s :'a)))
                      (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                    ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
           ((((/\) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))))
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list)))))
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list)))))))) [89]
        by MIZ3_HOL_BRANCHES [""] 9 (REPEAT STRIP_TAC),5,6,15,24,33,42,51,61,70,79;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ENSURES; EXIST_TRANSITION; UNLESS; APPEND]),5,89;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

(*
   Prove:
    !p q FPr GPr.
      (p ENSURES q) (APPEND FPr GPr) = (p ENSURES q) FPr /\ (p UNLESS q) GPr \/
                                       (p ENSURES q) GPr /\ (p UNLESS q) FPr
*)
let COMP_ENSURES_thm1 = prove_thm
  ("COMP_ENSURES_thm1",
   (`!(p:'a->bool) q FPr GPr.
      (p ENSURES q) (APPEND FPr GPr) <=>
         ((p ENSURES q) FPr /\ (p UNLESS q) GPr \/
          (p ENSURES q) GPr /\ (p UNLESS q) FPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:176:4:COMP_ENSURES_thm1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((=) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
          ((((/\) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))))))))))) [1]
proof
  (((!) :(('a->'a)list->bool)->bool)
   (\(GPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          ((((=) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))
           ((((\/) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
            ((((/\) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))))))))))) [2]
  proof
    let GPr FPr be ('a->'a)list;
    let p q be 'a->bool;
  qed by STRIP_ASSUME_TAC
  (IMP_ANTISYM_RULE (SPEC_ALL COMP_ENSURES_thm1_lemma_1)
     (SPEC_ALL COMP_ENSURES_thm1_lemma_2));
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

(*
   Prove:
    |- !p q FPr GPr.
         (p ENSURES q)FPr /\ (p UNLESS q)GPr ==> (p ENSURES q)(APPEND FPr GPr)
*)
let COMP_ENSURES_cor0 = prove_thm
  ("COMP_ENSURES_cor0",
   (`!(p:'a->bool) q FPr GPr.
      (p ENSURES q) FPr /\ (p UNLESS q) GPr
         ==> (p ENSURES q) (APPEND FPr GPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:192:4:COMP_ENSURES_cor0:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))))))))))) [2]
  proof
    let p q be 'a->bool;
    let FPr GPr be ('a->'a)list;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [3];
    assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ACCEPT_TAC
  (REWRITE_RULE
     [ASSUME (parse_term "((p:'a->bool) ENSURES q)FPr");
     ASSUME (parse_term "((p:'a->bool) UNLESS q)GPr")]
     (SPEC_ALL COMP_ENSURES_thm1))),4,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;


(*
   Prove:
    |- !p q FPr GPr.
         (p ENSURES q)GPr /\ (p UNLESS q)FPr ==> (p ENSURES q)(APPEND FPr GPr)
*)
let COMP_ENSURES_cor1 = prove_thm
  ("COMP_ENSURES_cor1",
   (`!(p:'a->bool) q FPr GPr.
      (p ENSURES q) GPr /\ (p UNLESS q) FPr
         ==> (p ENSURES q) (APPEND FPr GPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:208:4:COMP_ENSURES_cor1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))))))))))) [2]
  proof
    let p q be 'a->bool;
    let FPr GPr be ('a->'a)list;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [3];
    assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ACCEPT_TAC
  (REWRITE_RULE
     [ASSUME (parse_term "((p:'a->bool) ENSURES q)GPr");
     ASSUME (parse_term "((p:'a->bool) UNLESS q)FPr")]
     (SPEC_ALL COMP_ENSURES_thm1))),4,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;


(*
   Prove:
     !p q FPr GPr.
      (p INVARIANT q) (APPEND FPr GPr) =
          (p INVARIANT q) FPr /\ (p INVARIANT q) GPr
*)
let COMP_UNITY_cor0 = prove_thm
  ("COMP_UNITY_cor0",
   (`!(p0:'a->bool) p FPr GPr.
       (p INVARIANT (p0, APPEND FPr GPr)) =
          (p INVARIANT (p0,FPr) /\ p INVARIANT (p0,GPr))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:225:4:COMP_UNITY_cor0:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p0 :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((=) :bool->bool->bool)
          ((((INVARIANT) :('a->bool)->('a->bool)#('a->'a)list->bool)
            (p :'a->bool))
           ((((,) :('a->bool)->('a->'a)list->('a->bool)#('a->'a)list)
             (p0 :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (FPr :('a->'a)list)) (GPr :('a->'a)list)))))
         ((((/\) :bool->bool->bool)
           ((((INVARIANT) :('a->bool)->('a->bool)#('a->'a)list->bool)
             (p :'a->bool))
            ((((,) :('a->bool)->('a->'a)list->('a->bool)#('a->'a)list)
              (p0 :'a->bool)) (FPr :('a->'a)list))))
          ((((INVARIANT) :('a->bool)->('a->bool)#('a->'a)list->bool)
            (p :'a->bool))
           ((((,) :('a->bool)->('a->'a)list->('a->bool)#('a->'a)list)
             (p0 :'a->bool)) (GPr :('a->'a)list))))))))))))) [1]
proof
  (((!) :(('a->'a)list->bool)->bool)
   (\(FPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      (((!) :(('a->bool)->bool)->bool)
       (\(p0 :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(p :'a->bool).
          ((((=) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
                 ((p :'a->bool) (s :'a))))))
             ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (False :'a->bool))
                (FPr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))))
           ((((/\) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
                  ((p :'a->bool) (s :'a))))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list))))
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
                 ((p :'a->bool) (s :'a))))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list))))))))))))) [2]
  proof
    let FPr GPr be ('a->'a)list;
    let p0 p be 'a->bool;
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
       ((((==>) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
              ((p :'a->bool) (s :'a)))))) ((p :'a->bool) (s :'a)))))))) [3]
    proof
      let s be 'a;
      assume (p0:'a->bool) (s:'a) [4];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)) [5];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)) [6];
      assume !(s:'a). (p0:'a->bool) (s:'a) ==> (p:'a->bool) (s:'a) [7];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (RES_TAC),7,6,5,4;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
           ((p :'a->bool) (s :'a))))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list))))) [8]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)) [9];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)) [10];
      assume !(s:'a). (p0:'a->bool) (s:'a) ==> (p:'a->bool) (s:'a) [11];
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),11,10,9,10;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
           ((p :'a->bool) (s :'a))))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list))))) [12]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)) [13];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)) [14];
      assume !(s:'a). (p0:'a->bool) (s:'a) ==> (p:'a->bool) (s:'a) [15];
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),15,14,13,13;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
           ((p :'a->bool) (s :'a))))))
       ((((/\) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))))
     ((((/\) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
            ((p :'a->bool) (s :'a))))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list))))
      ((((/\) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
           ((p :'a->bool) (s :'a))))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list))))) [16]
      by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),3,8,3,12;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
             ((p :'a->bool) (s :'a))))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
            ((p :'a->bool) (s :'a))))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))))
     ((((/\) :bool->bool->bool)
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
          ((p :'a->bool) (s :'a))))))
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list))))) [17]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),3,8,12;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),16,17;
  (((!) :(('a->bool)->bool)->bool)
   (\(p0 :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((=) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
                 ((p :'a->bool) (s :'a))))))
             ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (False :'a->bool))
                (FPr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))))
           ((((/\) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
                  ((p :'a->bool) (s :'a))))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list))))
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
                 ((p :'a->bool) (s :'a))))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list))))))))))))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INVARIANT; STABLE; COMP_UNLESS_thm1]),18;
|miz})));;


(*
   Prove:
        !p FPr GPr.
           p STABLE (APPEND FPr GPr) = p STABLE FPr /\ p STABLE GPr
*)
let COMP_UNITY_cor1 = prove_thm
  ("COMP_UNITY_cor1",
   (`!(p:'a->bool) FPr GPr.
           (p STABLE (APPEND FPr GPr)) = (p STABLE FPr /\ p STABLE GPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:240:4:COMP_UNITY_cor1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)list->bool)->bool)
   (\(FPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((=) :bool->bool->bool)
        ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (FPr :('a->'a)list)) (GPr :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
          (FPr :('a->'a)list)))
        ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
         (GPr :('a->'a)list)))))))))) [1] by REWRITE_TAC [STABLE; COMP_UNLESS_thm1];
|miz})));;


(*
   Prove:
        !p q FPr GPr.
         (p UNLESS q) FPr /\ p STABLE GPr ==>(p UNLESS q) (APPEND FPr GPr)
*)
let COMP_UNITY_cor2 = prove_thm
  ("COMP_UNITY_cor2",
   (`!(p:'a->bool) q FPr GPr.
         (p UNLESS q) FPr /\ p STABLE GPr ==>(p UNLESS q) (APPEND FPr GPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:252:4:COMP_UNITY_cor2:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
           ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
            (GPr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))))) [1]
proof
  (((!) :(('a->'a)list->bool)->bool)
   (\(GPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))))))))))) [2]
  proof
    let GPr FPr be ('a->'a)list;
    let p q be 'a->bool;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)) [3];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  (((!) :(('a->'a)list->bool)->bool)
   (\(FPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))))))))) [5]
  proof
    let FPr GPr be ('a->'a)list;
    let p q be 'a->bool;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)) [6];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [7];
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (NIL :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list))) [8]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [UNLESS]),7;
    (((!) :(('a->'a)->bool)->bool)
     (\(h :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(t :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
         ((((==>) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (False :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
             (t :('a->'a)list))))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (t :('a->'a)list))))))))) [9]
    proof
      let h be 'a->'a;
      let t be ('a->'a)list;
      assume ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))) [10];
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool) ((q :'a->bool) (s :'a))))
         ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((False :'a->bool) (s :'a)))))
                ((((\/) :bool->bool->bool)
                  ((p :'a->bool) ((h :'a->'a) (s :'a))))
                 ((False :'a->bool) ((h :'a->'a) (s :'a))))))))
            ((((\/) :bool->bool->bool)
              ((p :'a->bool) ((h :'a->'a) (s :'a))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))))) [11]
      proof
        let s be 'a;
        assume ~(q:'a->bool) (s:'a) [12];
        assume (p:'a->bool) (s:'a) [13];
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)) [14];
        assume !(s:'a).
                   (p:'a->bool) (s:'a) /\ ~(False:'a->bool) (s:'a)
                   ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
                       (False:'a->bool) ((h:'a->'a) (s:'a)) [15];
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool) ((False :'a->bool) (s :'a))))
            ((((\/) :bool->bool->bool)
              ((p :'a->bool) ((h :'a->'a) (s :'a))))
             ((False :'a->bool) ((h :'a->'a) (s :'a))))))
          ((((\/) :bool->bool->bool)
            ((p :'a->bool) ((h :'a->'a) (s :'a))))
           ((q :'a->bool) ((h :'a->'a) (s :'a)))))) [16]
        proof
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [17];
          assume ~(False:'a->bool) (s:'a)
                 ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
                     (False:'a->bool) ((h:'a->'a) (s:'a)) [18];
          (~(False:'a->bool) (s:'a)
           ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
               (False:'a->bool) ((h:'a->'a) (s:'a)))
          ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
              (q:'a->bool) ((h:'a->'a) (s:'a)) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [FALSE_def; NOT_CLAUSES; OR_INTRO_THM1]),7,10,15,14,13,12,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "~(False:'a->bool) s ==> (p:'a->bool)(h s) \\/ False(h s)")),7,10,15,14,13,12,18,17,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RES_TAC),7,10,15,14,13,12,16;
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
       ((((==>) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
              (((~) :bool->bool) ((False :'a->bool) (s :'a)))))
            ((((\/) :bool->bool->bool)
              ((p :'a->bool) ((h :'a->'a) (s :'a))))
             ((False :'a->bool) ((h :'a->'a) (s :'a))))))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))) [20]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)) [21];
        assume !(s:'a).
                   (p:'a->bool) (s:'a) /\ ~(False:'a->bool) (s:'a)
                   ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
                       (False:'a->bool) ((h:'a->'a) (s:'a)) [22];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (RES_TAC),7,10,22,21;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((False :'a->bool) (s :'a)))))
             ((((\/) :bool->bool->bool)
               ((p :'a->bool) ((h :'a->'a) (s :'a))))
              ((False :'a->bool) ((h :'a->'a) (s :'a))))))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
              (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
            ((((\/) :bool->bool->bool)
              ((p :'a->bool) ((h :'a->'a) (s :'a))))
             ((q :'a->bool) ((h :'a->'a) (s :'a))))))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),7,10,11,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [UNLESS; UNLESS_STMT]),7,10,23;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))) [24]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))) [25]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "GPr:('a->'a)list"), (parse_term "GPr:('a->'a)list"))),7,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "((p:'a->bool) UNLESS False)GPr")),7,6,25;
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list))))
           ((((/\) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))))))))) [26]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STABLE; COMP_UNLESS_thm1]),26;
|miz})));;


(*
   Prove:
     !p0 p FPr GPr.
       p INVARIANT (p0; FPr) /\ p STABLE GPr
            ==> p INVARIANT (p0; (APPEND FPr GPr))
*)
let COMP_UNITY_cor3 = prove_thm
  ("COMP_UNITY_cor3",
   (`!(p0:'a->bool) p FPr GPr.
       p INVARIANT (p0, FPr) /\ p STABLE GPr ==>
                    p INVARIANT (p0, (APPEND FPr GPr))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:285:4:COMP_UNITY_cor3:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p0 :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((INVARIANT) :('a->bool)->('a->bool)#('a->'a)list->bool)
              (p :'a->bool))
             ((((,) :('a->bool)->('a->'a)list->('a->bool)#('a->'a)list)
               (p0 :'a->bool)) (FPr :('a->'a)list))))
           ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
            (GPr :('a->'a)list))))
         ((((INVARIANT) :('a->bool)->('a->bool)#('a->'a)list->bool)
           (p :'a->bool))
          ((((,) :('a->bool)->('a->'a)list->('a->bool)#('a->'a)list)
            (p0 :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))))))))))) [1]
proof
  (((!) :(('a->'a)list->bool)->bool)
   (\(GPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->bool)->bool)->bool)
       (\(p0 :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(p :'a->bool).
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (False :'a->bool))
                (GPr :('a->'a)list)))
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (False :'a->bool))
                 (FPr :('a->'a)list)))
               ((((==>) :bool->bool->bool)
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     ((p0 :'a->bool) (s :'a))) ((p :'a->bool) (s :'a))))))
                ((p :'a->bool) (s :'a)))))))))))))))) [2]
  proof
    let GPr FPr be ('a->'a)list;
    let p0 p be 'a->bool;
    let s be 'a;
    assume (p0:'a->bool) (s:'a) [3];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)) [4];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)) [5];
    assume !(s:'a). (p0:'a->bool) (s:'a) ==> (p:'a->bool) (s:'a) [6];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (RES_TAC),6,5,4,3;
  (((!) :(('a->'a)list->bool)->bool)
   (\(GPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->bool)->bool)->bool)
       (\(p0 :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(p :'a->bool).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
                 ((p :'a->bool) (s :'a))))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list))))))))))))) [7]
  proof
    let GPr FPr be ('a->'a)list;
    let p0 p be 'a->bool;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)) [8];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)) [9];
    assume !(s:'a). (p0:'a->bool) (s:'a) ==> (p:'a->bool) (s:'a) [10];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),10,9,8;
  (((!) :(('a->'a)list->bool)->bool)
   (\(FPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      (((!) :(('a->bool)->bool)->bool)
       (\(p0 :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(p :'a->bool).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
                 ((p :'a->bool) (s :'a))))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list))))))))))))) [11]
  proof
    let FPr GPr be ('a->'a)list;
    let p0 p be 'a->bool;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list)) [12];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)) [13];
    assume !(s:'a). (p0:'a->bool) (s:'a) ==> (p:'a->bool) (s:'a) [14];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),14,13,12;
  (((!) :(('a->bool)->bool)->bool)
   (\(p0 :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
                   ((p :'a->bool) (s :'a))))))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (False :'a->bool))
                (FPr :('a->'a)list))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list))))
           ((((/\) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
                ((p :'a->bool) (s :'a))))))
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (GPr :('a->'a)list))))))))))))) [15]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,7,11;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INVARIANT; STABLE; COMP_UNLESS_thm1]),15;
|miz})));;


(*
   Prove:
       !p q FPr GPr.
        (p ENSURES q) FPr /\ p STABLE GPr ==> (p ENSURES q) (APPEND FPr GPr)
*)
let COMP_UNITY_cor4 = prove_thm
  ("COMP_UNITY_cor4",
   (`!(p:'a->bool) q FPr GPr.
        (p ENSURES q) FPr /\ p STABLE GPr ==> (p ENSURES q) (APPEND FPr GPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:305:4:COMP_UNITY_cor4:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
           ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
            (GPr :('a->'a)list))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
             (GPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))))))))))) [2]
  proof
    let p q be 'a->bool;
    let FPr GPr be ('a->'a)list;
    assume ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
            (GPr :('a->'a)list)) [3];
    assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [4];
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool))
      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
        (FPr :('a->'a)list)) (GPr :('a->'a)list)))) [5]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [6];
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
         ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
          (GPr :('a->'a)list))))
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (FPr :('a->'a)list)) (GPr :('a->'a)list)))) [7]
      proof
        assume ((((/\) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
                ((((STABLE) :('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (GPr :('a->'a)list))) [8];
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))) [9]
        proof
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (FPr :('a->'a)list)) (GPr :('a->'a)list))) [10];
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (FPr :('a->'a)list)) (GPr :('a->'a)list)))) [11]
          proof
            assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (FPr :('a->'a)list)) [12];
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (NIL :('a->'a)list)) (GPr :('a->'a)list)))) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [EXIST_TRANSITION]),3,6,8,10;
            (((!) :(('a->'a)->bool)->bool)
             (\(h :'a->'a).
              (((!) :(('a->'a)list->bool)->bool)
               (\(t :('a->'a)list).
                ((((==>) :bool->bool->bool)
                  ((((==>) :bool->bool->bool)
                    (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                   (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                      (t :('a->'a)list)) (GPr :('a->'a)list)))))
                 ((((==>) :bool->bool->bool)
                   (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (h :'a->'a)) (t :('a->'a)list))))
                  (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (h :'a->'a)) (t :('a->'a)list)))
                    (GPr :('a->'a)list))))))))) [14]
            proof
              let h be 'a->'a;
              let t be ('a->'a)list;
              assume ((((==>) :bool->bool->bool)
                       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (t :('a->'a)list)))
                      (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p :'a->bool)) (q :'a->bool))
                       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                         (t :('a->'a)list)) (GPr :('a->'a)list)))) [15];
              ((((==>) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                     (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                   ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
               ((((\/) :bool->bool->bool)
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((p :'a->bool) (s :'a)))
                      (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                    ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (t :('a->'a)list)) (GPr :('a->'a)list))))) [16]
              proof
                assume !(s:'a).
                         (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                         ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [17];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,15,17;
              ((((==>) :bool->bool->bool)
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
               ((((\/) :bool->bool->bool)
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((p :'a->bool) (s :'a)))
                      (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                    ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (t :('a->'a)list)) (GPr :('a->'a)list))))) [18]
              proof
                assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                       (t :('a->'a)list)) [19];
                ((((==>) :bool->bool->bool)
                  (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (GPr :('a->'a)list))))
                 ((((\/) :bool->bool->bool)
                   (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((p :'a->bool) (s :'a)))
                        (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                      ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                  (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list)) (GPr :('a->'a)list))))) [20]
                proof
                  assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (p :'a->bool)) (q :'a->bool))
                          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                            (t :('a->'a)list)) (GPr :('a->'a)list))) [21];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,15,19,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RES_TAC),3,6,8,10,15,19,20;
              ((((==>) :bool->bool->bool)
                ((((\/) :bool->bool->bool)
                  (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((p :'a->bool) (s :'a)))
                       (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                     ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
               ((((\/) :bool->bool->bool)
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((p :'a->bool) (s :'a)))
                      (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                    ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (t :('a->'a)list)) (GPr :('a->'a)list))))) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),3,6,8,10,15,16,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [APPEND; EXIST_TRANSITION]),3,6,8,10,15,22;
            (((!) :(('a->'a)list->bool)->bool)
             (\(FPr :('a->'a)list).
              ((((==>) :bool->bool->bool)
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (FPr :('a->'a)list)) (GPr :('a->'a)list)))))) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),3,6,8,10,13,14;
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (FPr :('a->'a)list)) (GPr :('a->'a)list)))) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "FPr:('a->'a)list"), (parse_term "FPr:('a->'a)list"))),3,6,8,10,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "((p:'a->bool) EXIST_TRANSITION q)FPr")),3,6,8,10,12,24;
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (FPr :('a->'a)list)) (GPr :('a->'a)list)))) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),3,6,8,10,11;
          ((((==>) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (FPr :('a->'a)list)) (GPr :('a->'a)list)))) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ENSURES]),3,6,8,10,25;
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "((p:'a->bool) ENSURES q)FPr")),4,3,6,8,10,26;
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (FPr :('a->'a)list)) (GPr :('a->'a)list)))) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,8,10,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ENSURES]),4,3,6,8,10,28;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "FPr:('a->'a)list";
        parse_term "GPr:('a->'a)list"] COMP_UNITY_cor2))),4,3,6,8,9;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) UNLESS q)FPr";
        parse_term "(p:'a->bool) STABLE GPr"] AND_INTRO_THM))),4,3,6,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "FPr:('a->'a)list"] ENSURES_cor2))),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

(*
   Prove:
   !p q FPr GPr. (p UNLESS q)(APPEND FPr GPr) ==> (p UNLESS q) GPr
*)
let COMP_UNITY_cor5 = prove_thm
  ("COMP_UNITY_cor5",
   (`!(p:'a->bool) q FPr GPr. (p UNLESS q)(APPEND FPr GPr) ==> (p UNLESS q) GPr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:341:4:COMP_UNITY_cor5:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))))))))) [2]
    by REPEAT STRIP_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMP_UNLESS_thm1]),2;
|miz})));;

(*
   Prove:
    !p q FPr GPr. (p UNLESS q)(APPEND FPr GPr) ==> (p UNLESS q) FPr
*)
let COMP_UNITY_cor6 = prove_thm
  ("COMP_UNITY_cor6",
   (`!(p:'a->bool) q FPr GPr. (p UNLESS q)(APPEND FPr GPr) ==> (p UNLESS q) FPr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:351:4:COMP_UNITY_cor6:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))))))))) [2]
    by REPEAT STRIP_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMP_UNLESS_thm1]),2;
|miz})));;

(*
   Prove:
    !p q st FPr. (p UNLESS q)(CONS st FPr) ==> (p UNLESS q) FPr
*)
let COMP_UNITY_cor7 = prove_thm
  ("COMP_UNITY_cor7",
   (`!(p:'a->bool) q st FPr. (p UNLESS q)(CONS st FPr) ==> (p UNLESS q) FPr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:361:4:COMP_UNITY_cor7:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (FPr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)->bool)->bool)
       (\(st :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(FPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)) (st :'a->'a))
                 (s :'a)))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))))))))) [2]
    by REPEAT STRIP_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNLESS]),2;
|miz})));;

(*
   Prove:
        !p FPr GPr.
           (p ENSURES (NotX  p)) FPr ==> (p ENSURES (NotX  p)) (APPEND FPr GPr)
*)
let COMP_UNITY_cor8 = prove_thm
  ("COMP_UNITY_cor8",
   (`!(p:'a->bool) FPr GPr.
        (p ENSURES (Not p)) FPr ==> (p ENSURES (Not p)) (APPEND FPr GPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:372:4:COMP_UNITY_cor8:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)list->bool)->bool)
   (\(FPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
         (FPr :('a->'a)list)))
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->'a)list->bool)->bool)
   (\(GPr :('a->'a)list).
    ((((==>) :bool->bool->bool)
      (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
       (NIL :('a->'a)list)))
     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
        (NIL :('a->'a)list)) (GPr :('a->'a)list)))))) [2]
    by REWRITE_TAC [APPEND; ENSURES; UNLESS; EXIST_TRANSITION];
  (((!) :(('a->'a)->bool)->bool)
   (\(h :'a->'a).
    (((!) :(('a->'a)list->bool)->bool)
     (\(t :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool))
              ((Not :('a->bool)->'a->bool) (p :'a->bool)))
             (t :('a->'a)list)))
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool))
             ((Not :('a->bool)->'a->bool) (p :'a->bool)))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list)))))))
       (((!) :(('a->'a)list->bool)->bool)
        (\(GPr :('a->'a)list).
         ((((==>) :bool->bool->bool)
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool))
             ((Not :('a->bool)->'a->bool) (p :'a->bool)))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
             (t :('a->'a)list))))
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (p :'a->bool)))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (h :'a->'a)) (t :('a->'a)list))) (GPr :('a->'a)list))))))))))) [3]
  proof
    let h be 'a->'a;
    let t be ('a->'a)list;
    assume (((!) :(('a->'a)list->bool)->bool)
            (\(GPr :('a->'a)list).
             ((((==>) :bool->bool->bool)
               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool))
                 ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                (t :('a->'a)list)))
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool))
                ((Not :('a->bool)->'a->bool) (p :'a->bool)))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (t :('a->'a)list)) (GPr :('a->'a)list)))))) [4];
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             (((~) :bool->bool)
              (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
           (((Not :('a->bool)->'a->bool) (p :'a->bool))
            ((h :'a->'a) (s :'a)))))))
       ((((==>) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (t :('a->'a)list)))
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (h :'a->'a)) (s :'a)))))
         ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
             (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (p :'a->bool))) (h :'a->'a))
          (s :'a))))))) [5]
    proof
      let s be 'a;
      assume !(s:'a).
                 (p:'a->bool) (s:'a) /\
                 ~(Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a)
                 ==> (Not:('a->bool)->'a->bool) (p:'a->bool)
                     ((h:'a->'a) (s:'a)) [6];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (t :('a->'a)list)) [7];
      assume (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool))
                  ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                 (h :'a->'a)) (s :'a)))) [8];
      ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
          (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
        (h :'a->'a)) (s :'a)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [UNLESS_thm2]),4,8,7,6;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RES_TAC),4,8,7,6,9;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             (((~) :bool->bool)
              (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
           (((Not :('a->bool)->'a->bool) (p :'a->bool))
            ((h :'a->'a) (s :'a)))))))
       ((((==>) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (t :('a->'a)list)))
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (h :'a->'a)) (s :'a)))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (t :('a->'a)list)) (GPr :('a->'a)list)))))))) [10]
    proof
      let GPr be ('a->'a)list;
      assume !(s:'a).
                 (p:'a->bool) (s:'a) /\
                 ~(Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a)
                 ==> (Not:('a->bool)->'a->bool) (p:'a->bool)
                     ((h:'a->'a) (s:'a)) [11];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (t :('a->'a)list)) [12];
      assume (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool))
                  ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                 (h :'a->'a)) (s :'a)))) [13];
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
         (t :('a->'a)list)) (GPr :('a->'a)list))) [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [UNLESS_thm2]),4,13,12,11;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RES_TAC),4,13,12,11,14;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             (((~) :bool->bool)
              (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
           (((Not :('a->bool)->'a->bool) (p :'a->bool))
            ((h :'a->'a) (s :'a)))))))
       ((((==>) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (t :('a->'a)list)))
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (h :'a->'a)) (s :'a)))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool)
                 (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
              (((Not :('a->bool)->'a->bool) (p :'a->bool))
               ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (p :'a->bool)))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list)) (GPr :('a->'a)list))))))))) [15]
    proof
      let GPr be ('a->'a)list;
      assume !(s:'a).
                 (p:'a->bool) (s:'a) /\
                 ~(Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a)
                 ==> (Not:('a->bool)->'a->bool) (p:'a->bool)
                     ((h:'a->'a) (s:'a)) [16];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (t :('a->'a)list)) [17];
      assume (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool))
                  ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                 (h :'a->'a)) (s :'a)))) [18];
      ((((\/) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             (((~) :bool->bool)
              (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
           (((Not :('a->bool)->'a->bool) (p :'a->bool))
            ((h :'a->'a) (s :'a)))))))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (t :('a->'a)list)) (GPr :('a->'a)list)))) [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [UNLESS_thm2]),4,18,17,16;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RES_TAC),4,18,17,16,19;
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((==>) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
         (t :('a->'a)list)))
       ((((==>) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (t :('a->'a)list)))
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (h :'a->'a)) (s :'a)))))
         ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
             (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (p :'a->bool))) (h :'a->'a))
          (s :'a))))))) [20]
    proof
      let s be 'a;
      assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (t :('a->'a)list)) [21];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (t :('a->'a)list)) [22];
      assume (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool))
                  ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                 (h :'a->'a)) (s :'a)))) [23];
      ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
          (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
        (h :'a->'a)) (s :'a)) [24]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [UNLESS_thm2]),4,23,22,21;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RES_TAC),4,23,22,21,24;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
         (t :('a->'a)list)))
       ((((==>) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (t :('a->'a)list)))
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (h :'a->'a)) (s :'a)))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (t :('a->'a)list)) (GPr :('a->'a)list)))))))) [25]
    proof
      let GPr be ('a->'a)list;
      assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (t :('a->'a)list)) [26];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (t :('a->'a)list)) [27];
      assume (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool))
                  ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                 (h :'a->'a)) (s :'a)))) [28];
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
         (t :('a->'a)list)) (GPr :('a->'a)list))) [29]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [UNLESS_thm2]),4,28,27,26;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RES_TAC),4,28,27,26,29;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
         (t :('a->'a)list)))
       ((((==>) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (t :('a->'a)list)))
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (h :'a->'a)) (s :'a)))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool)
                 (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
              (((Not :('a->bool)->'a->bool) (p :'a->bool))
               ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (p :'a->bool)))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list)) (GPr :('a->'a)list))))))))) [30]
    proof
      let GPr be ('a->'a)list;
      assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (t :('a->'a)list)) [31];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (t :('a->'a)list)) [32];
      assume (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool))
                  ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                 (h :'a->'a)) (s :'a)))) [33];
      ((((\/) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             (((~) :bool->bool)
              (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
           (((Not :('a->bool)->'a->bool) (p :'a->bool))
            ((h :'a->'a) (s :'a)))))))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (t :('a->'a)list)) (GPr :('a->'a)list)))) [34]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC
  [UNDISCH_ALL
     (ONCE_REWRITE_RULE [EXIST_TRANSITION_thm12]
        (SPECL
           [parse_term "p:'a->bool";
           parse_term "Not (p:'a->bool)";
           parse_term "t:('a->'a)list";
           parse_term "GPr:('a->'a)list"] EXIST_TRANSITION_thm8))]),4,33,32,31;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RES_TAC),4,33,32,31,34;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool))
                 ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                (h :'a->'a)) (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool))
             ((Not :('a->bool)->'a->bool) (p :'a->bool)))
            (t :('a->'a)list))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool)
                 (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
              (((Not :('a->bool)->'a->bool) (p :'a->bool))
               ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (p :'a->bool)))
           (t :('a->'a)list)))))
       ((((/\) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 (p :'a->bool))
                ((Not :('a->bool)->'a->bool) (p :'a->bool)))
               (h :'a->'a)) (s :'a)))))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (p :'a->bool)))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list)) (GPr :('a->'a)list)))))
        ((((\/) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool)
                (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
             (((Not :('a->bool)->'a->bool) (p :'a->bool))
              ((h :'a->'a) (s :'a)))))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (t :('a->'a)list)) (GPr :('a->'a)list)))))))) [35]
      by MIZ3_HOL_BRANCHES [""] 6 (REPEAT STRIP_TAC),4,5,10,15,20,25,30;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [APPEND; ENSURES; UNLESS; EXIST_TRANSITION]),4,35;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz})));;

(*
   Prove:
        !p q FPr GPr.
           p STABLE FPr /\ (p UNLESS q) GPr ==> (p UNLESS q) (APPEND FPr GPr)
*)
let COMP_UNITY_cor9 = prove_thm
  ("COMP_UNITY_cor9",
   (`!(p:'a->bool) q FPr GPr.
         p STABLE FPr /\ (p UNLESS q) GPr ==> (p UNLESS q) (APPEND FPr GPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:391:4:COMP_UNITY_cor9:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
             (FPr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))))) [1]
proof
  (((!) :(('a->'a)list->bool)->bool)
   (\(GPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))))))))))) [2]
  proof
    let GPr FPr be ('a->'a)list;
    let p q be 'a->bool;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [3];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)) [4];
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (NIL :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list))) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [UNLESS]),3;
    (((!) :(('a->'a)->bool)->bool)
     (\(h :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(t :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
         ((((==>) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (False :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
             (t :('a->'a)list))))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (t :('a->'a)list))))))))) [6]
    proof
      let h be 'a->'a;
      let t be ('a->'a)list;
      assume ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))) [7];
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool) ((q :'a->bool) (s :'a))))
         ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((False :'a->bool) (s :'a)))))
                ((((\/) :bool->bool->bool)
                  ((p :'a->bool) ((h :'a->'a) (s :'a))))
                 ((False :'a->bool) ((h :'a->'a) (s :'a))))))))
            ((((\/) :bool->bool->bool)
              ((p :'a->bool) ((h :'a->'a) (s :'a))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))))) [8]
      proof
        let s be 'a;
        assume ~(q:'a->bool) (s:'a) [9];
        assume (p:'a->bool) (s:'a) [10];
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)) [11];
        assume !(s:'a).
                   (p:'a->bool) (s:'a) /\ ~(False:'a->bool) (s:'a)
                   ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
                       (False:'a->bool) ((h:'a->'a) (s:'a)) [12];
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool) ((False :'a->bool) (s :'a))))
            ((((\/) :bool->bool->bool)
              ((p :'a->bool) ((h :'a->'a) (s :'a))))
             ((False :'a->bool) ((h :'a->'a) (s :'a))))))
          ((((\/) :bool->bool->bool)
            ((p :'a->bool) ((h :'a->'a) (s :'a))))
           ((q :'a->bool) ((h :'a->'a) (s :'a)))))) [13]
        proof
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [14];
          assume ~(False:'a->bool) (s:'a)
                 ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
                     (False:'a->bool) ((h:'a->'a) (s:'a)) [15];
          (~(False:'a->bool) (s:'a)
           ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
               (False:'a->bool) ((h:'a->'a) (s:'a)))
          ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
              (q:'a->bool) ((h:'a->'a) (s:'a)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [FALSE_def; NOT_CLAUSES; OR_INTRO_THM1]),3,7,12,11,10,9,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "~(False:'a->bool) s ==> (p:'a->bool)(h s) \\/ False(h s)")),3,7,12,11,10,9,15,14,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RES_TAC),3,7,12,11,10,9,13;
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
       ((((==>) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
              (((~) :bool->bool) ((False :'a->bool) (s :'a)))))
            ((((\/) :bool->bool->bool)
              ((p :'a->bool) ((h :'a->'a) (s :'a))))
             ((False :'a->bool) ((h :'a->'a) (s :'a))))))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))) [17]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)) [18];
        assume !(s:'a).
                   (p:'a->bool) (s:'a) /\ ~(False:'a->bool) (s:'a)
                   ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
                       (False:'a->bool) ((h:'a->'a) (s:'a)) [19];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (RES_TAC),3,7,19,18;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((False :'a->bool) (s :'a)))))
             ((((\/) :bool->bool->bool)
               ((p :'a->bool) ((h :'a->'a) (s :'a))))
              ((False :'a->bool) ((h :'a->'a) (s :'a))))))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
              (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
            ((((\/) :bool->bool->bool)
              ((p :'a->bool) ((h :'a->'a) (s :'a))))
             ((q :'a->bool) ((h :'a->'a) (s :'a))))))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),3,7,8,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [UNLESS; UNLESS_STMT]),3,7,20;
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))) [21]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),3,5,6;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))) [22]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "FPr:('a->'a)list"), (parse_term "FPr:('a->'a)list"))),3,21;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "((p:'a->bool) UNLESS False)FPr")),4,3,22;
  (((!) :(('a->'a)list->bool)->bool)
   (\(FPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))))))))) [23]
  proof
    let FPr GPr be ('a->'a)list;
    let p q be 'a->bool;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [24];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)) [25];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),25,24;
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (False :'a->bool)) (FPr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
           ((((/\) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))))))))) [26]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,23;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STABLE; COMP_UNLESS_thm1]),26;
|miz})));;


(*
   Prove:
    !p q FPr GPr.
         (p UNLESS q) (APPEND FPr GPr) = (p UNLESS q) (APPEND GPr FPr)
*)
let COMP_UNITY_cor10 = prove_thm
  ("COMP_UNITY_cor10",
   (`!(p:'a->bool) q FPr GPr.
         (p UNLESS q) (APPEND FPr GPr) = (p UNLESS q) (APPEND GPr FPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:426:4:COMP_UNITY_cor10:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((=) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (GPr :('a->'a)list)) (FPr :('a->'a)list)))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(FPr :('a->'a)list).
          ((((=) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (GPr :('a->'a)list)) (FPr :('a->'a)list)))))))))))) [2]
  proof
    let p q be 'a->bool;
    let GPr FPr be ('a->'a)list;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))) [3]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [4];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,4;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))) [6]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [7];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),8,7;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
     ((((/\) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))) [9]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),3,6;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))) [10]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [11];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [12];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),12,11;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))) [13]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [14];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [15];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),15,14;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))
     ((((/\) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))) [16]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),10,13;
    ((((=) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
     ((((/\) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))) [17]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),9,16;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMP_UNLESS_thm1]),17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

(*
   Prove:
    !p q FPr GPr.
         (p ENSURES q) (APPEND FPr GPr) = (p ENSURES q) (APPEND GPr FPr)
*)
let COMP_UNITY_cor11 = prove_thm
  ("COMP_UNITY_cor11",
   (`!(p:'a->bool) q FPr GPr.
         (p ENSURES q) (APPEND FPr GPr) = (p ENSURES q) (APPEND GPr FPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:441:4:COMP_UNITY_cor11:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((=) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (GPr :('a->'a)list)) (FPr :('a->'a)list)))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(FPr :('a->'a)list).
          ((((=) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (GPr :('a->'a)list)) (FPr :('a->'a)list)))))))))))) [2]
  proof
    let p q be 'a->bool;
    let GPr FPr be ('a->'a)list;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
      ((((\/) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))) [3]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [4];
      assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,4;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
      ((((\/) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))) [6]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [7];
      assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),8,7;
    ((((==>) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))))
     ((((\/) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))
      ((((/\) :bool->bool->bool)
        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))) [9]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),3,6;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
      ((((\/) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))))) [10]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [11];
      assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [12];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),12,11;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
      ((((\/) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))))) [13]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [14];
      assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)) [15];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),15,14;
    ((((==>) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))
     ((((\/) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
      ((((/\) :bool->bool->bool)
        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))) [16]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),10,13;
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))
       ((((/\) :bool->bool->bool)
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))))
     ((((\/) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list))))
      ((((/\) :bool->bool->bool)
        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))))) [17]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),9,16;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMP_ENSURES_thm1]),17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

(*
   Prove:
    !p q FPr GPr.
      (p LEADSTO q) (APPEND FPr GPr) = (p LEADSTO q) (APPEND GPr FPr)
*)

(*
  |- (!p' q'.
     ((p' ENSURES q')(APPEND Pr1 Pr2) ==> (p' LEADSTO q')(APPEND Pr2 Pr1)) /\
     (!r.
       (p' LEADSTO r)(APPEND Pr1 Pr2) /\ (p' LEADSTO r)(APPEND Pr2 Pr1) /\
       (r LEADSTO q')(APPEND Pr1 Pr2) /\ (r LEADSTO q')(APPEND Pr2 Pr1) ==>
       (p' LEADSTO q')(APPEND Pr1 Pr2) ==> (p' LEADSTO q')(APPEND Pr2 Pr1)) /\
     (!P.
       (!i. ((P i) LEADSTO q')(APPEND Pr1 Pr2)) /\
       (!i. ((P i) LEADSTO q')(APPEND Pr2 Pr1)) ==>
          (($ExistsX  P) LEADSTO q')(APPEND Pr1 Pr2) ==>
          (($ExistsX  P) LEADSTO q')(APPEND Pr2 Pr1)))
     ==>
       (p LEADSTO q)(APPEND Pr1 Pr2) ==> (p LEADSTO q)(APPEND Pr2 Pr1)
*)
let COMP_UNITY_cor12_lemma00 = (Miz3_inline.theorem "@binding:Unity/mk_comp_unity.ml:470:4:COMP_UNITY_cor12_lemma00:0" {miz|parameter p q be 'a->bool;
parameter Pr2 Pr1 be ('a->'a)list;
((((==>) :bool->bool->bool)
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      ((((/\) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))
       ((((/\) :bool->bool->bool)
         (((!) :(('a->bool)->bool)->bool)
          (\(r :'a->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (r :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
              ((((/\) :bool->bool->bool)
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (r :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))))
               ((((/\) :bool->bool->bool)
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (r :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (r :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))))
            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))))
        (((!) :((('a->bool)->bool)->bool)->bool)
         (\(P :('a->bool)->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(('a->bool)->bool)->bool)
               (\(p :'a->bool).
                ((((==>) :bool->bool->bool)
                  ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                    (p :'a->bool)) (P :('a->bool)->bool)))
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list)))))))
             (((!) :(('a->bool)->bool)->bool)
              (\(p :'a->bool).
               ((((==>) :bool->bool->bool)
                 ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                   (p :'a->bool)) (P :('a->bool)->bool)))
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))))))))
           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((LUB :(('a->bool)->bool)->'a->bool)
               (P :('a->bool)->bool))) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))))))))))
 ((((==>) :bool->bool->bool)
   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool)) (q :'a->bool))
    (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
      (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
     (p :'a->bool)) (q :'a->bool))
   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
     (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))))) [1] by ACCEPT_TAC (BETA_RULE
  (SPECL
     [parse_term "\\(p:'a->bool) q. (p LEADSTO q)(APPEND Pr2 Pr1)";
     parse_term "p:'a->bool";
     parse_term "q:'a->bool";
     parse_term "APPEND (Pr1:('a->'a)list) Pr2"] LEADSTO_thm37));
|miz});;

let COMP_UNITY_cor12_lemma01 = TAC_PROOF
  (([],
   (`!(p':'a->bool) q' Pr1 Pr2.
      (p' ENSURES q')(APPEND Pr1 Pr2) ==> (p' LEADSTO q')(APPEND Pr2 Pr1)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:474:4:COMP_UNITY_cor12_lemma01:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p' :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q' :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr1 :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr2 :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p' :'a->bool)) (q' :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p' :'a->bool)) (q' :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p' :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q' :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr2 :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr1 :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p' :'a->bool)) (q' :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (q' :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))))))))) [2]
  proof
    let p' q' be 'a->bool;
    let Pr2 Pr1 be ('a->'a)list;
    assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (q' :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))) [3];
    ((((==>) :bool->bool->bool)
      (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p' :'a->bool)) (q' :'a->bool))
       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
         (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))))
     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p' :'a->bool)) (q' :'a->bool))
      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
        (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))) [4]
    proof
      assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (IMP_RES_TAC LEADSTO_thm0),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC
  (ONCE_REWRITE_RULE [COMP_UNITY_cor11]
     (ASSUME (parse_term "((p':'a->bool) ENSURES q')(APPEND Pr1 Pr2)")))),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

let COMP_UNITY_cor12_lemma02 = TAC_PROOF
  (([],
   (`!(p':'a->bool) q' Pr1 Pr2.
     (!r.
       (p' LEADSTO r)(APPEND Pr1 Pr2) /\ (p' LEADSTO r)(APPEND Pr2 Pr1) /\
       (r LEADSTO q')(APPEND Pr1 Pr2) /\ (r LEADSTO q')(APPEND Pr2 Pr1)
          ==> (p' LEADSTO q')(APPEND Pr2 Pr1))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:483:4:COMP_UNITY_cor12_lemma02:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p' :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q' :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr1 :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr2 :('a->'a)list).
        (((!) :(('a->bool)->bool)->bool)
         (\(r :'a->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (r :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
             ((((/\) :bool->bool->bool)
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p' :'a->bool)) (r :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))))
              ((((/\) :bool->bool->bool)
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (r :'a->bool)) (q' :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (r :'a->bool)) (q' :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))))
           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (q' :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(r :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr2 :('a->'a)list).
          (((!) :(('a->'a)list->bool)->bool)
           (\(Pr1 :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (r :'a->bool)) (q' :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))))
             ((((==>) :bool->bool->bool)
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (r :'a->bool)) (q' :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
              ((((==>) :bool->bool->bool)
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p' :'a->bool)) (r :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))))
               ((((==>) :bool->bool->bool)
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p' :'a->bool)) (r :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p' :'a->bool)) (q' :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))))))))))))))))) [2]
  proof
    let r p' q' be 'a->bool;
    let Pr2 Pr1 be ('a->'a)list;
    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (r :'a->bool)) (q' :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))) [3];
    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (r :'a->bool)) (q' :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))) [4];
    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (r :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))) [5];
    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (r :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))) [6];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (IMP_RES_TAC LEADSTO_thm1),6,5,4,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

let COMP_UNITY_cor12_lemma03 = TAC_PROOF
  (([],
   (`!(p':'a->bool) q' Pr1 Pr2.
     (!P:('a->bool)->bool.
       (!p''. p'' In P ==> (p'' LEADSTO q')(APPEND Pr1 Pr2)) /\
       (!p''. p'' In P ==> (p'' LEADSTO q')(APPEND Pr2 Pr1))
            ==> ((LUB P) LEADSTO q')(APPEND Pr2 Pr1))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:493:4:COMP_UNITY_cor12_lemma03:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p' :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q' :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr1 :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr2 :('a->'a)list).
        (((!) :((('a->bool)->bool)->bool)->bool)
         (\(P :('a->bool)->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(('a->bool)->bool)->bool)
               (\(p'' :'a->bool).
                ((((==>) :bool->bool->bool)
                  ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                    (p'' :'a->bool)) (P :('a->bool)->bool)))
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p'' :'a->bool)) (q' :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list)))))))
             (((!) :(('a->bool)->bool)->bool)
              (\(p'' :'a->bool).
               ((((==>) :bool->bool->bool)
                 ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                   (p'' :'a->bool)) (P :('a->bool)->bool)))
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p'' :'a->bool)) (q' :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))))))))
           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((LUB :(('a->bool)->bool)->'a->bool)
               (P :('a->bool)->bool))) (q' :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))))))))))) [1]
proof
  (((!) :((('a->bool)->bool)->bool)->bool)
   (\(P :('a->bool)->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q' :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr2 :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr1 :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((!) :(('a->bool)->bool)->bool)
             (\(p'' :'a->bool).
              ((((==>) :bool->bool->bool)
                ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                  (p'' :'a->bool)) (P :('a->bool)->bool)))
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p'' :'a->bool)) (q' :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))))
           ((((==>) :bool->bool->bool)
             (((!) :(('a->bool)->bool)->bool)
              (\(p'' :'a->bool).
               ((((==>) :bool->bool->bool)
                 ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                   (p'' :'a->bool)) (P :('a->bool)->bool)))
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p'' :'a->bool)) (q' :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list)))))))
            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((LUB :(('a->bool)->bool)->'a->bool)
                (P :('a->bool)->bool))) (q' :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))))))))))))) [2]
  proof
    let P be ('a->bool)->bool;
    let q' be 'a->bool;
    let Pr2 Pr1 be ('a->'a)list;
    assume (((!) :(('a->bool)->bool)->bool)
            (\(p'' :'a->bool).
             ((((==>) :bool->bool->bool)
               ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                 (p'' :'a->bool)) (P :('a->bool)->bool)))
              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p'' :'a->bool)) (q' :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))) [3];
    assume (((!) :(('a->bool)->bool)->bool)
            (\(p'' :'a->bool).
             ((((==>) :bool->bool->bool)
               ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                 (p'' :'a->bool)) (P :('a->bool)->bool)))
              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p'' :'a->bool)) (q' :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list)))))) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (IMP_RES_TAC LEADSTO_thm3a),4,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

(*
  |- !p q Pr1 Pr2.
       (p LEADSTO q)(APPEND Pr1 Pr2) ==> (p LEADSTO q)(APPEND Pr2 Pr1)
*)
let COMP_UNITY_cor12_lemma04 = (Miz3_inline.theorem "@binding:Unity/mk_comp_unity.ml:507:4:COMP_UNITY_cor12_lemma04:0" {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr2 :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr1 :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))))))))) [1] by ACCEPT_TAC (GEN_ALL
  (REWRITE_RULE
     [COMP_UNITY_cor12_lemma01;
     COMP_UNITY_cor12_lemma02;
     COMP_UNITY_cor12_lemma03] (SPEC_ALL COMP_UNITY_cor12_lemma00)));
|miz});;

(*
 |- !p q Pr1 Pr2. (p LEADSTO q)(APPEND Pr1 Pr2) = (p LEADSTO q)(APPEND Pr2 Pr1)
*)
let COMP_UNITY_cor12 = prove_thm
  ("COMP_UNITY_cor12",
   (`!(p:'a->bool) q Pr1 Pr2.
       (p LEADSTO q)(APPEND Pr1 Pr2) = (p LEADSTO q)(APPEND Pr2 Pr1)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:514:4:COMP_UNITY_cor12:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr1 :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr2 :('a->'a)list).
        ((((=) :bool->bool->bool)
          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr2 :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr1 :('a->'a)list).
          ((((=) :bool->bool->bool)
            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))))))))))) [2]
  proof
    let p q be 'a->bool;
    let Pr2 Pr1 be ('a->'a)list;
    ((((==>) :bool->bool->bool)
      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool))
       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
         (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list))))
     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool))
      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
        (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list)))) [3]
      by REWRITE_TAC [COMP_UNITY_cor12_lemma04];
    ((((==>) :bool->bool->bool)
    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
     (p :'a->bool)) (q :'a->bool))
    (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
     (Pr2 :('a->'a)list)) (Pr1 :('a->'a)list))))
    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
    (p :'a->bool)) (q :'a->bool))
    (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
    (Pr1 :('a->'a)list)) (Pr2 :('a->'a)list)))) [4]
      from REWRITE_TAC [COMP_UNITY_cor12_lemma04];
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

(*
  |- !p FPr GPr. p STABLE (APPEND FPr GPr) = p STABLE (APPEND GPr FPr)
*)
let COMP_UNITY_cor13 = prove_thm
  ("COMP_UNITY_cor13",
   (`!(p:'a->bool) FPr GPr.
      (p STABLE (APPEND FPr GPr)) = (p STABLE (APPEND GPr FPr))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:524:4:COMP_UNITY_cor13:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)list->bool)->bool)
   (\(FPr :('a->'a)list).
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((=) :bool->bool->bool)
        ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (FPr :('a->'a)list)) (GPr :('a->'a)list))))
       ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (GPr :('a->'a)list)) (FPr :('a->'a)list)))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        ((((=) :bool->bool->bool)
          ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (GPr :('a->'a)list)) (FPr :('a->'a)list)))))))))) [2]
  proof
    let p be 'a->bool;
    let GPr FPr be ('a->'a)list;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool))
       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
         (FPr :('a->'a)list)) (GPr :('a->'a)list))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (False :'a->bool))
      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
        (GPr :('a->'a)list)) (FPr :('a->'a)list)))) [3]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (FPr :('a->'a)list)) (GPr :('a->'a)list))) [4];
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COMP_UNITY_cor10]),4,4;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool))
       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
         (GPr :('a->'a)list)) (FPr :('a->'a)list))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (False :'a->bool))
      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
        (FPr :('a->'a)list)) (GPr :('a->'a)list)))) [5]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (GPr :('a->'a)list)) (FPr :('a->'a)list))) [6];
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COMP_UNITY_cor10]),6,6;
    ((((=) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool))
       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
         (FPr :('a->'a)list)) (GPr :('a->'a)list))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (False :'a->bool))
      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
        (GPr :('a->'a)list)) (FPr :('a->'a)list)))) [7]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STABLE]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;


(*
  |- !p0 p FPr GPr.
      p INVARIANT (p0, APPEND FPr GPr) = p INVARIANT (p0, APPEND GPr FPr)
*)
let COMP_UNITY_cor14 = prove_thm
  ("COMP_UNITY_cor14",
   (`!(p0:'a->bool) p FPr GPr.
      (p INVARIANT (p0, (APPEND FPr GPr)))
    =
      (p INVARIANT (p0, (APPEND GPr FPr)))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_comp_unity.ml:540:4:COMP_UNITY_cor14:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p0 :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((=) :bool->bool->bool)
          ((((INVARIANT) :('a->bool)->('a->bool)#('a->'a)list->bool)
            (p :'a->bool))
           ((((,) :('a->bool)->('a->'a)list->('a->bool)#('a->'a)list)
             (p0 :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (FPr :('a->'a)list)) (GPr :('a->'a)list)))))
         ((((INVARIANT) :('a->bool)->('a->bool)#('a->'a)list->bool)
           (p :'a->bool))
          ((((,) :('a->bool)->('a->'a)list->('a->bool)#('a->'a)list)
            (p0 :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (GPr :('a->'a)list)) (FPr :('a->'a)list))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p0 :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(FPr :('a->'a)list).
          ((((=) :bool->bool->bool)
            ((((INVARIANT) :('a->bool)->('a->bool)#('a->'a)list->bool)
              (p :'a->bool))
             ((((,) :('a->bool)->('a->'a)list->('a->bool)#('a->'a)list)
               (p0 :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (FPr :('a->'a)list)) (GPr :('a->'a)list)))))
           ((((INVARIANT) :('a->bool)->('a->bool)#('a->'a)list->bool)
             (p :'a->bool))
            ((((,) :('a->bool)->('a->'a)list->('a->bool)#('a->'a)list)
              (p0 :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (GPr :('a->'a)list)) (FPr :('a->'a)list))))))))))))) [2]
  proof
    let p p0 be 'a->bool;
    let GPr FPr be ('a->'a)list;
    ((((==>) :bool->bool->bool)
      ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
         (FPr :('a->'a)list)) (GPr :('a->'a)list))))
     ((((==>) :bool->bool->bool)
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
          ((p :'a->bool) (s :'a))))))
      ((((/\) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
           ((p :'a->bool) (s :'a))))))
       ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (GPr :('a->'a)list)) (FPr :('a->'a)list)))))) [3]
    proof
      assume ((((STABLE) :('a->bool)->('a->'a)list->bool)
               (p :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (FPr :('a->'a)list)) (GPr :('a->'a)list))) [4];
      assume !(s:'a). (p0:'a->bool) (s:'a) ==> (p:'a->bool) (s:'a) [5];
      ((((/\) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
           ((p :'a->bool) (s :'a))))))
       ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (FPr :('a->'a)list)) (GPr :('a->'a)list)))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,4;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [COMP_UNITY_cor13]),5,4,6;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
           ((p :'a->bool) (s :'a))))))
       ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (FPr :('a->'a)list)) (GPr :('a->'a)list)))))
     ((((/\) :bool->bool->bool)
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
          ((p :'a->bool) (s :'a))))))
      ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
         (GPr :('a->'a)list)) (FPr :('a->'a)list))))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
    ((((==>) :bool->bool->bool)
      ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
         (GPr :('a->'a)list)) (FPr :('a->'a)list))))
     ((((==>) :bool->bool->bool)
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
          ((p :'a->bool) (s :'a))))))
      ((((/\) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
           ((p :'a->bool) (s :'a))))))
       ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (FPr :('a->'a)list)) (GPr :('a->'a)list)))))) [8]
    proof
      assume ((((STABLE) :('a->bool)->('a->'a)list->bool)
               (p :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (GPr :('a->'a)list)) (FPr :('a->'a)list))) [9];
      assume !(s:'a). (p0:'a->bool) (s:'a) ==> (p:'a->bool) (s:'a) [10];
      ((((/\) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
           ((p :'a->bool) (s :'a))))))
       ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (GPr :('a->'a)list)) (FPr :('a->'a)list)))) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),10,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [COMP_UNITY_cor13]),10,9,11;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
           ((p :'a->bool) (s :'a))))))
       ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (GPr :('a->'a)list)) (FPr :('a->'a)list)))))
     ((((/\) :bool->bool->bool)
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
          ((p :'a->bool) (s :'a))))))
      ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
         (FPr :('a->'a)list)) (GPr :('a->'a)list))))) [12]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),8;
    ((((=) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
           ((p :'a->bool) (s :'a))))))
       ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (FPr :('a->'a)list)) (GPr :('a->'a)list)))))
     ((((/\) :bool->bool->bool)
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool) ((p0 :'a->bool) (s :'a)))
          ((p :'a->bool) (s :'a))))))
      ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
       (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
         (GPr :('a->'a)list)) (FPr :('a->'a)list))))) [13]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),7,12;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INVARIANT]),13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

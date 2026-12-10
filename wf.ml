(* ========================================================================= *)
(* Theory of wellfounded relations.                                          *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)

needs "arith.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition of wellfoundedness for arbitrary (infix) relation <<           *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("<<",(12,"right"));;

let WF = new_definition
  `WF(<<) <=> !P:A->bool. (?x. P(x)) ==> (?x. P(x) /\ !y. y << x ==> ~P(y))`;;

(* ------------------------------------------------------------------------- *)
(* Strengthen it to equality.                                                *)
(* ------------------------------------------------------------------------- *)

let WF_EQ = Miz3_inline.prove
 (`WF(<<) <=> !P:A->bool. (?x. P(x)) <=> (?x. P(x) /\ !y. y << x ==> ~P(y))`,
  ("@binding:wf.ml:25:4:WF_EQ:0", {miz|parameter << be A->A->bool;
(WF:(A->A->bool)->bool) ((<<):A->A->bool) =
(!(P:A->bool).
     (?(x:A). (P:A->bool) (x:A)) =
     (?(x:A).
          (P:A->bool) (x:A) /\
          (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A)))) [1]
proof
  (!(P:A->bool).
       (?(x:A). (P:A->bool) (x:A))
       ==> (?(x:A).
                (P:A->bool) (x:A) /\
                (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A)))) =
  (!(P:A->bool).
       (?(x:A). (P:A->bool) (x:A)) =
       (?(x:A).
            (P:A->bool) (x:A) /\
            (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A)))) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Equivalence of wellfounded induction.                                     *)
(* ------------------------------------------------------------------------- *)

let WF_IND = Miz3_inline.prove
 (`WF(<<) <=> !P:A->bool. (!x. (!y. y << x ==> P(y)) ==> P(x)) ==> !x. P(x)`,
  ("@binding:wf.ml:33:4:WF_IND:0", {miz|parameter << be A->A->bool;
(WF:(A->A->bool)->bool) ((<<):A->A->bool) =
(!(P:A->bool).
     (!(x:A).
          (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
          ==> (P:A->bool) (x:A))
     ==> (!(x:A). (P:A->bool) (x:A))) [1]
proof
  (!(P:A->bool).
       (?(x:A). (P:A->bool) (x:A))
       ==> (?(x:A).
                (P:A->bool) (x:A) /\
                (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A))))
  ==> (!(P:A->bool).
           (!(x:A).
                (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
                ==> (P:A->bool) (x:A))
           ==> (!(x:A). (P:A->bool) (x:A))) [2]
  proof
    assume !(P:A->bool).
               (?(x:A). (P:A->bool) (x:A))
               ==> (?(x:A).
                        (P:A->bool) (x:A) /\
                        (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A))) [3];
    let P be A->bool;
    ((?(x:A). ~(P:A->bool) (x:A))
     ==> (?(x:A).
              ~(P:A->bool) (x:A) /\
              (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))))
    ==> (!(x:A).
             (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
             ==> (P:A->bool) (x:A))
    ==> (!(x:A). (P:A->bool) (x:A)) [4] by MESON_TAC [];
    ((?(x:A). (\(x':A). ~(P:A->bool) (x':A)) (x:A))
     ==> (?(x:A).
              (\(x':A). ~(P:A->bool) (x':A)) (x:A) /\
              (!(y:A).
                   (y:A) << (x:A)
                   ==> ~(\(x':A). ~(P:A->bool) (x':A)) (y:A))))
    ==> (!(x:A).
             (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
             ==> (P:A->bool) (x:A))
    ==> (!(x:A). (P:A->bool) (x:A)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (SPEC (parse_term "\\x:A. ~P(x)")))),3,5;
  (!(P:A->bool).
       (!(x:A).
            (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
            ==> (P:A->bool) (x:A))
       ==> (!(x:A). (P:A->bool) (x:A)))
  ==> (!(P:A->bool).
           (?(x:A). (P:A->bool) (x:A))
           ==> (?(x:A).
                    (P:A->bool) (x:A) /\
                    (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A)))) [7]
  proof
    assume !(P:A->bool).
               (!(x:A).
                    (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
                    ==> (P:A->bool) (x:A))
               ==> (!(x:A). (P:A->bool) (x:A)) [8];
    let P be A->bool;
    ((!(x:A).
          (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A))
          ==> ~(P:A->bool) (x:A))
     ==> (!(x:A). ~(P:A->bool) (x:A)))
    ==> (?(x:A). (P:A->bool) (x:A))
    ==> (?(x:A).
             (P:A->bool) (x:A) /\
             (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A))) [9]
      by MESON_TAC [];
    ((!(x:A).
          (!(y:A).
               (y:A) << (x:A) ==> (\(x':A). ~(P:A->bool) (x':A)) (y:A))
          ==> (\(x':A). ~(P:A->bool) (x':A)) (x:A))
     ==> (!(x:A). (\(x':A). ~(P:A->bool) (x':A)) (x:A)))
    ==> (?(x:A). (P:A->bool) (x:A))
    ==> (?(x:A).
             (P:A->bool) (x:A) /\
             (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (SPEC (parse_term "\\x:A. ~P(x)")))),8,10;
  (!(P:A->bool).
       (?(x:A). (P:A->bool) (x:A))
       ==> (?(x:A).
                (P:A->bool) (x:A) /\
                (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A)))) =
  (!(P:A->bool).
       (!(x:A).
            (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
            ==> (P:A->bool) (x:A))
       ==> (!(x:A). (P:A->bool) (x:A))) [12]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF]),12;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Equivalence of the "infinite descending chains" version.                  *)
(* ------------------------------------------------------------------------- *)

let WF_DCHAIN = Miz3_inline.prove
 (`WF(<<) <=> ~(?s:num->A. !n. s(SUC n) << s(n))`,
  ("@binding:wf.ml:42:4:WF_DCHAIN:0", {miz|parameter << be A->A->bool;
(WF:(A->A->bool)->bool) ((<<):A->A->bool) =
~(?(s:num->A).
      !(n:num).
          (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num)) [1]
proof
  !(P:A->bool).
      ~((?(x:A). (P:A->bool) (x:A))
        ==> (?(x:A).
                 (P:A->bool) (x:A) /\
                 (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A))))
      ==> (?(s:num->A).
               !(n:num).
                   (s:num->A) ((SUC:num->num) (n:num)) <<
                   (s:num->A) (n:num)) [2]
  proof
    let P be A->bool;
    assume ~((?(x:A). (P:A->bool) (x:A))
             ==> (?(x:A).
                      (P:A->bool) (x:A) /\
                      (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A)))) [3];
    !(a:A).
        ~(?(x:A).
              (P:A->bool) (x:A) /\
              (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A)))
        ==> (P:A->bool) (a:A)
        ==> (?(s:num->A).
                 !(n:num).
                     (s:num->A) ((SUC:num->num) (n:num)) <<
                     (s:num->A) (n:num)) [4]
    proof
      let a be A;
      assume ~(?(x:A).
                   (P:A->bool) (x:A) /\
                   (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A))) [5];
      assume (P:A->bool) (a:A) [6];
      !(x:A).
          ?(y:A).
              (P:A->bool) (x:A) ==> (P:A->bool) (y:A) /\ (y:A) << (x:A) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),6,5;
      !(f:A->A).
          (!(x:A).
               (P:A->bool) (x:A)
               ==> (P:A->bool) ((f:A->A) (x:A)) /\
                   (f:A->A) (x:A) << (x:A))
          ==> (?(s:num->A).
                   !(n:num).
                       (s:num->A) ((SUC:num->num) (n:num)) <<
                       (s:num->A) (n:num)) [8]
      proof
        let f be A->A;
        assume !(x:A).
                   (P:A->bool) (x:A)
                   ==> (P:A->bool) ((f:A->A) (x:A)) /\
                       (f:A->A) (x:A) << (x:A) [9];
        !(s:num->A).
            (s:num->A) 0 = (a:A) /\
            (!(n:num).
                 (s:num->A) ((SUC:num->num) (n:num)) =
                 (f:A->A) ((s:num->A) (n:num)))
            ==> (?(s':num->A).
                     !(n:num).
                         (s':num->A) ((SUC:num->num) (n:num)) <<
                         (s':num->A) (n:num)) [10]
        proof
          let s be num->A;
          assume (s:num->A) 0 = (a:A) /\
                 (!(n:num).
                      (s:num->A) ((SUC:num->num) (n:num)) =
                      (f:A->A) ((s:num->A) (n:num))) [11];
          (f:A->A) (a:A) << (a:A) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),6,5,9,11;
          (P:A->bool) ((s:num->A) 0) /\
          (s:num->A) ((SUC:num->num) 0) << (s:num->A) 0 [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,9,11,12;
          !(n:num).
              (P:A->bool) ((s:num->A) (n:num)) /\
              (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num)
              ==> (P:A->bool) ((s:num->A) ((SUC:num->num) (n:num))) /\
                  (s:num->A) ((SUC:num->num) ((SUC:num->num) (n:num))) <<
                  (s:num->A) ((SUC:num->num) (n:num)) [14]
          proof
            let n be num;
            assume (P:A->bool) ((s:num->A) (n:num)) /\
                   (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num) [15];
            (P:A->bool) ((f:A->A) ((s:num->A) (n:num))) /\
            (f:A->A) ((f:A->A) ((s:num->A) (n:num))) <<
            (f:A->A) ((s:num->A) (n:num)) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,9,11,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,9,11,15,16;
          !(n:num).
              (P:A->bool) ((s:num->A) (n:num)) /\
              (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (INDUCT_TAC),6,5,9,11,13,14;
          !(n:num). (f:A->A) ((s:num->A) (n:num)) << (s:num->A) (n:num) [18] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!n. P(s n) /\\ s(SUC n):A << s(n)")
  (fun th -> ASM_MESON_TAC [th])),6,5,9,11,17;
          !(n:num).
              (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,9,11,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:num->A")),6,5,9,11,19;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CHOOSE_TAC
  (prove_recursive_functions_exist num_RECURSION
     (parse_term "(s(0) = a:A) /\\ (!n. s(SUC n) = f(s n))"))),6,5,9,10;
      (?(y:A->A).
           !(x:A).
               (P:A->bool) (x:A)
               ==> (P:A->bool) ((y:A->A) (x:A)) /\
                   (y:A->A) (x:A) << (x:A))
      ==> (?(s:num->A).
               !(n:num).
                   (s:num->A) ((SUC:num->num) (n:num)) <<
                   (s:num->A) (n:num)) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:A->A") STRIP_ASSUME_TAC)),6,5,8;
      (!(x:A).
           ?(y:A).
               (P:A->bool) (x:A)
               ==> (P:A->bool) (y:A) /\ (y:A) << (x:A))
      ==> (?(s:num->A).
               !(n:num).
                   (s:num->A) ((SUC:num->num) (n:num)) <<
                   (s:num->A) (n:num)) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SKOLEM_THM]),6,5,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!x:A. ?y. P(x) ==> P(y) /\\ y << x") MP_TAC),6,5,7,21;
    (?(x:A). (P:A->bool) (x:A)) /\
    ~(?(x:A).
          (P:A->bool) (x:A) /\
          (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A)))
    ==> (?(s:num->A).
             !(n:num).
                 (s:num->A) ((SUC:num->num) (n:num)) <<
                 (s:num->A) (n:num)) [22]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "a:A")) ASSUME_TAC)),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (REWRITE_RULE [NOT_IMP]))),3,22;
  (?(P:A->bool).
       ~((?(x:A). (P:A->bool) (x:A))
         ==> (?(x:A).
                  (P:A->bool) (x:A) /\
                  (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A)))))
  ==> (?(s:num->A).
           !(n:num).
               (s:num->A) ((SUC:num->num) (n:num)) <<
               (s:num->A) (n:num)) [23]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN CHOOSE_TAC),2;
  !(s:num->A).
      (!(n:num).
           (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num))
      ==> (?(P:A->bool).
               ~((?(x:A). (P:A->bool) (x:A))
                 ==> (?(x:A).
                          (P:A->bool) (x:A) /\
                          (!(y:A).
                               (y:A) << (x:A) ==> ~(P:A->bool) (y:A))))) [24]
  proof
    let s be num->A;
    assume !(n:num).
               (s:num->A) ((SUC:num->num) (n:num)) <<
               (s:num->A) (n:num) [25];
    ~((?(x:A) (n:num). (x:A) = (s:num->A) (n:num))
      ==> (?(x:A).
               (?(n:num). (x:A) = (s:num->A) (n:num)) /\
               (!(y:A).
                    (y:A) << (x:A)
                    ==> ~(?(n:num). (y:A) = (s:num->A) (n:num))))) [26]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),25;
    ~((?(x:A). (\(y:A). ?(n:num). (y:A) = (s:num->A) (n:num)) (x:A))
      ==> (?(x:A).
               (\(y:A). ?(n:num). (y:A) = (s:num->A) (n:num)) (x:A) /\
               (!(y:A).
                    (y:A) << (x:A)
                    ==> ~(\(y':A).
                              ?(n:num). (y':A) = (s:num->A) (n:num))
                         (y:A)))) [27]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),25,26;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\y:A. ?n:num. y = s(n)")),25,27;
  (?(s:num->A).
       !(n:num).
           (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num))
  ==> (?(P:A->bool).
           ~((?(x:A). (P:A->bool) (x:A))
             ==> (?(x:A).
                      (P:A->bool) (x:A) /\
                      (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A))))) [28]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN CHOOSE_TAC),24;
  (?(P:A->bool).
       ~((?(x:A). (P:A->bool) (x:A))
         ==> (?(x:A).
                  (P:A->bool) (x:A) /\
                  (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A))))) =
  (?(s:num->A).
       !(n:num).
           (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num)) [29]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),23,28;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [WF; TAUT (parse_term "(a <=> ~b) <=> (~a <=> b)"); NOT_FORALL_THM]),29;
|miz}));;

let WF_DHAIN_TRANSITIVE = Miz3_inline.prove
 (`!(<<):A->A->bool.
        (!x y z. x << y /\ y << z ==> x << z)
        ==> (WF(<<) <=> ~(?s:num->A. !i j. i < j ==> s j << s i))`,
  ("@binding:wf.ml:60:4:WF_DHAIN_TRANSITIVE:0", {miz|!(v:A->A->bool).
    (!(x:A) (y:A) (z:A).
         (v:A->A->bool) (x:A) (y:A) /\ (v:A->A->bool) (y:A) (z:A)
         ==> (v:A->A->bool) (x:A) (z:A))
    ==> (WF:(A->A->bool)->bool) (v:A->A->bool) =
        ~(?(s:num->A).
              !(i:num) (j:num).
                  (i:num) < (j:num)
                  ==> (v:A->A->bool) ((s:num->A) (j:num))
                      ((s:num->A) (i:num))) [1]
proof
  let << be A->A->bool;
  assume !(x:A) (y:A) (z:A).
             (x:A) << (y:A) /\ (y:A) << (z:A) ==> (x:A) << (z:A) [2];
  !(s:num->A).
      (!(n:num).
           (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num))
      ==> (!(i:num) (j:num).
               (i:num) < (j:num)
               ==> (s:num->A) (j:num) << (s:num->A) (i:num)) [3]
  proof
    let s be num->A;
    assume !(n:num).
               (s:num->A) ((SUC:num->num) (n:num)) <<
               (s:num->A) (n:num) [4];
    (!(x:num) (y:num) (z:num).
         (s:num->A) (y:num) << (s:num->A) (x:num) /\
         (s:num->A) (z:num) << (s:num->A) (y:num)
         ==> (s:num->A) (z:num) << (s:num->A) (x:num)) /\
    (!(j:num).
         (s:num->A) ((SUC:num->num) (j:num)) << (s:num->A) (j:num)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),2,4;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC TRANSITIVE_STEPWISE_LT),2,4,5;
  (?(s:num->A).
       !(n:num).
           (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num))
  ==> (?(s:num->A).
           !(i:num) (j:num).
               (i:num) < (j:num)
               ==> (s:num->A) (j:num) << (s:num->A) (i:num)) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),2,3;
  !(s:num->A).
      (!(i:num) (j:num).
           (i:num) < (j:num)
           ==> (s:num->A) (j:num) << (s:num->A) (i:num))
      ==> (!(n:num).
               (s:num->A) ((SUC:num->num) (n:num)) <<
               (s:num->A) (n:num)) [8]
  proof
    let s be num->A;
  qed by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [LT]),2;
  (?(s:num->A).
       !(i:num) (j:num).
           (i:num) < (j:num)
           ==> (s:num->A) (j:num) << (s:num->A) (i:num))
  ==> (?(s:num->A).
           !(n:num).
               (s:num->A) ((SUC:num->num) (n:num)) <<
               (s:num->A) (n:num)) [9]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),2,8;
  (?(s:num->A).
       !(n:num).
           (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num)) =
  (?(s:num->A).
       !(i:num) (j:num).
           (i:num) < (j:num)
           ==> (s:num->A) (j:num) << (s:num->A) (i:num)) [10]
    by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,7,9;
  ~(?(s:num->A).
        !(n:num).
            (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num)) =
  ~(?(s:num->A).
        !(i:num) (j:num).
            (i:num) < (j:num)
            ==> (s:num->A) (j:num) << (s:num->A) (i:num)) [11]
    by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),2,10;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [WF_DCHAIN]),2,11;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Equivalent to just *uniqueness* part of recursion.                        *)
(* ------------------------------------------------------------------------- *)

let WF_UREC = Miz3_inline.prove
 (`WF(<<) ==>
       !H. (!f g x. (!z. z << x ==> (f z = g z)) ==> (H f x = H g x))
            ==> !(f:A->B) g. (!x. f x = H f x) /\ (!x. g x = H g x)
                              ==> (f = g)`,
  ("@binding:wf.ml:73:4:WF_UREC:0", {miz|parameter << be A->A->bool;
(WF:(A->A->bool)->bool) ((<<):A->A->bool)
==> (!(H:(A->B)->A->B).
         (!(f:A->B) (g:A->B) (x:A).
              (!(z:A).
                   (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
              ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
                  (H:(A->B)->A->B) (g:A->B) (x:A))
         ==> (!(f:A->B) (g:A->B).
                  (!(x:A).
                       (f:A->B) (x:A) = (H:(A->B)->A->B) (f:A->B) (x:A)) /\
                  (!(x:A).
                       (g:A->B) (x:A) = (H:(A->B)->A->B) (g:A->B) (x:A))
                  ==> (f:A->B) = (g:A->B))) [1]
proof
  !(H:(A->B)->A->B) (f:A->B) (g:A->B).
      (!(x:A). (g:A->B) (x:A) = (H:(A->B)->A->B) (g:A->B) (x:A))
      ==> (!(x:A). (f:A->B) (x:A) = (H:(A->B)->A->B) (f:A->B) (x:A))
      ==> (!(f':A->B) (g':A->B) (x:A).
               (!(z:A).
                    (z:A) << (x:A)
                    ==> (f':A->B) (z:A) = (g':A->B) (z:A))
               ==> (H:(A->B)->A->B) (f':A->B) (x:A) =
                   (H:(A->B)->A->B) (g':A->B) (x:A))
      ==> (!(P:A->bool).
               (!(x:A).
                    (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
                    ==> (P:A->bool) (x:A))
               ==> (!(x:A). (P:A->bool) (x:A)))
      ==> (f:A->B) = (g:A->B) [2]
  proof
    let H be (A->B)->A->B;
    let f g be A->B;
    assume !(x:A). (g:A->B) (x:A) = (H:(A->B)->A->B) (g:A->B) (x:A) [3];
    assume !(x:A). (f:A->B) (x:A) = (H:(A->B)->A->B) (f:A->B) (x:A) [4];
    assume !(f:A->B) (g:A->B) (x:A).
               (!(z:A).
                    (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
               ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
                   (H:(A->B)->A->B) (g:A->B) (x:A) [5];
    assume !(P:A->bool).
               (!(x:A).
                    (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
                    ==> (P:A->bool) (x:A))
               ==> (!(x:A). (P:A->bool) (x:A)) [6];
    !(x:A).
        (!(y:A). (y:A) << (x:A) ==> (f:A->B) (y:A) = (g:A->B) (y:A))
        ==> (f:A->B) (x:A) = (g:A->B) (x:A) [7]
    proof
      let x be A;
      (H:(A->B)->A->B) (f:A->B) (x:A) = (H:(A->B)->A->B) (g:A->B) (x:A)
      ==> (f:A->B) (x:A) = (g:A->B) (x:A) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),6,5,4,3,8;
    !(x:A). (f:A->B) (x:A) = (g:A->B) (x:A) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),6,5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),6,5,4,3,9;
  (!(P:A->bool).
       (!(x:A).
            (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
            ==> (P:A->bool) (x:A))
       ==> (!(x:A). (P:A->bool) (x:A)))
  ==> (!(H:(A->B)->A->B).
           (!(f:A->B) (g:A->B) (x:A).
                (!(z:A).
                     (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
                ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
                    (H:(A->B)->A->B) (g:A->B) (x:A))
           ==> (!(f:A->B) (g:A->B).
                    (!(x:A).
                         (f:A->B) (x:A) =
                         (H:(A->B)->A->B) (f:A->B) (x:A)) /\
                    (!(x:A).
                         (g:A->B) (x:A) =
                         (H:(A->B)->A->B) (g:A->B) (x:A))
                    ==> (f:A->B) = (g:A->B))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_IND]),10;
|miz}));;

let WF_UREC_WF = Miz3_inline.prove
 (`(!H. (!f g x. (!z. z << x ==> (f z = g z)) ==> (H f x = H g x))
        ==> !(f:A->bool) g. (!x. f x = H f x) /\ (!x. g x = H g x)
                          ==> (f = g))
   ==> WF(<<)`,
  ("@binding:wf.ml:82:4:WF_UREC_WF:0", {miz|parameter << be A->A->bool;
(!(H:(A->bool)->A->bool).
     (!(f:A->bool) (g:A->bool) (x:A).
          (!(z:A).
               (z:A) << (x:A) ==> (f:A->bool) (z:A) = (g:A->bool) (z:A))
          ==> (H:(A->bool)->A->bool) (f:A->bool) (x:A) =
              (H:(A->bool)->A->bool) (g:A->bool) (x:A))
     ==> (!(f:A->bool) (g:A->bool).
              (!(x:A).
                   (f:A->bool) (x:A) =
                   (H:(A->bool)->A->bool) (f:A->bool) (x:A)) /\
              (!(x:A).
                   (g:A->bool) (x:A) =
                   (H:(A->bool)->A->bool) (g:A->bool) (x:A))
              ==> (f:A->bool) = (g:A->bool)))
==> (WF:(A->A->bool)->bool) ((<<):A->A->bool) [1]
proof
  (!(H:(A->bool)->A->bool).
       (!(f:A->bool) (g:A->bool) (x:A).
            (!(z:A).
                 (z:A) << (x:A)
                 ==> (f:A->bool) (z:A) = (g:A->bool) (z:A))
            ==> (H:(A->bool)->A->bool) (f:A->bool) (x:A) =
                (H:(A->bool)->A->bool) (g:A->bool) (x:A))
       ==> (!(f:A->bool) (g:A->bool).
                (!(x:A).
                     (f:A->bool) (x:A) =
                     (H:(A->bool)->A->bool) (f:A->bool) (x:A)) /\
                (!(x:A).
                     (g:A->bool) (x:A) =
                     (H:(A->bool)->A->bool) (g:A->bool) (x:A))
                ==> (f:A->bool) = (g:A->bool)))
  ==> (!(P:A->bool).
           (!(x:A).
                (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
                ==> (P:A->bool) (x:A))
           ==> (!(x:A). (P:A->bool) (x:A))) [2]
  proof
    assume !(H:(A->bool)->A->bool).
               (!(f:A->bool) (g:A->bool) (x:A).
                    (!(z:A).
                         (z:A) << (x:A)
                         ==> (f:A->bool) (z:A) = (g:A->bool) (z:A))
                    ==> (H:(A->bool)->A->bool) (f:A->bool) (x:A) =
                        (H:(A->bool)->A->bool) (g:A->bool) (x:A))
               ==> (!(f:A->bool) (g:A->bool).
                        (!(x:A).
                             (f:A->bool) (x:A) =
                             (H:(A->bool)->A->bool) (f:A->bool) (x:A)) /\
                        (!(x:A).
                             (g:A->bool) (x:A) =
                             (H:(A->bool)->A->bool) (g:A->bool) (x:A))
                        ==> (f:A->bool) = (g:A->bool)) [3];
    let P be A->bool;
    assume !(x:A).
               (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
               ==> (P:A->bool) (x:A) [4];
    !(f:A->bool) (g:A->bool) (x:A).
        (!(z:A).
             (z:A) << (x:A) ==> (f:A->bool) (z:A) = (g:A->bool) (z:A))
        ==> ((P:A->bool) (x:A) \/
             (!(z:A). (z:A) << (x:A) ==> (f:A->bool) (z:A))) =
            ((P:A->bool) (x:A) \/
             (!(z:A). (z:A) << (x:A) ==> (g:A->bool) (z:A))) [5]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
    ((!(x:A).
          (P:A->bool) (x:A) =
          ((P:A->bool) (x:A) \/
           (!(z:A). (z:A) << (x:A) ==> (P:A->bool) (z:A))))
     ==> (!(x:A). (P:A->bool) (x:A)))
    ==> (!(x:A). (P:A->bool) (x:A)) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
    ((!(x:A).
          (P:A->bool) (x:A) =
          ((P:A->bool) (x:A) \/
           (!(z:A). (z:A) << (x:A) ==> (P:A->bool) (z:A)))) /\
     (!(x:A).
          (\(x':A). (T:bool)) (x:A) =
          ((P:A->bool) (x:A) \/
           (!(z:A). (z:A) << (x:A) ==> (\(x':A). (T:bool)) (z:A))))
     ==> (P:A->bool) = (\(x:A). (T:bool)))
    ==> (!(x:A). (P:A->bool) (x:A)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM]),4,6;
    (!(f:A->bool) (g:A->bool).
         (!(x:A).
              (f:A->bool) (x:A) =
              ((P:A->bool) (x:A) \/
               (!(z:A). (z:A) << (x:A) ==> (f:A->bool) (z:A)))) /\
         (!(x:A).
              (g:A->bool) (x:A) =
              ((P:A->bool) (x:A) \/
               (!(z:A). (z:A) << (x:A) ==> (g:A->bool) (z:A))))
         ==> (f:A->bool) = (g:A->bool))
    ==> (!(x:A). (P:A->bool) (x:A)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "P:A->bool"; parse_term "\\x:A. T"]))),4,7;
    ((!(f:A->bool) (g:A->bool) (x:A).
          (!(z:A).
               (z:A) << (x:A) ==> (f:A->bool) (z:A) = (g:A->bool) (z:A))
          ==> ((P:A->bool) (x:A) \/
               (!(z:A). (z:A) << (x:A) ==> (f:A->bool) (z:A))) =
              ((P:A->bool) (x:A) \/
               (!(z:A). (z:A) << (x:A) ==> (g:A->bool) (z:A))))
     ==> (!(f:A->bool) (g:A->bool).
              (!(x:A).
                   (f:A->bool) (x:A) =
                   ((P:A->bool) (x:A) \/
                    (!(z:A). (z:A) << (x:A) ==> (f:A->bool) (z:A)))) /\
              (!(x:A).
                   (g:A->bool) (x:A) =
                   ((P:A->bool) (x:A) \/
                    (!(z:A). (z:A) << (x:A) ==> (g:A->bool) (z:A))))
              ==> (f:A->bool) = (g:A->bool)))
    ==> (!(x:A). (P:A->bool) (x:A)) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun t -> REWRITE_TAC [t])) (funpow 2 lhand)) snd)),4,5,8;
    ((!(f:A->bool) (g:A->bool) (x:A).
          (!(z:A).
               (z:A) << (x:A) ==> (f:A->bool) (z:A) = (g:A->bool) (z:A))
          ==> (\(f':A->bool) (x':A).
                   (P:A->bool) (x':A) \/
                   (!(z:A). (z:A) << (x':A) ==> (f':A->bool) (z:A)))
              (f:A->bool)
              (x:A) =
              (\(f':A->bool) (x':A).
                   (P:A->bool) (x':A) \/
                   (!(z:A). (z:A) << (x':A) ==> (f':A->bool) (z:A)))
              (g:A->bool)
              (x:A))
     ==> (!(f:A->bool) (g:A->bool).
              (!(x:A).
                   (f:A->bool) (x:A) =
                   (\(f':A->bool) (x':A).
                        (P:A->bool) (x':A) \/
                        (!(z:A).
                             (z:A) << (x':A) ==> (f':A->bool) (z:A)))
                   (f:A->bool)
                   (x:A)) /\
              (!(x:A).
                   (g:A->bool) (x:A) =
                   (\(f':A->bool) (x':A).
                        (P:A->bool) (x':A) \/
                        (!(z:A).
                             (z:A) << (x':A) ==> (f':A->bool) (z:A)))
                   (g:A->bool)
                   (x:A))
              ==> (f:A->bool) = (g:A->bool)))
    ==> (!(x:A). (P:A->bool) (x:A)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),4,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "\\f x. P(x:A) \\/ !z:A. z << x ==> f(z)")))),3,4,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_IND]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Stronger form of recursion with "inductive invariant" (Krstic/Matthews).  *)
(* ------------------------------------------------------------------------- *)

let WF_REC_INVARIANT = Miz3_inline.prove
 (`WF(<<)
   ==> !H S. (!f g x. (!z. z << x ==> (f z = g z) /\ S z (f z))
                      ==> (H f x = H g x) /\ S x (H f x))
             ==> ?f:A->B. !x. (f x = H f x)`,
  ("@binding:wf.ml:98:4:WF_REC_INVARIANT:0", {miz|parameter << be A->A->bool;
(WF:(A->A->bool)->bool) ((<<):A->A->bool)
==> (!(H:(A->B)->A->B) (S:A->B->bool).
         (!(f:A->B) (g:A->B) (x:A).
              (!(z:A).
                   (z:A) << (x:A)
                   ==> (f:A->B) (z:A) = (g:A->B) (z:A) /\
                       (S:A->B->bool) (z:A) ((f:A->B) (z:A)))
              ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
                  (H:(A->B)->A->B) (g:A->B) (x:A) /\
                  (S:A->B->bool) (x:A)
                  ((H:(A->B)->A->B) (f:A->B) (x:A)))
         ==> (?(f:A->B).
                  !(x:A).
                      (f:A->B) (x:A) = (H:(A->B)->A->B) (f:A->B) (x:A))) [1]
proof
  !(S:A->B->bool) (H:(A->B)->A->B).
      (!(f:A->B) (g:A->B) (x:A).
           (!(z:A).
                (z:A) << (x:A)
                ==> (f:A->B) (z:A) = (g:A->B) (z:A) /\
                    (S:A->B->bool) (z:A) ((f:A->B) (z:A)))
           ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
               (H:(A->B)->A->B) (g:A->B) (x:A) /\
               (S:A->B->bool) (x:A) ((H:(A->B)->A->B) (f:A->B) (x:A)))
      ==> (!(P:A->bool).
               (!(x:A).
                    (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
                    ==> (P:A->bool) (x:A))
               ==> (!(x:A). (P:A->bool) (x:A)))
      ==> (?(f:A->B).
               !(x:A). (f:A->B) (x:A) = (H:(A->B)->A->B) (f:A->B) (x:A)) [2]
  proof
    let S be A->B->bool;
    let H be (A->B)->A->B;
    assume !(f:A->B) (g:A->B) (x:A).
               (!(z:A).
                    (z:A) << (x:A)
                    ==> (f:A->B) (z:A) = (g:A->B) (z:A) /\
                        (S:A->B->bool) (z:A) ((f:A->B) (z:A)))
               ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
                   (H:(A->B)->A->B) (g:A->B) (x:A) /\
                   (S:A->B->bool) (x:A)
                   ((H:(A->B)->A->B) (f:A->B) (x:A)) [3];
    assume !(P:A->bool).
               (!(x:A).
                    (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
                    ==> (P:A->bool) (x:A))
               ==> (!(x:A). (P:A->bool) (x:A)) [4];
    !(R:A->B->bool).
        (!(a0:A) (a1:B).
             (R:A->B->bool) (a0:A) (a1:B) =
             (?(f:A->B).
                  (a1:B) = (H:(A->B)->A->B) (f:A->B) (a0:A) /\
                  (!(z:A).
                       (z:A) << (a0:A)
                       ==> (R:A->B->bool) (z:A) ((f:A->B) (z:A)))))
        ==> (!(R':A->B->bool).
                 (!(f:A->B) (x:A).
                      (!(z:A).
                           (z:A) << (x:A)
                           ==> (R':A->B->bool) (z:A) ((f:A->B) (z:A)))
                      ==> (R':A->B->bool) (x:A)
                          ((H:(A->B)->A->B) (f:A->B) (x:A)))
                 ==> (!(a0:A) (a1:B).
                          (R:A->B->bool) (a0:A) (a1:B)
                          ==> (R':A->B->bool) (a0:A) (a1:B)))
        ==> (!(f:A->B) (x:A).
                 (!(z:A).
                      (z:A) << (x:A)
                      ==> (R:A->B->bool) (z:A) ((f:A->B) (z:A)))
                 ==> (R:A->B->bool) (x:A)
                     ((H:(A->B)->A->B) (f:A->B) (x:A)))
        ==> (?(f:A->B).
                 !(x:A).
                     (f:A->B) (x:A) = (H:(A->B)->A->B) (f:A->B) (x:A)) [5]
    proof
      let R be A->B->bool;
      assume !(a0:A) (a1:B).
                 (R:A->B->bool) (a0:A) (a1:B) =
                 (?(f:A->B).
                      (a1:B) = (H:(A->B)->A->B) (f:A->B) (a0:A) /\
                      (!(z:A).
                           (z:A) << (a0:A)
                           ==> (R:A->B->bool) (z:A) ((f:A->B) (z:A)))) [6];
      assume !(R':A->B->bool).
                 (!(f:A->B) (x:A).
                      (!(z:A).
                           (z:A) << (x:A)
                           ==> (R':A->B->bool) (z:A) ((f:A->B) (z:A)))
                      ==> (R':A->B->bool) (x:A)
                          ((H:(A->B)->A->B) (f:A->B) (x:A)))
                 ==> (!(a0:A) (a1:B).
                          (R:A->B->bool) (a0:A) (a1:B)
                          ==> (R':A->B->bool) (a0:A) (a1:B)) [7];
      assume !(f:A->B) (x:A).
                 (!(z:A).
                      (z:A) << (x:A)
                      ==> (R:A->B->bool) (z:A) ((f:A->B) (z:A)))
                 ==> (R:A->B->bool) (x:A)
                     ((H:(A->B)->A->B) (f:A->B) (x:A)) [8];
      !(x:A).
          (!(y:A).
               (y:A) << (x:A)
               ==> (?!(y':B). (R:A->B->bool) (y:A) (y':B)))
          ==> (?!(y:B). (R:A->B->bool) (x:A) (y:B)) [9]
      proof
        let x be A;
        assume !(y:A).
                   (y:A) << (x:A)
                   ==> (?!(y':B). (R:A->B->bool) (y:A) (y':B)) [10];
        !(x:A) (y:B).
            (R:A->B->bool) (x:A) (y:B) ==> (S:A->B->bool) (x:A) (y:B) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),3,8,7,10;
        (!(x':A) (y:B).
             (R:A->B->bool) (x':A) (y:B)
             ==> (S:A->B->bool) (x':A) (y:B))
        ==> (?!(y:B).
                 ?(f:A->B).
                     (y:B) = (H:(A->B)->A->B) (f:A->B) (x:A) /\
                     (!(z:A).
                          (z:A) << (x:A)
                          ==> (R:A->B->bool) (z:A) ((f:A->B) (z:A)))) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),3,8,7,10;
        ?!(y:B).
            ?(f:A->B).
                (y:B) = (H:(A->B)->A->B) (f:A->B) (x:A) /\
                (!(z:A).
                     (z:A) << (x:A)
                     ==> (R:A->B->bool) (z:A) ((f:A->B) (z:A))) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x:A y:B. R x y ==> S x y") MP_TAC),3,8,7,10,11,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC BINDER_CONV [th])),3,8,7,6,10,13;
      !(x:A). ?!(y:B). (R:A->B->bool) (x:A) (y:B) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,3,8,7,6,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!x:A. ?!y:B. R x y") (fun th -> ASM_MESON_TAC [th])),4,3,8,7,6,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove_inductive_relations_exist\n    (parse_term \"!f:A->B x. (!z. z << x ==> R z (f z)) ==> R x (H f x)\") in\nX_CHOOSE_THEN (parse_term \"R:A->B->bool\") STRIP_ASSUME_TAC lemma"),4,3,5;
  (!(P:A->bool).
       (!(x:A).
            (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
            ==> (P:A->bool) (x:A))
       ==> (!(x:A). (P:A->bool) (x:A)))
  ==> (!(H:(A->B)->A->B) (S:A->B->bool).
           (!(f:A->B) (g:A->B) (x:A).
                (!(z:A).
                     (z:A) << (x:A)
                     ==> (f:A->B) (z:A) = (g:A->B) (z:A) /\
                         (S:A->B->bool) (z:A) ((f:A->B) (z:A)))
                ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
                    (H:(A->B)->A->B) (g:A->B) (x:A) /\
                    (S:A->B->bool) (x:A)
                    ((H:(A->B)->A->B) (f:A->B) (x:A)))
           ==> (?(f:A->B).
                    !(x:A).
                        (f:A->B) (x:A) =
                        (H:(A->B)->A->B) (f:A->B) (x:A))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_IND]),15;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Equivalent to just *existence* part of recursion.                         *)
(* ------------------------------------------------------------------------- *)

let WF_REC = Miz3_inline.prove
 (`WF(<<)
   ==> !H. (!f g x. (!z. z << x ==> (f z = g z)) ==> (H f x = H g x))
           ==> ?f:A->B. !x. f x = H f x`,
  ("@binding:wf.ml:116:4:WF_REC:0", {miz|parameter << be A->A->bool;
(WF:(A->A->bool)->bool) ((<<):A->A->bool)
==> (!(H:(A->B)->A->B).
         (!(f:A->B) (g:A->B) (x:A).
              (!(z:A).
                   (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
              ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
                  (H:(A->B)->A->B) (g:A->B) (x:A))
         ==> (?(f:A->B).
                  !(x:A).
                      (f:A->B) (x:A) = (H:(A->B)->A->B) (f:A->B) (x:A))) [1]
proof
  !(H:(A->B)->A->B).
      (!(f:A->B) (g:A->B) (x:A).
           (!(z:A). (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
           ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
               (H:(A->B)->A->B) (g:A->B) (x:A))
      ==> (WF:(A->A->bool)->bool) ((<<):A->A->bool)
      ==> (?(f:A->B).
               !(x:A). (f:A->B) (x:A) = (H:(A->B)->A->B) (f:A->B) (x:A)) [2]
  proof
    let H be (A->B)->A->B;
    assume !(f:A->B) (g:A->B) (x:A).
               (!(z:A).
                    (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
               ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
                   (H:(A->B)->A->B) (g:A->B) (x:A) [3];
    assume (WF:(A->A->bool)->bool) ((<<):A->A->bool) [4];
    !(f:A->B) (g:A->B) (x:A).
        (!(z:A).
             (z:A) << (x:A)
             ==> (f:A->B) (z:A) = (g:A->B) (z:A) /\
                 (\(x':A) (y:B). (T:bool)) (z:A) ((f:A->B) (z:A)))
        ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
            (H:(A->B)->A->B) (g:A->B) (x:A) /\
            (\(x':A) (y:B). (T:bool)) (x:A)
            ((H:(A->B)->A->B) (f:A->B) (x:A)) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    ?(S:A->B->bool).
        !(f:A->B) (g:A->B) (x:A).
            (!(z:A).
                 (z:A) << (x:A)
                 ==> (f:A->B) (z:A) = (g:A->B) (z:A) /\
                     (S:A->B->bool) (z:A) ((f:A->B) (z:A)))
            ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
                (H:(A->B)->A->B) (g:A->B) (x:A) /\
                (S:A->B->bool) (x:A) ((H:(A->B)->A->B) (f:A->B) (x:A)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\x:A y:B. T")),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MATCH_MP_TAC (MATCH_MP WF_REC_INVARIANT))),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let WF_REC_WF = Miz3_inline.prove
 (`(!H. (!f g x. (!z. z << x ==> (f z = g z)) ==> (H f x = H g x))
                 ==> ?f:A->num. !x. f x = H f x)
   ==> WF(<<)`,
  ("@binding:wf.ml:124:4:WF_REC_WF:0", {miz|parameter << be A->A->bool;
(!(H:(A->num)->A->num).
     (!(f:A->num) (g:A->num) (x:A).
          (!(z:A).
               (z:A) << (x:A) ==> (f:A->num) (z:A) = (g:A->num) (z:A))
          ==> (H:(A->num)->A->num) (f:A->num) (x:A) =
              (H:(A->num)->A->num) (g:A->num) (x:A))
     ==> (?(f:A->num).
              !(x:A).
                  (f:A->num) (x:A) =
                  (H:(A->num)->A->num) (f:A->num) (x:A)))
==> (WF:(A->A->bool)->bool) ((<<):A->A->bool) [1]
proof
  assume !(H:(A->num)->A->num).
             (!(f:A->num) (g:A->num) (x:A).
                  (!(z:A).
                       (z:A) << (x:A)
                       ==> (f:A->num) (z:A) = (g:A->num) (z:A))
                  ==> (H:(A->num)->A->num) (f:A->num) (x:A) =
                      (H:(A->num)->A->num) (g:A->num) (x:A))
             ==> (?(f:A->num).
                      !(x:A).
                          (f:A->num) (x:A) =
                          (H:(A->num)->A->num) (f:A->num) (x:A)) [2];
  !(x:num->A).
      (!(n:num).
           (x:num->A) ((SUC:num->num) (n:num)) << (x:num->A) (n:num))
      ==> (F:bool) [3]
  proof
    let x be num->A;
    assume !(n:num).
               (x:num->A) ((SUC:num->num) (n:num)) <<
               (x:num->A) (n:num) [4];
    !(n:num). ?(m:num). (x:num->A) (m:num) << (x:num->A) (n:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),2,4;
    !(n:num).
        (x:num->A) (@(m:num). (x:num->A) (m:num) << (x:num->A) (n:num)) <<
        (x:num->A) (n:num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (BINDER_CONV SELECT_CONV)),2,4,5;
    (!(n:num).
         (x:num->A)
         (@(m:num). (x:num->A) (m:num) << (x:num->A) (n:num)) <<
         (x:num->A) (n:num))
    ==> (F:bool) [7]
    proof
      assume !(n:num).
                 (x:num->A)
                 (@(m:num). (x:num->A) (m:num) << (x:num->A) (n:num)) <<
                 (x:num->A) (n:num) [8];
      !(f:A->num) (g:A->num) (x':A).
          (!(z:A).
               (z:A) << (x':A) ==> (f:A->num) (z:A) = (g:A->num) (z:A))
          ==> (if ?(p:num). (x':A) = (x:num->A) (p:num)
               then (SUC:num->num)
                    ((f:A->num)
                    ((x:num->A)
                    (@(m:num). (x:num->A) (m:num) << (x':A))))
               else 0) =
              (if ?(p:num). (x':A) = (x:num->A) (p:num)
               then (SUC:num->num)
                    ((g:A->num)
                    ((x:num->A)
                    (@(m:num). (x:num->A) (m:num) << (x':A))))
               else 0) [9]
      proof
        let f g be A->num;
        let x' be A;
        assume !(z:A).
                   (z:A) << (x':A)
                   ==> (f:A->num) (z:A) = (g:A->num) (z:A) [10];
        (?(p:num). (x':A) = (x:num->A) (p:num))
        ==> (SUC:num->num)
            ((f:A->num)
            ((x:num->A) (@(m:num). (x:num->A) (m:num) << (x':A)))) =
            (if (T:bool)
             then (SUC:num->num)
                  ((g:A->num)
                  ((x:num->A) (@(m:num). (x:num->A) (m:num) << (x':A))))
             else 0) [11]
        proof
          assume ?(p:num). (x':A) = (x:num->A) (p:num) [12];
          !(p:num).
              (?(p':num). (x:num->A) (p:num) = (x:num->A) (p':num))
              ==> (!(z:A).
                       (z:A) << (x:num->A) (p:num)
                       ==> (f:A->num) (z:A) = (g:A->num) (z:A))
              ==> (SUC:num->num)
                  ((f:A->num)
                  ((x:num->A)
                  (@(m:num). (x:num->A) (m:num) << (x:num->A) (p:num)))) =
                  (SUC:num->num)
                  ((g:A->num)
                  ((x:num->A)
                  (@(m:num). (x:num->A) (m:num) << (x:num->A) (p:num)))) [13]
          proof
            let p be num;
            assume ?(p':num). (x:num->A) (p:num) = (x:num->A) (p':num) [14];
            assume !(z:A).
                     (z:A) << (x:num->A) (p:num)
                     ==> (f:A->num) (z:A) = (g:A->num) (z:A) [15];
            (x:num->A)
            (@(m:num). (x:num->A) (m:num) << (x:num->A) (p:num)) <<
            (x:num->A) (p:num) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (FIRST_ASSUM MATCH_ACCEPT_TAC),2,4,8,15,14;
            (f:A->num)
            ((x:num->A)
            (@(m:num). (x:num->A) (m:num) << (x:num->A) (p:num))) =
            (g:A->num)
            ((x:num->A)
            (@(m:num). (x:num->A) (m:num) << (x:num->A) (p:num))) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),2,4,8,15,14,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),2,4,8,15,14,17;
          (SUC:num->num)
          ((f:A->num)
          ((x:num->A) (@(m:num). (x:num->A) (m:num) << (x':A)))) =
          (SUC:num->num)
          ((g:A->num)
          ((x:num->A) (@(m:num). (x:num->A) (m:num) << (x':A)))) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM (X_CHOOSE_THEN (parse_term "p:num") SUBST_ALL_TAC)),2,4,8,10,12,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),2,4,8,10,12,18;
        ~(?(p:num). (x':A) = (x:num->A) (p:num))
        ==> 0 =
            (if (F:bool)
             then (SUC:num->num)
                  ((g:A->num)
                  ((x:num->A) (@(m:num). (x:num->A) (m:num) << (x':A))))
             else 0) [19]
        proof
          assume ~(?(p:num). (x':A) = (x:num->A) (p:num)) [20];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC []),2,4,8,10,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,8,10,11,19;
      !(f:A->num) (g:A->num) (x':A).
          (!(z:A).
               (z:A) << (x':A) ==> (f:A->num) (z:A) = (g:A->num) (z:A))
          ==> (if ?(p:num). (x':A) = (x:num->A) (p:num)
               then (SUC:num->num)
                    ((f:A->num)
                    ((x:num->A)
                    (@(m:num). (x:num->A) (m:num) << (x':A))))
               else 0) =
              (if ?(p:num). (x':A) = (x:num->A) (p:num)
               then (SUC:num->num)
                    ((g:A->num)
                    ((x:num->A)
                    (@(m:num). (x:num->A) (m:num) << (x':A))))
               else 0) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),2,4,8,9;
      !(f:A->num).
          (!(x':A).
               (f:A->num) (x':A) =
               (if ?(p:num). (x':A) = (x:num->A) (p:num)
                then (SUC:num->num)
                     ((f:A->num)
                     ((x:num->A)
                     (@(m:num). (x:num->A) (m:num) << (x':A))))
                else 0))
          ==> (F:bool) [22]
      proof
        let f be A->num;
        !(n:num). ?(p:num). (x:num->A) (n:num) = (x:num->A) (p:num) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),2,4,8;
        (!(n:num).
             (f:A->num) ((x:num->A) (n:num)) =
             (SUC:num->num)
             ((f:A->num)
             ((x:num->A)
             (@(m:num). (x:num->A) (m:num) << (x:num->A) (n:num)))))
        ==> (F:bool) [24]
        proof
          assume !(n:num).
                     (f:A->num) ((x:num->A) (n:num)) =
                     (SUC:num->num)
                     ((f:A->num)
                     ((x:num->A)
                     (@(m:num).
                          (x:num->A) (m:num) << (x:num->A) (n:num)))) [25];
          !(n:num).
              ?(k:num).
                  (f:A->num) ((x:num->A) (k:num)) <
                  (f:A->num) ((x:num->A) (n:num)) [26]
          proof
            let n be num;
            (f:A->num)
            ((x:num->A)
            (@(m:num). (x:num->A) (m:num) << (x:num->A) (n:num))) <
            (SUC:num->num)
            ((f:A->num)
            ((x:num->A)
            (@(m:num). (x:num->A) (m:num) << (x:num->A) (n:num)))) [27]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [LT]),2,4,8,25;
            (f:A->num)
            ((x:num->A)
            (@(m:num). (x:num->A) (m:num) << (x:num->A) (n:num))) <
            (f:A->num) ((x:num->A) (n:num)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [th])),2,4,8,25,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "@m:num. x(m):A << x(n)")),2,4,8,25,28;
          (!(n:num).
               ?(k:num).
                   (f:A->num) ((x:num->A) (k:num)) <
                   (f:A->num) ((x:num->A) (n:num)))
          ==> (F:bool) [29]
          proof
            assume !(n:num).
                   ?(k:num).
                   (f:A->num) ((x:num->A) (k:num)) <
                   (f:A->num) ((x:num->A) (n:num)) [30];
            ~((?(n:num) (i:num).
                   (n:num) = (f:A->num) ((x:num->A) (i:num))) =
              (?(n:num).
                   (?(i:num).
                        (n:num) = (f:A->num) ((x:num->A) (i:num))) /\
                   (!(m:num).
                        (m:num) < (n:num)
                        ==> ~(?(i:num).
                                  (m:num) =
                                  (f:A->num) ((x:num->A) (i:num)))))) [31]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,4,8,25,30;
            (?(n:num).
                 (\(n':num).
                      ?(i:num).
                          (n':num) = (f:A->num) ((x:num->A) (i:num)))
                 (n:num)) =
            (?(n:num).
                 (\(n':num).
                      ?(i:num).
                          (n':num) = (f:A->num) ((x:num->A) (i:num)))
                 (n:num) /\
                 (!(m:num).
                      (m:num) < (n:num)
                      ==> ~(\(n':num).
                                ?(i:num).
                                    (n':num) =
                                    (f:A->num) ((x:num->A) (i:num)))
                           (m:num)))
            ==> (F:bool) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),2,4,8,25,30,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "\\n:num. ?i:num. n = f(x(i):A)") num_WOP)),2,4,8,25,30,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. ?k. f(x(k):A) < f(x(n))") ASSUME_TAC),2,4,8,25,26,29;
        ~(!(n:num).
              (f:A->num) ((x:num->A) (n:num)) =
              (SUC:num->num)
              ((f:A->num)
              ((x:num->A)
              (@(m:num). (x:num->A) (m:num) << (x:num->A) (n:num))))) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),2,4,8,24;
        (!(n:num).
             (f:A->num) ((x:num->A) (n:num)) =
             (if ?(p:num). (x:num->A) (n:num) = (x:num->A) (p:num)
              then (SUC:num->num)
                   ((f:A->num)
                   ((x:num->A)
                   (@(m:num). (x:num->A) (m:num) << (x:num->A) (n:num))))
              else 0))
        ==> (F:bool) [34] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n. ?p. (x:num->A) n = x p")
  (fun th -> REWRITE_TAC [th])),2,4,8,23,33;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (GEN (parse_term "n:num")))
     (SPEC (parse_term "(x:num->A) n")))),2,4,8,34;
      ~(?(f:A->num).
            !(x':A).
                (f:A->num) (x':A) =
                (if ?(p:num). (x':A) = (x:num->A) (p:num)
                 then (SUC:num->num)
                      ((f:A->num)
                      ((x:num->A)
                      (@(m:num). (x:num->A) (m:num) << (x':A))))
                 else 0)) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:A->num") MP_TAC)),2,4,8,22;
      (!(f:A->num) (g:A->num) (x':A).
           (!(z:A).
                (z:A) << (x':A) ==> (f:A->num) (z:A) = (g:A->num) (z:A))
           ==> (if ?(p:num). (x':A) = (x:num->A) (p:num)
                then (SUC:num->num)
                     ((f:A->num)
                     ((x:num->A)
                     (@(m:num). (x:num->A) (m:num) << (x':A))))
                else 0) =
               (if ?(p:num). (x':A) = (x:num->A) (p:num)
                then (SUC:num->num)
                     ((g:A->num)
                     ((x:num->A)
                     (@(m:num). (x:num->A) (m:num) << (x':A))))
                else 0)) /\
      ~(?(f:A->num).
            !(x':A).
                (f:A->num) (x':A) =
                (if ?(p:num). (x':A) = (x:num->A) (p:num)
                 then (SUC:num->num)
                      ((f:A->num)
                      ((x:num->A)
                      (@(m:num). (x:num->A) (m:num) << (x':A))))
                 else 0)) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),2,4,8,21,35;
      ((!(f:A->num) (g:A->num) (x':A).
            (!(z:A).
                 (z:A) << (x':A)
                 ==> (f:A->num) (z:A) = (g:A->num) (z:A))
            ==> (\(f':A->num) (y:A).
                     if ?(p:num). (y:A) = (x:num->A) (p:num)
                     then (SUC:num->num)
                          ((f':A->num)
                          ((x:num->A)
                          (@(m:num). (x:num->A) (m:num) << (y:A))))
                     else 0)
                (f:A->num)
                (x':A) =
                (\(f':A->num) (y:A).
                     if ?(p:num). (y:A) = (x:num->A) (p:num)
                     then (SUC:num->num)
                          ((f':A->num)
                          ((x:num->A)
                          (@(m:num). (x:num->A) (m:num) << (y:A))))
                     else 0)
                (g:A->num)
                (x':A))
       ==> (?(f:A->num).
                !(x':A).
                    (f:A->num) (x':A) =
                    (\(f':A->num) (y:A).
                         if ?(p:num). (y:A) = (x:num->A) (p:num)
                         then (SUC:num->num)
                              ((f':A->num)
                              ((x:num->A)
                              (@(m:num). (x:num->A) (m:num) << (y:A))))
                         else 0)
                    (f:A->num)
                    (x':A)))
      ==> (F:bool) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),2,4,8,36;
      (F:bool) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (SPEC
        (parse_term
           "\\f:A->num. \\y:A. if ?p:num. y = x(p)\n                     then SUC(f(x(@m. x(m) << y)))\n                     else 0")))),2,4,8,37;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),2,4,8,38;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!n. (x:num->A)(@m. x(m) << x(n)) << x(n)")
  ASSUME_TAC),2,4,6,7;
  ~(?(s:num->A).
        !(n:num).
            (s:num->A) ((SUC:num->num) (n:num)) << (s:num->A) (n:num)) [39]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "x:num->A"))),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [WF_DCHAIN]),2,39;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Combine the two versions of the recursion theorem.                        *)
(* ------------------------------------------------------------------------- *)

let WF_EREC = Miz3_inline.prove
 (`WF(<<) ==>
       !H. (!f g x. (!z. z << x ==> (f z = g z)) ==> (H f x = H g x))
            ==> ?!f:A->B. !x. f x = H f x`,
  ("@binding:wf.ml:155:4:WF_EREC:0", {miz|parameter << be A->A->bool;
(WF:(A->A->bool)->bool) ((<<):A->A->bool)
==> (!(H:(A->B)->A->B).
         (!(f:A->B) (g:A->B) (x:A).
              (!(z:A).
                   (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
              ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
                  (H:(A->B)->A->B) (g:A->B) (x:A))
         ==> (?!(f:A->B).
                  !(x:A).
                      (f:A->B) (x:A) = (H:(A->B)->A->B) (f:A->B) (x:A))) [1] by MESON_TAC [WF_REC; WF_UREC];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Defining a recursive function via an existence condition.                 *)
(* ------------------------------------------------------------------------- *)

let WF_REC_EXISTS = Miz3_inline.prove
 (`WF((<<):A->A->bool)
   ==> !P. (!f g x y. (!z. z << x ==> f z = g z) ==> (P f x y <=> P g x y)) /\
           (!f x. (!z. z << x ==> P f z (f z)) ==> ?y. P f x y)
           ==> ?f:A->B. !x. P f x (f x)`,
  ("@binding:wf.ml:165:4:WF_REC_EXISTS:0", {miz|parameter << be A->A->bool;
(WF:(A->A->bool)->bool) ((<<):A->A->bool)
==> (!(P:(A->B)->A->B->bool).
         (!(f:A->B) (g:A->B) (x:A) (y:B).
              (!(z:A).
                   (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
              ==> (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B) =
                  (P:(A->B)->A->B->bool) (g:A->B) (x:A) (y:B)) /\
         (!(f:A->B) (x:A).
              (!(z:A).
                   (z:A) << (x:A)
                   ==> (P:(A->B)->A->B->bool) (f:A->B) (z:A)
                       ((f:A->B) (z:A)))
              ==> (?(y:B). (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B)))
         ==> (?(f:A->B).
                  !(x:A).
                      (P:(A->B)->A->B->bool) (f:A->B) (x:A)
                      ((f:A->B) (x:A)))) [1]
proof
  !(P:(A->B)->A->B->bool).
      (!(f:A->B) (x:A).
           (!(z:A).
                (z:A) << (x:A)
                ==> (P:(A->B)->A->B->bool) (f:A->B) (z:A)
                    ((f:A->B) (z:A)))
           ==> (?(y:B). (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B)))
      ==> (!(f:A->B) (g:A->B) (x:A) (y:B).
               (!(z:A).
                    (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
               ==> (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B) =
                   (P:(A->B)->A->B->bool) (g:A->B) (x:A) (y:B))
      ==> (WF:(A->A->bool)->bool) ((<<):A->A->bool)
      ==> (?(f:A->B).
               !(x:A).
                   (P:(A->B)->A->B->bool) (f:A->B) (x:A)
                   ((f:A->B) (x:A))) [2]
  proof
    let P be (A->B)->A->B->bool;
    assume !(f:A->B) (x:A).
               (!(z:A).
                    (z:A) << (x:A)
                    ==> (P:(A->B)->A->B->bool) (f:A->B) (z:A)
                        ((f:A->B) (z:A)))
               ==> (?(y:B).
                        (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B)) [3];
    assume !(f:A->B) (g:A->B) (x:A) (y:B).
               (!(z:A).
                    (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
               ==> (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B) =
                   (P:(A->B)->A->B->bool) (g:A->B) (x:A) (y:B) [4];
    assume (WF:(A->A->bool)->bool) ((<<):A->A->bool) [5];
    !(f:A->B) (g:A->B) (x:A).
        (!(z:A). (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
        ==> (@(y:B). (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B)) =
            (@(y:B). (P:(A->B)->A->B->bool) (g:A->B) (x:A) (y:B)) [6]
    proof
      let f g be A->B;
      let x be A;
      assume !(z:A). (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A) [7];
      !(y:B).
          (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B) =
          (P:(A->B)->A->B->bool) (g:A->B) (x:A) (y:B) [8]
      proof
        let y be B;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,7,7;
      (\(y:B). (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B)) =
      (\(y:B). (P:(A->B)->A->B->bool) (g:A->B) (x:A) (y:B)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABS_TAC),5,4,3,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,7,9;
    ?(f:A->B).
        !(x:A).
            (f:A->B) (x:A) =
            (@(y:B). (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B)) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP WF_REC))),5,4,3,6;
    !(f:A->B).
        (!(x:A).
             (f:A->B) (x:A) =
             (@(y:B). (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B)))
        ==> (!(x:A).
                 (P:(A->B)->A->B->bool) (f:A->B) (x:A) ((f:A->B) (x:A))) [11]
    proof
      let f be A->B;
      (!(x:A).
           (@(y:B). (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B)) =
           (f:A->B) (x:A))
      ==> (!(x:A).
               (P:(A->B)->A->B->bool) (f:A->B) (x:A)
               (@(y:B). (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B))) [12]
      proof
        assume !(x:A).
                   (@(y:B).
                        (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B)) =
                   (f:A->B) (x:A) [13];
        !(x:A).
            (!(y:A).
                 (y:A) << (x:A)
                 ==> (?(y':B).
                          (P:(A->B)->A->B->bool) (f:A->B) (y:A) (y':B)))
            ==> (?(y:B). (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B)) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,13;
        !(x:A). ?(y:B). (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (GEN_REWRITE_RULE I [WF_IND]))),5,4,3,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC (BINDER_CONV SELECT_CONV)),5,4,3,13,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (ONCE_REWRITE_TAC [th]) (ASSUME_TAC (GSYM th)))),5,4,3,12;
    (?(f:A->B).
         !(x:A).
             (f:A->B) (x:A) =
             (@(y:B). (P:(A->B)->A->B->bool) (f:A->B) (x:A) (y:B)))
    ==> (?(f:A->B).
             !(x:A).
                 (P:(A->B)->A->B->bool) (f:A->B) (x:A) ((f:A->B) (x:A))) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,4,3,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?f:A->B. !x. f x = @y. P f x y") MP_TAC),5,4,3,10,16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some preservation theorems for wellfoundedness.                           *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("<<<",(12,"right"));;

let WF_SUBSET = Miz3_inline.prove
 (`!(<<) (<<<). (!(x:A) y. x << y ==> x <<< y) /\ WF(<<<) ==> WF(<<)`,
  ("@binding:wf.ml:188:4:WF_SUBSET:0", {miz|!(v:A->A->bool) (v':A->A->bool).
    (!(x:A) (y:A).
         (v:A->A->bool) (x:A) (y:A) ==> (v':A->A->bool) (x:A) (y:A)) /\
    (WF:(A->A->bool)->bool) (v':A->A->bool)
    ==> (WF:(A->A->bool)->bool) (v:A->A->bool) [1]
proof
  !(v:A->A->bool) (v':A->A->bool).
      (!(x:A) (y:A).
           (v':A->A->bool) (x:A) (y:A) ==> (v:A->A->bool) (x:A) (y:A)) /\
      (WF:(A->A->bool)->bool) (v:A->A->bool)
      ==> (WF:(A->A->bool)->bool) (v':A->A->bool) [2]
  proof
    let <<< << be A->A->bool;
    (!(x:A) (y:A). (x:A) << (y:A) ==> (x:A) <<< (y:A))
    ==> (WF:(A->A->bool)->bool) ((<<<):A->A->bool)
    ==> (WF:(A->A->bool)->bool) ((<<):A->A->bool) [3]
    proof
      assume !(x:A) (y:A). (x:A) << (y:A) ==> (x:A) <<< (y:A) [4];
      (!(P:A->bool).
           (?(x:A). (P:A->bool) (x:A))
           ==> (?(x:A).
                    (P:A->bool) (x:A) /\
                    (!(y:A). (y:A) <<< (x:A) ==> ~(P:A->bool) (y:A))))
      ==> (!(P:A->bool).
               (?(x:A). (P:A->bool) (x:A))
               ==> (?(x:A).
                        (P:A->bool) (x:A) /\
                        (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A)))) [5]
      proof
        assume !(P:A->bool).
                   (?(x:A). (P:A->bool) (x:A))
                   ==> (?(x:A).
                            (P:A->bool) (x:A) /\
                            (!(y:A).
                                 (y:A) <<< (x:A) ==> ~(P:A->bool) (y:A))) [6];
        let P be A->bool;
        (!(x:A) (y:A). (x:A) << (y:A) ==> (x:A) <<< (y:A))
        ==> (?(x:A).
                 (P:A->bool) (x:A) /\
                 (!(y:A). (y:A) <<< (x:A) ==> ~(P:A->bool) (y:A)))
        ==> (?(x:A).
                 (P:A->bool) (x:A) /\
                 (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A))) [7]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),6;
        (?(x:A).
             (P:A->bool) (x:A) /\
             (!(y:A). (y:A) <<< (x:A) ==> ~(P:A->bool) (y:A)))
        ==> (?(x:A).
                 (P:A->bool) (x:A) /\
                 (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A))) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "!(x:A) (y:A). x << y ==> x <<< y")),4,6,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,6,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [WF]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let WF_RESTRICT = Miz3_inline.prove
 (`!(<<) P:A->bool. WF(<<) ==> WF(\x y. P x /\ P y /\ x << y)`,
  ("@binding:wf.ml:195:4:WF_RESTRICT:0", {miz|!(v:A->A->bool) (P:A->bool).
    (WF:(A->A->bool)->bool) (v:A->A->bool)
    ==> (WF:(A->A->bool)->bool)
        (\(x:A) (y:A).
             (P:A->bool) (x:A) /\
             (P:A->bool) (y:A) /\
             (v:A->A->bool) (x:A) (y:A)) [1]
proof
  !(P:A->bool) (v:A->A->bool).
      (WF:(A->A->bool)->bool) (v:A->A->bool)
      ==> (WF:(A->A->bool)->bool)
          (\(x:A) (y:A).
               (P:A->bool) (x:A) /\
               (P:A->bool) (y:A) /\
               (v:A->A->bool) (x:A) (y:A)) [2]
  proof
    let P be A->bool;
    let << be A->A->bool;
    !(x:A) (y:A).
    (\(x':A) (y':A).
         (P:A->bool) (x':A) /\ (P:A->bool) (y':A) /\ (x':A) << (y':A))
    (x:A)
    (y:A)
    ==> (x:A) << (y:A) [3] by SIMP_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] WF_SUBSET)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let WF_MEASURE_GEN = Miz3_inline.prove
 (`!(<<) (m:A->B). WF(<<) ==> WF(\x x'. m x << m x')`,
  ("@binding:wf.ml:200:4:WF_MEASURE_GEN:0", {miz|!(v:B->B->bool) (m:A->B).
    (WF:(B->B->bool)->bool) (v:B->B->bool)
    ==> (WF:(A->A->bool)->bool)
        (\(x:A) (x':A).
             (v:B->B->bool) ((m:A->B) (x:A)) ((m:A->B) (x':A))) [1]
proof
  let << be B->B->bool;
  let m be A->B;
  !(P:A->bool) (x:A).
      (!(x':A).
           (!(y:A).
                (m:A->B) (y:A) << (m:A->B) (x':A) ==> (P:A->bool) (y:A))
           ==> (P:A->bool) (x':A))
      ==> (!(P':B->bool).
               (!(x':B).
                    (!(y:B). (y:B) << (x':B) ==> (P':B->bool) (y:B))
                    ==> (P':B->bool) (x':B))
               ==> (!(x':B). (P':B->bool) (x':B)))
      ==> (P:A->bool) (x:A) [2]
  proof
    let P be A->bool;
    let x be A;
    assume !(x:A).
               (!(y:A).
                    (m:A->B) (y:A) << (m:A->B) (x:A)
                    ==> (P:A->bool) (y:A))
               ==> (P:A->bool) (x:A) [3];
    assume !(P:B->bool).
               (!(x:B).
                    (!(y:B). (y:B) << (x:B) ==> (P:B->bool) (y:B))
                    ==> (P:B->bool) (x:B))
               ==> (!(x:B). (P:B->bool) (x:B)) [4];
    (!(x':A).
         (!(y:A).
              (m:A->B) (y:A) << (m:A->B) (x':A) ==> (P:A->bool) (y:A))
         ==> (P:A->bool) (x':A))
    ==> ((!(x':B).
              (!(y:B).
                   (y:B) << (x':B)
                   ==> (!(x'':A).
                            (m:A->B) (x'':A) = (y:B)
                            ==> (P:A->bool) (x'':A)))
              ==> (!(x'':A).
                       (m:A->B) (x'':A) = (x':B)
                       ==> (P:A->bool) (x'':A)))
         ==> (!(x':B) (x'':A).
                  (m:A->B) (x'':A) = (x':B) ==> (P:A->bool) (x'':A)))
    ==> (P:A->bool) (x:A) [5] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
    (!(x':A).
         (!(y:A).
              (m:A->B) (y:A) << (m:A->B) (x':A) ==> (P:A->bool) (y:A))
         ==> (P:A->bool) (x':A))
    ==> ((!(x':B).
              (!(y:B).
                   (y:B) << (x':B)
                   ==> (\(y':B).
                            !(x'':A).
                                (m:A->B) (x'':A) = (y':B)
                                ==> (P:A->bool) (x'':A))
                       (y:B))
              ==> (\(y:B).
                       !(x'':A).
                           (m:A->B) (x'':A) = (y:B)
                           ==> (P:A->bool) (x'':A))
                  (x':B))
         ==> (!(x':B).
                  (\(y:B).
                       !(x'':A).
                           (m:A->B) (x'':A) = (y:B)
                           ==> (P:A->bool) (x'':A))
                  (x':B)))
    ==> (P:A->bool) (x:A) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),4,5;
    ((!(x':B).
          (!(y:B).
               (y:B) << (x':B)
               ==> (\(y':B).
                        !(x'':A).
                            (m:A->B) (x'':A) = (y':B)
                            ==> (P:A->bool) (x'':A))
                   (y:B))
          ==> (\(y:B).
                   !(x'':A).
                       (m:A->B) (x'':A) = (y:B) ==> (P:A->bool) (x'':A))
              (x':B))
     ==> (!(x':B).
              (\(y:B).
                   !(x'':A).
                       (m:A->B) (x'':A) = (y:B) ==> (P:A->bool) (x'':A))
              (x':B)))
    ==> (P:A->bool) (x:A) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "!x. (!y. (m:A->B) y << m x ==> P y) ==> P x")),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (SPEC (parse_term "\\y:B. !x:A. (m(x) = y) ==> P x")))),4,3,7;
  (!(P:B->bool).
       (!(x:B).
            (!(y:B). (y:B) << (x:B) ==> (P:B->bool) (y:B))
            ==> (P:B->bool) (x:B))
       ==> (!(x:B). (P:B->bool) (x:B)))
  ==> (!(P:A->bool).
           (!(x:A).
                (!(y:A).
                     (m:A->B) (y:A) << (m:A->B) (x:A)
                     ==> (P:A->bool) (y:A))
                ==> (P:A->bool) (x:A))
           ==> (!(x:A). (P:A->bool) (x:A))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_IND]),8;
|miz}));;

let WF_LEX_DEPENDENT = Miz3_inline.prove
 (`!R:A->A->bool S:A->B->B->bool. WF(R) /\ (!a. WF(S a))
         ==> WF(\(r1,s1) (r2,s2). R r1 r2 \/ (r1 = r2) /\ S r1 s1 s2)`,
  ("@binding:wf.ml:207:4:WF_LEX_DEPENDENT:0", {miz|!(R:A->A->bool) (S:A->B->B->bool).
    (WF:(A->A->bool)->bool) (R:A->A->bool) /\
    (!(a:A). (WF:(B->B->bool)->bool) ((S:A->B->B->bool) (a:A)))
    ==> (WF:(A#B->A#B->bool)->bool)
        (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
             (R:A->A->bool) (r1:A) (r2:A) \/
             (r1:A) = (r2:A) /\ (S:A->B->B->bool) (r1:A) (s1:B) (s2:B)) [1]
proof
  let R be A->A->bool;
  let S be A->B->B->bool;
  (!(a:A) (P:B->bool).
       (?(x:B). (P:B->bool) (x:B))
       ==> (?(x:B).
                (P:B->bool) (x:B) /\
                (!(y:B).
                     (S:A->B->B->bool) (a:A) (y:B) (x:B)
                     ==> ~(P:B->bool) (y:B))))
  ==> (!(P:A->bool).
           (?(x:A). (P:A->bool) (x:A))
           ==> (?(x:A).
                    (P:A->bool) (x:A) /\
                    (!(y:A).
                         (R:A->A->bool) (y:A) (x:A)
                         ==> ~(P:A->bool) (y:A))))
  ==> (!(P:A#B->bool).
           (?(x:A#B). (P:A#B->bool) (x:A#B))
           ==> (?(x:A#B).
                    (P:A#B->bool) (x:A#B) /\
                    (!(y:A#B).
                         (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                              (R:A->A->bool) (r1:A) (r2:A) \/
                              (r1:A) = (r2:A) /\
                              (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                         (y:A#B)
                         (x:A#B)
                         ==> ~(P:A#B->bool) (y:A#B)))) [2]
  proof
    assume !(a:A) (P:B->bool).
               (?(x:B). (P:B->bool) (x:B))
               ==> (?(x:B).
                        (P:B->bool) (x:B) /\
                        (!(y:B).
                             (S:A->B->B->bool) (a:A) (y:B) (x:B)
                             ==> ~(P:B->bool) (y:B))) [3];
    assume !(P:A->bool).
               (?(x:A). (P:A->bool) (x:A))
               ==> (?(x:A).
                        (P:A->bool) (x:A) /\
                        (!(y:A).
                             (R:A->A->bool) (y:A) (x:A)
                             ==> ~(P:A->bool) (y:A))) [4];
    let P be A#B->bool;
    !(a0:A) (b0:B).
        (P:A#B->bool) ((a0:A),(b0:B))
        ==> (?(x:A#B).
                 (P:A#B->bool) (x:A#B) /\
                 (!(y:A#B).
                      (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                           (R:A->A->bool) (r1:A) (r2:A) \/
                           (r1:A) = (r2:A) /\
                           (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                      (y:A#B)
                      (x:A#B)
                      ==> ~(P:A#B->bool) (y:A#B))) [5]
    proof
      let a0 be A;
      let b0 be B;
      assume (P:A#B->bool) ((a0:A),(b0:B)) [6];
      !(a:A).
          (!(y:A).
               (R:A->A->bool) (y:A) (a:A)
               ==> ~(?(b:B). (P:A#B->bool) ((y:A),(b:B))))
          ==> (?(b:B). (P:A#B->bool) ((a:A),(b:B)))
          ==> (?(x:A#B).
                   (P:A#B->bool) (x:A#B) /\
                   (!(y:A#B).
                        (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                             (R:A->A->bool) (r1:A) (r2:A) \/
                             (r1:A) = (r2:A) /\
                             (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                        (y:A#B)
                        (x:A#B)
                        ==> ~(P:A#B->bool) (y:A#B))) [7]
      proof
        let a be A;
        assume !(y:A).
                   (R:A->A->bool) (y:A) (a:A)
                   ==> ~(?(b:B). (P:A#B->bool) ((y:A),(b:B))) [8];
        !(b1:B).
            (P:A#B->bool) ((a:A),(b1:B))
            ==> (?(x:A#B).
                     (P:A#B->bool) (x:A#B) /\
                     (!(y:A#B).
                          (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                               (R:A->A->bool) (r1:A) (r2:A) \/
                               (r1:A) = (r2:A) /\
                               (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                          (y:A#B)
                          (x:A#B)
                          ==> ~(P:A#B->bool) (y:A#B))) [9]
        proof
          let b1 be B;
          assume (P:A#B->bool) ((a:A),(b1:B)) [10];
          !(b:B).
              (!(y:B).
                   (S:A->B->B->bool) (a:A) (y:B) (b:B)
                   ==> ~(P:A#B->bool) ((a:A),(y:B)))
              ==> (P:A#B->bool) ((a:A),(b:B))
              ==> (?(x:A#B).
                       (P:A#B->bool) (x:A#B) /\
                       (!(y:A#B).
                            (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                                 (R:A->A->bool) (r1:A) (r2:A) \/
                                 (r1:A) = (r2:A) /\
                                 (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                            (y:A#B)
                            (x:A#B)
                            ==> ~(P:A#B->bool) (y:A#B))) [11]
          proof
            let b be B;
            assume !(y:B).
                       (S:A->B->B->bool) (a:A) (y:B) (b:B)
                       ==> ~(P:A#B->bool) ((a:A),(y:B)) [12];
            assume (P:A#B->bool) ((a:A),(b:B)) [13];
            !(p1:A) (p2:B).
                (R:A->A->bool) (p1:A) (a:A) \/
                (p1:A) = (a:A) /\ (S:A->B->B->bool) (p1:A) (p2:B) (b:B)
                ==> ~(P:A#B->bool) ((p1:A),(p2:B)) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,8,10,12,13;
            !(y:A#B).
                (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                     (R:A->A->bool) (r1:A) (r2:A) \/
                     (r1:A) = (r2:A) /\
                     (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                (y:A#B)
                ((a:A),(b:B))
                ==> ~(P:A#B->bool) (y:A#B) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM]),6,8,10,12,13,14;
            (P:A#B->bool) ((a:A),(b:B)) /\
            (!(y:A#B).
                 (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                      (R:A->A->bool) (r1:A) (r2:A) \/
                      (r1:A) = (r2:A) /\
                      (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                 (y:A#B)
                 ((a:A),(b:B))
                 ==> ~(P:A#B->bool) (y:A#B)) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,8,10,12,13,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(a:A,b:B)")),6,8,10,12,13,16;
          (?(x:B).
               (P:A#B->bool) ((a:A),(x:B)) /\
               (!(y:B).
                    (S:A->B->B->bool) (a:A) (y:B) (x:B)
                    ==> ~(P:A#B->bool) ((a:A),(y:B))))
          ==> (?(x:A#B).
                   (P:A#B->bool) (x:A#B) /\
                   (!(y:A#B).
                        (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                             (R:A->A->bool) (r1:A) (r2:A) \/
                             (r1:A) = (r2:A) /\
                             (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                        (y:A#B)
                        (x:A#B)
                        ==> ~(P:A#B->bool) (y:A#B))) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "b:B") (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))),6,8,10,11;
          ((P:A#B->bool) ((a:A),(b1:B))
           ==> (?(x:B).
                    (P:A#B->bool) ((a:A),(x:B)) /\
                    (!(y:B).
                         (S:A->B->B->bool) (a:A) (y:B) (x:B)
                         ==> ~(P:A#B->bool) ((a:A),(y:B)))))
          ==> (?(x:A#B).
                   (P:A#B->bool) (x:A#B) /\
                   (!(y:A#B).
                        (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                             (R:A->A->bool) (r1:A) (r2:A) \/
                             (r1:A) = (r2:A) /\
                             (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                        (y:A#B)
                        (x:A#B)
                        ==> ~(P:A#B->bool) (y:A#B))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,8,10,18;
          (!(x:B).
               (P:A#B->bool) ((a:A),(x:B))
               ==> (?(x':B).
                        (P:A#B->bool) ((a:A),(x':B)) /\
                        (!(y:B).
                             (S:A->B->B->bool) (a:A) (y:B) (x':B)
                             ==> ~(P:A#B->bool) ((a:A),(y:B)))))
          ==> (?(x:A#B).
                   (P:A#B->bool) (x:A#B) /\
                   (!(y:A#B).
                        (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                             (R:A->A->bool) (r1:A) (r2:A) \/
                             (r1:A) = (r2:A) /\
                             (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                        (y:A#B)
                        (x:A#B)
                        ==> ~(P:A#B->bool) (y:A#B))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "b1:B")))),6,8,10,19;
          ((?(x:B). (\(b:B). (P:A#B->bool) ((a:A),(b:B))) (x:B))
           ==> (?(x:B).
                    (\(b:B). (P:A#B->bool) ((a:A),(b:B))) (x:B) /\
                    (!(y:B).
                         (S:A->B->B->bool) (a:A) (y:B) (x:B)
                         ==> ~(\(b:B). (P:A#B->bool) ((a:A),(b:B)))
                              (y:B))))
          ==> (?(x:A#B).
                   (P:A#B->bool) (x:A#B) /\
                   (!(y:A#B).
                        (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                             (R:A->A->bool) (r1:A) (r2:A) \/
                             (r1:A) = (r2:A) /\
                             (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                        (y:A#B)
                        (x:A#B)
                        ==> ~(P:A#B->bool) (y:A#B))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),6,8,10,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL [parse_term "a:A"; parse_term "\\b. (P:A#B->bool) (a,b)"]))),3,6,8,10,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "b1:B"))),3,6,8,9;
      (?(x:A).
           (?(b:B). (P:A#B->bool) ((x:A),(b:B))) /\
           (!(y:A).
                (R:A->A->bool) (y:A) (x:A)
                ==> ~(?(b:B). (P:A#B->bool) ((y:A),(b:B)))))
      ==> (?(x:A#B).
               (P:A#B->bool) (x:A#B) /\
               (!(y:A#B).
                    (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                         (R:A->A->bool) (r1:A) (r2:A) \/
                         (r1:A) = (r2:A) /\
                         (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                    (y:A#B)
                    (x:A#B)
                    ==> ~(P:A#B->bool) (y:A#B))) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "a:A") (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))),3,6,7;
      ((P:A#B->bool) ((a0:A),(b0:B))
       ==> (?(x:A).
                (?(b:B). (P:A#B->bool) ((x:A),(b:B))) /\
                (!(y:A).
                     (R:A->A->bool) (y:A) (x:A)
                     ==> ~(?(b:B). (P:A#B->bool) ((y:A),(b:B))))))
      ==> (?(x:A#B).
               (P:A#B->bool) (x:A#B) /\
               (!(y:A#B).
                    (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                         (R:A->A->bool) (r1:A) (r2:A) \/
                         (r1:A) = (r2:A) /\
                         (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                    (y:A#B)
                    (x:A#B)
                    ==> ~(P:A#B->bool) (y:A#B))) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,6,22;
      (!(x:A) (b:B).
           (P:A#B->bool) ((x:A),(b:B))
           ==> (?(x':A).
                    (?(b':B). (P:A#B->bool) ((x':A),(b':B))) /\
                    (!(y:A).
                         (R:A->A->bool) (y:A) (x':A)
                         ==> ~(?(b':B). (P:A#B->bool) ((y:A),(b':B))))))
      ==> (?(x:A#B).
               (P:A#B->bool) (x:A#B) /\
               (!(y:A#B).
                    (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                         (R:A->A->bool) (r1:A) (r2:A) \/
                         (r1:A) = (r2:A) /\
                         (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                    (y:A#B)
                    (x:A#B)
                    ==> ~(P:A#B->bool) (y:A#B))) [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "a0:A"; parse_term "b0:B"]))),3,6,23;
      ((?(x:A). (\(a:A). ?(b:B). (P:A#B->bool) ((a:A),(b:B))) (x:A))
       ==> (?(x:A).
                (\(a:A). ?(b:B). (P:A#B->bool) ((a:A),(b:B))) (x:A) /\
                (!(y:A).
                     (R:A->A->bool) (y:A) (x:A)
                     ==> ~(\(a:A). ?(b:B). (P:A#B->bool) ((a:A),(b:B)))
                          (y:A))))
      ==> (?(x:A#B).
               (P:A#B->bool) (x:A#B) /\
               (!(y:A#B).
                    (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                         (R:A->A->bool) (r1:A) (r2:A) \/
                         (r1:A) = (r2:A) /\
                         (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                    (y:A#B)
                    (x:A#B)
                    ==> ~(P:A#B->bool) (y:A#B))) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),3,6,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "\\a:A. ?b:B. P(a,b)")))),4,3,6,25;
    !(p1:A) (p2:B).
        (P:A#B->bool) ((p1:A),(p2:B))
        ==> (?(x:A#B).
                 (P:A#B->bool) (x:A#B) /\
                 (!(y:A#B).
                      (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                           (R:A->A->bool) (r1:A) (r2:A) \/
                           (r1:A) = (r2:A) /\
                           (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                      (y:A#B)
                      (x:A#B)
                      ==> ~(P:A#B->bool) (y:A#B))) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a0:A"; parse_term "b0:B"]),4,3,5;
    !(x:A#B).
        (P:A#B->bool) (x:A#B)
        ==> (?(x':A#B).
                 (P:A#B->bool) (x':A#B) /\
                 (!(y:A#B).
                      (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                           (R:A->A->bool) (r1:A) (r2:A) \/
                           (r1:A) = (r2:A) /\
                           (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                      (y:A#B)
                      (x':A#B)
                      ==> ~(P:A#B->bool) (y:A#B))) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC I [FORALL_PAIR_THM]),4,3,27;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,3,28;
  (!(P:A->bool).
       (?(x:A). (P:A->bool) (x:A))
       ==> (?(x:A).
                (P:A->bool) (x:A) /\
                (!(y:A).
                     (R:A->A->bool) (y:A) (x:A) ==> ~(P:A->bool) (y:A)))) /\
  (!(a:A) (P:B->bool).
       (?(x:B). (P:B->bool) (x:B))
       ==> (?(x:B).
                (P:B->bool) (x:B) /\
                (!(y:B).
                     (S:A->B->B->bool) (a:A) (y:B) (x:B)
                     ==> ~(P:B->bool) (y:B))))
  ==> (!(P:A#B->bool).
           (?(x:A#B). (P:A#B->bool) (x:A#B))
           ==> (?(x:A#B).
                    (P:A#B->bool) (x:A#B) /\
                    (!(y:A#B).
                         (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
                              (R:A->A->bool) (r1:A) (r2:A) \/
                              (r1:A) = (r2:A) /\
                              (S:A->B->B->bool) (r1:A) (s1:B) (s2:B))
                         (y:A#B)
                         (x:A#B)
                         ==> ~(P:A#B->bool) (y:A#B)))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF]),30;
|miz}));;

let WF_LEX = Miz3_inline.prove
 (`!R:A->A->bool S:B->B->bool. WF(R) /\ WF(S)
         ==> WF(\(r1,s1) (r2,s2). R r1 r2 \/ (r1 = r2) /\ S s1 s2)`,
  ("@binding:wf.ml:226:4:WF_LEX:0", {miz|!(R:A->A->bool) (S:B->B->bool).
    (WF:(A->A->bool)->bool) (R:A->A->bool) /\
    (WF:(B->B->bool)->bool) (S:B->B->bool)
    ==> (WF:(A#B->A#B->bool)->bool)
        (\((r1:A),(s1:B)) ((r2:A),(s2:B)).
             (R:A->A->bool) (r1:A) (r2:A) \/
             (r1:A) = (r2:A) /\ (S:B->B->bool) (s1:B) (s2:B)) [1] by SIMP_TAC [WF_LEX_DEPENDENT; ETA_AX];
|miz}));;

let WF_POINTWISE = Miz3_inline.prove
 (`WF((<<) :A->A->bool) /\ WF((<<<) :B->B->bool)
   ==> WF(\(x1,y1) (x2,y2). x1 << x2 /\ y1 <<< y2)`,
  ("@binding:wf.ml:231:4:WF_POINTWISE:0", {miz|parameter << be A->A->bool;
parameter <<< be B->B->bool;
(WF:(A->A->bool)->bool) ((<<):A->A->bool) /\
(WF:(B->B->bool)->bool) ((<<<):B->B->bool)
==> (WF:(A#B->A#B->bool)->bool)
    (\((x1:A),(y1:B)) ((x2:A),(y2:B)).
         (x1:A) << (x2:A) /\ (y1:B) <<< (y2:B)) [1]
proof
  (WF:(B->B->bool)->bool) ((<<<):B->B->bool)
  ==> (WF:(A->A->bool)->bool) ((<<):A->A->bool)
  ==> (WF:(A#B->A#B->bool)->bool)
      (\((x1:A),(y1:B)) ((x2:A),(y2:B)).
           (x1:A) << (x2:A) /\ (y1:B) <<< (y2:B)) [2]
  proof
    assume (WF:(B->B->bool)->bool) ((<<<):B->B->bool) [3];
    assume (WF:(A->A->bool)->bool) ((<<):A->A->bool) [4];
    !(p1:A) (p2:B) (p1':A) (p2':B).
        (p1:A) << (p1':A) /\ (p2:B) <<< (p2':B)
        ==> (p1:A) << (p1':A) \/ (p1:A) = (p1':A) /\ (p2:B) <<< (p2':B) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC TAUT),4,3;
    !(x:A#B) (y:A#B).
        (\((x1:A),(y1:B)) ((x2:A),(y2:B)).
             (x1:A) << (x2:A) /\ (y1:B) <<< (y2:B))
        (x:A#B)
        (y:A#B)
        ==> (\((x1:A),(y1:B)) ((x2:A),(y2:B)).
                 (x1:A) << (x2:A) \/
                 (x1:A) = (x2:A) /\ (y1:B) <<< (y2:B))
            (x:A#B)
            (y:A#B) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM]),4,3,5;
    (WF:(A->A->bool)->bool) ((<<):A->A->bool) /\
    (WF:(B->B->bool)->bool) ((<<<):B->B->bool) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
    (WF:(A#B->A#B->bool)->bool)
    (\((x1:A),(y1:B)) ((x2:A),(y2:B)).
         (x1:A) << (x2:A) \/ (x1:A) = (x2:A) /\ (y1:B) <<< (y2:B)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC WF_LEX),4,3,7;
    (!(x:A#B) (y:A#B).
         (\((x1:A),(y1:B)) ((x2:A),(y2:B)).
              (x1:A) << (x2:A) /\ (y1:B) <<< (y2:B))
         (x:A#B)
         (y:A#B)
         ==> (\((x1:A),(y1:B)) ((x2:A),(y2:B)).
                  (x1:A) << (x2:A) \/
                  (x1:A) = (x2:A) /\ (y1:B) <<< (y2:B))
             (x:A#B)
             (y:A#B)) /\
    (WF:(A#B->A#B->bool)->bool)
    (\((x1:A),(y1:B)) ((x2:A),(y2:B)).
         (x1:A) << (x2:A) \/ (x1:A) = (x2:A) /\ (y1:B) <<< (y2:B)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,6,8;
    ?(v:A#B->A#B->bool).
        (!(x:A#B) (y:A#B).
             (\((x1:A),(y1:B)) ((x2:A),(y2:B)).
                  (x1:A) << (x2:A) /\ (y1:B) <<< (y2:B))
             (x:A#B)
             (y:A#B)
             ==> (v:A#B->A#B->bool) (x:A#B) (y:A#B)) /\
        (WF:(A#B->A#B->bool)->bool) (v:A#B->A#B->bool) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\(x1,y1) (x2,y2). x1 << x2 \\/ (x1:A = x2) /\\ (y1:B) <<< (y2:B)")),4,3,9;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC WF_SUBSET),4,3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Wellfoundedness properties of natural numbers.                            *)
(* ------------------------------------------------------------------------- *)

let WF_num = Miz3_inline.prove
 (`WF(<)`,
  ("@binding:wf.ml:244:4:WF_num:0", {miz|(WF:(num->num->bool)->bool) ((<):num->num->bool) [1] by REWRITE_TAC [WF_IND; num_WF];
|miz}));;

let WF_REC_num = Miz3_inline.prove
 (`!H. (!f g n. (!m. m < n ==> (f m = g m)) ==> (H f n = H g n))
        ==> ?f:num->A. !n. f n = H f n`,
  ("@binding:wf.ml:248:4:WF_REC_num:0", {miz|!(H:(num->A)->num->A).
    (!(f:num->A) (g:num->A) (n:num).
         (!(m:num).
              (m:num) < (n:num)
              ==> (f:num->A) (m:num) = (g:num->A) (m:num))
         ==> (H:(num->A)->num->A) (f:num->A) (n:num) =
             (H:(num->A)->num->A) (g:num->A) (n:num))
    ==> (?(f:num->A).
             !(n:num).
                 (f:num->A) (n:num) =
                 (H:(num->A)->num->A) (f:num->A) (n:num)) [1] by MATCH_ACCEPT_TAC (MATCH_MP WF_REC WF_num);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Natural number measures (useful in program verification).                 *)
(* ------------------------------------------------------------------------- *)

let MEASURE = new_definition
  `MEASURE (m:A->num) = \x y. m(x) < m(y)`;;

let WF_MEASURE = Miz3_inline.prove
 (`!m:A->num. WF(MEASURE m)`,
  ("@binding:wf.ml:260:4:WF_MEASURE:0", {miz|!(m:A->num).
    (WF:(A->A->bool)->bool) ((MEASURE:(A->num)->A->A->bool) (m:A->num)) [1]
proof
  let m be A->num;
  (WF:(num->num->bool)->bool) ((<):num->num->bool) [2]
    by MATCH_ACCEPT_TAC WF_num;
  (WF:(A->A->bool)->bool)
  (\(x:A) (y:A). (m:A->num) (x:A) < (m:A->num) (y:A)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WF_MEASURE_GEN),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEASURE]),3;
|miz}));;

let MEASURE_LE = Miz3_inline.prove
 (`!m:A->num. (!y. MEASURE m y a ==> MEASURE m y b) <=> m(a) <= m(b)`,
  ("@binding:wf.ml:266:4:MEASURE_LE:0", {miz|parameter a b be A;
!(m:A->num).
    (!(y:A).
         (MEASURE:(A->num)->A->A->bool) (m:A->num) (y:A) (a:A)
         ==> (MEASURE:(A->num)->A->A->bool) (m:A->num) (y:A) (b:A)) =
    ((m:A->num) (a:A) <= (m:A->num) (b:A)) [1]
proof
  !(m:A->num).
      (!(y:A).
           (m:A->num) (y:A) < (m:A->num) (a:A)
           ==> (m:A->num) (y:A) < (m:A->num) (b:A)) =
      ((m:A->num) (a:A) <= (m:A->num) (b:A)) [2]
    by MESON_TAC [NOT_LE; LTE_TRANS; LT_REFL];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEASURE]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Trivially, a WF relation is irreflexive and antisymmetric.                *)
(* ------------------------------------------------------------------------- *)

let WF_ANTISYM = Miz3_inline.prove
 (`!(<<) x y:A. WF(<<) ==> ~(x << y /\ y << x)`,
  ("@binding:wf.ml:274:4:WF_ANTISYM:0", {miz|!(v:A->A->bool) (x:A) (y:A).
    (WF:(A->A->bool)->bool) (v:A->A->bool)
    ==> ~((v:A->A->bool) (x:A) (y:A) /\ (v:A->A->bool) (y:A) (x:A)) [1]
proof
  !(x:A) (y:A) (v:A->A->bool).
      (v:A->A->bool) (y:A) (x:A)
      ==> (v:A->A->bool) (x:A) (y:A)
      ==> (WF:(A->A->bool)->bool) (v:A->A->bool)
      ==> (F:bool) [2]
  proof
    let x y be A;
    let << be A->A->bool;
    assume (y:A) << (x:A) [3];
    assume (x:A) << (y:A) [4];
    assume (WF:(A->A->bool)->bool) ((<<):A->A->bool) [5];
    ((?(x':A). (\(z:A). (z:A) = (x:A) \/ (z:A) = (y:A)) (x':A))
     ==> (?(x':A).
              (\(z:A). (z:A) = (x:A) \/ (z:A) = (y:A)) (x':A) /\
              (!(y':A).
                   (y':A) << (x':A)
                   ==> ~(\(z:A). (z:A) = (x:A) \/ (z:A) = (y:A)) (y':A))))
    ==> (F:bool) [6] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,3;
    (!(P:A->bool).
         (?(x:A). (P:A->bool) (x:A))
         ==> (?(x:A).
                  (P:A->bool) (x:A) /\
                  (!(y:A). (y:A) << (x:A) ==> ~(P:A->bool) (y:A))))
    ==> (F:bool) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\z:A. z = x \\/ z = y")))),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [WF]))),5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let WF_REFL = Miz3_inline.prove
 (`!x:A. WF(<<) ==> ~(x << x)`,
  ("@binding:wf.ml:281:4:WF_REFL:0", {miz|parameter << be A->A->bool;
!(x:A). (WF:(A->A->bool)->bool) ((<<):A->A->bool) ==> ~((x:A) << (x:A)) [1] by MESON_TAC [WF_ANTISYM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Even more trivially, the everywhere-false relation is wellfounded.        *)
(* ------------------------------------------------------------------------- *)

let WF_FALSE = Miz3_inline.prove
 (`WF(\x y:A. F)`,
  ("@binding:wf.ml:289:4:WF_FALSE:0", {miz|(WF:(A->A->bool)->bool) (\(x:A) (y:A). (F:bool)) [1] by REWRITE_TAC [WF];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The Nash-Williams minimal bad sequence argument for some predicate `bad`  *)
(* that is a "safety property" in the Lamport/Alpern/Schneider sense.        *)
(* ------------------------------------------------------------------------- *)

let MINIMAL_BAD_SEQUENCE = Miz3_inline.prove
 (`!(<<) (bad:(num->A)->bool).
        WF(<<) /\
        (!x. ~bad x ==> ?n. !y. (!k. k < n ==> y k = x k) ==> ~bad y) /\
        (?x. bad x)
         ==> ?y. bad y /\
                 !z n. bad z /\ (!k. k < n ==> z k = y k) ==> ~(z n << y n)`,
  ("@binding:wf.ml:298:4:MINIMAL_BAD_SEQUENCE:0", {miz|!(v:A->A->bool) (bad:(num->A)->bool).
    (WF:(A->A->bool)->bool) (v:A->A->bool) /\
    (!(x:num->A).
         ~(bad:(num->A)->bool) (x:num->A)
         ==> (?(n:num).
                  !(y:num->A).
                      (!(k:num).
                           (k:num) < (n:num)
                           ==> (y:num->A) (k:num) = (x:num->A) (k:num))
                      ==> ~(bad:(num->A)->bool) (y:num->A))) /\
    (?(x:num->A). (bad:(num->A)->bool) (x:num->A))
    ==> (?(y:num->A).
             (bad:(num->A)->bool) (y:num->A) /\
             (!(z:num->A) (n:num).
                  (bad:(num->A)->bool) (z:num->A) /\
                  (!(k:num).
                       (k:num) < (n:num)
                       ==> (z:num->A) (k:num) = (y:num->A) (k:num))
                  ==> ~(v:A->A->bool) ((z:num->A) (n:num))
                       ((y:num->A) (n:num)))) [1]
proof
  !(bad:(num->A)->bool) (v:A->A->bool).
      (WF:(A->A->bool)->bool) (v:A->A->bool) /\
      (!(x:num->A).
           ~(bad:(num->A)->bool) (x:num->A)
           ==> (?(n:num).
                    !(y:num->A).
                        (!(k:num).
                             (k:num) < (n:num)
                             ==> (y:num->A) (k:num) =
                                 (x:num->A) (k:num))
                        ==> ~(bad:(num->A)->bool) (y:num->A))) /\
      (?(x:num->A). (bad:(num->A)->bool) (x:num->A))
      ==> (?(y:num->A).
               (bad:(num->A)->bool) (y:num->A) /\
               (!(z:num->A) (n:num).
                    (bad:(num->A)->bool) (z:num->A) /\
                    (!(k:num).
                         (k:num) < (n:num)
                         ==> (z:num->A) (k:num) = (y:num->A) (k:num))
                    ==> ~(v:A->A->bool) ((z:num->A) (n:num))
                         ((y:num->A) (n:num)))) [2]
  proof
    let bad be (num->A)->bool;
    let << be A->A->bool;
    assume (WF:(A->A->bool)->bool) ((<<):A->A->bool) /\
           (!(x:num->A).
                ~(bad:(num->A)->bool) (x:num->A)
                ==> (?(n:num).
                         !(y:num->A).
                             (!(k:num).
                                  (k:num) < (n:num)
                                  ==> (y:num->A) (k:num) =
                                      (x:num->A) (k:num))
                             ==> ~(bad:(num->A)->bool) (y:num->A))) /\
           (?(x:num->A). (bad:(num->A)->bool) (x:num->A)) [3];
    !(x:num->A) (n:num).
        (!(z:num).
             (z:num) < (n:num)
             ==> (?(y:num->A).
                      (bad:(num->A)->bool) (y:num->A) /\
                      (!(k:num).
                           (k:num) < (z:num)
                           ==> (y:num->A) (k:num) = (x:num->A) (k:num)) /\
                      (y:num->A) (z:num) = (x:num->A) (z:num)) /\
                 (!(z':num->A).
                      (bad:(num->A)->bool) (z':num->A) /\
                      (!(k:num).
                           (k:num) < (z:num)
                           ==> (z':num->A) (k:num) = (x:num->A) (k:num))
                      ==> ~((z':num->A) (z:num) << (x:num->A) (z:num))))
        ==> (?(y:A).
                 (?(y':num->A).
                      (bad:(num->A)->bool) (y':num->A) /\
                      (!(k:num).
                           (k:num) < (n:num)
                           ==> (y':num->A) (k:num) = (x:num->A) (k:num)) /\
                      (y':num->A) (n:num) = (y:A)) /\
                 (!(z:num->A).
                      (bad:(num->A)->bool) (z:num->A) /\
                      (!(k:num).
                           (k:num) < (n:num)
                           ==> (z:num->A) (k:num) = (x:num->A) (k:num))
                      ==> ~((z:num->A) (n:num) << (y:A)))) [4]
    proof
      let x be num->A;
      let n be num;
      assume !(z:num).
                 (z:num) < (n:num)
                 ==> (?(y:num->A).
                          (bad:(num->A)->bool) (y:num->A) /\
                          (!(k:num).
                               (k:num) < (z:num)
                               ==> (y:num->A) (k:num) =
                                   (x:num->A) (k:num)) /\
                          (y:num->A) (z:num) = (x:num->A) (z:num)) /\
                     (!(z':num->A).
                          (bad:(num->A)->bool) (z':num->A) /\
                          (!(k:num).
                               (k:num) < (z:num)
                               ==> (z':num->A) (k:num) =
                                   (x:num->A) (k:num))
                          ==> ~((z':num->A) (z:num) <<
                                (x:num->A) (z:num))) [5];
      (!(z:num).
           (z:num) < 0
           ==> (?(y:num->A).
                    (bad:(num->A)->bool) (y:num->A) /\
                    (!(k:num).
                         (k:num) < (z:num)
                         ==> (y:num->A) (k:num) = (x:num->A) (k:num)) /\
                    (y:num->A) (z:num) = (x:num->A) (z:num)) /\
               (!(z':num->A).
                    (bad:(num->A)->bool) (z':num->A) /\
                    (!(k:num).
                         (k:num) < (z:num)
                         ==> (z':num->A) (k:num) = (x:num->A) (k:num))
                    ==> ~((z':num->A) (z:num) << (x:num->A) (z:num)))) /\
      (WF:(A->A->bool)->bool) ((<<):A->A->bool) /\
      (!(x':num->A).
           ~(bad:(num->A)->bool) (x':num->A)
           ==> (?(n:num).
                    !(y:num->A).
                        (!(k:num).
                             (k:num) < (n:num)
                             ==> (y:num->A) (k:num) =
                                 (x':num->A) (k:num))
                        ==> ~(bad:(num->A)->bool) (y:num->A))) /\
      (?(x':num->A). (bad:(num->A)->bool) (x':num->A))
      ==> (?(y:num->A).
               (bad:(num->A)->bool) (y:num->A) /\
               (!(k:num).
                    (k:num) < 0
                    ==> (y:num->A) (k:num) = (x:num->A) (k:num))) [6]
        by SIMP_TAC [LT];
      !(n:num).
          ((!(z:num).
                (z:num) < (n:num)
                ==> (?(y:num->A).
                         (bad:(num->A)->bool) (y:num->A) /\
                         (!(k:num).
                              (k:num) < (z:num)
                              ==> (y:num->A) (k:num) =
                                  (x:num->A) (k:num)) /\
                         (y:num->A) (z:num) = (x:num->A) (z:num)) /\
                    (!(z':num->A).
                         (bad:(num->A)->bool) (z':num->A) /\
                         (!(k:num).
                              (k:num) < (z:num)
                              ==> (z':num->A) (k:num) =
                                  (x:num->A) (k:num))
                         ==> ~((z':num->A) (z:num) <<
                               (x:num->A) (z:num)))) /\
           (WF:(A->A->bool)->bool) ((<<):A->A->bool) /\
           (!(x':num->A).
                ~(bad:(num->A)->bool) (x':num->A)
                ==> (?(n':num).
                         !(y:num->A).
                             (!(k:num).
                                  (k:num) < (n':num)
                                  ==> (y:num->A) (k:num) =
                                      (x':num->A) (k:num))
                             ==> ~(bad:(num->A)->bool) (y:num->A))) /\
           (?(x':num->A). (bad:(num->A)->bool) (x':num->A))
           ==> (?(y:num->A).
                    (bad:(num->A)->bool) (y:num->A) /\
                    (!(k:num).
                         (k:num) < (n:num)
                         ==> (y:num->A) (k:num) = (x:num->A) (k:num))))
          ==> (!(z:num).
                   (z:num) < (SUC:num->num) (n:num)
                   ==> (?(y:num->A).
                            (bad:(num->A)->bool) (y:num->A) /\
                            (!(k:num).
                                 (k:num) < (z:num)
                                 ==> (y:num->A) (k:num) =
                                     (x:num->A) (k:num)) /\
                            (y:num->A) (z:num) = (x:num->A) (z:num)) /\
                       (!(z':num->A).
                            (bad:(num->A)->bool) (z':num->A) /\
                            (!(k:num).
                                 (k:num) < (z:num)
                                 ==> (z':num->A) (k:num) =
                                     (x:num->A) (k:num))
                            ==> ~((z':num->A) (z:num) <<
                                  (x:num->A) (z:num)))) /\
              (WF:(A->A->bool)->bool) ((<<):A->A->bool) /\
              (!(x':num->A).
                   ~(bad:(num->A)->bool) (x':num->A)
                   ==> (?(n':num).
                            !(y:num->A).
                                (!(k:num).
                                     (k:num) < (n':num)
                                     ==> (y:num->A) (k:num) =
                                         (x':num->A) (k:num))
                                ==> ~(bad:(num->A)->bool) (y:num->A))) /\
              (?(x':num->A). (bad:(num->A)->bool) (x':num->A))
          ==> (?(y:num->A).
                   (bad:(num->A)->bool) (y:num->A) /\
                   (!(k:num).
                        (k:num) < (SUC:num->num) (n:num)
                        ==> (y:num->A) (k:num) = (x:num->A) (k:num))) [7]
      proof
        let n be num;
        assume (!(z:num).
                    (z:num) < (n:num)
                    ==> (?(y:num->A).
                             (bad:(num->A)->bool) (y:num->A) /\
                             (!(k:num).
                                  (k:num) < (z:num)
                                  ==> (y:num->A) (k:num) =
                                      (x:num->A) (k:num)) /\
                             (y:num->A) (z:num) = (x:num->A) (z:num)) /\
                        (!(z':num->A).
                             (bad:(num->A)->bool) (z':num->A) /\
                             (!(k:num).
                                  (k:num) < (z:num)
                                  ==> (z':num->A) (k:num) =
                                      (x:num->A) (k:num))
                             ==> ~((z':num->A) (z:num) <<
                                   (x:num->A) (z:num)))) /\
               (WF:(A->A->bool)->bool) ((<<):A->A->bool) /\
               (!(x':num->A).
                    ~(bad:(num->A)->bool) (x':num->A)
                    ==> (?(n':num).
                             !(y:num->A).
                                 (!(k:num).
                                      (k:num) < (n':num)
                                      ==> (y:num->A) (k:num) =
                                          (x':num->A) (k:num))
                                 ==> ~(bad:(num->A)->bool) (y:num->A))) /\
               (?(x':num->A). (bad:(num->A)->bool) (x':num->A))
               ==> (?(y:num->A).
                        (bad:(num->A)->bool) (y:num->A) /\
                        (!(k:num).
                             (k:num) < (n:num)
                             ==> (y:num->A) (k:num) =
                                 (x:num->A) (k:num))) [8];
        (!(z:num).
             (z:num) = (n:num) \/ (z:num) < (n:num)
             ==> (?(y:num->A).
                      (bad:(num->A)->bool) (y:num->A) /\
                      (!(k:num).
                           (k:num) < (z:num)
                           ==> (y:num->A) (k:num) = (x:num->A) (k:num)) /\
                      (y:num->A) (z:num) = (x:num->A) (z:num)) /\
                 (!(z':num->A).
                      (bad:(num->A)->bool) (z':num->A) /\
                      (!(k:num).
                           (k:num) < (z:num)
                           ==> (z':num->A) (k:num) = (x:num->A) (k:num))
                      ==> ~((z':num->A) (z:num) << (x:num->A) (z:num)))) /\
        (WF:(A->A->bool)->bool) ((<<):A->A->bool) /\
        (!(x':num->A).
             ~(bad:(num->A)->bool) (x':num->A)
             ==> (?(n':num).
                      !(y:num->A).
                          (!(k:num).
                               (k:num) < (n':num)
                               ==> (y:num->A) (k:num) =
                                   (x':num->A) (k:num))
                          ==> ~(bad:(num->A)->bool) (y:num->A))) /\
        (?(x':num->A). (bad:(num->A)->bool) (x':num->A))
        ==> (?(y:num->A).
                 (bad:(num->A)->bool) (y:num->A) /\
                 (!(k:num).
                      (k:num) = (n:num) \/ (k:num) < (n:num)
                      ==> (y:num->A) (k:num) = (x:num->A) (k:num))) [9]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [LT]),8,9;
      !(n:num).
          (!(z:num).
               (z:num) < (n:num)
               ==> (?(y:num->A).
                        (bad:(num->A)->bool) (y:num->A) /\
                        (!(k:num).
                             (k:num) < (z:num)
                             ==> (y:num->A) (k:num) =
                                 (x:num->A) (k:num)) /\
                        (y:num->A) (z:num) = (x:num->A) (z:num)) /\
                   (!(z':num->A).
                        (bad:(num->A)->bool) (z':num->A) /\
                        (!(k:num).
                             (k:num) < (z:num)
                             ==> (z':num->A) (k:num) =
                                 (x:num->A) (k:num))
                        ==> ~((z':num->A) (z:num) <<
                              (x:num->A) (z:num)))) /\
          (WF:(A->A->bool)->bool) ((<<):A->A->bool) /\
          (!(x':num->A).
               ~(bad:(num->A)->bool) (x':num->A)
               ==> (?(n':num).
                        !(y:num->A).
                            (!(k:num).
                                 (k:num) < (n':num)
                                 ==> (y:num->A) (k:num) =
                                     (x':num->A) (k:num))
                            ==> ~(bad:(num->A)->bool) (y:num->A))) /\
          (?(x':num->A). (bad:(num->A)->bool) (x':num->A))
          ==> (?(y:num->A).
                   (bad:(num->A)->bool) (y:num->A) /\
                   (!(k:num).
                        (k:num) < (n:num)
                        ==> (y:num->A) (k:num) = (x:num->A) (k:num))) [10]
        by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),6,7;
      (!(z:num).
           (z:num) < (n:num)
           ==> (?(y:num->A).
                    (bad:(num->A)->bool) (y:num->A) /\
                    (!(k:num).
                         (k:num) < (z:num)
                         ==> (y:num->A) (k:num) = (x:num->A) (k:num)) /\
                    (y:num->A) (z:num) = (x:num->A) (z:num)) /\
               (!(z':num->A).
                    (bad:(num->A)->bool) (z':num->A) /\
                    (!(k:num).
                         (k:num) < (z:num)
                         ==> (z':num->A) (k:num) = (x:num->A) (k:num))
                    ==> ~((z':num->A) (z:num) << (x:num->A) (z:num)))) /\
      (WF:(A->A->bool)->bool) ((<<):A->A->bool) /\
      (!(x':num->A).
           ~(bad:(num->A)->bool) (x':num->A)
           ==> (?(n':num).
                    !(y:num->A).
                        (!(k:num).
                             (k:num) < (n':num)
                             ==> (y:num->A) (k:num) =
                                 (x':num->A) (k:num))
                        ==> ~(bad:(num->A)->bool) (y:num->A))) /\
      (?(x':num->A). (bad:(num->A)->bool) (x':num->A))
      ==> (?(y:num->A).
               (bad:(num->A)->bool) (y:num->A) /\
               (!(k:num).
                    (k:num) < (n:num)
                    ==> (y:num->A) (k:num) = (x:num->A) (k:num))) [11]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),10;
      ?(y:num->A).
          (bad:(num->A)->bool) (y:num->A) /\
          (!(k:num).
               (k:num) < (n:num)
               ==> (y:num->A) (k:num) = (x:num->A) (k:num)) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,5,11;
      (!(P:(num->A)->bool).
           (?(x':num->A). (P:(num->A)->bool) (x':num->A))
           ==> (?(x':num->A).
                    (P:(num->A)->bool) (x':num->A) /\
                    (!(y:num->A).
                         (y:num->A) (n:num) << (x':num->A) (n:num)
                         ==> ~(P:(num->A)->bool) (y:num->A))))
      ==> (?(y:num->A).
               ((bad:(num->A)->bool) (y:num->A) /\
                (!(k:num).
                     (k:num) < (n:num)
                     ==> (y:num->A) (k:num) = (x:num->A) (k:num))) /\
               (!(z:num->A).
                    (z:num->A) (n:num) << (y:num->A) (n:num)
                    ==> ~((bad:(num->A)->bool) (z:num->A) /\
                          (!(k:num).
                               (k:num) < (n:num)
                               ==> (z:num->A) (k:num) =
                                   (x:num->A) (k:num))))) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN MATCH_MP_TAC),3,5,12;
      (WF:((num->A)->(num->A)->bool)->bool)
      (\(x':num->A) (x'':num->A).
           (x':num->A) (n:num) << (x'':num->A) (n:num))
      ==> (?(y:num->A).
               ((bad:(num->A)->bool) (y:num->A) /\
                (!(k:num).
                     (k:num) < (n:num)
                     ==> (y:num->A) (k:num) = (x:num->A) (k:num))) /\
               (!(z:num->A).
                    (z:num->A) (n:num) << (y:num->A) (n:num)
                    ==> ~((bad:(num->A)->bool) (z:num->A) /\
                          (!(k:num).
                               (k:num) < (n:num)
                               ==> (z:num->A) (k:num) =
                                   (x:num->A) (k:num))))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [WF]),3,5,13;
      ((WF:(A->A->bool)->bool) ((<<):A->A->bool)
       ==> (WF:((num->A)->(num->A)->bool)->bool)
           (\(x':num->A) (x'':num->A).
                (\(x''':num->A). (x''':num->A) (n:num)) (x':num->A) <<
                (\(x''':num->A). (x''':num->A) (n:num)) (x'':num->A)))
      ==> (?(y:num->A).
               ((bad:(num->A)->bool) (y:num->A) /\
                (!(k:num).
                     (k:num) < (n:num)
                     ==> (y:num->A) (k:num) = (x:num->A) (k:num))) /\
               (!(z:num->A).
                    (z:num->A) (n:num) << (y:num->A) (n:num)
                    ==> ~((bad:(num->A)->bool) (z:num->A) /\
                          (!(k:num).
                               (k:num) < (n:num)
                               ==> (z:num->A) (k:num) =
                                   (x:num->A) (k:num))))) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,14;
      ?(y:num->A).
          ((bad:(num->A)->bool) (y:num->A) /\
           (!(k:num).
                (k:num) < (n:num)
                ==> (y:num->A) (k:num) = (x:num->A) (k:num))) /\
          (!(z:num->A).
               (z:num->A) (n:num) << (y:num->A) (n:num)
               ==> ~((bad:(num->A)->bool) (z:num->A) /\
                     (!(k:num).
                          (k:num) < (n:num)
                          ==> (z:num->A) (k:num) = (x:num->A) (k:num)))) [16] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL [parse_term "(<<):A->A->bool"; parse_term "\\x:num->A. x n"]
     WF_MEASURE_GEN)),3,5,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [MESON []
     (parse_term
        "(?a. (?y. P y /\\ Q y /\\ f y = a) /\\ (!z. A z ==> ~B a z)) <=>\n     ?y. (P y /\\ Q y) /\\ (!z. B (f y) z ==> ~A z)")]),3,5,16;
    (!(x:num->A) (g:num->A) (n:num) (y:A).
         (!(z:num).
              (z:num) < (n:num)
              ==> (x:num->A) (z:num) = (g:num->A) (z:num))
         ==> ((?(y':num->A).
                   (bad:(num->A)->bool) (y':num->A) /\
                   (!(k:num).
                        (k:num) < (n:num)
                        ==> (y':num->A) (k:num) = (x:num->A) (k:num)) /\
                   (y':num->A) (n:num) = (y:A)) /\
              (!(z:num->A).
                   (bad:(num->A)->bool) (z:num->A) /\
                   (!(k:num).
                        (k:num) < (n:num)
                        ==> (z:num->A) (k:num) = (x:num->A) (k:num))
                   ==> ~((z:num->A) (n:num) << (y:A)))) =
             ((?(y':num->A).
                   (bad:(num->A)->bool) (y':num->A) /\
                   (!(k:num).
                        (k:num) < (n:num)
                        ==> (y':num->A) (k:num) = (g:num->A) (k:num)) /\
                   (y':num->A) (n:num) = (y:A)) /\
              (!(z:num->A).
                   (bad:(num->A)->bool) (z:num->A) /\
                   (!(k:num).
                        (k:num) < (n:num)
                        ==> (z:num->A) (k:num) = (g:num->A) (k:num))
                   ==> ~((z:num->A) (n:num) << (y:A))))) /\
    (!(x:num->A) (n:num).
         (!(z:num).
              (z:num) < (n:num)
              ==> (?(y:num->A).
                       (bad:(num->A)->bool) (y:num->A) /\
                       (!(k:num).
                            (k:num) < (z:num)
                            ==> (y:num->A) (k:num) = (x:num->A) (k:num)) /\
                       (y:num->A) (z:num) = (x:num->A) (z:num)) /\
                  (!(z':num->A).
                       (bad:(num->A)->bool) (z':num->A) /\
                       (!(k:num).
                            (k:num) < (z:num)
                            ==> (z':num->A) (k:num) =
                                (x:num->A) (k:num))
                       ==> ~((z':num->A) (z:num) << (x:num->A) (z:num))))
         ==> (?(y:A).
                  (?(y':num->A).
                       (bad:(num->A)->bool) (y':num->A) /\
                       (!(k:num).
                            (k:num) < (n:num)
                            ==> (y':num->A) (k:num) =
                                (x:num->A) (k:num)) /\
                       (y':num->A) (n:num) = (y:A)) /\
                  (!(z:num->A).
                       (bad:(num->A)->bool) (z:num->A) /\
                       (!(k:num).
                            (k:num) < (n:num)
                            ==> (z:num->A) (k:num) = (x:num->A) (k:num))
                       ==> ~((z:num->A) (n:num) << (y:A))))) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC []),3,4;
    ?(x:num->A).
        !(n:num).
            (?(y:num->A).
                 (bad:(num->A)->bool) (y:num->A) /\
                 (!(k:num).
                      (k:num) < (n:num)
                      ==> (y:num->A) (k:num) = (x:num->A) (k:num)) /\
                 (y:num->A) (n:num) = (x:num->A) (n:num)) /\
            (!(z:num->A).
                 (bad:(num->A)->bool) (z:num->A) /\
                 (!(k:num).
                      (k:num) < (n:num)
                      ==> (z:num->A) (k:num) = (x:num->A) (k:num))
                 ==> ~((z:num->A) (n:num) << (x:num->A) (n:num))) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (MATCH_MP WF_REC_EXISTS WF_num)),3,18;
    !(y:num->A).
        (!(n:num).
             (?(y':num->A).
                  (bad:(num->A)->bool) (y':num->A) /\
                  (!(k:num).
                       (k:num) < (n:num)
                       ==> (y':num->A) (k:num) = (y:num->A) (k:num)) /\
                  (y':num->A) (n:num) = (y:num->A) (n:num)) /\
             (!(z:num->A).
                  (bad:(num->A)->bool) (z:num->A) /\
                  (!(k:num).
                       (k:num) < (n:num)
                       ==> (z:num->A) (k:num) = (y:num->A) (k:num))
                  ==> ~((z:num->A) (n:num) << (y:num->A) (n:num))))
        ==> (bad:(num->A)->bool) (y:num->A) /\
            (!(z:num->A) (n:num).
                 (bad:(num->A)->bool) (z:num->A) /\
                 (!(k:num).
                      (k:num) < (n:num)
                      ==> (z:num->A) (k:num) = (y:num->A) (k:num))
                 ==> ~((z:num->A) (n:num) << (y:num->A) (n:num))) [20]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),3;
    (?(x:num->A).
         !(n:num).
             (?(y:num->A).
                  (bad:(num->A)->bool) (y:num->A) /\
                  (!(k:num).
                       (k:num) < (n:num)
                       ==> (y:num->A) (k:num) = (x:num->A) (k:num)) /\
                  (y:num->A) (n:num) = (x:num->A) (n:num)) /\
             (!(z:num->A).
                  (bad:(num->A)->bool) (z:num->A) /\
                  (!(k:num).
                       (k:num) < (n:num)
                       ==> (z:num->A) (k:num) = (x:num->A) (k:num))
                  ==> ~((z:num->A) (n:num) << (x:num->A) (n:num))))
    ==> (?(y:num->A).
             (bad:(num->A)->bool) (y:num->A) /\
             (!(z:num->A) (n:num).
                  (bad:(num->A)->bool) (z:num->A) /\
                  (!(k:num).
                       (k:num) < (n:num)
                       ==> (z:num->A) (k:num) = (y:num->A) (k:num))
                  ==> ~((z:num->A) (n:num) << (y:num->A) (n:num)))) [21]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),3,20;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "?x:num->A. !n. (?y. bad y /\\ (!k. k < n ==> y k = x k) /\\ y n = x n) /\\\n                   !z. bad z /\\ (!k. k < n ==> z k = x k) ==> ~(z n << x n)")
  MP_TAC),3,19,21;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Tail recursion.                                                           *)
(* ------------------------------------------------------------------------- *)

let WF_REC_TAIL = Miz3_inline.prove
 (`!P g h. ?f:A->B. !x. f x = if P(x) then f(g x) else h x`,
  ("@binding:wf.ml:324:4:WF_REC_TAIL:0", {miz|!(P:A->bool) (g:A->A) (h:A->B).
    ?(f:A->B).
        !(x:A).
            (f:A->B) (x:A) =
            (if (P:A->bool) (x:A)
             then (f:A->B) ((g:A->A) (x:A))
             else (h:A->B) (x:A)) [1]
proof
  let P be A->bool;
  let g be A->A;
  let h be A->B;
  !(s:A->num->A).
      (!(x:A) (n:num).
           (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) =
           (g:A->A) ((s:A->num->A) (x:A) (n:num)))
      ==> (!(x:A). (s:A->num->A) (x:A) 0 = (x:A))
      ==> (?(f:A->B).
               !(x:A).
                   (f:A->B) (x:A) =
                   (if (P:A->bool) (x:A)
                    then (f:A->B) ((g:A->A) (x:A))
                    else (h:A->B) (x:A))) [2]
  proof
    let s be A->num->A;
    assume !(x:A) (n:num).
               (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) =
               (g:A->A) ((s:A->num->A) (x:A) (n:num)) [3];
    assume !(x:A). (s:A->num->A) (x:A) 0 = (x:A) [4];
    !(something_arbitrary:B) (x:A).
        (\(x':A).
             if ?(n:num). ~(P:A->bool) ((s:A->num->A) (x':A) (n:num))
             then (h:A->B)
                  (@(y:A).
                       ?(n:num).
                           (y:A) = (s:A->num->A) (x':A) (n:num) /\
                           ~(P:A->bool) ((s:A->num->A) (x':A) (n:num)) /\
                           (!(m:num).
                                (m:num) < (n:num)
                                ==> (P:A->bool)
                                    ((s:A->num->A) (x':A) (m:num))))
             else (something_arbitrary:B))
        (x:A) =
        (if (P:A->bool) (x:A)
         then (\(x':A).
                   if ?(n:num).
                          ~(P:A->bool) ((s:A->num->A) (x':A) (n:num))
                   then (h:A->B)
                        (@(y:A).
                             ?(n:num).
                                 (y:A) = (s:A->num->A) (x':A) (n:num) /\
                                 ~(P:A->bool)
                                  ((s:A->num->A) (x':A) (n:num)) /\
                                 (!(m:num).
                                      (m:num) < (n:num)
                                      ==> (P:A->bool)
                                          ((s:A->num->A) (x':A)
                                          (m:num))))
                   else (something_arbitrary:B))
              ((g:A->A) (x:A))
         else (h:A->B) (x:A)) [5]
    proof
      let something_arbitrary be B;
      let x be A;
      !(x:A).
          (s:A->num->A) ((g:A->A) (x:A)) 0 =
          (s:A->num->A) (x:A) ((SUC:num->num) 0) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
      !(n:num).
          (!(x:A).
               (s:A->num->A) ((g:A->A) (x:A)) (n:num) =
               (s:A->num->A) (x:A) ((SUC:num->num) (n:num)))
          ==> (!(x:A).
                   (s:A->num->A) ((g:A->A) (x:A))
                   ((SUC:num->num) (n:num)) =
                   (s:A->num->A) (x:A)
                   ((SUC:num->num) ((SUC:num->num) (n:num)))) [7]
      proof
        let n be num;
        assume !(x:A).
                   (s:A->num->A) ((g:A->A) (x:A)) (n:num) =
                   (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) [8];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,8;
      !(n:num) (x:A).
          (s:A->num->A) ((g:A->A) (x:A)) (n:num) =
          (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,6,7;
      (!(n:num) (x':A).
           (s:A->num->A) ((g:A->A) (x':A)) (n:num) =
           (s:A->num->A) (x':A) ((SUC:num->num) (n:num)))
      ==> (\(x':A).
               if ?(n:num). ~(P:A->bool) ((s:A->num->A) (x':A) (n:num))
               then (h:A->B)
                    (@(y:A).
                         ?(n:num).
                             (y:A) = (s:A->num->A) (x':A) (n:num) /\
                             ~(P:A->bool)
                              ((s:A->num->A) (x':A) (n:num)) /\
                             (!(m:num).
                                  (m:num) < (n:num)
                                  ==> (P:A->bool)
                                      ((s:A->num->A) (x':A) (m:num))))
               else (something_arbitrary:B))
          (x:A) =
          (if (P:A->bool) (x:A)
           then (\(x':A).
                     if ?(n:num).
                            ~(P:A->bool) ((s:A->num->A) (x':A) (n:num))
                     then (h:A->B)
                          (@(y:A).
                               ?(n:num).
                                   (y:A) = (s:A->num->A) (x':A) (n:num) /\
                                   ~(P:A->bool)
                                    ((s:A->num->A) (x':A) (n:num)) /\
                                   (!(m:num).
                                        (m:num) < (n:num)
                                        ==> (P:A->bool)
                                            ((s:A->num->A) (x':A)
                                            (m:num))))
                     else (something_arbitrary:B))
                ((g:A->A) (x:A))
           else (h:A->B) (x:A)) [10]
      proof
        assume !(n:num) (x:A).
                   (s:A->num->A) ((g:A->A) (x:A)) (n:num) =
                   (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) [11];
        (P:A->bool) (x:A)
        ==> (\(x':A).
                 if ?(n:num).
                        ~(P:A->bool) ((s:A->num->A) (x':A) (n:num))
                 then (h:A->B)
                      (@(y:A).
                           ?(n:num).
                               (y:A) = (s:A->num->A) (x':A) (n:num) /\
                               ~(P:A->bool)
                                ((s:A->num->A) (x':A) (n:num)) /\
                               (!(m:num).
                                    (m:num) < (n:num)
                                    ==> (P:A->bool)
                                        ((s:A->num->A) (x':A) (m:num))))
                 else (something_arbitrary:B))
            (x:A) =
            (if (P:A->bool) (x:A)
             then (\(x':A).
                       if ?(n:num).
                              ~(P:A->bool)
                               ((s:A->num->A) (x':A) (n:num))
                       then (h:A->B)
                            (@(y:A).
                                 ?(n:num).
                                     (y:A) =
                                     (s:A->num->A) (x':A) (n:num) /\
                                     ~(P:A->bool)
                                      ((s:A->num->A) (x':A) (n:num)) /\
                                     (!(m:num).
                                          (m:num) < (n:num)
                                          ==> (P:A->bool)
                                              ((s:A->num->A) (x':A)
                                              (m:num))))
                       else (something_arbitrary:B))
                  ((g:A->A) (x:A))
             else (h:A->B) (x:A)) [12]
        proof
          assume (P:A->bool) (x:A) [13];
          (?(n:num). ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)))
          ==> (h:A->B)
              (@(y:A).
                   ?(n:num).
                       (y:A) = (s:A->num->A) (x:A) (n:num) /\
                       ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                       (!(m:num).
                            (m:num) < (n:num)
                            ==> (P:A->bool)
                                ((s:A->num->A) (x:A) (m:num)))) =
              (if (T:bool)
               then (h:A->B)
                    (@(y:A).
                         ?(n:num).
                             (y:A) =
                             (s:A->num->A) (x:A)
                             ((SUC:num->num) (n:num)) /\
                             ~(P:A->bool)
                              ((s:A->num->A) (x:A)
                              ((SUC:num->num) (n:num))) /\
                             (!(m:num).
                                  (m:num) < (n:num)
                                  ==> (P:A->bool)
                                      ((s:A->num->A) (x:A)
                                      ((SUC:num->num) (m:num)))))
               else (something_arbitrary:B)) [14]
          proof
            assume ?(n:num). ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) [15];
            (h:A->B)
            (@(y:A).
                 ?(n:num).
                     (y:A) =
                     (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) /\
                     ~(P:A->bool)
                      ((s:A->num->A) (x:A) ((SUC:num->num) (n:num))) /\
                     (!(m:num).
                          (m:num) < (n:num)
                          ==> (P:A->bool)
                              ((s:A->num->A) (x:A)
                              ((SUC:num->num) (m:num))))) =
            (h:A->B)
            (@(y:A).
                 ?(n:num).
                     (y:A) = (s:A->num->A) (x:A) (n:num) /\
                     ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                     (!(m:num).
                          (m:num) < (n:num)
                          ==> (P:A->bool) ((s:A->num->A) (x:A) (m:num)))) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (exec_tactic "let lemma1 =\n  prove\n    ((parse_term \"~(P 0) ==> ((?n. P(SUC n)) <=> (?n. P(n)))\"),\n      (MESON_TAC [num_CASES; NOT_SUC]))\nand lemma2 =\n  prove\n    ((parse_term\n        \"(P 0) ==> ((!m. m < n ==> P(SUC m)) <=> (!m. m < SUC n ==> P(m)))\"),\n      (then_ (then_ (REPEAT (orelse_ DISCH_TAC EQ_TAC)) INDUCT_TAC)\n         (ASM_MESON_TAC [LT_SUC; LT_0]))) in\nASM_SIMP_TAC [lemma2; lemma1]"),4,11,13,15;
            (h:A->B)
            (@(y:A).
                 ?(n:num).
                     (y:A) = (s:A->num->A) (x:A) (n:num) /\
                     ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                     (!(m:num).
                          (m:num) < (n:num)
                          ==> (P:A->bool) ((s:A->num->A) (x:A) (m:num)))) =
            (h:A->B)
            (@(y:A).
                 ?(n:num).
                     (y:A) =
                     (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) /\
                     ~(P:A->bool)
                      ((s:A->num->A) (x:A) ((SUC:num->num) (n:num))) /\
                     (!(m:num).
                          (m:num) < (n:num)
                          ==> (P:A->bool)
                              ((s:A->num->A) (x:A)
                              ((SUC:num->num) (m:num))))) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),4,11,13,15,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,11,13,15,17;
          ~(?(n:num). ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)))
          ==> (something_arbitrary:B) =
              (if (F:bool)
               then (h:A->B)
                    (@(y:A).
                         ?(n:num).
                             (y:A) =
                             (s:A->num->A) (x:A)
                             ((SUC:num->num) (n:num)) /\
                             ~(P:A->bool)
                              ((s:A->num->A) (x:A)
                              ((SUC:num->num) (n:num))) /\
                             (!(m:num).
                                  (m:num) < (n:num)
                                  ==> (P:A->bool)
                                      ((s:A->num->A) (x:A)
                                      ((SUC:num->num) (m:num)))))
               else (something_arbitrary:B)) [18]
          proof
            assume ~(?(n:num).
                         ~(P:A->bool) ((s:A->num->A) (x:A) (n:num))) [19];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,11,13,19;
          (if ?(n:num). ~(P:A->bool) ((s:A->num->A) (x:A) (n:num))
           then (h:A->B)
                (@(y:A).
                     ?(n:num).
                         (y:A) = (s:A->num->A) (x:A) (n:num) /\
                         ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                         (!(m:num).
                              (m:num) < (n:num)
                              ==> (P:A->bool)
                                  ((s:A->num->A) (x:A) (m:num))))
           else (something_arbitrary:B)) =
          (if ?(n:num). ~(P:A->bool) ((s:A->num->A) (x:A) (n:num))
           then (h:A->B)
                (@(y:A).
                     ?(n:num).
                         (y:A) =
                         (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) /\
                         ~(P:A->bool)
                          ((s:A->num->A) (x:A)
                          ((SUC:num->num) (n:num))) /\
                         (!(m:num).
                              (m:num) < (n:num)
                              ==> (P:A->bool)
                                  ((s:A->num->A) (x:A)
                                  ((SUC:num->num) (m:num)))))
           else (something_arbitrary:B)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,11,13,14,18;
          (if ?(n:num). ~(P:A->bool) ((s:A->num->A) (x:A) (n:num))
           then (h:A->B)
                (@(y:A).
                     ?(n:num).
                         (y:A) = (s:A->num->A) (x:A) (n:num) /\
                         ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                         (!(m:num).
                              (m:num) < (n:num)
                              ==> (P:A->bool)
                                  ((s:A->num->A) (x:A) (m:num))))
           else (something_arbitrary:B)) =
          (if ?(n:num).
                  ~(P:A->bool)
                   ((s:A->num->A) (x:A) ((SUC:num->num) (n:num)))
           then (h:A->B)
                (@(y:A).
                     ?(n:num).
                         (y:A) =
                         (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) /\
                         ~(P:A->bool)
                          ((s:A->num->A) (x:A)
                          ((SUC:num->num) (n:num))) /\
                         (!(m:num).
                              (m:num) < (n:num)
                              ==> (P:A->bool)
                                  ((s:A->num->A) (x:A)
                                  ((SUC:num->num) (m:num)))))
           else (something_arbitrary:B)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term \"~(P 0) ==> ((?n. P(SUC n)) <=> (?n. P(n)))\"),\n      (MESON_TAC [num_CASES; NOT_SUC]))\nand lemma2 =\n  prove\n    ((parse_term\n        \"(P 0) ==> ((!m. m < n ==> P(SUC m)) <=> (!m. m < SUC n ==> P(m)))\"),\n      (then_ (then_ (REPEAT (orelse_ DISCH_TAC EQ_TAC)) INDUCT_TAC)\n         (ASM_MESON_TAC [LT_SUC; LT_0]))) in\nASM_SIMP_TAC [lemma1]"),4,11,13,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,11,13,21;
        ~(P:A->bool) (x:A)
        ==> (\(x':A).
                 if ?(n:num).
                        ~(P:A->bool) ((s:A->num->A) (x':A) (n:num))
                 then (h:A->B)
                      (@(y:A).
                           ?(n:num).
                               (y:A) = (s:A->num->A) (x':A) (n:num) /\
                               ~(P:A->bool)
                                ((s:A->num->A) (x':A) (n:num)) /\
                               (!(m:num).
                                    (m:num) < (n:num)
                                    ==> (P:A->bool)
                                        ((s:A->num->A) (x':A) (m:num))))
                 else (something_arbitrary:B))
            (x:A) =
            (if (P:A->bool) (x:A)
             then (\(x':A).
                       if ?(n:num).
                              ~(P:A->bool)
                               ((s:A->num->A) (x':A) (n:num))
                       then (h:A->B)
                            (@(y:A).
                                 ?(n:num).
                                     (y:A) =
                                     (s:A->num->A) (x':A) (n:num) /\
                                     ~(P:A->bool)
                                      ((s:A->num->A) (x':A) (n:num)) /\
                                     (!(m:num).
                                          (m:num) < (n:num)
                                          ==> (P:A->bool)
                                              ((s:A->num->A) (x':A)
                                              (m:num))))
                       else (something_arbitrary:B))
                  ((g:A->A) (x:A))
             else (h:A->B) (x:A)) [22]
        proof
          assume ~(P:A->bool) (x:A) [23];
          (?(n:num). ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)))
          ==> (h:A->B)
              (@(y:A).
                   ?(n:num).
                       (y:A) = (s:A->num->A) (x:A) (n:num) /\
                       ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                       (!(m:num).
                            (m:num) < (n:num)
                            ==> (P:A->bool)
                                ((s:A->num->A) (x:A) (m:num)))) =
              (h:A->B) (x:A) [24]
          proof
            assume ?(n:num). ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) [25];
            !(y:A).
                (?(n:num).
                     (y:A) = (s:A->num->A) (x:A) (n:num) /\
                     ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                     (!(m:num).
                          (m:num) < (n:num)
                          ==> (P:A->bool) ((s:A->num->A) (x:A) (m:num)))) =
                (y:A) =
                (x:A) [26]
            proof
              let y be A;
              (y:A) = (s:A->num->A) (x:A) 0 /\
              ~(P:A->bool) ((s:A->num->A) (x:A) 0) /\
              (!(m:num).
                   (m:num) < 0
                   ==> (P:A->bool) ((s:A->num->A) (x:A) (m:num)))
              ==> (s:A->num->A) (x:A) 0 = (x:A) [27]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,11,23,25;
              !(n:num).
                  ((y:A) = (s:A->num->A) (x:A) (n:num) /\
                   ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                   (!(m:num).
                        (m:num) < (n:num)
                        ==> (P:A->bool) ((s:A->num->A) (x:A) (m:num)))
                   ==> (s:A->num->A) (x:A) (n:num) = (x:A))
                  ==> (y:A) =
                      (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) /\
                      ~(P:A->bool)
                       ((s:A->num->A) (x:A) ((SUC:num->num) (n:num))) /\
                      (!(m:num).
                           (m:num) < (SUC:num->num) (n:num)
                           ==> (P:A->bool)
                               ((s:A->num->A) (x:A) (m:num)))
                  ==> (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) =
                      (x:A) [28]
              proof
                let n be num;
                assume (y:A) = (s:A->num->A) (x:A) (n:num) /\
                       ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                       (!(m:num).
                            (m:num) < (n:num)
                            ==> (P:A->bool)
                                ((s:A->num->A) (x:A) (m:num)))
                       ==> (s:A->num->A) (x:A) (n:num) = (x:A) [29];
                (y:A) = (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) /\
                ~(P:A->bool)
                 ((s:A->num->A) (x:A) ((SUC:num->num) (n:num))) /\
                (!(m:num).
                     (m:num) < (SUC:num->num) (n:num)
                     ==> (P:A->bool) ((s:A->num->A) (x:A) (m:num)))
                ==> (s:A->num->A) (x:A) ((SUC:num->num) (n:num)) =
                    (x:A) [30]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_0]),4,11,23,25,29;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,11,23,25,29,30;
              !(n:num).
                  (y:A) = (s:A->num->A) (x:A) (n:num) /\
                  ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                  (!(m:num).
                       (m:num) < (n:num)
                       ==> (P:A->bool) ((s:A->num->A) (x:A) (m:num)))
                  ==> (s:A->num->A) (x:A) (n:num) = (x:A) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (INDUCT_TAC),4,11,23,25,27,28;
              (?(n:num).
                   (y:A) = (s:A->num->A) (x:A) (n:num) /\
                   ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                   (!(m:num).
                        (m:num) < (n:num)
                        ==> (P:A->bool) ((s:A->num->A) (x:A) (m:num))))
              ==> (y:A) = (x:A) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM]),4,11,23,25,31;
              (y:A) = (x:A)
              ==> (?(n:num).
                       (y:A) = (s:A->num->A) (x:A) (n:num) /\
                       ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                       (!(m:num).
                            (m:num) < (n:num)
                            ==> (P:A->bool)
                                ((s:A->num->A) (x:A) (m:num)))) [33]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LT]),4,11,23,25;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (EQ_TAC),4,11,23,25,32,33;
            !(y:A).
                (\(y':A).
                     ?(n:num).
                         (y':A) = (s:A->num->A) (x:A) (n:num) /\
                         ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                         (!(m:num).
                              (m:num) < (n:num)
                              ==> (P:A->bool)
                                  ((s:A->num->A) (x:A) (m:num))))
                (y:A) =
                (y:A) =
                (x:A) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC []),4,11,23,25,26;
            (@(y:A).
                 ?(n:num).
                     (y:A) = (s:A->num->A) (x:A) (n:num) /\
                     ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                     (!(m:num).
                          (m:num) < (n:num)
                          ==> (P:A->bool) ((s:A->num->A) (x:A) (m:num)))) =
            (x:A) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),4,11,23,25,34;
            (h:A->B)
            (@(y:A).
                 ?(n:num).
                     (y:A) = (s:A->num->A) (x:A) (n:num) /\
                     ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                     (!(m:num).
                          (m:num) < (n:num)
                          ==> (P:A->bool) ((s:A->num->A) (x:A) (m:num)))) =
            (h:A->B) (x:A) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,11,23,25,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),4,11,23,25,36;
          ~(?(n:num). ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)))
          ==> (something_arbitrary:B) = (h:A->B) (x:A) [37]
          proof
            assume ~(?(n:num).
                         ~(P:A->bool) ((s:A->num->A) (x:A) (n:num))) [38];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,11,23,38;
          (if ?(n:num). ~(P:A->bool) ((s:A->num->A) (x:A) (n:num))
           then (h:A->B)
                (@(y:A).
                     ?(n:num).
                         (y:A) = (s:A->num->A) (x:A) (n:num) /\
                         ~(P:A->bool) ((s:A->num->A) (x:A) (n:num)) /\
                         (!(m:num).
                              (m:num) < (n:num)
                              ==> (P:A->bool)
                                  ((s:A->num->A) (x:A) (m:num))))
           else (something_arbitrary:B)) =
          (h:A->B) (x:A) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,11,23,24,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,11,23,39;
        (\(x':A).
             if ?(n:num). ~(P:A->bool) ((s:A->num->A) (x':A) (n:num))
             then (h:A->B)
                  (@(y:A).
                       ?(n:num).
                           (y:A) = (s:A->num->A) (x':A) (n:num) /\
                           ~(P:A->bool) ((s:A->num->A) (x':A) (n:num)) /\
                           (!(m:num).
                                (m:num) < (n:num)
                                ==> (P:A->bool)
                                    ((s:A->num->A) (x':A) (m:num))))
             else (something_arbitrary:B))
        (x:A) =
        (if (P:A->bool) (x:A)
         then (\(x':A).
                   if ?(n:num).
                          ~(P:A->bool) ((s:A->num->A) (x':A) (n:num))
                   then (h:A->B)
                        (@(y:A).
                             ?(n:num).
                                 (y:A) = (s:A->num->A) (x':A) (n:num) /\
                                 ~(P:A->bool)
                                  ((s:A->num->A) (x':A) (n:num)) /\
                                 (!(m:num).
                                      (m:num) < (n:num)
                                      ==> (P:A->bool)
                                          ((s:A->num->A) (x':A)
                                          (m:num))))
                   else (something_arbitrary:B))
              ((g:A->A) (x:A))
         else (h:A->B) (x:A)) [40]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "(P:A->bool) x")),4,11,12,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_THEN (parse_term "!x:A n. s x (SUC n) :A = g (s x n)") (K ALL_TAC)),4,3,11,40;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!n x:A. s (g x) n :A = s x (SUC n)") ASSUME_TAC),4,3,9,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x:A. if ?n:num. ~P(s x n)\n                    then (h:A->B)(@y. ?n. (y = s x n) /\\ ~P(s x n) /\\\n                                          !m. m < n ==> P(s x m))\n                    else something_arbitrary:B")),4,3,5;
  (?(fn:A->num->A).
       (!(x:A). (fn:A->num->A) (x:A) 0 = (x:A)) /\
       (!(x:A) (n:num).
            (fn:A->num->A) (x:A) ((SUC:num->num) (n:num)) =
            (g:A->A) ((fn:A->num->A) (x:A) (n:num))))
  ==> (?(f:A->B).
           !(x:A).
               (f:A->B) (x:A) =
               (if (P:A->bool) (x:A)
                then (f:A->B) ((g:A->A) (x:A))
                else (h:A->B) (x:A))) [42]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:A->num->A") STRIP_ASSUME_TAC)),2;
  (!(x:A).
       ?(fn:num->A).
           (fn:num->A) 0 = (x:A) /\
           (!(n:num).
                (fn:num->A) ((SUC:num->num) (n:num)) =
                (\(y:A) (n':num). (g:A->A) (y:A)) ((fn:num->A) (n:num))
                (n:num)))
  ==> (?(f:A->B).
           !(x:A).
               (f:A->B) (x:A) =
               (if (P:A->bool) (x:A)
                then (f:A->B) ((g:A->A) (x:A))
                else (h:A->B) (x:A))) [43]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SKOLEM_THM; FORALL_AND_THM]),42;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (GEN (parse_term "x:A")
     (ISPECL [parse_term "x:A"; parse_term "\\y:A n:num. g(y):A"]
        num_RECURSION))),43;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A more general mix of tail and wellfounded recursion.                     *)
(* ------------------------------------------------------------------------- *)

let WF_REC_TAIL_GENERAL = Miz3_inline.prove
 (`!P G H. WF(<<) /\
           (!f g x. (!z. z << x ==> (f z = g z))
                    ==> (P f x <=> P g x) /\ G f x = G g x /\ H f x = H g x) /\
           (!f g x. (!z. z << x ==> (f z = g z)) ==> (H f x = H g x)) /\
           (!f x y. P f x /\ y << G f x ==> y << x)
           ==> ?f:A->B. !x. f x = if P f x then f(G f x) else H f x`,
  ("@binding:wf.ml:359:4:WF_REC_TAIL_GENERAL:0", {miz|parameter << be A->A->bool;
!(P:(A->B)->A->bool) (G:(A->B)->A->A) (H:(A->B)->A->B).
    (WF:(A->A->bool)->bool) ((<<):A->A->bool) /\
    (!(f:A->B) (g:A->B) (x:A).
         (!(z:A). (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
         ==> (P:(A->B)->A->bool) (f:A->B) (x:A) =
             (P:(A->B)->A->bool) (g:A->B) (x:A) /\
             (G:(A->B)->A->A) (f:A->B) (x:A) =
             (G:(A->B)->A->A) (g:A->B) (x:A) /\
             (H:(A->B)->A->B) (f:A->B) (x:A) =
             (H:(A->B)->A->B) (g:A->B) (x:A)) /\
    (!(f:A->B) (g:A->B) (x:A).
         (!(z:A). (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
         ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
             (H:(A->B)->A->B) (g:A->B) (x:A)) /\
    (!(f:A->B) (x:A) (y:A).
         (P:(A->B)->A->bool) (f:A->B) (x:A) /\
         (y:A) << (G:(A->B)->A->A) (f:A->B) (x:A)
         ==> (y:A) << (x:A))
    ==> (?(f:A->B).
             !(x:A).
                 (f:A->B) (x:A) =
                 (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                  then (f:A->B) ((G:(A->B)->A->A) (f:A->B) (x:A))
                  else (H:(A->B)->A->B) (f:A->B) (x:A))) [1]
proof
  !(P:(A->B)->A->bool) (G:(A->B)->A->A) (H:(A->B)->A->B).
      (!(f:A->B) (x:A) (y:A).
           (P:(A->B)->A->bool) (f:A->B) (x:A) /\
           (y:A) << (G:(A->B)->A->A) (f:A->B) (x:A)
           ==> (y:A) << (x:A))
      ==> (!(f:A->B) (g:A->B) (x:A).
               (!(z:A).
                    (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
               ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
                   (H:(A->B)->A->B) (g:A->B) (x:A))
      ==> (!(f:A->B) (g:A->B) (x:A).
               (!(z:A).
                    (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
               ==> (P:(A->B)->A->bool) (f:A->B) (x:A) =
                   (P:(A->B)->A->bool) (g:A->B) (x:A) /\
                   (G:(A->B)->A->A) (f:A->B) (x:A) =
                   (G:(A->B)->A->A) (g:A->B) (x:A) /\
                   (H:(A->B)->A->B) (f:A->B) (x:A) =
                   (H:(A->B)->A->B) (g:A->B) (x:A))
      ==> (WF:(A->A->bool)->bool) ((<<):A->A->bool)
      ==> (?(f:A->B).
               !(x:A).
                   (f:A->B) (x:A) =
                   (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                    then (f:A->B) ((G:(A->B)->A->A) (f:A->B) (x:A))
                    else (H:(A->B)->A->B) (f:A->B) (x:A))) [2]
  proof
    let P be (A->B)->A->bool;
    let G be (A->B)->A->A;
    let H be (A->B)->A->B;
    assume !(f:A->B) (x:A) (y:A).
               (P:(A->B)->A->bool) (f:A->B) (x:A) /\
               (y:A) << (G:(A->B)->A->A) (f:A->B) (x:A)
               ==> (y:A) << (x:A) [3];
    assume !(f:A->B) (g:A->B) (x:A).
               (!(z:A).
                    (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
               ==> (H:(A->B)->A->B) (f:A->B) (x:A) =
                   (H:(A->B)->A->B) (g:A->B) (x:A) [4];
    assume !(f:A->B) (g:A->B) (x:A).
               (!(z:A).
                    (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
               ==> (P:(A->B)->A->bool) (f:A->B) (x:A) =
                   (P:(A->B)->A->bool) (g:A->B) (x:A) /\
                   (G:(A->B)->A->A) (f:A->B) (x:A) =
                   (G:(A->B)->A->A) (g:A->B) (x:A) /\
                   (H:(A->B)->A->B) (f:A->B) (x:A) =
                   (H:(A->B)->A->B) (g:A->B) (x:A) [5];
    assume (WF:(A->A->bool)->bool) ((<<):A->A->bool) [6];
    !(terminates:(A->B)->A->bool).
        (!(f:A->B).
             ((!(x:A).
                   ~(P:(A->B)->A->bool) (f:A->B) (x:A)
                   ==> (terminates:(A->B)->A->bool) (f:A->B) (x:A)) /\
              (!(x:A).
                   (P:(A->B)->A->bool) (f:A->B) (x:A) /\
                   (terminates:(A->B)->A->bool) (f:A->B)
                   ((G:(A->B)->A->A) (f:A->B) (x:A))
                   ==> (terminates:(A->B)->A->bool) (f:A->B) (x:A))) /\
             (!(terminates':A->bool).
                  (!(x:A).
                       ~(P:(A->B)->A->bool) (f:A->B) (x:A)
                       ==> (terminates':A->bool) (x:A)) /\
                  (!(x:A).
                       (P:(A->B)->A->bool) (f:A->B) (x:A) /\
                       (terminates':A->bool)
                       ((G:(A->B)->A->A) (f:A->B) (x:A))
                       ==> (terminates':A->bool) (x:A))
                  ==> (!(a:A).
                           (terminates:(A->B)->A->bool) (f:A->B) (a:A)
                           ==> (terminates':A->bool) (a:A))) /\
             (!(a:A).
                  (terminates:(A->B)->A->bool) (f:A->B) (a:A) =
                  (~(P:(A->B)->A->bool) (f:A->B) (a:A) \/
                   (P:(A->B)->A->bool) (f:A->B) (a:A) /\
                   (terminates:(A->B)->A->bool) (f:A->B)
                   ((G:(A->B)->A->A) (f:A->B) (a:A)))))
        ==> (?(f:A->B).
                 !(x:A).
                     (f:A->B) (x:A) =
                     (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                      then (f:A->B) ((G:(A->B)->A->A) (f:A->B) (x:A))
                      else (H:(A->B)->A->B) (f:A->B) (x:A))) [7]
    proof
      let terminates be (A->B)->A->bool;
      (!(f:A->B) (a:A).
           (~(P:(A->B)->A->bool) (f:A->B) (a:A) \/
            (P:(A->B)->A->bool) (f:A->B) (a:A) /\
            (terminates:(A->B)->A->bool) (f:A->B)
            ((G:(A->B)->A->A) (f:A->B) (a:A))) =
           (terminates:(A->B)->A->bool) (f:A->B) (a:A))
      ==> (!(f:A->B) (terminates':A->bool).
               (!(x:A).
                    ~(P:(A->B)->A->bool) (f:A->B) (x:A)
                    ==> (terminates':A->bool) (x:A)) /\
               (!(x:A).
                    (P:(A->B)->A->bool) (f:A->B) (x:A) /\
                    (terminates':A->bool)
                    ((G:(A->B)->A->A) (f:A->B) (x:A))
                    ==> (terminates':A->bool) (x:A))
               ==> (!(a:A).
                        (terminates:(A->B)->A->bool) (f:A->B) (a:A)
                        ==> (terminates':A->bool) (a:A)))
      ==> (!(f:A->B) (x:A).
               (P:(A->B)->A->bool) (f:A->B) (x:A) /\
               (terminates:(A->B)->A->bool) (f:A->B)
               ((G:(A->B)->A->A) (f:A->B) (x:A))
               ==> (terminates:(A->B)->A->bool) (f:A->B) (x:A))
      ==> (!(f:A->B) (x:A).
               ~(P:(A->B)->A->bool) (f:A->B) (x:A)
               ==> (terminates:(A->B)->A->bool) (f:A->B) (x:A))
      ==> (?(f:A->B).
               !(x:A).
                   (f:A->B) (x:A) =
                   (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                    then (f:A->B) ((G:(A->B)->A->A) (f:A->B) (x:A))
                    else (H:(A->B)->A->B) (f:A->B) (x:A))) [8]
      proof
        assume !(f:A->B) (a:A).
                   (~(P:(A->B)->A->bool) (f:A->B) (a:A) \/
                    (P:(A->B)->A->bool) (f:A->B) (a:A) /\
                    (terminates:(A->B)->A->bool) (f:A->B)
                    ((G:(A->B)->A->A) (f:A->B) (a:A))) =
                   (terminates:(A->B)->A->bool) (f:A->B) (a:A) [9];
        assume !(f:A->B) (terminates':A->bool).
                   (!(x:A).
                        ~(P:(A->B)->A->bool) (f:A->B) (x:A)
                        ==> (terminates':A->bool) (x:A)) /\
                   (!(x:A).
                        (P:(A->B)->A->bool) (f:A->B) (x:A) /\
                        (terminates':A->bool)
                        ((G:(A->B)->A->A) (f:A->B) (x:A))
                        ==> (terminates':A->bool) (x:A))
                   ==> (!(a:A).
                            (terminates:(A->B)->A->bool) (f:A->B) (a:A)
                            ==> (terminates':A->bool) (a:A)) [10];
        assume !(f:A->B) (x:A).
                   (P:(A->B)->A->bool) (f:A->B) (x:A) /\
                   (terminates:(A->B)->A->bool) (f:A->B)
                   ((G:(A->B)->A->A) (f:A->B) (x:A))
                   ==> (terminates:(A->B)->A->bool) (f:A->B) (x:A) [11];
        assume !(f:A->B) (x:A).
                   ~(P:(A->B)->A->bool) (f:A->B) (x:A)
                   ==> (terminates:(A->B)->A->bool) (f:A->B) (x:A) [12];
        ?(while:(A->B)->A->A).
            !(f:A->B) (x:A).
                (while:(A->B)->A->A) (f:A->B) (x:A) =
                (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                 then (while:(A->B)->A->A) (f:A->B)
                      ((G:(A->B)->A->A) (f:A->B) (x:A))
                 else (x:A)) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [GSYM SKOLEM_THM; WF_REC_TAIL]),6,5,4,3,12,11,10,9;
        !(while:(A->B)->A->A).
            (!(f:A->B) (x:A).
                 (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                  then (while:(A->B)->A->A) (f:A->B)
                       ((G:(A->B)->A->A) (f:A->B) (x:A))
                  else (x:A)) =
                 (while:(A->B)->A->A) (f:A->B) (x:A))
            ==> (?(f:A->B).
                     !(x:A).
                         (f:A->B) (x:A) =
                         (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                          then (f:A->B)
                               ((G:(A->B)->A->A) (f:A->B) (x:A))
                          else (H:(A->B)->A->B) (f:A->B) (x:A))) [14]
        proof
          let while be (A->B)->A->A;
          assume !(f:A->B) (x:A).
                     (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                      then (while:(A->B)->A->A) (f:A->B)
                           ((G:(A->B)->A->A) (f:A->B) (x:A))
                      else (x:A)) =
                     (while:(A->B)->A->A) (f:A->B) (x:A) [15];
          !(anything:B).
              ?(f:A->B).
                  !(x:A).
                      (f:A->B) (x:A) =
                      (if (terminates:(A->B)->A->bool) (f:A->B) (x:A)
                       then (H:(A->B)->A->B) (f:A->B)
                            ((while:(A->B)->A->A) (f:A->B) (x:A))
                       else (anything:B)) [16]
          proof
            let anything be B;
            !(f:A->B) (g:A->B) (x:A).
                (!(z:A).
                     (z:A) << (x:A) ==> (f:A->B) (z:A) = (g:A->B) (z:A))
                ==> (if (terminates:(A->B)->A->bool) (f:A->B) (x:A)
                     then (H:(A->B)->A->B) (f:A->B)
                          ((while:(A->B)->A->A) (f:A->B) (x:A))
                     else (anything:B)) =
                    (if (terminates:(A->B)->A->bool) (g:A->B) (x:A)
                     then (H:(A->B)->A->B) (g:A->B)
                          ((while:(A->B)->A->A) (g:A->B) (x:A))
                     else (anything:B)) [17]
            proof
              let f g be A->B;
              let x be A;
              assume !(z:A).
                         (z:A) << (x:A)
                         ==> (f:A->B) (z:A) = (g:A->B) (z:A) [18];
              !(f':A->B) (g:A->B) (x:A).
                  (!(x':A) (y:A).
                       (P:(A->B)->A->bool) (f':A->B) (x':A) /\
                       (y:A) << (G:(A->B)->A->A) (f':A->B) (x':A)
                       ==> (y:A) << (x':A)) /\
                  (!(y:A).
                       (!(z:A). (z:A) << (y:A) ==> (z:A) << (x:A))
                       ==> (P:(A->B)->A->bool) (f':A->B) (y:A) =
                           (P:(A->B)->A->bool) (g:A->B) (y:A) /\
                           (G:(A->B)->A->A) (f':A->B) (y:A) =
                           (G:(A->B)->A->A) (g:A->B) (y:A))
                  ==> (terminates:(A->B)->A->bool) (f':A->B) (x:A)
                  ==> (terminates:(A->B)->A->bool) (g:A->B) (x:A) [19]
              proof
                let f' be A->B;
                !(g':A->B) (x:A).
                    (!(x':A) (y:A).
                         (P:(A->B)->A->bool) (f':A->B) (x':A) /\
                         (y:A) << (G:(A->B)->A->A) (f':A->B) (x':A)
                         ==> (y:A) << (x':A)) /\
                    (!(y:A).
                         (!(z:A). (z:A) << (y:A) ==> (z:A) << (x:A))
                         ==> (P:(A->B)->A->bool) (f':A->B) (y:A) =
                             (P:(A->B)->A->bool) (g':A->B) (y:A) /\
                             (G:(A->B)->A->A) (f':A->B) (y:A) =
                             (G:(A->B)->A->A) (g':A->B) (y:A))
                    ==> (terminates:(A->B)->A->bool) (f':A->B) (x:A)
                    ==> (terminates:(A->B)->A->bool) (g':A->B) (x:A) [20]
                proof
                  let g' be A->B;
                  (!(x:A).
                       (P:(A->B)->A->bool) (f':A->B) (x:A)
                       ==> (!(y:A).
                                (y:A) <<
                                (G:(A->B)->A->A) (f':A->B) (x:A)
                                ==> (y:A) << (x:A)))
                  ==> (!(x:A).
                           (!(y:A).
                                (!(z:A).
                                     (z:A) << (y:A) ==> (z:A) << (x:A))
                                ==> (P:(A->B)->A->bool) (f':A->B) (y:A) =
                                    (P:(A->B)->A->bool) (g':A->B) (y:A) /\
                                    (G:(A->B)->A->A) (f':A->B) (y:A) =
                                    (G:(A->B)->A->A) (g':A->B) (y:A))
                           ==> (terminates:(A->B)->A->bool) (f':A->B)
                               (x:A)
                           ==> (terminates:(A->B)->A->bool) (g':A->B)
                               (x:A)) [21]
                  proof
                    assume !(x:A).
                               (P:(A->B)->A->bool) (f':A->B) (x:A)
                               ==> (!(y:A).
                                        (y:A) <<
                                        (G:(A->B)->A->A) (f':A->B)
                                        (x:A)
                                        ==> (y:A) << (x:A)) [22];
                    (!(x:A).
                         ~(P:(A->B)->A->bool) (f':A->B) (x:A)
                         ==> (!(y:A).
                                  (!(z:A).
                                       (z:A) << (y:A)
                                       ==> (z:A) << (x:A))
                                  ==> (P:(A->B)->A->bool) (f':A->B)
                                      (y:A) =
                                      (P:(A->B)->A->bool) (g':A->B)
                                      (y:A) /\
                                      (G:(A->B)->A->A) (f':A->B) (y:A) =
                                      (G:(A->B)->A->A) (g':A->B) (y:A))
                         ==> (terminates:(A->B)->A->bool) (g':A->B)
                             (x:A)) /\
                    (!(x:A).
                         (P:(A->B)->A->bool) (f':A->B) (x:A) /\
                         ((!(y:A).
                               (!(z:A).
                                    (z:A) << (y:A)
                                    ==> (z:A) <<
                                        (G:(A->B)->A->A) (f':A->B)
                                        (x:A))
                               ==> (P:(A->B)->A->bool) (f':A->B) (y:A) =
                                   (P:(A->B)->A->bool) (g':A->B) (y:A) /\
                                   (G:(A->B)->A->A) (f':A->B) (y:A) =
                                   (G:(A->B)->A->A) (g':A->B) (y:A))
                          ==> (terminates:(A->B)->A->bool) (g':A->B)
                              ((G:(A->B)->A->A) (f':A->B) (x:A)))
                         ==> (!(y:A).
                                  (!(z:A).
                                       (z:A) << (y:A)
                                       ==> (z:A) << (x:A))
                                  ==> (P:(A->B)->A->bool) (f':A->B)
                                      (y:A) =
                                      (P:(A->B)->A->bool) (g':A->B)
                                      (y:A) /\
                                      (G:(A->B)->A->A) (f':A->B) (y:A) =
                                      (G:(A->B)->A->A) (g':A->B) (y:A))
                         ==> (terminates:(A->B)->A->bool) (g':A->B)
                             (x:A)) [23]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,12,11,9,15,18,22;
                    !(x:A).
                        (terminates:(A->B)->A->bool) (f':A->B) (x:A)
                        ==> (!(y:A).
                                 (!(z:A).
                                      (z:A) << (y:A) ==> (z:A) << (x:A))
                                 ==> (P:(A->B)->A->bool) (f':A->B)
                                     (y:A) =
                                     (P:(A->B)->A->bool) (g':A->B)
                                     (y:A) /\
                                     (G:(A->B)->A->A) (f':A->B) (y:A) =
                                     (G:(A->B)->A->A) (g':A->B) (y:A))
                        ==> (terminates:(A->B)->A->bool) (g':A->B)
                            (x:A) [24]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,5,4,3,12,11,10,9,15,18,22,23;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b ==> a ==> c")]),6,5,4,3,12,11,10,9,15,18,22,24;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM; IMP_CONJ]),6,5,4,3,12,11,10,9,15,18,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),6,5,4,3,12,11,10,9,15,18,20;
              !(f:A->B) (g:A->B) (x:A).
                  (!(x':A) (y:A).
                       (P:(A->B)->A->bool) (f:A->B) (x':A) /\
                       (y:A) << (G:(A->B)->A->A) (f:A->B) (x':A)
                       ==> (y:A) << (x':A)) /\
                  (!(y:A).
                       (!(z:A). (z:A) << (y:A) ==> (z:A) << (x:A))
                       ==> (P:(A->B)->A->bool) (f:A->B) (y:A) =
                           (P:(A->B)->A->bool) (g:A->B) (y:A) /\
                           (G:(A->B)->A->A) (f:A->B) (y:A) =
                           (G:(A->B)->A->A) (g:A->B) (y:A))
                  ==> (terminates:(A->B)->A->bool) (f:A->B) (x:A)
                  ==> (terminates:(A->B)->A->bool) (g:A->B) (x:A) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),6,5,4,3,12,11,10,9,15,18,19;
              (terminates:(A->B)->A->bool) (f:A->B) (x:A) =
              (terminates:(A->B)->A->bool) (g:A->B) (x:A) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!f g x.\n           (!x y. P f x /\\ y << G (f:A->B) x ==> y << x) /\\\n           (!y:A. (!z:A. z << y ==> z << x)\n                  ==> (P f y = P g y) /\\ (G f y = G g y))\n               ==> terminates f x ==> terminates g x")
  (fun th -> then_ (then_ EQ_TAC (MATCH_MP_TAC th)) (ASM_MESON_TAC []))),6,5,4,3,12,11,10,9,15,18,25;
              (terminates:(A->B)->A->bool) (g:A->B) (x:A)
              ==> (terminates:(A->B)->A->bool) (f:A->B) (x:A)
              ==> (while:(A->B)->A->A) (f:A->B) (x:A) =
                  (while:(A->B)->A->A) (g:A->B) (x:A) [27]
              proof
                assume (terminates:(A->B)->A->bool) (g:A->B) (x:A) [28];
                assume (terminates:(A->B)->A->bool) (f:A->B) (x:A) [29];
                (!(x:A).
                     ~(P:(A->B)->A->bool) (f:A->B) (x:A)
                     ==> (!(y:A).
                              (!(z:A).
                                   (z:A) << (y:A) ==> (z:A) << (x:A))
                              ==> (P:(A->B)->A->bool) (f:A->B) (y:A) =
                                  (P:(A->B)->A->bool) (g:A->B) (y:A) /\
                                  (G:(A->B)->A->A) (f:A->B) (y:A) =
                                  (G:(A->B)->A->A) (g:A->B) (y:A))
                     ==> (while:(A->B)->A->A) (f:A->B) (x:A) =
                         (while:(A->B)->A->A) (g:A->B) (x:A)) /\
                (!(x:A).
                     (P:(A->B)->A->bool) (f:A->B) (x:A) /\
                     ((!(y:A).
                           (!(z:A).
                                (z:A) << (y:A)
                                ==> (z:A) <<
                                    (G:(A->B)->A->A) (f:A->B) (x:A))
                           ==> (P:(A->B)->A->bool) (f:A->B) (y:A) =
                               (P:(A->B)->A->bool) (g:A->B) (y:A) /\
                               (G:(A->B)->A->A) (f:A->B) (y:A) =
                               (G:(A->B)->A->A) (g:A->B) (y:A))
                      ==> (while:(A->B)->A->A) (f:A->B)
                          ((G:(A->B)->A->A) (f:A->B) (x:A)) =
                          (while:(A->B)->A->A) (g:A->B)
                          ((G:(A->B)->A->A) (f:A->B) (x:A)))
                     ==> (!(y:A).
                              (!(z:A).
                                   (z:A) << (y:A) ==> (z:A) << (x:A))
                              ==> (P:(A->B)->A->bool) (f:A->B) (y:A) =
                                  (P:(A->B)->A->bool) (g:A->B) (y:A) /\
                                  (G:(A->B)->A->A) (f:A->B) (y:A) =
                                  (G:(A->B)->A->A) (g:A->B) (y:A))
                     ==> (while:(A->B)->A->A) (f:A->B) (x:A) =
                         (while:(A->B)->A->A) (g:A->B) (x:A)) [30]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,12,11,9,15,18,29,28;
                !(x:A).
                    (terminates:(A->B)->A->bool) (f:A->B) (x:A)
                    ==> (!(y:A).
                             (!(z:A).
                                  (z:A) << (y:A) ==> (z:A) << (x:A))
                             ==> (P:(A->B)->A->bool) (f:A->B) (y:A) =
                                 (P:(A->B)->A->bool) (g:A->B) (y:A) /\
                                 (G:(A->B)->A->A) (f:A->B) (y:A) =
                                 (G:(A->B)->A->A) (g:A->B) (y:A))
                    ==> (while:(A->B)->A->A) (f:A->B) (x:A) =
                        (while:(A->B)->A->A) (g:A->B) (x:A) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,5,4,3,12,11,10,9,15,18,29,28,30;
                !(x:A).
                    (terminates:(A->B)->A->bool) (f:A->B) (x:A) /\
                    (!(y:A).
                         (!(z:A). (z:A) << (y:A) ==> (z:A) << (x:A))
                         ==> (P:(A->B)->A->bool) (f:A->B) (y:A) =
                             (P:(A->B)->A->bool) (g:A->B) (y:A) /\
                             (G:(A->B)->A->A) (f:A->B) (y:A) =
                             (G:(A->B)->A->A) (g:A->B) (y:A))
                    ==> (while:(A->B)->A->A) (f:A->B) (x:A) =
                        (while:(A->B)->A->A) (g:A->B) (x:A) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ]),6,5,4,3,12,11,10,9,15,18,29,28,31;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!x:A. terminates (f:A->B) x /\\\n              (!y:A. (!z:A. z << y ==> z << x)\n                     ==> (P f y <=> P g y) /\\ (G f y :A = G g y))\n              ==> (while f x :A = while g x)")
  (fun th -> then_ (MATCH_MP_TAC th) (ASM_MESON_TAC []))),6,5,4,3,12,11,10,9,15,18,29,28,32;
              (terminates:(A->B)->A->bool) (g:A->B) (x:A)
              ==> (terminates:(A->B)->A->bool) (f:A->B) (x:A)
              ==> (H:(A->B)->A->B) (f:A->B)
                  ((while:(A->B)->A->A) (f:A->B) (x:A)) =
                  (H:(A->B)->A->B) (g:A->B)
                  ((while:(A->B)->A->A) (f:A->B) (x:A)) [33]
              proof
                assume (terminates:(A->B)->A->bool) (g:A->B) (x:A) [34];
                assume (terminates:(A->B)->A->bool) (f:A->B) (x:A) [35];
                !(f':A->B).
                    (!(x:A) (y:A).
                         (P:(A->B)->A->bool) (f':A->B) (x:A) /\
                         (y:A) << (G:(A->B)->A->A) (f':A->B) (x:A)
                         ==> (y:A) << (x:A))
                    ==> (!(x:A).
                             (terminates:(A->B)->A->bool) (f':A->B)
                             (x:A)
                             ==> (!(y:A).
                                      (y:A) <<
                                      (while:(A->B)->A->A) (f':A->B)
                                      (x:A)
                                      ==> (y:A) << (x:A))) [36]
                proof
                  let f' be A->B;
                  assume !(x:A) (y:A).
                             (P:(A->B)->A->bool) (f':A->B) (x:A) /\
                             (y:A) << (G:(A->B)->A->A) (f':A->B) (x:A)
                             ==> (y:A) << (x:A) [37];
                  (!(x:A).
                       ~(P:(A->B)->A->bool) (f':A->B) (x:A)
                       ==> (!(y:A).
                                (y:A) <<
                                (while:(A->B)->A->A) (f':A->B) (x:A)
                                ==> (y:A) << (x:A))) /\
                  (!(x:A).
                       (P:(A->B)->A->bool) (f':A->B) (x:A) /\
                       (!(y:A).
                            (y:A) <<
                            (while:(A->B)->A->A) (f':A->B)
                            ((G:(A->B)->A->A) (f':A->B) (x:A))
                            ==> (y:A) <<
                                (G:(A->B)->A->A) (f':A->B) (x:A))
                       ==> (!(y:A).
                                (y:A) <<
                                (while:(A->B)->A->A) (f':A->B) (x:A)
                                ==> (y:A) << (x:A))) [38]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,3,12,11,9,15,18,35,34,37;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,5,3,12,11,10,9,15,18,35,34,37,38;
                !(f:A->B).
                    (!(x:A) (y:A).
                         (P:(A->B)->A->bool) (f:A->B) (x:A) /\
                         (y:A) << (G:(A->B)->A->A) (f:A->B) (x:A)
                         ==> (y:A) << (x:A))
                    ==> (!(x:A).
                             (terminates:(A->B)->A->bool) (f:A->B)
                             (x:A)
                             ==> (!(y:A).
                                      (y:A) <<
                                      (while:(A->B)->A->A) (f:A->B)
                                      (x:A)
                                      ==> (y:A) << (x:A))) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),6,5,3,12,11,10,9,15,18,35,34,36;
                !(z:A).
                    (z:A) << (while:(A->B)->A->A) (f:A->B) (x:A)
                    ==> (f:A->B) (z:A) = (g:A->B) (z:A) [41] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!f:A->B. (!x:A y:A. P f x /\\ y << G f x ==> y << x)\n         ==> !x. terminates f x ==> !y. y << while f x ==> y << x")
  (fun th -> ASM_MESON_TAC [th])),6,5,3,12,11,10,9,15,18,35,34,40;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,5,4,3,12,11,10,9,15,18,35,34,41;
              (terminates:(A->B)->A->bool) (f:A->B) (x:A) =
              (terminates:(A->B)->A->bool) (g:A->B) (x:A) /\
              ((terminates:(A->B)->A->bool) (f:A->B) (x:A) /\
               (terminates:(A->B)->A->bool) (g:A->B) (x:A)
               ==> (while:(A->B)->A->A) (f:A->B) (x:A) =
                   (while:(A->B)->A->A) (g:A->B) (x:A) /\
                   (H:(A->B)->A->B) (f:A->B)
                   ((while:(A->B)->A->A) (f:A->B) (x:A)) =
                   (H:(A->B)->A->B) (g:A->B)
                   ((while:(A->B)->A->A) (f:A->B) (x:A))) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,9,15,18,26,27,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(a = b) /\\ (a /\\ b ==> (x = y) /\\ (f x = g x))\n      ==> ((if a then f x else d) = (if b then g y else d))"))),6,5,4,3,12,11,10,9,15,18,42;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP WF_REC))),6,5,4,3,12,11,10,9,15,17;
          !(anything:B).
              (?(f:A->B).
                   !(x:A).
                       (f:A->B) (x:A) =
                       (if (terminates:(A->B)->A->bool) (f:A->B) (x:A)
                        then (H:(A->B)->A->B) (f:A->B)
                             ((while:(A->B)->A->A) (f:A->B) (x:A))
                        else (anything:B)))
              ==> (?(f:A->B).
                       !(x:A).
                           (f:A->B) (x:A) =
                           (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                            then (f:A->B)
                                 ((G:(A->B)->A->A) (f:A->B) (x:A))
                            else (H:(A->B)->A->B) (f:A->B) (x:A))) [43]
          proof
            let anything be B;
            !(f:A->B).
                (!(x:A).
                     (f:A->B) (x:A) =
                     (if (terminates:(A->B)->A->bool) (f:A->B) (x:A)
                      then (H:(A->B)->A->B) (f:A->B)
                           ((while:(A->B)->A->A) (f:A->B) (x:A))
                      else (anything:B)))
                ==> (!(x:A).
                         (f:A->B) (x:A) =
                         (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                          then (f:A->B)
                               ((G:(A->B)->A->A) (f:A->B) (x:A))
                          else (H:(A->B)->A->B) (f:A->B) (x:A))) [44]
            proof
              let f be A->B;
              (!(x:A).
                   (if (terminates:(A->B)->A->bool) (f:A->B) (x:A)
                    then (H:(A->B)->A->B) (f:A->B)
                         ((while:(A->B)->A->A) (f:A->B) (x:A))
                    else (anything:B)) =
                   (f:A->B) (x:A))
              ==> (!(x:A).
                       (f:A->B) (x:A) =
                       (if (terminates:(A->B)->A->bool) (f:A->B) (x:A)
                        then (H:(A->B)->A->B) (f:A->B)
                             ((while:(A->B)->A->A) (f:A->B) (x:A))
                        else (anything:B)))
              ==> (!(x:A).
                       (f:A->B) (x:A) =
                       (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                        then (f:A->B) ((G:(A->B)->A->A) (f:A->B) (x:A))
                        else (H:(A->B)->A->B) (f:A->B) (x:A))) [45]
              proof
                assume !(x:A).
                           (if (terminates:(A->B)->A->bool) (f:A->B)
                               (x:A)
                            then (H:(A->B)->A->B) (f:A->B)
                                 ((while:(A->B)->A->A) (f:A->B) (x:A))
                            else (anything:B)) =
                           (f:A->B) (x:A) [46];
                !(x:A).
                    (f:A->B) (x:A) =
                    (if (terminates:(A->B)->A->bool) (f:A->B) (x:A)
                     then (H:(A->B)->A->B) (f:A->B)
                          ((while:(A->B)->A->A) (f:A->B) (x:A))
                     else (anything:B))
                    ==> (f:A->B) (x:A) =
                        (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                         then (f:A->B)
                              ((G:(A->B)->A->A) (f:A->B) (x:A))
                         else (H:(A->B)->A->B) (f:A->B) (x:A)) [47]
                proof
                  let x be A;
                  (P:(A->B)->A->bool) (f:A->B) (x:A)
                  ==> (f:A->B) (x:A) =
                      (if (terminates:(A->B)->A->bool) (f:A->B) (x:A)
                       then (H:(A->B)->A->B) (f:A->B)
                            ((while:(A->B)->A->A) (f:A->B) (x:A))
                       else (anything:B))
                  ==> (f:A->B) (x:A) =
                      (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                       then (f:A->B) ((G:(A->B)->A->A) (f:A->B) (x:A))
                       else (H:(A->B)->A->B) (f:A->B) (x:A)) [48]
                  proof
                    assume (P:(A->B)->A->bool) (f:A->B) (x:A) [49];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,12,11,10,9,15,46,49;
                  ~(P:(A->B)->A->bool) (f:A->B) (x:A)
                  ==> (f:A->B) (x:A) =
                      (if (terminates:(A->B)->A->bool) (f:A->B) (x:A)
                       then (H:(A->B)->A->B) (f:A->B)
                            ((while:(A->B)->A->A) (f:A->B) (x:A))
                       else (anything:B))
                  ==> (f:A->B) (x:A) =
                      (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                       then (f:A->B) ((G:(A->B)->A->A) (f:A->B) (x:A))
                       else (H:(A->B)->A->B) (f:A->B) (x:A)) [50]
                  proof
                    assume ~(P:(A->B)->A->bool) (f:A->B) (x:A) [51];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,12,11,10,9,15,46,51;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "P (f:A->B) (x:A) :bool")),6,5,4,3,12,11,10,9,15,46,48,50;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),6,5,4,3,12,11,10,9,15,46,47;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC (GSYM th)) (MP_TAC th))),6,5,4,3,12,11,10,9,15,45;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,5,4,3,12,11,10,9,15,44;
          ?(f:A->B).
              !(x:A).
                  (f:A->B) (x:A) =
                  (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                   then (f:A->B) ((G:(A->B)->A->A) (f:A->B) (x:A))
                   else (H:(A->B)->A->B) (f:A->B) (x:A)) [52] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?f:A->B. !x. f x = if terminates f x then H f (while f x :A) else anything")
  MP_TAC),6,5,4,3,12,11,10,9,15,16,43;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,12,11,10,9,15,52;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?while. !f:A->B x:A. while f x = if P f x then while f (G f x) else x")
  ((o) STRIP_ASSUME_TAC GSYM)),6,5,4,3,12,11,10,9,13,14;
      ((!(f:A->B) (x:A).
            ~(P:(A->B)->A->bool) (f:A->B) (x:A)
            ==> (terminates:(A->B)->A->bool) (f:A->B) (x:A)) /\
       (!(f:A->B) (x:A).
            (P:(A->B)->A->bool) (f:A->B) (x:A) /\
            (terminates:(A->B)->A->bool) (f:A->B)
            ((G:(A->B)->A->A) (f:A->B) (x:A))
            ==> (terminates:(A->B)->A->bool) (f:A->B) (x:A))) /\
      (!(f:A->B) (terminates':A->bool).
           (!(x:A).
                ~(P:(A->B)->A->bool) (f:A->B) (x:A)
                ==> (terminates':A->bool) (x:A)) /\
           (!(x:A).
                (P:(A->B)->A->bool) (f:A->B) (x:A) /\
                (terminates':A->bool) ((G:(A->B)->A->A) (f:A->B) (x:A))
                ==> (terminates':A->bool) (x:A))
           ==> (!(a:A).
                    (terminates:(A->B)->A->bool) (f:A->B) (a:A)
                    ==> (terminates':A->bool) (a:A))) /\
      (!(f:A->B) (a:A).
           (terminates:(A->B)->A->bool) (f:A->B) (a:A) =
           (~(P:(A->B)->A->bool) (f:A->B) (a:A) \/
            (P:(A->B)->A->bool) (f:A->B) (a:A) /\
            (terminates:(A->B)->A->bool) (f:A->B)
            ((G:(A->B)->A->A) (f:A->B) (a:A))))
      ==> (?(f:A->B).
               !(x:A).
                   (f:A->B) (x:A) =
                   (if (P:(A->B)->A->bool) (f:A->B) (x:A)
                    then (f:A->B) ((G:(A->B)->A->A) (f:A->B) (x:A))
                    else (H:(A->B)->A->B) (f:A->B) (x:A))) [53]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),6,5,4,3,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),6,5,4,3,53;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CHOOSE_THEN MP_TAC
  (prove_inductive_relations_exist
     (parse_term
        "(!x:A. ~(P f x) ==> terminates f x) /\\\n      (!x. P (f:A->B) x /\\ terminates f (G f x) ==> terminates f x)"))),6,5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Tactic to apply WF induction on a free "measured" term in the goal.       *)
(* ------------------------------------------------------------------------- *)

let WF_INDUCT_TAC =
  let qqconv =
    let pth = Miz3_inline.prove
     (`(!x. P x ==> !y. Q x y) <=> !y x. P x ==> Q x y`, ("@binding:wf.ml:422:14:__miz3_local_19963:0", {miz|parameter P be ?26302->bool;
parameter Q be ?26302->?26301->bool;
(!(x:?26302).
     (P:?26302->bool) (x:?26302)
     ==> (!(y:?26301). (Q:?26302->?26301->bool) (x:?26302) (y:?26301))) =
(!(y:?26301) (x:?26302).
     (P:?26302->bool) (x:?26302)
     ==> (Q:?26302->?26301->bool) (x:?26302) (y:?26301)) [1] by MESON_TAC [];
|miz})) in
    GEN_REWRITE_CONV I [pth]
  and eqconv =
    let pth = Miz3_inline.prove
     (`(!m. P m ==> (m = e) ==> Q) <=> (P e ==> Q)`, ("@binding:wf.ml:426:14:__miz3_local_20100:0", {miz|parameter P be ?26320->bool;
parameter e be ?26320;
parameter Q be bool;
(!(m:?26320).
     (P:?26320->bool) (m:?26320)
     ==> (m:?26320) = (e:?26320)
     ==> (Q:bool)) =
((P:?26320->bool) (e:?26320) ==> (Q:bool)) [1] by MESON_TAC [];
|miz})) in
    REWR_CONV pth in
  let rec qqconvs tm =
    try (qqconv THENC BINDER_CONV qqconvs) tm
    with Failure _ -> eqconv tm in
  fun tm (asl,w as gl) ->
    let fvs = frees tm
    and gv = genvar(type_of tm) in
    let pat = list_mk_forall(gv::fvs,mk_imp(mk_eq(gv,tm),w)) in
    let th0 = UNDISCH(PART_MATCH rand num_WF pat) in
    let th1 = MP (SPECL (tm::fvs) th0) (REFL tm) in
    let th2 = CONV_RULE(LAND_CONV qqconvs) (DISCH_ALL th1) in
    (MATCH_MP_TAC th2 THEN MAP_EVERY X_GEN_TAC fvs THEN
     CONV_TAC(LAND_CONV qqconvs) THEN DISCH_THEN ASSUME_TAC) gl;;

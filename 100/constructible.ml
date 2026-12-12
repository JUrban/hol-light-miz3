(* ========================================================================= *)
(* Non-constructibility of irrational cubic equation solutions.              *)
(*                                                                           *)
(* This gives the two classic impossibility results: trisecting an angle or  *)
(* constructing the cube using traditional geometric constructions.          *)
(*                                                                           *)
(* This elementary proof (not using field extensions etc.) is taken from     *)
(* Dickson's "First Course in the Theory of Equations", chapter III.         *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Library/floor.ml";;
needs "Multivariate/transcendentals.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The critical lemma.                                                       *)
(* ------------------------------------------------------------------------- *)

let STEP_LEMMA = Miz3_inline.prove
 (`!P. (!n. P(&n)) /\
       (!x. P x ==> P(--x)) /\
       (!x. P x /\ ~(x = &0) ==> P(inv x)) /\
       (!x y. P x /\ P y ==> P(x + y)) /\
       (!x y. P x /\ P y ==> P(x * y))
       ==> !a b c z u v s.
               P a /\ P b /\ P c /\
               z pow 3 + a * z pow 2 + b * z + c = &0 /\
               P u /\ P v /\ P(s * s) /\ z = u + v * s
               ==> ?w. P w /\ w pow 3 + a * w pow 2 + b * w + c = &0`,
  ("@binding:100/constructible.ml:21:4:STEP_LEMMA:0", {miz|!P.
    (!n. P (real_of_num n)) /\
    (!x. P x ==> P (real_neg x)) /\
    (!x. P x /\ ~(x = (real_of_num 0)) ==> P (real_inv x)) /\
    (!x y. P x /\ P y ==> P (real_add x y)) /\
    (!x y. P x /\ P y ==> P (real_mul x y))
    ==> (!a b c z u v s.
             P a /\
             P b /\
             P c /\
             real_add (real_pow z 3)
             (real_add (real_mul a (real_pow z 2))
             (real_add (real_mul b z) c)) =
             (real_of_num 0) /\
             P u /\
             P v /\
             P (real_mul s s) /\
             z = real_add u (real_mul v s)
             ==> (?w.
                      P w /\
                      real_add (real_pow w 3)
                      (real_add (real_mul a (real_pow w 2))
                      (real_add (real_mul b w) c)) =
                      (real_of_num 0))) [1]
proof
  let P be real->bool;
  (!x y. P x /\ P y ==> P (real_mul x y))
  ==> (!x y. P x /\ P y ==> P (real_add x y))
  ==> (!x. P x /\ ~(x = (real_of_num 0)) ==> P (real_inv x))
  ==> (!x. P x ==> P (real_neg x))
  ==> (!n. P (real_of_num n))
  ==> (!a b c z u v s.
           P a /\
           P b /\
           P c /\
           real_add (real_pow z 3)
           (real_add (real_mul a (real_pow z 2))
           (real_add (real_mul b z) c)) =
           (real_of_num 0) /\
           P u /\
           P v /\
           P (real_mul s s) /\
           z = real_add u (real_mul v s)
           ==> (?w.
                    P w /\
                    real_add (real_pow w 3)
                    (real_add (real_mul a (real_pow w 2))
                    (real_add (real_mul b w) c)) =
                    (real_of_num 0))) [2]
  proof
    assume !x y. P x /\ P y ==> P (real_mul x y) [3];
    assume !x y. P x /\ P y ==> P (real_add x y) [4];
    assume !x. P x /\ ~(x = (real_of_num 0)) ==> P (real_inv x) [5];
    assume !x. P x ==> P (real_neg x) [6];
    assume !n. P (real_of_num n) [7];
    !z u v s a b c.
    P a /\
    P b /\
    P c /\
    real_add (real_pow z 3)
    (real_add (real_mul a (real_pow z 2)) (real_add (real_mul b z) c)) =
    (real_of_num 0) /\
    P u /\
    P v /\
    P (real_mul s s) /\
    z = real_add u (real_mul v s)
    ==> (?w.
       P w /\
       real_add (real_pow w 3)
       (real_add (real_mul a (real_pow w 2))
       (real_add (real_mul b w) c)) =
       (real_of_num 0)) [8]
    proof
      let z u v s a b c be real;
      real_mul v s = (real_of_num 0)
      ==> P a /\
          P b /\
          P c /\
          real_add (real_pow z 3)
          (real_add (real_mul a (real_pow z 2))
          (real_add (real_mul b z) c)) =
          (real_of_num 0) /\
          P u /\
          P v /\
          P (real_mul s s) /\
          z = real_add u (real_mul v s)
      ==> (?w.
               P w /\
               real_add (real_pow w 3)
               (real_add (real_mul a (real_pow w 2))
               (real_add (real_mul b w) c)) =
               (real_of_num 0)) [9]
      proof
        assume real_mul v s = (real_of_num 0) [10];
        P a /\
        P b /\
        P c /\
        real_add (real_pow z 3)
        (real_add (real_mul a (real_pow z 2))
        (real_add (real_mul b z) c)) =
        (real_of_num 0) /\
        P u /\
        P v /\
        P (real_mul s s) /\
        z = u
        ==> (?w.
                 P w /\
                 real_add (real_pow w 3)
                 (real_add (real_mul a (real_pow w 2))
                 (real_add (real_mul b w) c)) =
                 (real_of_num 0)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),7,6,5,4,3,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ADD_RID]),7,6,5,4,3,10,11;
      ~(real_mul v s = (real_of_num 0))
      ==> P a /\
          P b /\
          P c /\
          real_add (real_pow z 3)
          (real_add (real_mul a (real_pow z 2))
          (real_add (real_mul b z) c)) =
          (real_of_num 0) /\
          P u /\
          P v /\
          P (real_mul s s) /\
          z = real_add u (real_mul v s)
      ==> (?w.
               P w /\
               real_add (real_pow w 3)
               (real_add (real_mul a (real_pow w 2))
               (real_add (real_mul b w) c)) =
               (real_of_num 0)) [12]
      proof
        assume ~(real_mul v s = (real_of_num 0)) [13];
        z = real_add u (real_mul v s)
        ==> P (real_mul s s)
        ==> P v
        ==> P u
        ==> real_add (real_pow z 3)
            (real_add (real_mul a (real_pow z 2))
            (real_add (real_mul b z) c)) =
            (real_of_num 0)
        ==> P c
        ==> P b
        ==> P a
        ==> (?w.
                 P w /\
                 real_add (real_pow w 3)
                 (real_add (real_mul a (real_pow w 2))
                 (real_add (real_mul b w) c)) =
                 (real_of_num 0)) [14]
        proof
          assume z = real_add u (real_mul v s) [15];
          assume P (real_mul s s) [16];
          assume P v [17];
          assume P u [18];
          assume real_add (real_pow z 3)
                 (real_add (real_mul a (real_pow z 2))
                 (real_add (real_mul b z) c)) =
                 (real_of_num 0) [19];
          assume P c [20];
          assume P b [21];
          assume P a [22];
          P (real_mul s s)
          ==> P v
          ==> P u
          ==> real_add (real_pow (real_add u (real_mul v s)) 3)
              (real_add
               (real_mul a (real_pow (real_add u (real_mul v s)) 2))
              (real_add (real_mul b (real_add u (real_mul v s))) c)) =
              (real_of_num 0)
          ==> (?w.
                   P w /\
                   real_add (real_pow w 3)
                   (real_add (real_mul a (real_pow w 2))
                   (real_add (real_mul b w) c)) =
                   (real_of_num 0)) [23]
          proof
            assume P (real_mul s s) [24];
            assume P v [25];
            assume P u [26];
            assume real_add (real_pow (real_add u (real_mul v s)) 3)
                   (real_add
                    (real_mul a
                    (real_pow (real_add u (real_mul v s)) 2))
                   (real_add (real_mul b (real_add u (real_mul v s)))
                   c)) =
                   (real_of_num 0) [27];
            !B A.
                real_add (real_mul (real_pow s 2) (real_pow v 3))
                (real_add
                 (real_mul (real_of_num 2) (real_mul a (real_mul u v)))
                (real_add
                 (real_mul (real_of_num 3) (real_mul (real_pow u 2) v))
                (real_mul b v))) =
                B
                ==> real_add
                    (real_mul a
                    (real_mul (real_pow s 2) (real_pow v 2)))
                    (real_add
                     (real_mul (real_of_num 3)
                     (real_mul (real_pow s 2)
                     (real_mul u (real_pow v 2))))
                    (real_add (real_mul a (real_pow u 2))
                    (real_add (real_pow u 3)
                    (real_add (real_mul b u) c)))) =
                    A
                ==> (?w.
                         P w /\
                         real_add (real_pow w 3)
                         (real_add (real_mul a (real_pow w 2))
                         (real_add (real_mul b w) c)) =
                         (real_of_num 0)) [28]
            proof
              let B A be real;
              assume real_add (real_mul (real_pow s 2) (real_pow v 3))
                     (real_add
                      (real_mul (real_of_num 2)
                      (real_mul a (real_mul u v)))
                     (real_add
                      (real_mul (real_of_num 3)
                      (real_mul (real_pow u 2) v))
                     (real_mul b v))) =
                     B [29];
              assume real_add
                     (real_mul a
                     (real_mul (real_pow s 2) (real_pow v 2)))
                     (real_add
                      (real_mul (real_of_num 3)
                      (real_mul (real_pow s 2)
                      (real_mul u (real_pow v 2))))
                     (real_add (real_mul a (real_pow u 2))
                     (real_add (real_pow u 3)
                     (real_add (real_mul b u) c)))) =
                     A [30];
              (real_of_num 0) =
              real_add (real_pow (real_add u (real_mul v s)) 3)
              (real_add
               (real_mul a (real_pow (real_add u (real_mul v s)) 2))
              (real_add (real_mul b (real_add u (real_mul v s))) c))
              ==> A =
                  real_add
                  (real_mul a (real_mul (real_pow s 2) (real_pow v 2)))
                  (real_add
                   (real_mul (real_of_num 3)
                   (real_mul (real_pow s 2)
                   (real_mul u (real_pow v 2))))
                  (real_add (real_mul a (real_pow u 2))
                  (real_add (real_pow u 3) (real_add (real_mul b u) c))))
              ==> B =
                  real_add (real_mul (real_pow s 2) (real_pow v 3))
                  (real_add
                   (real_mul (real_of_num 2)
                   (real_mul a (real_mul u v)))
                  (real_add
                   (real_mul (real_of_num 3)
                   (real_mul (real_pow u 2) v))
                  (real_mul b v)))
              ==> real_add A (real_mul B s) = (real_of_num 0) [31]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RING),7,6,5,4,3,13,22,21,20,26,25,24;
              real_add A (real_mul B s) = (real_of_num 0) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC SYM))),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,31;
              real_add A (real_mul B s) = (real_of_num 0)
              ==> (?w.
                       P w /\
                       real_add (real_pow w 3)
                       (real_add (real_mul a (real_pow w 2))
                       (real_add (real_mul b w) c)) =
                       (real_of_num 0)) [33]
              proof
                assume real_add A (real_mul B s) = (real_of_num 0) [34];
                P s
                ==> (?w.
                         P w /\
                         real_add (real_pow w 3)
                         (real_add (real_mul a (real_pow w 2))
                         (real_add (real_mul b w) c)) =
                         (real_of_num 0)) [35]
                proof
                  assume P s [36];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,34,36;
                ~P s
                ==> (?w.
                         P w /\
                         real_add (real_pow w 3)
                         (real_add (real_mul a (real_pow w 2))
                         (real_add (real_mul b w) c)) =
                         (real_of_num 0)) [37]
                proof
                  assume ~P s [38];
                  ~(B = (real_of_num 0)) ==> ~ ~P s [39]
                  proof
                    assume ~(B = (real_of_num 0)) [40];
                    P
                    (real_add
                     (real_mul a
                     (real_mul (real_mul s s) (real_mul v v)))
                    (real_add
                     (real_mul (real_of_num 3)
                     (real_mul (real_mul s s)
                     (real_mul u (real_mul v v))))
                    (real_add (real_mul a (real_mul u u))
                    (real_add (real_mul u (real_mul u u))
                    (real_add (real_mul b u) c))))) [41]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REPEAT
  (orelse_ (FIRST_ASSUM MATCH_ACCEPT_TAC)
     (then_ (FIRST_ASSUM MATCH_MP_TAC) (REPEAT CONJ_TAC)))),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40;
                    P
                    (real_add
                     (real_mul a
                     (real_mul (real_pow s 2) (real_pow v 2)))
                    (real_add
                     (real_mul (real_of_num 3)
                     (real_mul (real_pow s 2)
                     (real_mul u (real_pow v 2))))
                    (real_add (real_mul a (real_pow u 2))
                    (real_add (real_pow u 3)
                    (real_add (real_mul b u) c))))) [42]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x pow 3 = x * x * x"); REAL_POW_2]),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40,41;
                    P A [43]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["A"; "B"]),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40,42;
                    P (real_neg A) [44]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40,43;
                    P
                    (real_add
                     (real_mul (real_mul s s)
                     (real_mul v (real_mul v v)))
                    (real_add
                     (real_mul (real_of_num 2)
                     (real_mul a (real_mul u v)))
                    (real_add
                     (real_mul (real_of_num 3)
                     (real_mul (real_mul u u) v))
                    (real_mul b v)))) [45]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REPEAT
  (orelse_ (FIRST_ASSUM MATCH_ACCEPT_TAC)
     (then_ (FIRST_ASSUM MATCH_MP_TAC) (REPEAT CONJ_TAC)))),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40;
                    P
                    (real_add (real_mul (real_pow s 2) (real_pow v 3))
                    (real_add
                     (real_mul (real_of_num 2)
                     (real_mul a (real_mul u v)))
                    (real_add
                     (real_mul (real_of_num 3)
                     (real_mul (real_pow u 2) v))
                    (real_mul b v)))) [46]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x pow 3 = x * x * x"); REAL_POW_2]),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40,45;
                    P B [47]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["A"; "B"]),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40,46;
                    P B /\ ~(B = (real_of_num 0)) [48]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40,47;
                    P (real_inv B) [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40,48;
                    P (real_neg A) /\ P (real_inv B) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40,44,49;
                    P (real_mul (real_neg A) (real_inv B)) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40,50;
                    P (real_div (real_neg A) B) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div]),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40,51;
                    s = real_div (real_neg A) B ==> P s [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40,52;
                    (~(B = (real_of_num 0))
                     ==> s = real_div (real_neg A) B)
                    ==> P s [54]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,40,53;
                    P s [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (REAL_FIELD
           (parse_term "A + B * s = &0 ==> ~(B = &0) ==> s = --A / B"))))),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,34,40,54;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,34,40,55;
                  ~P s ==> B = (real_of_num 0) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,34,39;
                  B = (real_of_num 0) [57]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~P(s:real)")),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,34,38,56;
                  B = (real_of_num 0)
                  ==> (?w.
                           P w /\
                           real_add (real_pow w 3)
                           (real_add (real_mul a (real_pow w 2))
                           (real_add (real_mul b w) c)) =
                           (real_of_num 0)) [58]
                  proof
                    assume B = (real_of_num 0) [59];
                    ~(real_mul v s = (real_of_num 0))
                    ==> P a
                    ==> P b
                    ==> P c
                    ==> real_add
                        (real_pow (real_add u (real_mul v s)) 3)
                        (real_add
                         (real_mul a
                         (real_pow (real_add u (real_mul v s)) 2))
                        (real_add
                         (real_mul b (real_add u (real_mul v s)))
                        c)) =
                        (real_of_num 0)
                    ==> P u
                    ==> P v
                    ==> P (real_mul s s)
                    ==> real_add
                        (real_mul a
                        (real_mul (real_pow s 2) (real_pow v 2)))
                        (real_add
                         (real_mul (real_of_num 3)
                         (real_mul (real_pow s 2)
                         (real_mul u (real_pow v 2))))
                        (real_add (real_mul a (real_pow u 2))
                        (real_add (real_pow u 3)
                        (real_add (real_mul b u) c)))) =
                        A
                    ==> real_add
                        (real_mul (real_pow s 2) (real_pow v 3))
                        (real_add
                         (real_mul (real_of_num 2)
                         (real_mul a (real_mul u v)))
                        (real_add
                         (real_mul (real_of_num 3)
                         (real_mul (real_pow u 2) v))
                        (real_mul b v))) =
                        B
                    ==> real_add A (real_mul B s) = (real_of_num 0)
                    ==> ~P s
                    ==> B = (real_of_num 0)
                    ==> real_add
                        (real_pow
                         (real_neg
                         (real_add a (real_mul (real_of_num 2) u)))
                        3)
                        (real_add
                         (real_mul a
                         (real_pow
                          (real_neg
                          (real_add a (real_mul (real_of_num 2) u)))
                         2))
                        (real_add
                         (real_mul b
                         (real_neg
                         (real_add a (real_mul (real_of_num 2) u))))
                        c)) =
                        (real_of_num 0) [60]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC REAL_RING),7,6,5,4,3;
                    real_add
                    (real_pow
                     (real_neg
                     (real_add a (real_mul (real_of_num 2) u)))
                    3)
                    (real_add
                     (real_mul a
                     (real_pow
                      (real_neg
                      (real_add a (real_mul (real_of_num 2) u)))
                     2))
                    (real_add
                     (real_mul b
                     (real_neg
                     (real_add a (real_mul (real_of_num 2) u))))
                    c)) =
                    (real_of_num 0) [61]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (check ((o) ((o) not is_forall) concl))))),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,34,38,59,60;
                    P
                    (real_neg
                    (real_add a (real_mul (real_of_num 2) u))) /\
                    real_add
                    (real_pow
                     (real_neg
                     (real_add a (real_mul (real_of_num 2) u)))
                    3)
                    (real_add
                     (real_mul a
                     (real_pow
                      (real_neg
                      (real_add a (real_mul (real_of_num 2) u)))
                     2))
                    (real_add
                     (real_mul b
                     (real_neg
                     (real_add a (real_mul (real_of_num 2) u))))
                    c)) =
                    (real_of_num 0) [62]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,34,38,59,61;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "--(a + &2 * u)")),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,34,38,59,62;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "B = &0") ASSUME_TAC),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,34,38,57,58;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(P:real->bool) s")),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,34,35,37;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "A + B * s = &0") ASSUME_TAC),7,6,5,4,3,13,22,21,20,27,26,25,24,30,29,32,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY ABBREV_TAC
  [parse_term
     "A = a * s pow 2 * v pow 2 + &3 * s pow 2 * u * v pow 2 +\n         a * u pow 2 + u pow 3 +  b * u + c";
  parse_term
    "B = s pow 2 * v pow 3 + &2 * a * u * v + &3 * u pow 2 * v + b * v"]),7,6,5,4,3,13,22,21,20,27,26,25,24,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),7,6,5,4,3,13,22,21,20,19,18,17,16,15,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,3,13,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "v * s = &0")),7,6,5,4,3,9,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),7,6,5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Instantiate to square roots.                                              *)
(* ------------------------------------------------------------------------- *)

let STEP_LEMMA_SQRT = Miz3_inline.prove
 (`!P. (!n. P(&n)) /\
       (!x. P x ==> P(--x)) /\
       (!x. P x /\ ~(x = &0) ==> P(inv x)) /\
       (!x y. P x /\ P y ==> P(x + y)) /\
       (!x y. P x /\ P y ==> P(x * y))
       ==> !a b c z u v s.
               P a /\ P b /\ P c /\
               z pow 3 + a * z pow 2 + b * z + c = &0 /\
               P u /\ P v /\ P(s) /\ &0 <= s /\ z = u + v * sqrt(s)
               ==> ?w. P w /\ w pow 3 + a * w pow 2 + b * w + c = &0`,
  ("@binding:100/constructible.ml:64:4:STEP_LEMMA_SQRT:0", {miz|!P. ((forall n. P (&n)) /\
(forall x. P x ==> P (--x)) /\
(forall x. P x /\ ~(x = &0) ==> P (inv x)) /\
(forall x y. P x /\ P y ==> P (x + y)) /\
(forall x y. P x /\ P y ==> P (x * y))
==> (forall a b c z u v s.
         P a /\
         P b /\
         P c /\
         z pow 3 + a * z pow 2 + b * z + c = &0 /\
         P u /\
         P v /\
         P s /\
         &0 <= s /\
         z = u + v * sqrt s
         ==> (exists w. P w /\ w pow 3 + a * w pow 2 + b * w + c = &0)))
proof
  let P be real->bool;
  now [sufficient]
    assume forall a b c z u v s.
        P a /\
        P b /\
        P c /\
        z pow 3 + a * z pow 2 + b * z + c = &0 /\
        P u /\
        P v /\
        P (s * s) /\
        z = u + v * s
        ==> (exists w. P w /\ w pow 3 + a * w pow 2 + b * w + c = &0) [hyp];
    thus forall a b c z u v s.
        P a /\
        P b /\
        P c /\
        z pow 3 + a * z pow 2 + b * z + c = &0 /\
        P u /\
        P v /\
        P s /\
        &0 <= s /\
        z = u + v * sqrt s
        ==> (exists w. P w /\ w pow 3 + a * w pow 2 + b * w + c = &0)
    proof
      let a b c z u v s be real;
      assume P a /\
      P b /\
      P c /\
      z pow 3 + a * z pow 2 + b * z + c = &0 /\
      P u /\
      P v /\
      P s /\
      &0 <= s /\
      z = u + v * sqrt s [hyp2];
      exists z u v s.
          P a /\
          P b /\
          P c /\
          z pow 3 + a * z pow 2 + b * z + c = &0 /\
          P u /\
          P v /\
          P (s * s) /\
          z = u + v * s [sufficient2] by ASM_MESON_TAC [SQRT_POW_2; REAL_POW_2], hyp2;
    qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, sufficient2;
  end;
qed by DISCH_THEN ((o) ASSUME_TAC (MATCH_MP STEP_LEMMA)), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Numbers definable by radicals involving square roots only.                *)
(* ------------------------------------------------------------------------- *)

let radical_RULES,radical_INDUCT,radical_CASES = new_inductive_definition
 `(!x. rational x ==> radical x) /\
  (!x. radical x ==> radical (--x)) /\
  (!x. radical x /\ ~(x = &0) ==> radical (inv x)) /\
  (!x y. radical x /\ radical y ==> radical (x + y)) /\
  (!x y. radical x /\ radical y ==> radical (x * y)) /\
  (!x. radical x /\ &0 <= x ==> radical (sqrt x))`;;

let RADICAL_RULES = Miz3_inline.prove
 (`(!n. radical(&n)) /\
   (!x. rational x ==> radical x) /\
   (!x. radical x ==> radical (--x)) /\
   (!x. radical x /\ ~(x = &0) ==> radical (inv x)) /\
   (!x y. radical x /\ radical y ==> radical (x + y)) /\
   (!x y. radical x /\ radical y ==> radical (x - y)) /\
   (!x y. radical x /\ radical y ==> radical (x * y)) /\
   (!x y. radical x /\ radical y /\ ~(y = &0) ==> radical (x / y)) /\
   (!x n. radical x ==> radical(x pow n)) /\
   (!x. radical x /\ &0 <= x ==> radical (sqrt x))`,
  ("@binding:100/constructible.ml:91:4:RADICAL_RULES:0", {miz|(forall n. radical (&n)) /\
(forall x. rational x ==> radical x) /\
(forall x. radical x ==> radical (--x)) /\
(forall x. radical x /\ ~(x = &0) ==> radical (inv x)) /\
(forall x y. radical x /\ radical y ==> radical (x + y)) /\
(forall x y. radical x /\ radical y ==> radical (x - y)) /\
(forall x y. radical x /\ radical y ==> radical (x * y)) /\
(forall x y. radical x /\ radical y /\ ~(y = &0) ==> radical (x / y)) /\
(forall x n. radical x ==> radical (x pow n)) /\
(forall x. radical x /\ &0 <= x ==> radical (sqrt x))
proof
  forall x n. radical x ==> radical (x pow n) [sufficient]
  proof
    let x be real;
    radical x ==> radical (x pow 0) [base] by ASM_SIMP_TAC [radical_RULES; real_pow; RATIONAL_NUM];
    now [step]
      let n be num;
      assume radical x ==> radical (x pow n) [hyp];
      thus radical x ==> radical (x pow SUC n) by ASM_SIMP_TAC [radical_RULES; real_pow; RATIONAL_NUM], hyp;
    end;
  qed by INDUCT_TAC, base, step;
qed by SIMP_TAC [real_div; real_sub; radical_RULES; RATIONAL_NUM], sufficient;
|miz}));;

let RADICAL_TAC =
  REPEAT(MATCH_ACCEPT_TAC (CONJUNCT1 RADICAL_RULES) ORELSE
         (MAP_FIRST MATCH_MP_TAC(tl(tl(CONJUNCTS RADICAL_RULES))) THEN
          REPEAT CONJ_TAC));;

(* ------------------------------------------------------------------------- *)
(* Explicit "expressions" to support inductive proof.                        *)
(* ------------------------------------------------------------------------- *)

let expression_INDUCT,expression_RECURSION = define_type
 "expression = Constant real
             | Negation expression
             | Inverse expression
             | Addition expression expression
             | Multiplication expression expression
             | Sqrt expression";;

(* ------------------------------------------------------------------------- *)
(* Interpretation.                                                           *)
(* ------------------------------------------------------------------------- *)

let value = define
 `(value(Constant x) = x) /\
  (value(Negation e) = --(value e)) /\
  (value(Inverse e) = inv(value e)) /\
  (value(Addition e1 e2) = value e1 + value e2) /\
  (value(Multiplication e1 e2) = value e1 * value e2) /\
  (value(Sqrt e) = sqrt(value e))`;;

(* ------------------------------------------------------------------------- *)
(* Wellformedness of an expression.                                          *)
(* ------------------------------------------------------------------------- *)

let wellformed = define
 `(wellformed(Constant x) <=> rational x) /\
  (wellformed(Negation e) <=> wellformed e) /\
  (wellformed(Inverse e) <=> ~(value e = &0) /\ wellformed e) /\
  (wellformed(Addition e1 e2) <=> wellformed e1 /\ wellformed e2) /\
  (wellformed(Multiplication e1 e2) <=> wellformed e1 /\ wellformed e2) /\
  (wellformed(Sqrt e) <=> &0 <= value e /\ wellformed e)`;;

(* ------------------------------------------------------------------------- *)
(* The set of radicals in an expression.                                     *)
(* ------------------------------------------------------------------------- *)

let radicals = define
 `(radicals(Constant x) = {}) /\
  (radicals(Negation e) = radicals e) /\
  (radicals(Inverse e) = radicals e) /\
  (radicals(Addition e1 e2) = (radicals e1) UNION (radicals e2)) /\
  (radicals(Multiplication e1 e2) = (radicals e1) UNION (radicals e2)) /\
  (radicals(Sqrt e) = e INSERT (radicals e))`;;

let FINITE_RADICALS = Miz3_inline.prove
 (`!e. FINITE(radicals e)`,
  ("@binding:100/constructible.ml:159:4:FINITE_RADICALS:0", {miz|forall e. FINITE (radicals e)
proof
  (forall a. FINITE (radicals (Constant a))) /\
  (forall a. FINITE (radicals a) ==> FINITE (radicals (Negation a))) /\
  (forall a. FINITE (radicals a) ==> FINITE (radicals (Inverse a))) /\
  (forall a0 a1.
       FINITE (radicals a0) /\ FINITE (radicals a1)
       ==> FINITE (radicals (Addition a0 a1))) /\
  (forall a0 a1.
       FINITE (radicals a0) /\ FINITE (radicals a1)
       ==> FINITE (radicals (Multiplication a0 a1))) /\
  (forall a. FINITE (radicals a) ==> FINITE (radicals (Sqrt a))) [sufficient] by SIMP_TAC [radicals; FINITE_RULES; FINITE_UNION];
qed by MATCH_MP_TAC expression_INDUCT, sufficient;
|miz}));;

let WELLFORMED_RADICALS = Miz3_inline.prove
 (`!e. wellformed e ==> !r. r IN radicals(e) ==> &0 <= value r`,
  ("@binding:100/constructible.ml:164:4:WELLFORMED_RADICALS:0", {miz|forall e.
    wellformed e ==> (forall r. r IN radicals e ==> &0 <= value r)
proof
  (forall a.
       wellformed (Constant a)
       ==> (forall r. r IN radicals (Constant a) ==> &0 <= value r)) /\
  (forall a.
       (wellformed a ==> (forall r. r IN radicals a ==> &0 <= value r))
       ==> wellformed (Negation a)
       ==> (forall r. r IN radicals (Negation a) ==> &0 <= value r)) /\
  (forall a.
       (wellformed a ==> (forall r. r IN radicals a ==> &0 <= value r))
       ==> wellformed (Inverse a)
       ==> (forall r. r IN radicals (Inverse a) ==> &0 <= value r)) /\
  (forall a0 a1.
       (wellformed a0 ==> (forall r. r IN radicals a0 ==> &0 <= value r)) /\
       (wellformed a1 ==> (forall r. r IN radicals a1 ==> &0 <= value r))
       ==> wellformed (Addition a0 a1)
       ==> (forall r. r IN radicals (Addition a0 a1) ==> &0 <= value r)) /\
  (forall a0 a1.
       (wellformed a0 ==> (forall r. r IN radicals a0 ==> &0 <= value r)) /\
       (wellformed a1 ==> (forall r. r IN radicals a1 ==> &0 <= value r))
       ==> wellformed (Multiplication a0 a1)
       ==> (forall r.
                r IN radicals (Multiplication a0 a1) ==> &0 <= value r)) /\
  (forall a.
       (wellformed a ==> (forall r. r IN radicals a ==> &0 <= value r))
       ==> wellformed (Sqrt a)
       ==> (forall r. r IN radicals (Sqrt a) ==> &0 <= value r)) [sufficient] by (REWRITE_TAC [radicals; wellformed; NOT_IN_EMPTY; IN_UNION; IN_INSERT] THEN MESON_TAC []);
qed by MATCH_MP_TAC expression_INDUCT, sufficient;
|miz}));;

let RADICALS_WELLFORMED = Miz3_inline.prove
 (`!e. wellformed e ==> !r. r IN radicals e ==> wellformed r`,
  ("@binding:100/constructible.ml:170:4:RADICALS_WELLFORMED:0", {miz|forall e. wellformed e ==> (forall r. r IN radicals e ==> wellformed r)
proof
  (forall a.
       wellformed (Constant a)
       ==> (forall r. r IN radicals (Constant a) ==> wellformed r)) /\
  (forall a.
       (wellformed a ==> (forall r. r IN radicals a ==> wellformed r))
       ==> wellformed (Negation a)
       ==> (forall r. r IN radicals (Negation a) ==> wellformed r)) /\
  (forall a.
       (wellformed a ==> (forall r. r IN radicals a ==> wellformed r))
       ==> wellformed (Inverse a)
       ==> (forall r. r IN radicals (Inverse a) ==> wellformed r)) /\
  (forall a0 a1.
       (wellformed a0 ==> (forall r. r IN radicals a0 ==> wellformed r)) /\
       (wellformed a1 ==> (forall r. r IN radicals a1 ==> wellformed r))
       ==> wellformed (Addition a0 a1)
       ==> (forall r. r IN radicals (Addition a0 a1) ==> wellformed r)) /\
  (forall a0 a1.
       (wellformed a0 ==> (forall r. r IN radicals a0 ==> wellformed r)) /\
       (wellformed a1 ==> (forall r. r IN radicals a1 ==> wellformed r))
       ==> wellformed (Multiplication a0 a1)
       ==> (forall r.
                r IN radicals (Multiplication a0 a1) ==> wellformed r)) /\
  (forall a.
       (wellformed a ==> (forall r. r IN radicals a ==> wellformed r))
       ==> wellformed (Sqrt a)
       ==> (forall r. r IN radicals (Sqrt a) ==> wellformed r)) [sufficient] by (REWRITE_TAC [radicals; wellformed; NOT_IN_EMPTY; IN_UNION; IN_INSERT] THEN MESON_TAC []);
qed by MATCH_MP_TAC expression_INDUCT, sufficient;
|miz}));;

let RADICALS_SUBSET = Miz3_inline.prove
 (`!e r. r IN radicals e ==> radicals(r) SUBSET radicals(e)`,
  ("@binding:100/constructible.ml:176:4:RADICALS_SUBSET:0", {miz|forall e r. r IN radicals e ==> radicals r SUBSET radicals e
proof
  (forall a r.
       r IN radicals (Constant a)
       ==> radicals r SUBSET radicals (Constant a)) /\
  (forall a.
       (forall r. r IN radicals a ==> radicals r SUBSET radicals a)
       ==> (forall r.
                r IN radicals (Negation a)
                ==> radicals r SUBSET radicals (Negation a))) /\
  (forall a.
       (forall r. r IN radicals a ==> radicals r SUBSET radicals a)
       ==> (forall r.
                r IN radicals (Inverse a)
                ==> radicals r SUBSET radicals (Inverse a))) /\
  (forall a0 a1.
       (forall r. r IN radicals a0 ==> radicals r SUBSET radicals a0) /\
       (forall r. r IN radicals a1 ==> radicals r SUBSET radicals a1)
       ==> (forall r.
                r IN radicals (Addition a0 a1)
                ==> radicals r SUBSET radicals (Addition a0 a1))) /\
  (forall a0 a1.
       (forall r. r IN radicals a0 ==> radicals r SUBSET radicals a0) /\
       (forall r. r IN radicals a1 ==> radicals r SUBSET radicals a1)
       ==> (forall r.
                r IN radicals (Multiplication a0 a1)
                ==> radicals r SUBSET radicals (Multiplication a0 a1))) /\
  (forall a.
       (forall r. r IN radicals a ==> radicals r SUBSET radicals a)
       ==> (forall r.
                r IN radicals (Sqrt a)
                ==> radicals r SUBSET radicals (Sqrt a))) [sufficient] by (REWRITE_TAC [radicals; IN_UNION; NOT_IN_EMPTY; IN_INSERT; SUBSET] THEN MESON_TAC []);
qed by MATCH_MP_TAC expression_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that every radical is the interpretation of a wellformed expresion.  *)
(* ------------------------------------------------------------------------- *)

let RADICAL_EXPRESSION = Miz3_inline.prove
 (`!x. radical x <=> ?e. wellformed e /\ x = value e`,
  ("@binding:100/constructible.ml:186:4:RADICAL_EXPRESSION:0", {miz|forall x. radical x <=> (exists e. wellformed e /\ x = value e)
proof
  let x be real;
  radical x ==> (exists e. wellformed e /\ x = value e) [forward]
  proof
    now [branch]
      let x be real;
      assume rational x [hyp];
      thus exists e. wellformed e /\ x = value e by ASM_MESON_TAC [value; wellformed], hyp;
    end;
    now [branch2]
      let e be expression;
      let x be real;
      assume wellformed e [hyp2];
      assume x = value e [hyp3];
      thus exists e. wellformed e /\ --x = value e
      proof
        exists e'. wellformed e' /\ --value e = value e' [sufficient3] by ASM_MESON_TAC [value; wellformed], hyp2;
      qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), hyp2, hyp3, sufficient3;
    end;
    now [branch3]
      let e be expression;
      let x be real;
      assume wellformed e [hyp4];
      assume x = value e [hyp5];
      assume ~(x = &0) [hyp6];
      thus exists e. wellformed e /\ inv x = value e
      proof
        now [sufficient4]
          assume ~(value e = &0) [hyp7];
          thus exists e'. wellformed e' /\ inv (value e) = value e' by ASM_MESON_TAC [value; wellformed], hyp4, hyp7;
        end;
      qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), hyp4, hyp5, hyp6, sufficient4;
    end;
    now [branch4]
      let e' e be expression;
      let x y be real;
      assume wellformed e [hyp8];
      assume x = value e [hyp9];
      assume wellformed e' [hyp10];
      assume y = value e' [hyp11];
      thus exists e. wellformed e /\ x + y = value e
      proof
        exists e''. wellformed e'' /\ value e + value e' = value e'' [sufficient5] by ASM_MESON_TAC [value; wellformed], hyp8, hyp10;
      qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), hyp8, hyp9, hyp10, hyp11, sufficient5;
    end;
    now [branch5]
      let e' e be expression;
      let x y be real;
      assume wellformed e [hyp12];
      assume x = value e [hyp13];
      assume wellformed e' [hyp14];
      assume y = value e' [hyp15];
      thus exists e. wellformed e /\ x * y = value e
      proof
        exists e''. wellformed e'' /\ value e * value e' = value e'' [sufficient6] by ASM_MESON_TAC [value; wellformed], hyp12, hyp14;
      qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), hyp12, hyp13, hyp14, hyp15, sufficient6;
    end;
    now [branch6]
      let e be expression;
      let x be real;
      assume wellformed e [hyp16];
      assume x = value e [hyp17];
      assume &0 <= x [hyp18];
      thus exists e. wellformed e /\ sqrt x = value e
      proof
        now [sufficient7]
          assume &0 <= value e [hyp19];
          thus exists e'. wellformed e' /\ sqrt (value e) = value e' by ASM_MESON_TAC [value; wellformed], hyp16, hyp19;
        end;
      qed by REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC), hyp16, hyp17, hyp18, sufficient7;
    end;
    (forall x. rational x ==> (exists e. wellformed e /\ x = value e)) /\
    (forall x.
         (exists e. wellformed e /\ x = value e)
         ==> (exists e. wellformed e /\ --x = value e)) /\
    (forall x.
         (exists e. wellformed e /\ x = value e) /\ ~(x = &0)
         ==> (exists e. wellformed e /\ inv x = value e)) /\
    (forall x y.
         (exists e. wellformed e /\ x = value e) /\
         (exists e. wellformed e /\ y = value e)
         ==> (exists e. wellformed e /\ x + y = value e)) /\
    (forall x y.
         (exists e. wellformed e /\ x = value e) /\
         (exists e. wellformed e /\ y = value e)
         ==> (exists e. wellformed e /\ x * y = value e)) /\
    (forall x.
         (exists e. wellformed e /\ x = value e) /\ &0 <= x
         ==> (exists e. wellformed e /\ sqrt x = value e)) [sufficient2] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6;
    forall x. radical x ==> (exists e. wellformed e /\ x = value e) [sufficient] by MATCH_MP_TAC radical_INDUCT, sufficient2;
  qed by SPEC_TAC (`x:real`, `x:real`), sufficient;
  (exists e. wellformed e /\ x = value e) ==> radical x [backward]
  proof
    (forall a. wellformed (Constant a) ==> radical (value (Constant a))) /\
    (forall a.
         (wellformed a ==> radical (value a))
         ==> wellformed (Negation a)
         ==> radical (value (Negation a))) /\
    (forall a.
         (wellformed a ==> radical (value a))
         ==> wellformed (Inverse a)
         ==> radical (value (Inverse a))) /\
    (forall a0 a1.
         (wellformed a0 ==> radical (value a0)) /\
         (wellformed a1 ==> radical (value a1))
         ==> wellformed (Addition a0 a1)
         ==> radical (value (Addition a0 a1))) /\
    (forall a0 a1.
         (wellformed a0 ==> radical (value a0)) /\
         (wellformed a1 ==> radical (value a1))
         ==> wellformed (Multiplication a0 a1)
         ==> radical (value (Multiplication a0 a1))) /\
    (forall a.
         (wellformed a ==> radical (value a))
         ==> wellformed (Sqrt a)
         ==> radical (value (Sqrt a))) [sufficient13] by (REWRITE_TAC [value; wellformed] THEN SIMP_TAC [radical_RULES]);
    forall e. wellformed e ==> radical (value e) [sufficient12] by MATCH_MP_TAC expression_INDUCT, sufficient13;
    forall e.
        wellformed e ==> (forall x. x = value e ==> radical (value e)) [sufficient11] by REWRITE_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL], sufficient12;
    forall e x. wellformed e /\ x = value e ==> radical (value e) [sufficient10] by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient11;
    forall x e. wellformed e /\ x = value e ==> radical (value e) [sufficient9] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient10;
    forall x. (exists e. wellformed e /\ x = value e) ==> radical x [sufficient8] by SIMP_TAC [LEFT_IMP_EXISTS_THM], sufficient9;
  qed by SPEC_TAC (`x:real`, `x:real`), sufficient8;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Nesting depth of radicals in an expression.                               *)
(* ------------------------------------------------------------------------- *)

let LT_MAX = Miz3_inline.prove
 (`!a b c. a < MAX b c <=> a < b \/ a < c`,
  ("@binding:100/constructible.ml:201:4:LT_MAX:0", {miz|forall a b c. a < MAX b c <=> a < b \/ a < c by ARITH_TAC;
|miz}));;

let depth = define
 `(depth(Constant x) = 0) /\
  (depth(Negation e) = depth e) /\
  (depth(Inverse e) = depth e) /\
  (depth(Addition e1 e2) = MAX (depth e1) (depth e2)) /\
  (depth(Multiplication e1 e2) = MAX (depth e1) (depth e2)) /\
  (depth(Sqrt e) = 1 + depth e)`;;

let IN_RADICALS_SMALLER = Miz3_inline.prove
 (`!r s. s IN radicals(r) ==> depth(s) < depth(r)`,
  ("@binding:100/constructible.ml:213:4:IN_RADICALS_SMALLER:0", {miz|forall r s. s IN radicals r ==> depth s < depth r
proof
  (forall s. s IN {} ==> depth s < 0) /\
  (forall a0 a1.
       (forall s. s IN radicals a0 ==> depth s < depth a0) /\
       (forall s. s IN radicals a1 ==> depth s < depth a1)
       ==> (forall s.
                s IN radicals a0 UNION radicals a1
                ==> depth s < MAX (depth a0) (depth a1))) /\
  (forall a0 a1.
       (forall s. s IN radicals a0 ==> depth s < depth a0) /\
       (forall s. s IN radicals a1 ==> depth s < depth a1)
       ==> (forall s.
                s IN radicals a0 UNION radicals a1
                ==> depth s < MAX (depth a0) (depth a1))) /\
  (forall a.
       (forall s. s IN radicals a ==> depth s < depth a)
       ==> (forall s. s IN a INSERT radicals a ==> depth s < 1 + depth a)) [sufficient2] by (REWRITE_TAC [IN_UNION; NOT_IN_EMPTY; IN_INSERT; LT_MAX] THEN MESON_TAC [ARITH_RULE `s = a \/ s < a ==> s < 1 + a`]);
  (forall a s.
       s IN radicals (Constant a) ==> depth s < depth (Constant a)) /\
  (forall a.
       (forall s. s IN radicals a ==> depth s < depth a)
       ==> (forall s.
                s IN radicals (Negation a)
                ==> depth s < depth (Negation a))) /\
  (forall a.
       (forall s. s IN radicals a ==> depth s < depth a)
       ==> (forall s.
                s IN radicals (Inverse a) ==> depth s < depth (Inverse a))) /\
  (forall a0 a1.
       (forall s. s IN radicals a0 ==> depth s < depth a0) /\
       (forall s. s IN radicals a1 ==> depth s < depth a1)
       ==> (forall s.
                s IN radicals (Addition a0 a1)
                ==> depth s < depth (Addition a0 a1))) /\
  (forall a0 a1.
       (forall s. s IN radicals a0 ==> depth s < depth a0) /\
       (forall s. s IN radicals a1 ==> depth s < depth a1)
       ==> (forall s.
                s IN radicals (Multiplication a0 a1)
                ==> depth s < depth (Multiplication a0 a1))) /\
  (forall a.
       (forall s. s IN radicals a ==> depth s < depth a)
       ==> (forall s.
                s IN radicals (Sqrt a) ==> depth s < depth (Sqrt a))) [sufficient] by REWRITE_TAC [radicals; depth], sufficient2;
qed by MATCH_MP_TAC expression_INDUCT, sufficient;
|miz}));;

let NOT_IN_OWN_RADICALS = Miz3_inline.prove
 (`!r. ~(r IN radicals r)`,
  ("@binding:100/constructible.ml:219:4:NOT_IN_OWN_RADICALS:0", {miz|forall r. ~(r IN radicals r) by MESON_TAC [IN_RADICALS_SMALLER; LT_REFL];
|miz}));;

let RADICALS_EMPTY_RATIONAL = Miz3_inline.prove
 (`!e. wellformed e /\ radicals e = {} ==> rational(value e)`,
  ("@binding:100/constructible.ml:223:4:RADICALS_EMPTY_RATIONAL:0", {miz|forall e. wellformed e /\ radicals e = {} ==> rational (value e)
proof
  forall a.
      (wellformed a /\ radicals a = {} ==> rational (value a))
      ==> wellformed a /\ radicals a = {}
      ==> rational (--value a) [branch]
  proof
    let a be expression;
    now [sufficient3]
      assume wellformed a [hyp];
      assume radicals a = {} [hyp2];
      thus (wellformed a /\ radicals a = {} ==> rational (value a))
      ==> rational (--value a) by ASM_SIMP_TAC [RATIONAL_CLOSED], hyp, hyp2;
    end;
  qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient3;
  forall a.
      (wellformed a /\ radicals a = {} ==> rational (value a))
      ==> (~(value a = &0) /\ wellformed a) /\ radicals a = {}
      ==> rational (inv (value a)) [branch2]
  proof
    let a be expression;
    now [sufficient4]
      assume wellformed a [hyp4];
      assume radicals a = {} [hyp5];
      thus (wellformed a /\ radicals a = {} ==> rational (value a))
      ==> rational (inv (value a)) by ASM_SIMP_TAC [RATIONAL_CLOSED], hyp4, hyp5;
    end;
  qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient4;
  forall a0 a1.
      (wellformed a0 /\ radicals a0 = {} ==> rational (value a0)) /\
      (wellformed a1 /\ radicals a1 = {} ==> rational (value a1))
      ==> (wellformed a0 /\ wellformed a1) /\
          radicals a0 = {} /\
          radicals a1 = {}
      ==> rational (value a0 + value a1) [branch3]
  proof
    let a0 a1 be expression;
    now [sufficient5]
      assume wellformed a0 [hyp6];
      assume wellformed a1 [hyp7];
      assume radicals a0 = {} [hyp8];
      assume radicals a1 = {} [hyp9];
      thus (wellformed a0 /\ radicals a0 = {} ==> rational (value a0)) /\
      (wellformed a1 /\ radicals a1 = {} ==> rational (value a1))
      ==> rational (value a0 + value a1) by ASM_SIMP_TAC [RATIONAL_CLOSED], hyp6, hyp7, hyp8, hyp9;
    end;
  qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient5;
  forall a0 a1.
      (wellformed a0 /\ radicals a0 = {} ==> rational (value a0)) /\
      (wellformed a1 /\ radicals a1 = {} ==> rational (value a1))
      ==> (wellformed a0 /\ wellformed a1) /\
          radicals a0 = {} /\
          radicals a1 = {}
      ==> rational (value a0 * value a1) [branch4]
  proof
    let a0 a1 be expression;
    now [sufficient6]
      assume wellformed a0 [hyp10];
      assume wellformed a1 [hyp11];
      assume radicals a0 = {} [hyp12];
      assume radicals a1 = {} [hyp13];
      thus (wellformed a0 /\ radicals a0 = {} ==> rational (value a0)) /\
      (wellformed a1 /\ radicals a1 = {} ==> rational (value a1))
      ==> rational (value a0 * value a1) by ASM_SIMP_TAC [RATIONAL_CLOSED], hyp10, hyp11, hyp12, hyp13;
    end;
  qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), sufficient6;
  (forall a.
       (wellformed a /\ radicals a = {} ==> rational (value a))
       ==> wellformed a /\ radicals a = {}
       ==> rational (--value a)) /\
  (forall a.
       (wellformed a /\ radicals a = {} ==> rational (value a))
       ==> (~(value a = &0) /\ wellformed a) /\ radicals a = {}
       ==> rational (inv (value a))) /\
  (forall a0 a1.
       (wellformed a0 /\ radicals a0 = {} ==> rational (value a0)) /\
       (wellformed a1 /\ radicals a1 = {} ==> rational (value a1))
       ==> (wellformed a0 /\ wellformed a1) /\
           radicals a0 = {} /\
           radicals a1 = {}
       ==> rational (value a0 + value a1)) /\
  (forall a0 a1.
       (wellformed a0 /\ radicals a0 = {} ==> rational (value a0)) /\
       (wellformed a1 /\ radicals a1 = {} ==> rational (value a1))
       ==> (wellformed a0 /\ wellformed a1) /\
           radicals a0 = {} /\
           radicals a1 = {}
       ==> rational (value a0 * value a1)) [sufficient2] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4;
  (forall a.
       wellformed (Constant a) /\ radicals (Constant a) = {}
       ==> rational (value (Constant a))) /\
  (forall a.
       (wellformed a /\ radicals a = {} ==> rational (value a))
       ==> wellformed (Negation a) /\ radicals (Negation a) = {}
       ==> rational (value (Negation a))) /\
  (forall a.
       (wellformed a /\ radicals a = {} ==> rational (value a))
       ==> wellformed (Inverse a) /\ radicals (Inverse a) = {}
       ==> rational (value (Inverse a))) /\
  (forall a0 a1.
       (wellformed a0 /\ radicals a0 = {} ==> rational (value a0)) /\
       (wellformed a1 /\ radicals a1 = {} ==> rational (value a1))
       ==> wellformed (Addition a0 a1) /\ radicals (Addition a0 a1) = {}
       ==> rational (value (Addition a0 a1))) /\
  (forall a0 a1.
       (wellformed a0 /\ radicals a0 = {} ==> rational (value a0)) /\
       (wellformed a1 /\ radicals a1 = {} ==> rational (value a1))
       ==> wellformed (Multiplication a0 a1) /\
           radicals (Multiplication a0 a1) = {}
       ==> rational (value (Multiplication a0 a1))) /\
  (forall a.
       (wellformed a /\ radicals a = {} ==> rational (value a))
       ==> wellformed (Sqrt a) /\ radicals (Sqrt a) = {}
       ==> rational (value (Sqrt a))) [sufficient] by REWRITE_TAC [wellformed; value; radicals; EMPTY_UNION; NOT_INSERT_EMPTY], sufficient2;
qed by MATCH_MP_TAC expression_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Crucial point about splitting off some "topmost" radical.                 *)
(* ------------------------------------------------------------------------- *)

let FINITE_MAX = Miz3_inline.prove
 (`!s. FINITE s ==> ~(s = {}) ==> ?b:num. b IN s /\ !a. a IN s ==> a <= b`,
  ("@binding:100/constructible.ml:235:4:FINITE_MAX:0", {miz|!(s:num->bool). (FINITE s
==> ~(s = {})
==> (exists b. b IN s /\ (forall a. a IN s ==> a <= b)))
proof
  forall x s.
      (~(s = ({} :num->bool))
       ==> (exists b. b IN s /\ (forall a. a IN s ==> a <= b))) /\
      ~(x IN s) /\
      FINITE s
      ==> (exists b.
               (b = x \/ b IN s) /\
               (forall a. a = x \/ a IN s ==> a <= b)) [sufficient2]
  proof
    let x be num;
    let s be num->bool;
    cases;
    suppose s = {} [case_hyp];
    qed by ASM_SIMP_TAC [NOT_IN_EMPTY; UNWIND_THM2; LE_REFL], case_hyp;
    suppose ~(s = {}) [case_hyp2];
      (exists b. b IN s /\ (forall a. a IN s ==> a <= b)) /\
      ~(x IN s) /\
      FINITE s
      ==> (exists b.
               (b = x \/ b IN s) /\ (forall a. a = x \/ a IN s ==> a <= b)) [sufficient3] by (REWRITE_TAC [RIGHT_OR_DISTRIB; EXISTS_OR_THM; UNWIND_THM2] THEN MESON_TAC [LE_CASES; LE_REFL; LE_TRANS]), case_hyp2;
    qed by ASM_SIMP_TAC [NOT_IN_EMPTY; UNWIND_THM2; LE_REFL], case_hyp2, sufficient3;
  end;
  (~(({} :num->bool) = ({} :num->bool))
   ==> (exists b.
            b IN ({} :num->bool) /\
            (forall a. a IN ({} :num->bool) ==> a <= b))) /\
  (forall x s.
       (~(s = ({} :num->bool))
        ==> (exists b. b IN s /\ (forall a. a IN s ==> a <= b))) /\
       ~(x IN s) /\
       FINITE s
       ==> ~(x INSERT s = ({} :num->bool))
       ==> (exists b.
                b IN x INSERT s /\ (forall a. a IN x INSERT s ==> a <= b))) [sufficient] by REWRITE_TAC [NOT_INSERT_EMPTY; IN_INSERT], sufficient2;
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let RADICAL_TOP = Miz3_inline.prove
 (`!e. ~(radicals e = {})
       ==> ?r. r IN radicals e /\
               !s. s IN radicals(e) ==> ~(r IN radicals s)`,
  ("@binding:100/constructible.ml:244:4:RADICAL_TOP:0", {miz|!e. (~(radicals e = {})
==> (exists r.
         r IN radicals e /\
         (forall s. s IN radicals e ==> ~(r IN radicals s))))
proof
  let e be expression;
  assume ~(radicals e = {}) [hyp];
  (exists b.
       b IN IMAGE depth (radicals e) /\
       (forall a. a IN IMAGE depth (radicals e) ==> a <= b))
  ==> (exists r.
           r IN radicals e /\
           (forall s. s IN radicals e ==> ~(r IN radicals s))) [sufficient2] by (REWRITE_TAC [EXISTS_IN_IMAGE; FORALL_IN_IMAGE] THEN MESON_TAC [IN_RADICALS_SMALLER; NOT_LT]), hyp;
  (FINITE (IMAGE depth (radicals e))
   ==> ~(IMAGE depth (radicals e) = {})
   ==> (exists b.
            b IN IMAGE depth (radicals e) /\
            (forall a. a IN IMAGE depth (radicals e) ==> a <= b)))
  ==> (exists r.
           r IN radicals e /\
           (forall s. s IN radicals e ==> ~(r IN radicals s))) [sufficient] by ASM_SIMP_TAC [IMAGE_EQ_EMPTY; FINITE_IMAGE; FINITE_RADICALS], hyp, sufficient2;
qed by MP_TAC (SPEC `IMAGE depth (radicals e)` FINITE_MAX), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* By rearranging the expression we can use it in a canonical way.           *)
(* ------------------------------------------------------------------------- *)

let RADICAL_CANONICAL_TRIVIAL = Miz3_inline.prove
 (`!e r.
     (r IN radicals e
            ==> (?a b.
                   wellformed a /\
                   wellformed b /\
                   value e = value a + value b * sqrt (value r) /\
                   radicals a SUBSET radicals e DELETE r /\
                   radicals b SUBSET radicals e DELETE r /\
                   radicals r SUBSET radicals e DELETE r))
     ==> wellformed e
         ==> ?a b. wellformed a /\
                   wellformed b /\
                   value e = value a + value b * sqrt (value r) /\
                   radicals a SUBSET (radicals e UNION radicals r) DELETE r /\
                   radicals b SUBSET (radicals e UNION radicals r) DELETE r /\
                   radicals r SUBSET (radicals e UNION radicals r) DELETE r`,
  ("@binding:100/constructible.ml:258:4:RADICAL_CANONICAL_TRIVIAL:0", {miz|!e r.
    (r IN radicals e
     ==> (?a b.
              wellformed a /\
              wellformed b /\
              value e =
              real_add (value a) (real_mul (value b) (sqrt (value r))) /\
              radicals a SUBSET radicals e DELETE r /\
              radicals b SUBSET radicals e DELETE r /\
              radicals r SUBSET radicals e DELETE r))
    ==> wellformed e
    ==> (?a b.
             wellformed a /\
             wellformed b /\
             value e =
             real_add (value a) (real_mul (value b) (sqrt (value r))) /\
             radicals a SUBSET (radicals e UNION radicals r) DELETE r /\
             radicals b SUBSET (radicals e UNION radicals r) DELETE r /\
             radicals r SUBSET (radicals e UNION radicals r) DELETE r) [1]
proof
  let e r be expression;
  r IN radicals e
  ==> (r IN radicals e
       ==> (?a b.
                wellformed a /\
                wellformed b /\
                value e =
                real_add (value a)
                (real_mul (value b) (sqrt (value r))) /\
                radicals a SUBSET radicals e DELETE r /\
                radicals b SUBSET radicals e DELETE r /\
                radicals r SUBSET radicals e DELETE r))
  ==> wellformed e
  ==> (?a b.
           wellformed a /\
           wellformed b /\
           value e =
           real_add (value a) (real_mul (value b) (sqrt (value r))) /\
           radicals a SUBSET (radicals e UNION radicals r) DELETE r /\
           radicals b SUBSET (radicals e UNION radicals r) DELETE r /\
           radicals r SUBSET (radicals e UNION radicals r) DELETE r) [2]
  proof
    assume r IN radicals e [3];
    wellformed e
    ==> (?a b.
    wellformed a /\
    wellformed b /\
    value e = real_add (value a) (real_mul (value b) (sqrt (value r))) /\
    radicals a SUBSET radicals e DELETE r /\
    radicals b SUBSET radicals e DELETE r /\
    radicals r SUBSET radicals e DELETE r)
    ==> (?a b.
    wellformed a /\
    wellformed b /\
    value e = real_add (value a) (real_mul (value b) (sqrt (value r))) /\
    radicals a SUBSET (radicals e UNION radicals r) DELETE r /\
    radicals b SUBSET (radicals e UNION radicals r) DELETE r /\
    radicals r SUBSET (radicals e UNION radicals r) DELETE r) [4]
    proof
      assume wellformed e [5];
      !a b.
          wellformed a /\
          wellformed b /\
          value e =
          real_add (value a) (real_mul (value b) (sqrt (value r))) /\
          radicals a SUBSET radicals e DELETE r /\
          radicals b SUBSET radicals e DELETE r /\
          radicals r SUBSET radicals e DELETE r
          ==> wellformed a /\
              wellformed b /\
              value e =
              real_add (value a) (real_mul (value b) (sqrt (value r))) /\
              radicals a SUBSET (radicals e UNION radicals r) DELETE r /\
              radicals b SUBSET (radicals e UNION radicals r) DELETE r /\
              radicals r SUBSET (radicals e UNION radicals r) DELETE r [6]
      proof
        let a b be expression;
      qed by MIZ3_HOL_CONTEXT [""; ""] (SET_TAC []),3,5;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC)),3,5,6;
    (?a b.
    wellformed a /\
    wellformed b /\
    value e = real_add (value a) (real_mul (value b) (sqrt (value r))) /\
    radicals a SUBSET radicals e DELETE r /\
    radicals b SUBSET radicals e DELETE r /\
    radicals r SUBSET radicals e DELETE r)
    ==> wellformed e
    ==> (?a b.
    wellformed a /\
    wellformed b /\
    value e = real_add (value a) (real_mul (value b) (sqrt (value r))) /\
    radicals a SUBSET (radicals e UNION radicals r) DELETE r /\
    radicals b SUBSET (radicals e UNION radicals r) DELETE r /\
    radicals r SUBSET (radicals e UNION radicals r) DELETE r) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC []),3,7;
  ~(r IN radicals e)
  ==> (r IN radicals e
       ==> (?a b.
                wellformed a /\
                wellformed b /\
                value e =
                real_add (value a)
                (real_mul (value b) (sqrt (value r))) /\
                radicals a SUBSET radicals e DELETE r /\
                radicals b SUBSET radicals e DELETE r /\
                radicals r SUBSET radicals e DELETE r))
  ==> wellformed e
  ==> (?a b.
           wellformed a /\
           wellformed b /\
           value e =
           real_add (value a) (real_mul (value b) (sqrt (value r))) /\
           radicals a SUBSET (radicals e UNION radicals r) DELETE r /\
           radicals b SUBSET (radicals e UNION radicals r) DELETE r /\
           radicals r SUBSET (radicals e UNION radicals r) DELETE r) [8]
  proof
    assume ~(r IN radicals e) [9];
    wellformed e
    ==> (?a b.
    wellformed a /\
    wellformed b /\
    value e = real_add (value a) (real_mul (value b) (sqrt (value r))) /\
    radicals a SUBSET (radicals e UNION radicals r) DELETE r /\
    radicals b SUBSET (radicals e UNION radicals r) DELETE r /\
    radicals r SUBSET (radicals e UNION radicals r) DELETE r) [10]
    proof
      assume wellformed e [11];
      ~(r IN radicals r)
      ==> ~(r IN radicals e)
      ==> radicals e SUBSET (radicals e UNION radicals r) DELETE r /\
          {} SUBSET (radicals e UNION radicals r) DELETE r /\
          radicals r SUBSET (radicals e UNION radicals r) DELETE r [12]
        by MIZ3_HOL_CONTEXT [""] (SET_TAC []),11;
      ~(r IN radicals e)
      ==> radicals e SUBSET (radicals e UNION radicals r) DELETE r /\
          {} SUBSET (radicals e UNION radicals r) DELETE r /\
          radicals r SUBSET (radicals e UNION radicals r) DELETE r [13]
        by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "r:expression") NOT_IN_OWN_RADICALS)),11,12;
      radicals e SUBSET (radicals e UNION radicals r) DELETE r /\
      {} SUBSET (radicals e UNION radicals r) DELETE r /\
      radicals r SUBSET (radicals e UNION radicals r) DELETE r [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(r IN radicals e)")),9,11,13;
      rational (real_of_num 0) /\
      value e =
      real_add (value e) (real_mul (real_of_num 0) (sqrt (value r))) /\
      radicals e SUBSET (radicals e UNION radicals r) DELETE r /\
      {} SUBSET (radicals e UNION radicals r) DELETE r /\
      radicals r SUBSET (radicals e UNION radicals r) DELETE r [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RATIONAL_NUM; REAL_MUL_LZERO; REAL_ADD_RID]),9,11,14;
      wellformed e /\
      wellformed (Constant (real_of_num 0)) /\
      value e =
      real_add (value e)
      (real_mul (value (Constant (real_of_num 0))) (sqrt (value r))) /\
      radicals e SUBSET (radicals e UNION radicals r) DELETE r /\
      radicals (Constant (real_of_num 0)) SUBSET
      (radicals e UNION radicals r) DELETE r /\
      radicals r SUBSET (radicals e UNION radicals r) DELETE r [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [wellformed; value; radicals]),9,11,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "e:expression"; parse_term "Constant(&0)"]),9,11,16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC []),9,10;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "r IN radicals e")),2,8;
|miz}));;

let RADICAL_CANONICAL = Miz3_inline.prove
 (`!e. wellformed e /\ ~(radicals e = {})
       ==> ?r. r IN radicals(e) /\
               ?a b. wellformed(Addition a (Multiplication b (Sqrt r))) /\
                     value e = value(Addition a (Multiplication b (Sqrt r))) /\
                     (radicals a) SUBSET (radicals(e) DELETE r) /\
                     (radicals b) SUBSET (radicals(e) DELETE r) /\
                     (radicals r) SUBSET (radicals(e) DELETE r)`,
  ("@binding:100/constructible.ml:285:4:RADICAL_CANONICAL:0", {miz|!e.
    wellformed e /\ ~(radicals e = {})
    ==> (?r.
             r IN radicals e /\
             (?a b.
                  wellformed (Addition a (Multiplication b (Sqrt r))) /\
                  value e =
                  value (Addition a (Multiplication b (Sqrt r))) /\
                  radicals a SUBSET radicals e DELETE r /\
                  radicals b SUBSET radicals e DELETE r /\
                  radicals r SUBSET radicals e DELETE r)) [1]
proof
  !e.
      ~(radicals e = {})
      ==> wellformed e
      ==> (?r.
               r IN radicals e /\
               (?a b.
                    wellformed (Addition a (Multiplication b (Sqrt r))) /\
                    value e =
                    value (Addition a (Multiplication b (Sqrt r))) /\
                    radicals a SUBSET radicals e DELETE r /\
                    radicals b SUBSET radicals e DELETE r /\
                    radicals r SUBSET radicals e DELETE r)) [2]
  proof
    let e be expression;
    assume ~(radicals e = {}) [3];
    assume wellformed e [4];
    !r.
    r IN radicals e /\ (!s. s IN radicals e ==> ~(r IN radicals s))
    ==> r IN radicals e /\
    (?a b.
       wellformed (Addition a (Multiplication b (Sqrt r))) /\
       value e = value (Addition a (Multiplication b (Sqrt r))) /\
       radicals a SUBSET radicals e DELETE r /\
       radicals b SUBSET radicals e DELETE r /\
       radicals r SUBSET radicals e DELETE r) [5]
    proof
      let r be expression;
      r IN radicals e
      ==> (!s. s IN radicals e ==> ~(r IN radicals s))
      ==> r IN radicals e /\
          (?a b.
               wellformed (Addition a (Multiplication b (Sqrt r))) /\
               value e = value (Addition a (Multiplication b (Sqrt r))) /\
               radicals a SUBSET radicals e DELETE r /\
               radicals b SUBSET radicals e DELETE r /\
               radicals r SUBSET radicals e DELETE r) [6]
      proof
        assume r IN radicals e [7];
        real_le (real_of_num 0) (value r) /\ wellformed r [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [WELLFORMED_RADICALS; RADICALS_WELLFORMED]),4,7;
        wellformed r
        ==> real_le (real_of_num 0) (value r)
        ==> (!s. s IN radicals e ==> ~(r IN radicals s))
        ==> (?a b.
                 wellformed (Addition a (Multiplication b (Sqrt r))) /\
                 value e =
                 value (Addition a (Multiplication b (Sqrt r))) /\
                 radicals a SUBSET radicals e DELETE r /\
                 radicals b SUBSET radicals e DELETE r /\
                 radicals r SUBSET radicals e DELETE r) [9]
        proof
          assume wellformed r [10];
          assume real_le (real_of_num 0) (value r) [11];
          !e1.
              (r IN radicals e1 /\
               wellformed e1 /\
               (!s. s IN radicals e1 ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        value e1 =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET radicals e1 DELETE r /\
                        radicals b SUBSET radicals e1 DELETE r /\
                        radicals r SUBSET radicals e1 DELETE r))
              ==> r IN radicals e1 /\
                  wellformed e1 /\
                  (!s. s IN radicals e1 ==> ~(r IN radicals s))
              ==> (?a' b.
                       wellformed a' /\
                       wellformed b /\
                       real_neg (value e1) =
                       real_add (value a')
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a' SUBSET radicals e1 DELETE r /\
                       radicals b SUBSET radicals e1 DELETE r /\
                       radicals r SUBSET radicals e1 DELETE r) [12]
          proof
            let e1 be expression;
            (!s. s IN radicals e1 ==> ~(r IN radicals s))
            ==> wellformed e1
            ==> r IN radicals e1
            ==> (r IN radicals e1 /\
                 wellformed e1 /\
                 (!s. s IN radicals e1 ==> ~(r IN radicals s))
                 ==> (?a' b.
                          wellformed a' /\
                          wellformed b /\
                          value e1 =
                          real_add (value a')
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a' SUBSET radicals e1 DELETE r /\
                          radicals b SUBSET radicals e1 DELETE r /\
                          radicals r SUBSET radicals e1 DELETE r))
            ==> (?a' b.
                     wellformed a' /\
                     wellformed b /\
                     real_neg (value e1) =
                     real_add (value a')
                     (real_mul (value b) (sqrt (value r))) /\
                     radicals a' SUBSET radicals e1 DELETE r /\
                     radicals b SUBSET radicals e1 DELETE r /\
                     radicals r SUBSET radicals e1 DELETE r) [13]
            proof
              assume !s. s IN radicals e1 ==> ~(r IN radicals s) [14];
              assume wellformed e1 [15];
              assume r IN radicals e1 [16];
              !a b.
                  wellformed a /\
                  wellformed b /\
                  value e1 =
                  real_add (value a)
                  (real_mul (value b) (sqrt (value r))) /\
                  radicals a SUBSET radicals e1 DELETE r /\
                  radicals b SUBSET radicals e1 DELETE r /\
                  radicals r SUBSET radicals e1 DELETE r
                  ==> (?a' b.
                           wellformed a' /\
                           wellformed b /\
                           real_neg (value e1) =
                           real_add (value a')
                           (real_mul (value b) (sqrt (value r))) /\
                           radicals a' SUBSET radicals e1 DELETE r /\
                           radicals b SUBSET radicals e1 DELETE r /\
                           radicals r SUBSET radicals e1 DELETE r) [17]
              proof
                let a b be expression;
                radicals r SUBSET radicals e1 DELETE r
                ==> radicals b SUBSET radicals e1 DELETE r
                ==> radicals a SUBSET radicals e1 DELETE r
                ==> value e1 =
                    real_add (value a)
                    (real_mul (value b) (sqrt (value r)))
                ==> wellformed b
                ==> wellformed a
                ==> (?a' b.
                         wellformed a' /\
                         wellformed b /\
                         real_neg (value e1) =
                         real_add (value a')
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a' SUBSET radicals e1 DELETE r /\
                         radicals b SUBSET radicals e1 DELETE r /\
                         radicals r SUBSET radicals e1 DELETE r) [18]
                proof
                  assume radicals r SUBSET radicals e1 DELETE r [19];
                  assume radicals b SUBSET radicals e1 DELETE r [20];
                  assume radicals a SUBSET radicals e1 DELETE r [21];
                  assume value e1 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) [22];
                  assume wellformed b [23];
                  assume wellformed a [24];
                  real_neg
                  (real_add (value a)
                  (real_mul (value b) (sqrt (value r)))) =
                  real_add (real_neg (value a))
                  (real_mul (real_neg (value b)) (sqrt (value r))) [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),11,10,16,15,14,24,23,22,21,20,19;
                  wellformed (Negation a) /\
                  wellformed (Negation b) /\
                  real_neg (value e1) =
                  real_add (value (Negation a))
                  (real_mul (value (Negation b)) (sqrt (value r))) /\
                  radicals (Negation a) SUBSET radicals e1 DELETE r /\
                  radicals (Negation b) SUBSET radicals e1 DELETE r /\
                  radicals r SUBSET radicals e1 DELETE r [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [value; wellformed; radicals]),11,10,16,15,14,24,23,22,21,20,19,25;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "Negation a"; parse_term "Negation b"]),11,10,16,15,14,24,23,22,21,20,19,26;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),11,10,16,15,14,18;
              !a' b.
                  wellformed a' /\
                  wellformed b /\
                  value e1 =
                  real_add (value a')
                  (real_mul (value b) (sqrt (value r))) /\
                  radicals a' SUBSET radicals e1 DELETE r /\
                  radicals b SUBSET radicals e1 DELETE r /\
                  radicals r SUBSET radicals e1 DELETE r
                  ==> (?a' b.
                           wellformed a' /\
                           wellformed b /\
                           real_neg (value e1) =
                           real_add (value a')
                           (real_mul (value b) (sqrt (value r))) /\
                           radicals a' SUBSET radicals e1 DELETE r /\
                           radicals b SUBSET radicals e1 DELETE r /\
                           radicals r SUBSET radicals e1 DELETE r) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:expression"; parse_term "b:expression"]),11,10,16,15,14,17;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),11,10,16,15,14,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),11,10,13;
          !a.
              (r IN radicals a /\
               wellformed a /\
               (!s. s IN radicals a ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        value a =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET radicals a DELETE r /\
                        radicals b SUBSET radicals a DELETE r /\
                        radicals r SUBSET radicals a DELETE r))
              ==> r IN radicals a /\
                  wellformed a /\
                  (!s. s IN radicals a ==> ~(r IN radicals s))
              ==> (?a' b.
                       wellformed a' /\
                       wellformed b /\
                       real_neg (value a) =
                       real_add (value a')
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a' SUBSET radicals a DELETE r /\
                       radicals b SUBSET radicals a DELETE r /\
                       radicals r SUBSET radicals a DELETE r) [28]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "e1:expression")),11,10,12;
          !e1.
              (r IN radicals e1 /\
               wellformed e1 /\
               (!s. s IN radicals e1 ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        value e1 =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET radicals e1 DELETE r /\
                        radicals b SUBSET radicals e1 DELETE r /\
                        radicals r SUBSET radicals e1 DELETE r))
              ==> r IN radicals e1 /\
                  (~(value e1 = (real_of_num 0)) /\ wellformed e1) /\
                  (!s. s IN radicals e1 ==> ~(r IN radicals s))
              ==> (?a' b.
                       wellformed a' /\
                       wellformed b /\
                       real_inv (value e1) =
                       real_add (value a')
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a' SUBSET radicals e1 DELETE r /\
                       radicals b SUBSET radicals e1 DELETE r /\
                       radicals r SUBSET radicals e1 DELETE r) [29]
          proof
            let e1 be expression;
            (!s. s IN radicals e1 ==> ~(r IN radicals s))
            ==> wellformed e1
            ==> ~(value e1 = (real_of_num 0))
            ==> r IN radicals e1
            ==> (r IN radicals e1 /\
                 wellformed e1 /\
                 (!s. s IN radicals e1 ==> ~(r IN radicals s))
                 ==> (?a' b.
                          wellformed a' /\
                          wellformed b /\
                          value e1 =
                          real_add (value a')
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a' SUBSET radicals e1 DELETE r /\
                          radicals b SUBSET radicals e1 DELETE r /\
                          radicals r SUBSET radicals e1 DELETE r))
            ==> (?a' b.
                     wellformed a' /\
                     wellformed b /\
                     real_inv (value e1) =
                     real_add (value a')
                     (real_mul (value b) (sqrt (value r))) /\
                     radicals a' SUBSET radicals e1 DELETE r /\
                     radicals b SUBSET radicals e1 DELETE r /\
                     radicals r SUBSET radicals e1 DELETE r) [30]
            proof
              assume !s. s IN radicals e1 ==> ~(r IN radicals s) [31];
              assume wellformed e1 [32];
              assume ~(value e1 = (real_of_num 0)) [33];
              assume r IN radicals e1 [34];
              !a b.
                  wellformed a /\
                  wellformed b /\
                  value e1 =
                  real_add (value a)
                  (real_mul (value b) (sqrt (value r))) /\
                  radicals a SUBSET radicals e1 DELETE r /\
                  radicals b SUBSET radicals e1 DELETE r /\
                  radicals r SUBSET radicals e1 DELETE r
                  ==> (?a' b.
                           wellformed a' /\
                           wellformed b /\
                           real_inv (value e1) =
                           real_add (value a')
                           (real_mul (value b) (sqrt (value r))) /\
                           radicals a' SUBSET radicals e1 DELETE r /\
                           radicals b SUBSET radicals e1 DELETE r /\
                           radicals r SUBSET radicals e1 DELETE r) [35]
              proof
                let a b be expression;
                real_mul (value b) (sqrt (value r)) = value a
                ==> wellformed a /\
                    wellformed b /\
                    value e1 =
                    real_add (value a)
                    (real_mul (value b) (sqrt (value r))) /\
                    radicals a SUBSET radicals e1 DELETE r /\
                    radicals b SUBSET radicals e1 DELETE r /\
                    radicals r SUBSET radicals e1 DELETE r
                ==> (?a' b.
                         wellformed a' /\
                         wellformed b /\
                         real_inv (value e1) =
                         real_add (value a')
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a' SUBSET radicals e1 DELETE r /\
                         radicals b SUBSET radicals e1 DELETE r /\
                         radicals r SUBSET radicals e1 DELETE r) [36]
                proof
                  assume real_mul (value b) (sqrt (value r)) = value a [37];
                  radicals r SUBSET radicals e1 DELETE r
                  ==> radicals b SUBSET radicals e1 DELETE r
                  ==> radicals a SUBSET radicals e1 DELETE r
                  ==> value e1 = real_add (value a) (value a)
                  ==> wellformed b
                  ==> wellformed a
                  ==> (?a' b.
                           wellformed a' /\
                           wellformed b /\
                           real_inv (value e1) =
                           real_add (value a')
                           (real_mul (value b) (sqrt (value r))) /\
                           radicals a' SUBSET radicals e1 DELETE r /\
                           radicals b SUBSET radicals e1 DELETE r /\
                           radicals r SUBSET radicals e1 DELETE r) [38]
                  proof
                    assume radicals r SUBSET radicals e1 DELETE r [39];
                    assume radicals b SUBSET radicals e1 DELETE r [40];
                    assume radicals a SUBSET radicals e1 DELETE r [41];
                    assume value e1 = real_add (value a) (value a) [42];
                    assume wellformed b [43];
                    assume wellformed a [44];
                    radicals r SUBSET radicals e1 DELETE r
                    ==> radicals b SUBSET radicals e1 DELETE r
                    ==> radicals a SUBSET radicals e1 DELETE r
                    ==> wellformed b
                    ==> wellformed a
                    ==> real_mul (value b) (sqrt (value r)) = value a
                    ==> (!s. s IN radicals e1 ==> ~(r IN radicals s))
                    ==> wellformed e1
                    ==> ~(real_add (value a) (value a) =
                          (real_of_num 0))
                    ==> (?a' b.
                             wellformed a' /\
                             wellformed b /\
                             real_inv (real_add (value a) (value a)) =
                             real_add (value a')
                             (real_mul (value b) (sqrt (value r))) /\
                             radicals a' SUBSET radicals e1 DELETE r /\
                             radicals b SUBSET radicals e1 DELETE r /\
                             radicals r SUBSET radicals e1 DELETE r) [45]
                    proof
                      assume radicals r SUBSET radicals e1 DELETE r [46];
                      assume radicals b SUBSET radicals e1 DELETE r [47];
                      assume radicals a SUBSET radicals e1 DELETE r [48];
                      assume wellformed b [49];
                      assume wellformed a [50];
                      assume real_mul (value b) (sqrt (value r)) =
                             value a [51];
                      assume !s.
                                 s IN radicals e1
                                 ==> ~(r IN radicals s) [52];
                      assume wellformed e1 [53];
                      assume ~(real_add (value a) (value a) =
                               (real_of_num 0)) [54];
                      ~(real_add (value a) (value a) = (real_of_num 0))
                      ==> ~(real_mul (real_of_num 2) (value a) =
                            (real_of_num 0)) /\
                          real_inv (real_add (value a) (value a)) =
                          real_add
                          (real_inv
                          (real_mul (real_of_num 2) (value a)))
                          (real_mul (real_of_num 0) (sqrt (value r))) [55]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_FIELD),11,10,34,53,52,51,50,49,48,47,46;
                      ~(real_mul (real_of_num 2) (value a) =
                        (real_of_num 0)) /\
                      real_inv (real_add (value a) (value a)) =
                      real_add
                      (real_inv (real_mul (real_of_num 2) (value a)))
                      (real_mul (real_of_num 0) (sqrt (value r))) [56]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(value a + value a = &0)")),11,10,34,54,53,52,51,50,49,48,47,46,55;
                      real_le (real_of_num 0) (value r)
                      ==> wellformed r
                      ==> r IN radicals e1
                      ==> ~(real_add (value a) (value a) =
                            (real_of_num 0))
                      ==> wellformed e1
                      ==> (!s. s IN radicals e1 ==> ~(r IN radicals s))
                      ==> real_mul (value b) (sqrt (value r)) = value a
                      ==> wellformed a
                      ==> wellformed b
                      ==> radicals a SUBSET radicals e1 DELETE r
                      ==> radicals b SUBSET radicals e1 DELETE r
                      ==> radicals r SUBSET radicals e1 DELETE r
                      ==> {} UNION radicals a SUBSET
                          radicals e1 DELETE r [57] from SET_TAC [];
                      {} UNION radicals a SUBSET radicals e1 DELETE r [58]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),11,10,34,54,53,52,51,50,49,48,47,46,57;
                      (~(real_mul (real_of_num 2) (value a) =
                         (real_of_num 0)) /\
                       real_inv (real_add (value a) (value a)) =
                       real_add
                       (real_inv (real_mul (real_of_num 2) (value a)))
                       (real_mul (real_of_num 0) (sqrt (value r)))) /\
                      {} UNION radicals a SUBSET radicals e1 DELETE r [59]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),11,10,34,54,53,52,51,50,49,48,47,46,56,58;
                      (~(real_mul (real_of_num 2) (value a) =
                         (real_of_num 0)) /\
                       rational (real_of_num 2)) /\
                      rational (real_of_num 0) /\
                      real_inv (real_add (value a) (value a)) =
                      real_add
                      (real_inv (real_mul (real_of_num 2) (value a)))
                      (real_mul (real_of_num 0) (sqrt (value r))) /\
                      {} UNION radicals a SUBSET radicals e1 DELETE r /\
                      {} SUBSET radicals e1 DELETE r [60]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RATIONAL_NUM; EMPTY_SUBSET; CONJ_ASSOC]),11,10,34,54,53,52,51,50,49,48,47,46,59;
                      wellformed
                      (Inverse
                      (Multiplication (Constant (real_of_num 2)) a)) /\
                      wellformed (Constant (real_of_num 0)) /\
                      real_inv (real_add (value a) (value a)) =
                      real_add
                      (value
                      (Inverse
                      (Multiplication (Constant (real_of_num 2)) a)))
                      (real_mul (value (Constant (real_of_num 0)))
                      (sqrt (value r))) /\
                      radicals
                      (Inverse
                      (Multiplication (Constant (real_of_num 2)) a)) SUBSET
                      radicals e1 DELETE r /\
                      radicals (Constant (real_of_num 0)) SUBSET
                      radicals e1 DELETE r /\
                      radicals r SUBSET radicals e1 DELETE r [61]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [value; radicals; wellformed]),11,10,34,54,53,52,51,50,49,48,47,46,60;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "Inverse(Multiplication (Constant(&2)) a)";
  parse_term "Constant(&0)"]),11,10,34,54,53,52,51,50,49,48,47,46,61;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),11,10,34,33,32,31,37,44,43,42,41,40,39,45;
                  wellformed a /\
                  wellformed b /\
                  value e1 = real_add (value a) (value a) /\
                  radicals a SUBSET radicals e1 DELETE r /\
                  radicals b SUBSET radicals e1 DELETE r /\
                  radicals r SUBSET radicals e1 DELETE r
                  ==> (?a' b.
                           wellformed a' /\
                           wellformed b /\
                           real_inv (value e1) =
                           real_add (value a')
                           (real_mul (value b) (sqrt (value r))) /\
                           radicals a' SUBSET radicals e1 DELETE r /\
                           radicals b SUBSET radicals e1 DELETE r /\
                           radicals r SUBSET radicals e1 DELETE r) [62]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),11,10,34,33,32,31,37,38;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,34,33,32,31,37,62;
                ~(real_mul (value b) (sqrt (value r)) = value a)
                ==> wellformed a /\
                    wellformed b /\
                    value e1 =
                    real_add (value a)
                    (real_mul (value b) (sqrt (value r))) /\
                    radicals a SUBSET radicals e1 DELETE r /\
                    radicals b SUBSET radicals e1 DELETE r /\
                    radicals r SUBSET radicals e1 DELETE r
                ==> (?a' b.
                         wellformed a' /\
                         wellformed b /\
                         real_inv (value e1) =
                         real_add (value a')
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a' SUBSET radicals e1 DELETE r /\
                         radicals b SUBSET radicals e1 DELETE r /\
                         radicals r SUBSET radicals e1 DELETE r) [63]
                proof
                  assume ~(real_mul (value b) (sqrt (value r)) =
                           value a) [64];
                  radicals r SUBSET radicals e1 DELETE r
                  ==> radicals b SUBSET radicals e1 DELETE r
                  ==> radicals a SUBSET radicals e1 DELETE r
                  ==> value e1 =
                      real_add (value a)
                      (real_mul (value b) (sqrt (value r)))
                  ==> wellformed b
                  ==> wellformed a
                  ==> (?a' b.
                           wellformed a' /\
                           wellformed b /\
                           real_inv (value e1) =
                           real_add (value a')
                           (real_mul (value b) (sqrt (value r))) /\
                           radicals a' SUBSET radicals e1 DELETE r /\
                           radicals b SUBSET radicals e1 DELETE r /\
                           radicals r SUBSET radicals e1 DELETE r) [65]
                  proof
                    assume radicals r SUBSET radicals e1 DELETE r [66];
                    assume radicals b SUBSET radicals e1 DELETE r [67];
                    assume radicals a SUBSET radicals e1 DELETE r [68];
                    assume value e1 =
                           real_add (value a)
                           (real_mul (value b) (sqrt (value r))) [69];
                    assume wellformed b [70];
                    assume wellformed a [71];
                    real_pow (sqrt (value r)) 2 = value r
                    ==> ~(real_add (value a)
                          (real_mul (value b) (sqrt (value r))) =
                          (real_of_num 0))
                    ==> ~(real_mul (value b) (sqrt (value r)) =
                          value a)
                    ==> ~(real_add (real_mul (value a) (value a))
                          (real_mul (real_mul (value b) (value b))
                          (real_neg (value r))) =
                          (real_of_num 0)) /\
                        ~(real_add (real_mul (value a) (value a))
                          (real_mul (real_mul (value b) (value b))
                          (real_neg (value r))) =
                          (real_of_num 0)) /\
                        real_inv
                        (real_add (value a)
                        (real_mul (value b) (sqrt (value r)))) =
                        real_add
                        (real_mul (value a)
                        (real_inv
                        (real_add (real_mul (value a) (value a))
                        (real_mul (real_mul (value b) (value b))
                        (real_neg (value r))))))
                        (real_mul
                         (real_mul (real_neg (value b))
                         (real_inv
                         (real_add (real_mul (value a) (value a))
                         (real_mul (real_mul (value b) (value b))
                         (real_neg (value r))))))
                        (sqrt (value r))) [72]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_FIELD),11,10,34,32,31,71,70,69,68,67,66;
                    ~(real_add (value a)
                      (real_mul (value b) (sqrt (value r))) =
                      (real_of_num 0))
                    ==> ~(real_mul (value b) (sqrt (value r)) =
                          value a)
                    ==> ~(real_add (real_mul (value a) (value a))
                          (real_mul (real_mul (value b) (value b))
                          (real_neg (value r))) =
                          (real_of_num 0)) /\
                        ~(real_add (real_mul (value a) (value a))
                          (real_mul (real_mul (value b) (value b))
                          (real_neg (value r))) =
                          (real_of_num 0)) /\
                        real_inv
                        (real_add (value a)
                        (real_mul (value b) (sqrt (value r)))) =
                        real_add
                        (real_mul (value a)
                        (real_inv
                        (real_add (real_mul (value a) (value a))
                        (real_mul (real_mul (value b) (value b))
                        (real_neg (value r))))))
                        (real_mul
                         (real_mul (real_neg (value b))
                         (real_inv
                         (real_add (real_mul (value a) (value a))
                         (real_mul (real_mul (value b) (value b))
                         (real_neg (value r))))))
                        (sqrt (value r))) [73]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP SQRT_POW_2))),11,10,34,32,31,71,70,69,68,67,66,72;
                    ~(value e1 = (real_of_num 0))
                    ==> ~(real_mul (value b) (sqrt (value r)) =
                          value a)
                    ==> ~(real_add (real_mul (value a) (value a))
                          (real_mul (real_mul (value b) (value b))
                          (real_neg (value r))) =
                          (real_of_num 0)) /\
                        ~(real_add (real_mul (value a) (value a))
                          (real_mul (real_mul (value b) (value b))
                          (real_neg (value r))) =
                          (real_of_num 0)) /\
                        real_inv
                        (real_add (value a)
                        (real_mul (value b) (sqrt (value r)))) =
                        real_add
                        (real_mul (value a)
                        (real_inv
                        (real_add (real_mul (value a) (value a))
                        (real_mul (real_mul (value b) (value b))
                        (real_neg (value r))))))
                        (real_mul
                         (real_mul (real_neg (value b))
                         (real_inv
                         (real_add (real_mul (value a) (value a))
                         (real_mul (real_mul (value b) (value b))
                         (real_neg (value r))))))
                        (sqrt (value r))) [74]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,34,32,31,71,70,69,68,67,66,73;
                    ~(real_mul (value b) (sqrt (value r)) = value a)
                    ==> ~(real_add (real_mul (value a) (value a))
                          (real_mul (real_mul (value b) (value b))
                          (real_neg (value r))) =
                          (real_of_num 0)) /\
                        ~(real_add (real_mul (value a) (value a))
                          (real_mul (real_mul (value b) (value b))
                          (real_neg (value r))) =
                          (real_of_num 0)) /\
                        real_inv
                        (real_add (value a)
                        (real_mul (value b) (sqrt (value r)))) =
                        real_add
                        (real_mul (value a)
                        (real_inv
                        (real_add (real_mul (value a) (value a))
                        (real_mul (real_mul (value b) (value b))
                        (real_neg (value r))))))
                        (real_mul
                         (real_mul (real_neg (value b))
                         (real_inv
                         (real_add (real_mul (value a) (value a))
                         (real_mul (real_mul (value b) (value b))
                         (real_neg (value r))))))
                        (sqrt (value r))) [75]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(value e1 = &0)")),11,10,34,33,32,31,71,70,69,68,67,66,74;
                    ~(real_add (real_mul (value a) (value a))
                      (real_mul (real_mul (value b) (value b))
                      (real_neg (value r))) =
                      (real_of_num 0)) /\
                    ~(real_add (real_mul (value a) (value a))
                      (real_mul (real_mul (value b) (value b))
                      (real_neg (value r))) =
                      (real_of_num 0)) /\
                    real_inv
                    (real_add (value a)
                    (real_mul (value b) (sqrt (value r)))) =
                    real_add
                    (real_mul (value a)
                    (real_inv
                    (real_add (real_mul (value a) (value a))
                    (real_mul (real_mul (value b) (value b))
                    (real_neg (value r))))))
                    (real_mul
                     (real_mul (real_neg (value b))
                     (real_inv
                     (real_add (real_mul (value a) (value a))
                     (real_mul (real_mul (value b) (value b))
                     (real_neg (value r))))))
                    (sqrt (value r))) [76]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(value b * sqrt (value r) = value a)")),11,10,34,33,32,31,64,71,70,69,68,67,66,75;
                    wellformed
                    (Multiplication a
                    (Inverse
                    (Addition (Multiplication a a)
                    (Multiplication (Multiplication b b) (Negation r))))) /\
                    wellformed
                    (Multiplication (Negation b)
                    (Inverse
                    (Addition (Multiplication a a)
                    (Multiplication (Multiplication b b) (Negation r))))) /\
                    real_inv (value e1) =
                    real_add
                    (value
                    (Multiplication a
                    (Inverse
                    (Addition (Multiplication a a)
                    (Multiplication (Multiplication b b) (Negation r))))))
                    (real_mul
                     (value
                     (Multiplication (Negation b)
                     (Inverse
                     (Addition (Multiplication a a)
                     (Multiplication (Multiplication b b) (Negation r))))))
                    (sqrt (value r))) /\
                    radicals
                    (Multiplication a
                    (Inverse
                    (Addition (Multiplication a a)
                    (Multiplication (Multiplication b b) (Negation r))))) SUBSET
                    radicals e1 DELETE r /\
                    radicals
                    (Multiplication (Negation b)
                    (Inverse
                    (Addition (Multiplication a a)
                    (Multiplication (Multiplication b b) (Negation r))))) SUBSET
                    radicals e1 DELETE r /\
                    radicals r SUBSET radicals e1 DELETE r [77]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [value; wellformed; radicals; UNION_SUBSET]),11,10,34,33,32,31,64,71,70,69,68,67,66,76;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term
     "Multiplication a (Inverse\n        (Addition (Multiplication a a)\n                  (Multiplication (Multiplication b b) (Negation r))))";
  parse_term
    "Multiplication (Negation b) (Inverse\n        (Addition (Multiplication a a)\n                  (Multiplication (Multiplication b b) (Negation r))))"]),11,10,34,33,32,31,64,71,70,69,68,67,66,77;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),11,10,34,33,32,31,64,65;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "value b * sqrt(value r) = value a")),11,10,34,33,32,31,36,63;
              !a' b.
                  wellformed a' /\
                  wellformed b /\
                  value e1 =
                  real_add (value a')
                  (real_mul (value b) (sqrt (value r))) /\
                  radicals a' SUBSET radicals e1 DELETE r /\
                  radicals b SUBSET radicals e1 DELETE r /\
                  radicals r SUBSET radicals e1 DELETE r
                  ==> (?a' b.
                           wellformed a' /\
                           wellformed b /\
                           real_inv (value e1) =
                           real_add (value a')
                           (real_mul (value b) (sqrt (value r))) /\
                           radicals a' SUBSET radicals e1 DELETE r /\
                           radicals b SUBSET radicals e1 DELETE r /\
                           radicals r SUBSET radicals e1 DELETE r) [78]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:expression"; parse_term "b:expression"]),11,10,34,33,32,31,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),11,10,34,33,32,31,78;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),11,10,30;
          !a.
              (r IN radicals a /\
               wellformed a /\
               (!s. s IN radicals a ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        value a =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET radicals a DELETE r /\
                        radicals b SUBSET radicals a DELETE r /\
                        radicals r SUBSET radicals a DELETE r))
              ==> r IN radicals a /\
                  (~(value a = (real_of_num 0)) /\ wellformed a) /\
                  (!s. s IN radicals a ==> ~(r IN radicals s))
              ==> (?a' b.
                       wellformed a' /\
                       wellformed b /\
                       real_inv (value a) =
                       real_add (value a')
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a' SUBSET radicals a DELETE r /\
                       radicals b SUBSET radicals a DELETE r /\
                       radicals r SUBSET radicals a DELETE r) [79]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "e1:expression")),11,10,29;
          !e1 a1.
              (r IN radicals e1 /\
               wellformed e1 /\
               (!s. s IN radicals e1 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value e1 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals e1 DELETE r /\
                        radicals b SUBSET radicals e1 DELETE r /\
                        radicals r SUBSET radicals e1 DELETE r)) /\
              (r IN radicals a1 /\
               wellformed a1 /\
               (!s. s IN radicals a1 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value a1 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals a1 DELETE r /\
                        radicals b SUBSET radicals a1 DELETE r /\
                        radicals r SUBSET radicals a1 DELETE r))
              ==> (r IN radicals e1 \/ r IN radicals a1) /\
                  (wellformed e1 /\ wellformed a1) /\
                  (!s.
                       s IN radicals e1 \/ s IN radicals a1
                       ==> ~(r IN radicals s))
              ==> (?a b.
                       wellformed a /\
                       wellformed b /\
                       real_add (value e1) (value a1) =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET
                       (radicals e1 UNION radicals a1) DELETE r /\
                       radicals b SUBSET
                       (radicals e1 UNION radicals a1) DELETE r /\
                       radicals r SUBSET
                       (radicals e1 UNION radicals a1) DELETE r) [80]
          proof
            let e1 be expression;
            !e2.
                (r IN radicals e1 /\
                 wellformed e1 /\
                 (!s. s IN radicals e1 ==> ~(r IN radicals s))
                 ==> (?a b.
                          wellformed a /\
                          wellformed b /\
                          value e1 =
                          real_add (value a)
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a SUBSET radicals e1 DELETE r /\
                          radicals b SUBSET radicals e1 DELETE r /\
                          radicals r SUBSET radicals e1 DELETE r)) /\
                (r IN radicals e2 /\
                 wellformed e2 /\
                 (!s. s IN radicals e2 ==> ~(r IN radicals s))
                 ==> (?a b.
                          wellformed a /\
                          wellformed b /\
                          value e2 =
                          real_add (value a)
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a SUBSET radicals e2 DELETE r /\
                          radicals b SUBSET radicals e2 DELETE r /\
                          radicals r SUBSET radicals e2 DELETE r))
                ==> (r IN radicals e1 \/ r IN radicals e2) /\
                    (wellformed e1 /\ wellformed e2) /\
                    (!s.
                         s IN radicals e1 \/ s IN radicals e2
                         ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         real_add (value e1) (value e2) =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals e2) DELETE r) [81]
            proof
              let e2 be expression;
              (!s. s IN radicals e2 ==> ~(r IN radicals s))
              ==> (!s. s IN radicals e1 ==> ~(r IN radicals s))
              ==> wellformed e2
              ==> wellformed e1
              ==> (r IN radicals e1 /\
                   wellformed e1 /\
                   (!s. s IN radicals e1 ==> ~(r IN radicals s))
                   ==> (?a b.
                            wellformed a /\
                            wellformed b /\
                            value e1 =
                            real_add (value a)
                            (real_mul (value b) (sqrt (value r))) /\
                            radicals a SUBSET radicals e1 DELETE r /\
                            radicals b SUBSET radicals e1 DELETE r /\
                            radicals r SUBSET radicals e1 DELETE r)) /\
                  (r IN radicals e2 /\
                   wellformed e2 /\
                   (!s. s IN radicals e2 ==> ~(r IN radicals s))
                   ==> (?a b.
                            wellformed a /\
                            wellformed b /\
                            value e2 =
                            real_add (value a)
                            (real_mul (value b) (sqrt (value r))) /\
                            radicals a SUBSET radicals e2 DELETE r /\
                            radicals b SUBSET radicals e2 DELETE r /\
                            radicals r SUBSET radicals e2 DELETE r))
              ==> r IN radicals e1 \/ r IN radicals e2
              ==> (?a b.
                       wellformed a /\
                       wellformed b /\
                       real_add (value e1) (value e2) =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET
                       (radicals e1 UNION radicals e2) DELETE r /\
                       radicals b SUBSET
                       (radicals e1 UNION radicals e2) DELETE r /\
                       radicals r SUBSET
                       (radicals e1 UNION radicals e2) DELETE r) [82]
              proof
                assume !s. s IN radicals e2 ==> ~(r IN radicals s) [83];
                assume !s. s IN radicals e1 ==> ~(r IN radicals s) [84];
                assume wellformed e2 [85];
                assume wellformed e1 [86];
                r IN radicals e1 \/ r IN radicals e2
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value e2 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e2 UNION radicals r) DELETE r /\
                         radicals b SUBSET
                         (radicals e2 UNION radicals r) DELETE r /\
                         radicals r SUBSET
                         (radicals e2 UNION radicals r) DELETE r) /\
                    (?a b.
                         wellformed a /\
                         wellformed b /\
                         value e1 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals r) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals r) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals r) DELETE r)
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         real_add (value e1) (value e2) =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals e2) DELETE r) [87]
                proof
                  assume r IN radicals e1 \/ r IN radicals e2 [88];
                  !a1 b1 a2 b2.
                      (wellformed a1 /\
                       wellformed b1 /\
                       value e2 =
                       real_add (value a1)
                       (real_mul (value b1) (sqrt (value r))) /\
                       radicals a1 SUBSET
                       (radicals e2 UNION radicals r) DELETE r /\
                       radicals b1 SUBSET
                       (radicals e2 UNION radicals r) DELETE r /\
                       radicals r SUBSET
                       (radicals e2 UNION radicals r) DELETE r) /\
                      wellformed a2 /\
                      wellformed b2 /\
                      value e1 =
                      real_add (value a2)
                      (real_mul (value b2) (sqrt (value r))) /\
                      radicals a2 SUBSET
                      (radicals e1 UNION radicals r) DELETE r /\
                      radicals b2 SUBSET
                      (radicals e1 UNION radicals r) DELETE r /\
                      radicals r SUBSET
                      (radicals e1 UNION radicals r) DELETE r
                      ==> (?a b.
                               wellformed a /\
                               wellformed b /\
                               real_add (value e1) (value e2) =
                               real_add (value a)
                               (real_mul (value b) (sqrt (value r))) /\
                               radicals a SUBSET
                               (radicals e1 UNION radicals e2) DELETE r /\
                               radicals b SUBSET
                               (radicals e1 UNION radicals e2) DELETE r /\
                               radicals r SUBSET
                               (radicals e1 UNION radicals e2) DELETE r) [89]
                  proof
                    let a1 b1 a2 b2 be expression;
                    radicals r SUBSET
                    (radicals e1 UNION radicals r) DELETE r
                    ==> radicals b2 SUBSET
                        (radicals e1 UNION radicals r) DELETE r
                    ==> radicals a2 SUBSET
                        (radicals e1 UNION radicals r) DELETE r
                    ==> value e1 =
                        real_add (value a2)
                        (real_mul (value b2) (sqrt (value r)))
                    ==> wellformed b2
                    ==> wellformed a2
                    ==> radicals r SUBSET
                        (radicals e2 UNION radicals r) DELETE r
                    ==> radicals b1 SUBSET
                        (radicals e2 UNION radicals r) DELETE r
                    ==> radicals a1 SUBSET
                        (radicals e2 UNION radicals r) DELETE r
                    ==> value e2 =
                        real_add (value a1)
                        (real_mul (value b1) (sqrt (value r)))
                    ==> wellformed b1
                    ==> wellformed a1
                    ==> (?a b.
                             wellformed a /\
                             wellformed b /\
                             real_add (value e1) (value e2) =
                             real_add (value a)
                             (real_mul (value b) (sqrt (value r))) /\
                             radicals a SUBSET
                             (radicals e1 UNION radicals e2) DELETE r /\
                             radicals b SUBSET
                             (radicals e1 UNION radicals e2) DELETE r /\
                             radicals r SUBSET
                             (radicals e1 UNION radicals e2) DELETE r) [90]
                    proof
                      assume radicals r SUBSET
                             (radicals e1 UNION radicals r) DELETE r [91];
                      assume radicals b2 SUBSET
                             (radicals e1 UNION radicals r) DELETE r [92];
                      assume radicals a2 SUBSET
                             (radicals e1 UNION radicals r) DELETE r [93];
                      assume value e1 =
                             real_add (value a2)
                             (real_mul (value b2) (sqrt (value r))) [94];
                      assume wellformed b2 [95];
                      assume wellformed a2 [96];
                      assume radicals r SUBSET
                             (radicals e2 UNION radicals r) DELETE r [97];
                      assume radicals b1 SUBSET
                             (radicals e2 UNION radicals r) DELETE r [98];
                      assume radicals a1 SUBSET
                             (radicals e2 UNION radicals r) DELETE r [99];
                      assume value e2 =
                             real_add (value a1)
                             (real_mul (value b1) (sqrt (value r))) [100];
                      assume wellformed b1 [101];
                      assume wellformed a1 [102];
                      real_add
                      (real_add (value a2)
                      (real_mul (value b2) (sqrt (value r))))
                      (real_add (value a1)
                      (real_mul (value b1) (sqrt (value r)))) =
                      real_add (real_add (value a1) (value a2))
                      (real_mul (real_add (value b1) (value b2))
                      (sqrt (value r))) [103]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),11,10,86,85,84,83,88,102,101,100,99,98,97,96,95,94,93,92,91;
                      real_le (real_of_num 0) (value r)
                      ==> wellformed r
                      ==> wellformed e1
                      ==> wellformed e2
                      ==> (!s. s IN radicals e1 ==> ~(r IN radicals s))
                      ==> (!s. s IN radicals e2 ==> ~(r IN radicals s))
                      ==> r IN radicals e1 \/ r IN radicals e2
                      ==> wellformed a1
                      ==> wellformed b1
                      ==> value e2 =
                          real_add (value a1)
                          (real_mul (value b1) (sqrt (value r)))
                      ==> radicals a1 SUBSET
                          (radicals e2 UNION radicals r) DELETE r
                      ==> radicals b1 SUBSET
                          (radicals e2 UNION radicals r) DELETE r
                      ==> radicals r SUBSET
                          (radicals e2 UNION radicals r) DELETE r
                      ==> wellformed a2
                      ==> wellformed b2
                      ==> value e1 =
                          real_add (value a2)
                          (real_mul (value b2) (sqrt (value r)))
                      ==> radicals a2 SUBSET
                          (radicals e1 UNION radicals r) DELETE r
                      ==> radicals b2 SUBSET
                          (radicals e1 UNION radicals r) DELETE r
                      ==> radicals r SUBSET
                          (radicals e1 UNION radicals r) DELETE r
                      ==> (r IN radicals e2
                           ==> radicals r SUBSET radicals e2)
                      ==> (r IN radicals e1
                           ==> radicals r SUBSET radicals e1)
                      ==> ~(r IN radicals r)
                      ==> radicals a1 UNION radicals a2 SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          radicals b1 UNION radicals b2 SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          radicals r SUBSET
                          (radicals e1 UNION radicals e2) DELETE r [104]
                        from SET_TAC [];
                      (r IN radicals e2
                       ==> radicals r SUBSET radicals e2)
                      ==> (r IN radicals e1
                           ==> radicals r SUBSET radicals e1)
                      ==> ~(r IN radicals r)
                      ==> radicals a1 UNION radicals a2 SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          radicals b1 UNION radicals b2 SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          radicals r SUBSET
                          (radicals e1 UNION radicals e2) DELETE r [105]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),11,10,86,85,84,83,88,102,101,100,99,98,97,96,95,94,93,92,91,104;
                      (r IN radicals e1
                       ==> radicals r SUBSET radicals e1)
                      ==> ~(r IN radicals r)
                      ==> radicals a1 UNION radicals a2 SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          radicals b1 UNION radicals b2 SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          radicals r SUBSET
                          (radicals e1 UNION radicals e2) DELETE r [106]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "e2:expression"; parse_term "r:expression"]
     RADICALS_SUBSET)),11,10,86,85,84,83,88,102,101,100,99,98,97,96,95,94,93,92,91,105;
                      ~(r IN radicals r)
                      ==> radicals a1 UNION radicals a2 SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          radicals b1 UNION radicals b2 SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          radicals r SUBSET
                          (radicals e1 UNION radicals e2) DELETE r [107]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "e1:expression"; parse_term "r:expression"]
     RADICALS_SUBSET)),11,10,86,85,84,83,88,102,101,100,99,98,97,96,95,94,93,92,91,106;
                      radicals a1 UNION radicals a2 SUBSET
                      (radicals e1 UNION radicals e2) DELETE r /\
                      radicals b1 UNION radicals b2 SUBSET
                      (radicals e1 UNION radicals e2) DELETE r /\
                      radicals r SUBSET
                      (radicals e1 UNION radicals e2) DELETE r [108]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "r:expression") NOT_IN_OWN_RADICALS)),11,10,86,85,84,83,88,102,101,100,99,98,97,96,95,94,93,92,91,107;
                      real_add
                      (real_add (value a2)
                      (real_mul (value b2) (sqrt (value r))))
                      (real_add (value a1)
                      (real_mul (value b1) (sqrt (value r)))) =
                      real_add (real_add (value a1) (value a2))
                      (real_mul (real_add (value b1) (value b2))
                      (sqrt (value r))) /\
                      radicals a1 UNION radicals a2 SUBSET
                      (radicals e1 UNION radicals e2) DELETE r /\
                      radicals b1 UNION radicals b2 SUBSET
                      (radicals e1 UNION radicals e2) DELETE r /\
                      radicals r SUBSET
                      (radicals e1 UNION radicals e2) DELETE r [109]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),11,10,86,85,84,83,88,102,101,100,99,98,97,96,95,94,93,92,91,103,108;
                      wellformed (Addition a1 a2) /\
                      wellformed (Addition b1 b2) /\
                      real_add (value e1) (value e2) =
                      real_add (value (Addition a1 a2))
                      (real_mul (value (Addition b1 b2))
                      (sqrt (value r))) /\
                      radicals (Addition a1 a2) SUBSET
                      (radicals e1 UNION radicals e2) DELETE r /\
                      radicals (Addition b1 b2) SUBSET
                      (radicals e1 UNION radicals e2) DELETE r /\
                      radicals r SUBSET
                      (radicals e1 UNION radicals e2) DELETE r [110]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [value; wellformed; radicals]),11,10,86,85,84,83,88,102,101,100,99,98,97,96,95,94,93,92,91,109;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "Addition a1 a2"; parse_term "Addition b1 b2"]),11,10,86,85,84,83,88,102,101,100,99,98,97,96,95,94,93,92,91,110;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),11,10,86,85,84,83,88,90;
                  !a b a' b'.
                      (wellformed a /\
                       wellformed b /\
                       value e2 =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET
                       (radicals e2 UNION radicals r) DELETE r /\
                       radicals b SUBSET
                       (radicals e2 UNION radicals r) DELETE r /\
                       radicals r SUBSET
                       (radicals e2 UNION radicals r) DELETE r) /\
                      wellformed a' /\
                      wellformed b' /\
                      value e1 =
                      real_add (value a')
                      (real_mul (value b') (sqrt (value r))) /\
                      radicals a' SUBSET
                      (radicals e1 UNION radicals r) DELETE r /\
                      radicals b' SUBSET
                      (radicals e1 UNION radicals r) DELETE r /\
                      radicals r SUBSET
                      (radicals e1 UNION radicals r) DELETE r
                      ==> (?a b.
                               wellformed a /\
                               wellformed b /\
                               real_add (value e1) (value e2) =
                               real_add (value a)
                               (real_mul (value b) (sqrt (value r))) /\
                               radicals a SUBSET
                               (radicals e1 UNION radicals e2) DELETE r /\
                               radicals b SUBSET
                               (radicals e1 UNION radicals e2) DELETE r /\
                               radicals r SUBSET
                               (radicals e1 UNION radicals e2) DELETE r) [111] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a1:expression";
  parse_term "b1:expression";
  parse_term "a2:expression";
  parse_term "b2:expression"]),11,10,86,85,84,83,88,89;
                  (?a b.
                       (wellformed a /\
                        wellformed b /\
                        value e2 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET
                        (radicals e2 UNION radicals r) DELETE r /\
                        radicals b SUBSET
                        (radicals e2 UNION radicals r) DELETE r /\
                        radicals r SUBSET
                        (radicals e2 UNION radicals r) DELETE r) /\
                       (?a b.
                            wellformed a /\
                            wellformed b /\
                            value e1 =
                            real_add (value a)
                            (real_mul (value b) (sqrt (value r))) /\
                            radicals a SUBSET
                            (radicals e1 UNION radicals r) DELETE r /\
                            radicals b SUBSET
                            (radicals e1 UNION radicals r) DELETE r /\
                            radicals r SUBSET
                            (radicals e1 UNION radicals r) DELETE r))
                  ==> (?a b.
                           wellformed a /\
                           wellformed b /\
                           real_add (value e1) (value e2) =
                           real_add (value a)
                           (real_mul (value b) (sqrt (value r))) /\
                           radicals a SUBSET
                           (radicals e1 UNION radicals e2) DELETE r /\
                           radicals b SUBSET
                           (radicals e1 UNION radicals e2) DELETE r /\
                           radicals r SUBSET
                           (radicals e1 UNION radicals e2) DELETE r) [112]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),11,10,86,85,84,83,88,111;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),11,10,86,85,84,83,88,112;
                (?a b.
                     wellformed a /\
                     wellformed b /\
                     value e2 =
                     real_add (value a)
                     (real_mul (value b) (sqrt (value r))) /\
                     radicals a SUBSET
                     (radicals e2 UNION radicals r) DELETE r /\
                     radicals b SUBSET
                     (radicals e2 UNION radicals r) DELETE r /\
                     radicals r SUBSET
                     (radicals e2 UNION radicals r) DELETE r) /\
                (?a b.
                     wellformed a /\
                     wellformed b /\
                     value e1 =
                     real_add (value a)
                     (real_mul (value b) (sqrt (value r))) /\
                     radicals a SUBSET
                     (radicals e1 UNION radicals r) DELETE r /\
                     radicals b SUBSET
                     (radicals e1 UNION radicals r) DELETE r /\
                     radicals r SUBSET
                     (radicals e1 UNION radicals r) DELETE r)
                ==> r IN radicals e1 \/ r IN radicals e2
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         real_add (value e1) (value e2) =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals e2) DELETE r) [113]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),11,10,86,85,84,83,87;
                (?a b.
                     wellformed a /\
                     wellformed b /\
                     value e2 =
                     real_add (value a)
                     (real_mul (value b) (sqrt (value r))) /\
                     radicals a SUBSET
                     (radicals e2 UNION radicals r) DELETE r /\
                     radicals b SUBSET
                     (radicals e2 UNION radicals r) DELETE r /\
                     radicals r SUBSET
                     (radicals e2 UNION radicals r) DELETE r)
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value e1 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals r) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals r) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals r) DELETE r)
                ==> r IN radicals e1 \/ r IN radicals e2
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         real_add (value e1) (value e2) =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals e2) DELETE r) [114]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [IMP_IMP]),11,10,86,85,84,83,113;
                (wellformed e2
                 ==> (?a b.
                          wellformed a /\
                          wellformed b /\
                          value e2 =
                          real_add (value a)
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a SUBSET
                          (radicals e2 UNION radicals r) DELETE r /\
                          radicals b SUBSET
                          (radicals e2 UNION radicals r) DELETE r /\
                          radicals r SUBSET
                          (radicals e2 UNION radicals r) DELETE r))
                ==> (wellformed e1
                     ==> (?a b.
                              wellformed a /\
                              wellformed b /\
                              value e1 =
                              real_add (value a)
                              (real_mul (value b) (sqrt (value r))) /\
                              radicals a SUBSET
                              (radicals e1 UNION radicals r) DELETE r /\
                              radicals b SUBSET
                              (radicals e1 UNION radicals r) DELETE r /\
                              radicals r SUBSET
                              (radicals e1 UNION radicals r) DELETE r))
                ==> r IN radicals e1 \/ r IN radicals e2
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         real_add (value e1) (value e2) =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals e2) DELETE r) [115]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,86,85,84,83,114;
                (r IN radicals e1
                 ==> (?a b.
                          wellformed a /\
                          wellformed b /\
                          value e1 =
                          real_add (value a)
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a SUBSET radicals e1 DELETE r /\
                          radicals b SUBSET radicals e1 DELETE r /\
                          radicals r SUBSET radicals e1 DELETE r)) /\
                (r IN radicals e2
                 ==> (?a b.
                          wellformed a /\
                          wellformed b /\
                          value e2 =
                          real_add (value a)
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a SUBSET radicals e2 DELETE r /\
                          radicals b SUBSET radicals e2 DELETE r /\
                          radicals r SUBSET radicals e2 DELETE r))
                ==> r IN radicals e1 \/ r IN radicals e2
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         real_add (value e1) (value e2) =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals e2) DELETE r) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) MP_TAC (MATCH_MP RADICAL_CANONICAL_TRIVIAL)))),11,10,86,85,84,83,115;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,86,85,84,83,116;
              (r IN radicals e1 /\
               wellformed e1 /\
               (!s. s IN radicals e1 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value e1 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals e1 DELETE r /\
                        radicals b SUBSET radicals e1 DELETE r /\
                        radicals r SUBSET radicals e1 DELETE r)) /\
              (r IN radicals e2 /\
               wellformed e2 /\
               (!s. s IN radicals e2 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value e2 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals e2 DELETE r /\
                        radicals b SUBSET radicals e2 DELETE r /\
                        radicals r SUBSET radicals e2 DELETE r))
              ==> (r IN radicals e1 \/ r IN radicals e2) /\
                  (wellformed e1 /\ wellformed e2) /\
                  (!s. s IN radicals e1 ==> ~(r IN radicals s)) /\
                  (!s. s IN radicals e2 ==> ~(r IN radicals s))
              ==> (?a b.
                       wellformed a /\
                       wellformed b /\
                       real_add (value e1) (value e2) =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET
                       (radicals e1 UNION radicals e2) DELETE r /\
                       radicals b SUBSET
                       (radicals e1 UNION radicals e2) DELETE r /\
                       radicals r SUBSET
                       (radicals e1 UNION radicals e2) DELETE r) [117]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) (MP_TAC th))),11,10,82;
              (r IN radicals e1 /\
               wellformed e1 /\
               (!s. s IN radicals e1 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value e1 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals e1 DELETE r /\
                        radicals b SUBSET radicals e1 DELETE r /\
                        radicals r SUBSET radicals e1 DELETE r)) /\
              (r IN radicals e2 /\
               wellformed e2 /\
               (!s. s IN radicals e2 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value e2 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals e2 DELETE r /\
                        radicals b SUBSET radicals e2 DELETE r /\
                        radicals r SUBSET radicals e2 DELETE r))
              ==> (r IN radicals e1 \/ r IN radicals e2) /\
                  (wellformed e1 /\ wellformed e2) /\
                  (!s.
                       (s IN radicals e1 ==> ~(r IN radicals s)) /\
                       (s IN radicals e2 ==> ~(r IN radicals s)))
              ==> (?a b.
                       wellformed a /\
                       wellformed b /\
                       real_add (value e1) (value e2) =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET
                       (radicals e1 UNION radicals e2) DELETE r /\
                       radicals b SUBSET
                       (radicals e1 UNION radicals e2) DELETE r /\
                       radicals r SUBSET
                       (radicals e1 UNION radicals e2) DELETE r) [118]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),11,10,117;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),11,10,118;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY (X_GEN_TAC (parse_term "e2:expression"))),11,10,81;
          !a0 a1.
              (r IN radicals a0 /\
               wellformed a0 /\
               (!s. s IN radicals a0 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value a0 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals a0 DELETE r /\
                        radicals b SUBSET radicals a0 DELETE r /\
                        radicals r SUBSET radicals a0 DELETE r)) /\
              (r IN radicals a1 /\
               wellformed a1 /\
               (!s. s IN radicals a1 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value a1 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals a1 DELETE r /\
                        radicals b SUBSET radicals a1 DELETE r /\
                        radicals r SUBSET radicals a1 DELETE r))
              ==> (r IN radicals a0 \/ r IN radicals a1) /\
                  (wellformed a0 /\ wellformed a1) /\
                  (!s.
                       s IN radicals a0 \/ s IN radicals a1
                       ==> ~(r IN radicals s))
              ==> (?a b.
                       wellformed a /\
                       wellformed b /\
                       real_add (value a0) (value a1) =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET
                       (radicals a0 UNION radicals a1) DELETE r /\
                       radicals b SUBSET
                       (radicals a0 UNION radicals a1) DELETE r /\
                       radicals r SUBSET
                       (radicals a0 UNION radicals a1) DELETE r) [119]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "e1:expression")),11,10,80;
          !e1 a1.
              (r IN radicals e1 /\
               wellformed e1 /\
               (!s. s IN radicals e1 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value e1 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals e1 DELETE r /\
                        radicals b SUBSET radicals e1 DELETE r /\
                        radicals r SUBSET radicals e1 DELETE r)) /\
              (r IN radicals a1 /\
               wellformed a1 /\
               (!s. s IN radicals a1 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value a1 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals a1 DELETE r /\
                        radicals b SUBSET radicals a1 DELETE r /\
                        radicals r SUBSET radicals a1 DELETE r))
              ==> (r IN radicals e1 \/ r IN radicals a1) /\
                  (wellformed e1 /\ wellformed a1) /\
                  (!s.
                       s IN radicals e1 \/ s IN radicals a1
                       ==> ~(r IN radicals s))
              ==> (?a b.
                       wellformed a /\
                       wellformed b /\
                       real_mul (value e1) (value a1) =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET
                       (radicals e1 UNION radicals a1) DELETE r /\
                       radicals b SUBSET
                       (radicals e1 UNION radicals a1) DELETE r /\
                       radicals r SUBSET
                       (radicals e1 UNION radicals a1) DELETE r) [120]
          proof
            let e1 be expression;
            !e2.
                (r IN radicals e1 /\
                 wellformed e1 /\
                 (!s. s IN radicals e1 ==> ~(r IN radicals s))
                 ==> (?a b.
                          wellformed a /\
                          wellformed b /\
                          value e1 =
                          real_add (value a)
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a SUBSET radicals e1 DELETE r /\
                          radicals b SUBSET radicals e1 DELETE r /\
                          radicals r SUBSET radicals e1 DELETE r)) /\
                (r IN radicals e2 /\
                 wellformed e2 /\
                 (!s. s IN radicals e2 ==> ~(r IN radicals s))
                 ==> (?a b.
                          wellformed a /\
                          wellformed b /\
                          value e2 =
                          real_add (value a)
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a SUBSET radicals e2 DELETE r /\
                          radicals b SUBSET radicals e2 DELETE r /\
                          radicals r SUBSET radicals e2 DELETE r))
                ==> (r IN radicals e1 \/ r IN radicals e2) /\
                    (wellformed e1 /\ wellformed e2) /\
                    (!s.
                         s IN radicals e1 \/ s IN radicals e2
                         ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         real_mul (value e1) (value e2) =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals e2) DELETE r) [121]
            proof
              let e2 be expression;
              (!s. s IN radicals e2 ==> ~(r IN radicals s))
              ==> (!s. s IN radicals e1 ==> ~(r IN radicals s))
              ==> wellformed e2
              ==> wellformed e1
              ==> (r IN radicals e1 /\
                   wellformed e1 /\
                   (!s. s IN radicals e1 ==> ~(r IN radicals s))
                   ==> (?a b.
                            wellformed a /\
                            wellformed b /\
                            value e1 =
                            real_add (value a)
                            (real_mul (value b) (sqrt (value r))) /\
                            radicals a SUBSET radicals e1 DELETE r /\
                            radicals b SUBSET radicals e1 DELETE r /\
                            radicals r SUBSET radicals e1 DELETE r)) /\
                  (r IN radicals e2 /\
                   wellformed e2 /\
                   (!s. s IN radicals e2 ==> ~(r IN radicals s))
                   ==> (?a b.
                            wellformed a /\
                            wellformed b /\
                            value e2 =
                            real_add (value a)
                            (real_mul (value b) (sqrt (value r))) /\
                            radicals a SUBSET radicals e2 DELETE r /\
                            radicals b SUBSET radicals e2 DELETE r /\
                            radicals r SUBSET radicals e2 DELETE r))
              ==> r IN radicals e1 \/ r IN radicals e2
              ==> (?a b.
                       wellformed a /\
                       wellformed b /\
                       real_mul (value e1) (value e2) =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET
                       (radicals e1 UNION radicals e2) DELETE r /\
                       radicals b SUBSET
                       (radicals e1 UNION radicals e2) DELETE r /\
                       radicals r SUBSET
                       (radicals e1 UNION radicals e2) DELETE r) [122]
              proof
                assume !s. s IN radicals e2 ==> ~(r IN radicals s) [123];
                assume !s. s IN radicals e1 ==> ~(r IN radicals s) [124];
                assume wellformed e2 [125];
                assume wellformed e1 [126];
                r IN radicals e1 \/ r IN radicals e2
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value e2 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e2 UNION radicals r) DELETE r /\
                         radicals b SUBSET
                         (radicals e2 UNION radicals r) DELETE r /\
                         radicals r SUBSET
                         (radicals e2 UNION radicals r) DELETE r) /\
                    (?a b.
                         wellformed a /\
                         wellformed b /\
                         value e1 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals r) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals r) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals r) DELETE r)
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         real_mul (value e1) (value e2) =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals e2) DELETE r) [127]
                proof
                  assume r IN radicals e1 \/ r IN radicals e2 [128];
                  !a1 b1 a2 b2.
                      (wellformed a1 /\
                       wellformed b1 /\
                       value e2 =
                       real_add (value a1)
                       (real_mul (value b1) (sqrt (value r))) /\
                       radicals a1 SUBSET
                       (radicals e2 UNION radicals r) DELETE r /\
                       radicals b1 SUBSET
                       (radicals e2 UNION radicals r) DELETE r /\
                       radicals r SUBSET
                       (radicals e2 UNION radicals r) DELETE r) /\
                      wellformed a2 /\
                      wellformed b2 /\
                      value e1 =
                      real_add (value a2)
                      (real_mul (value b2) (sqrt (value r))) /\
                      radicals a2 SUBSET
                      (radicals e1 UNION radicals r) DELETE r /\
                      radicals b2 SUBSET
                      (radicals e1 UNION radicals r) DELETE r /\
                      radicals r SUBSET
                      (radicals e1 UNION radicals r) DELETE r
                      ==> (?a b.
                               wellformed a /\
                               wellformed b /\
                               real_mul (value e1) (value e2) =
                               real_add (value a)
                               (real_mul (value b) (sqrt (value r))) /\
                               radicals a SUBSET
                               (radicals e1 UNION radicals e2) DELETE r /\
                               radicals b SUBSET
                               (radicals e1 UNION radicals e2) DELETE r /\
                               radicals r SUBSET
                               (radicals e1 UNION radicals e2) DELETE r) [129]
                  proof
                    let a1 b1 a2 b2 be expression;
                    radicals r SUBSET
                    (radicals e1 UNION radicals r) DELETE r
                    ==> radicals b2 SUBSET
                        (radicals e1 UNION radicals r) DELETE r
                    ==> radicals a2 SUBSET
                        (radicals e1 UNION radicals r) DELETE r
                    ==> value e1 =
                        real_add (value a2)
                        (real_mul (value b2) (sqrt (value r)))
                    ==> wellformed b2
                    ==> wellformed a2
                    ==> radicals r SUBSET
                        (radicals e2 UNION radicals r) DELETE r
                    ==> radicals b1 SUBSET
                        (radicals e2 UNION radicals r) DELETE r
                    ==> radicals a1 SUBSET
                        (radicals e2 UNION radicals r) DELETE r
                    ==> value e2 =
                        real_add (value a1)
                        (real_mul (value b1) (sqrt (value r)))
                    ==> wellformed b1
                    ==> wellformed a1
                    ==> (?a b.
                             wellformed a /\
                             wellformed b /\
                             real_mul (value e1) (value e2) =
                             real_add (value a)
                             (real_mul (value b) (sqrt (value r))) /\
                             radicals a SUBSET
                             (radicals e1 UNION radicals e2) DELETE r /\
                             radicals b SUBSET
                             (radicals e1 UNION radicals e2) DELETE r /\
                             radicals r SUBSET
                             (radicals e1 UNION radicals e2) DELETE r) [130]
                    proof
                      assume radicals r SUBSET
                             (radicals e1 UNION radicals r) DELETE r [131];
                      assume radicals b2 SUBSET
                             (radicals e1 UNION radicals r) DELETE r [132];
                      assume radicals a2 SUBSET
                             (radicals e1 UNION radicals r) DELETE r [133];
                      assume value e1 =
                             real_add (value a2)
                             (real_mul (value b2) (sqrt (value r))) [134];
                      assume wellformed b2 [135];
                      assume wellformed a2 [136];
                      assume radicals r SUBSET
                             (radicals e2 UNION radicals r) DELETE r [137];
                      assume radicals b1 SUBSET
                             (radicals e2 UNION radicals r) DELETE r [138];
                      assume radicals a1 SUBSET
                             (radicals e2 UNION radicals r) DELETE r [139];
                      assume value e2 =
                             real_add (value a1)
                             (real_mul (value b1) (sqrt (value r))) [140];
                      assume wellformed b1 [141];
                      assume wellformed a1 [142];
                      real_pow (sqrt (value r)) 2 = value r
                      ==> real_mul
                          (real_add (value a2)
                          (real_mul (value b2) (sqrt (value r))))
                          (real_add (value a1)
                          (real_mul (value b1) (sqrt (value r)))) =
                          real_add
                          (real_add (real_mul (value a1) (value a2))
                          (real_mul (real_mul (value b1) (value b2))
                          (value r)))
                          (real_mul
                           (real_add (real_mul (value a1) (value b2))
                           (real_mul (value a2) (value b1)))
                          (sqrt (value r))) [143]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RING),11,10,126,125,124,123,128,142,141,140,139,138,137,136,135,134,133,132,131;
                      real_mul
                      (real_add (value a2)
                      (real_mul (value b2) (sqrt (value r))))
                      (real_add (value a1)
                      (real_mul (value b1) (sqrt (value r)))) =
                      real_add
                      (real_add (real_mul (value a1) (value a2))
                      (real_mul (real_mul (value b1) (value b2))
                      (value r)))
                      (real_mul
                       (real_add (real_mul (value a1) (value b2))
                       (real_mul (value a2) (value b1)))
                      (sqrt (value r))) [144]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP SQRT_POW_2))),11,10,126,125,124,123,128,142,141,140,139,138,137,136,135,134,133,132,131,143;
                      real_le (real_of_num 0) (value r)
                      ==> wellformed r
                      ==> wellformed e1
                      ==> wellformed e2
                      ==> (!s. s IN radicals e1 ==> ~(r IN radicals s))
                      ==> (!s. s IN radicals e2 ==> ~(r IN radicals s))
                      ==> r IN radicals e1 \/ r IN radicals e2
                      ==> wellformed a1
                      ==> wellformed b1
                      ==> value e2 =
                          real_add (value a1)
                          (real_mul (value b1) (sqrt (value r)))
                      ==> radicals a1 SUBSET
                          (radicals e2 UNION radicals r) DELETE r
                      ==> radicals b1 SUBSET
                          (radicals e2 UNION radicals r) DELETE r
                      ==> radicals r SUBSET
                          (radicals e2 UNION radicals r) DELETE r
                      ==> wellformed a2
                      ==> wellformed b2
                      ==> value e1 =
                          real_add (value a2)
                          (real_mul (value b2) (sqrt (value r)))
                      ==> radicals a2 SUBSET
                          (radicals e1 UNION radicals r) DELETE r
                      ==> radicals b2 SUBSET
                          (radicals e1 UNION radicals r) DELETE r
                      ==> radicals r SUBSET
                          (radicals e1 UNION radicals r) DELETE r
                      ==> (r IN radicals e2
                           ==> radicals r SUBSET radicals e2)
                      ==> (r IN radicals e1
                           ==> radicals r SUBSET radicals e1)
                      ==> ~(r IN radicals r)
                      ==> (radicals a1 UNION radicals a2) UNION
                          (radicals b1 UNION radicals b2) UNION
                          radicals r SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          (radicals a1 UNION radicals b2) UNION
                          radicals a2 UNION
                          radicals b1 SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          radicals r SUBSET
                          (radicals e1 UNION radicals e2) DELETE r [145]
                        from SET_TAC [];
                      (r IN radicals e2
                       ==> radicals r SUBSET radicals e2)
                      ==> (r IN radicals e1
                           ==> radicals r SUBSET radicals e1)
                      ==> ~(r IN radicals r)
                      ==> (radicals a1 UNION radicals a2) UNION
                          (radicals b1 UNION radicals b2) UNION
                          radicals r SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          (radicals a1 UNION radicals b2) UNION
                          radicals a2 UNION
                          radicals b1 SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          radicals r SUBSET
                          (radicals e1 UNION radicals e2) DELETE r [146]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),11,10,126,125,124,123,128,142,141,140,139,138,137,136,135,134,133,132,131,145;
                      (r IN radicals e1
                       ==> radicals r SUBSET radicals e1)
                      ==> ~(r IN radicals r)
                      ==> (radicals a1 UNION radicals a2) UNION
                          (radicals b1 UNION radicals b2) UNION
                          radicals r SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          (radicals a1 UNION radicals b2) UNION
                          radicals a2 UNION
                          radicals b1 SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          radicals r SUBSET
                          (radicals e1 UNION radicals e2) DELETE r [147]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "e2:expression"; parse_term "r:expression"]
     RADICALS_SUBSET)),11,10,126,125,124,123,128,142,141,140,139,138,137,136,135,134,133,132,131,146;
                      ~(r IN radicals r)
                      ==> (radicals a1 UNION radicals a2) UNION
                          (radicals b1 UNION radicals b2) UNION
                          radicals r SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          (radicals a1 UNION radicals b2) UNION
                          radicals a2 UNION
                          radicals b1 SUBSET
                          (radicals e1 UNION radicals e2) DELETE r /\
                          radicals r SUBSET
                          (radicals e1 UNION radicals e2) DELETE r [148]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "e1:expression"; parse_term "r:expression"]
     RADICALS_SUBSET)),11,10,126,125,124,123,128,142,141,140,139,138,137,136,135,134,133,132,131,147;
                      (radicals a1 UNION radicals a2) UNION
                      (radicals b1 UNION radicals b2) UNION
                      radicals r SUBSET
                      (radicals e1 UNION radicals e2) DELETE r /\
                      (radicals a1 UNION radicals b2) UNION
                      radicals a2 UNION
                      radicals b1 SUBSET
                      (radicals e1 UNION radicals e2) DELETE r /\
                      radicals r SUBSET
                      (radicals e1 UNION radicals e2) DELETE r [149]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "r:expression") NOT_IN_OWN_RADICALS)),11,10,126,125,124,123,128,142,141,140,139,138,137,136,135,134,133,132,131,148;
                      real_mul
                      (real_add (value a2)
                      (real_mul (value b2) (sqrt (value r))))
                      (real_add (value a1)
                      (real_mul (value b1) (sqrt (value r)))) =
                      real_add
                      (real_add (real_mul (value a1) (value a2))
                      (real_mul (real_mul (value b1) (value b2))
                      (value r)))
                      (real_mul
                       (real_add (real_mul (value a1) (value b2))
                       (real_mul (value a2) (value b1)))
                      (sqrt (value r))) /\
                      (radicals a1 UNION radicals a2) UNION
                      (radicals b1 UNION radicals b2) UNION
                      radicals r SUBSET
                      (radicals e1 UNION radicals e2) DELETE r /\
                      (radicals a1 UNION radicals b2) UNION
                      radicals a2 UNION
                      radicals b1 SUBSET
                      (radicals e1 UNION radicals e2) DELETE r /\
                      radicals r SUBSET
                      (radicals e1 UNION radicals e2) DELETE r [150]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),11,10,126,125,124,123,128,142,141,140,139,138,137,136,135,134,133,132,131,144,149;
                      wellformed
                      (Addition (Multiplication a1 a2)
                      (Multiplication (Multiplication b1 b2) r)) /\
                      wellformed
                      (Addition (Multiplication a1 b2)
                      (Multiplication a2 b1)) /\
                      real_mul (value e1) (value e2) =
                      real_add
                      (value
                      (Addition (Multiplication a1 a2)
                      (Multiplication (Multiplication b1 b2) r)))
                      (real_mul
                       (value
                       (Addition (Multiplication a1 b2)
                       (Multiplication a2 b1)))
                      (sqrt (value r))) /\
                      radicals
                      (Addition (Multiplication a1 a2)
                      (Multiplication (Multiplication b1 b2) r)) SUBSET
                      (radicals e1 UNION radicals e2) DELETE r /\
                      radicals
                      (Addition (Multiplication a1 b2)
                      (Multiplication a2 b1)) SUBSET
                      (radicals e1 UNION radicals e2) DELETE r /\
                      radicals r SUBSET
                      (radicals e1 UNION radicals e2) DELETE r [151]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [value; wellformed; radicals]),11,10,126,125,124,123,128,142,141,140,139,138,137,136,135,134,133,132,131,150;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term
     "Addition (Multiplication a1 a2)\n                (Multiplication (Multiplication b1 b2) r)";
  parse_term "Addition (Multiplication a1 b2) (Multiplication a2 b1)"]),11,10,126,125,124,123,128,142,141,140,139,138,137,136,135,134,133,132,131,151;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),11,10,126,125,124,123,128,130;
                  !a b a' b'.
                      (wellformed a /\
                       wellformed b /\
                       value e2 =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET
                       (radicals e2 UNION radicals r) DELETE r /\
                       radicals b SUBSET
                       (radicals e2 UNION radicals r) DELETE r /\
                       radicals r SUBSET
                       (radicals e2 UNION radicals r) DELETE r) /\
                      wellformed a' /\
                      wellformed b' /\
                      value e1 =
                      real_add (value a')
                      (real_mul (value b') (sqrt (value r))) /\
                      radicals a' SUBSET
                      (radicals e1 UNION radicals r) DELETE r /\
                      radicals b' SUBSET
                      (radicals e1 UNION radicals r) DELETE r /\
                      radicals r SUBSET
                      (radicals e1 UNION radicals r) DELETE r
                      ==> (?a b.
                               wellformed a /\
                               wellformed b /\
                               real_mul (value e1) (value e2) =
                               real_add (value a)
                               (real_mul (value b) (sqrt (value r))) /\
                               radicals a SUBSET
                               (radicals e1 UNION radicals e2) DELETE r /\
                               radicals b SUBSET
                               (radicals e1 UNION radicals e2) DELETE r /\
                               radicals r SUBSET
                               (radicals e1 UNION radicals e2) DELETE r) [152] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a1:expression";
  parse_term "b1:expression";
  parse_term "a2:expression";
  parse_term "b2:expression"]),11,10,126,125,124,123,128,129;
                  (?a b.
                       (wellformed a /\
                        wellformed b /\
                        value e2 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET
                        (radicals e2 UNION radicals r) DELETE r /\
                        radicals b SUBSET
                        (radicals e2 UNION radicals r) DELETE r /\
                        radicals r SUBSET
                        (radicals e2 UNION radicals r) DELETE r) /\
                       (?a b.
                            wellformed a /\
                            wellformed b /\
                            value e1 =
                            real_add (value a)
                            (real_mul (value b) (sqrt (value r))) /\
                            radicals a SUBSET
                            (radicals e1 UNION radicals r) DELETE r /\
                            radicals b SUBSET
                            (radicals e1 UNION radicals r) DELETE r /\
                            radicals r SUBSET
                            (radicals e1 UNION radicals r) DELETE r))
                  ==> (?a b.
                           wellformed a /\
                           wellformed b /\
                           real_mul (value e1) (value e2) =
                           real_add (value a)
                           (real_mul (value b) (sqrt (value r))) /\
                           radicals a SUBSET
                           (radicals e1 UNION radicals e2) DELETE r /\
                           radicals b SUBSET
                           (radicals e1 UNION radicals e2) DELETE r /\
                           radicals r SUBSET
                           (radicals e1 UNION radicals e2) DELETE r) [153]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),11,10,126,125,124,123,128,152;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),11,10,126,125,124,123,128,153;
                (?a b.
                     wellformed a /\
                     wellformed b /\
                     value e2 =
                     real_add (value a)
                     (real_mul (value b) (sqrt (value r))) /\
                     radicals a SUBSET
                     (radicals e2 UNION radicals r) DELETE r /\
                     radicals b SUBSET
                     (radicals e2 UNION radicals r) DELETE r /\
                     radicals r SUBSET
                     (radicals e2 UNION radicals r) DELETE r) /\
                (?a b.
                     wellformed a /\
                     wellformed b /\
                     value e1 =
                     real_add (value a)
                     (real_mul (value b) (sqrt (value r))) /\
                     radicals a SUBSET
                     (radicals e1 UNION radicals r) DELETE r /\
                     radicals b SUBSET
                     (radicals e1 UNION radicals r) DELETE r /\
                     radicals r SUBSET
                     (radicals e1 UNION radicals r) DELETE r)
                ==> r IN radicals e1 \/ r IN radicals e2
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         real_mul (value e1) (value e2) =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals e2) DELETE r) [154]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),11,10,126,125,124,123,127;
                (?a b.
                     wellformed a /\
                     wellformed b /\
                     value e2 =
                     real_add (value a)
                     (real_mul (value b) (sqrt (value r))) /\
                     radicals a SUBSET
                     (radicals e2 UNION radicals r) DELETE r /\
                     radicals b SUBSET
                     (radicals e2 UNION radicals r) DELETE r /\
                     radicals r SUBSET
                     (radicals e2 UNION radicals r) DELETE r)
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value e1 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals r) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals r) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals r) DELETE r)
                ==> r IN radicals e1 \/ r IN radicals e2
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         real_mul (value e1) (value e2) =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals e2) DELETE r) [155]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [IMP_IMP]),11,10,126,125,124,123,154;
                (wellformed e2
                 ==> (?a b.
                          wellformed a /\
                          wellformed b /\
                          value e2 =
                          real_add (value a)
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a SUBSET
                          (radicals e2 UNION radicals r) DELETE r /\
                          radicals b SUBSET
                          (radicals e2 UNION radicals r) DELETE r /\
                          radicals r SUBSET
                          (radicals e2 UNION radicals r) DELETE r))
                ==> (wellformed e1
                     ==> (?a b.
                              wellformed a /\
                              wellformed b /\
                              value e1 =
                              real_add (value a)
                              (real_mul (value b) (sqrt (value r))) /\
                              radicals a SUBSET
                              (radicals e1 UNION radicals r) DELETE r /\
                              radicals b SUBSET
                              (radicals e1 UNION radicals r) DELETE r /\
                              radicals r SUBSET
                              (radicals e1 UNION radicals r) DELETE r))
                ==> r IN radicals e1 \/ r IN radicals e2
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         real_mul (value e1) (value e2) =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals e2) DELETE r) [156]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,126,125,124,123,155;
                (r IN radicals e1
                 ==> (?a b.
                          wellformed a /\
                          wellformed b /\
                          value e1 =
                          real_add (value a)
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a SUBSET radicals e1 DELETE r /\
                          radicals b SUBSET radicals e1 DELETE r /\
                          radicals r SUBSET radicals e1 DELETE r)) /\
                (r IN radicals e2
                 ==> (?a b.
                          wellformed a /\
                          wellformed b /\
                          value e2 =
                          real_add (value a)
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a SUBSET radicals e2 DELETE r /\
                          radicals b SUBSET radicals e2 DELETE r /\
                          radicals r SUBSET radicals e2 DELETE r))
                ==> r IN radicals e1 \/ r IN radicals e2
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         real_mul (value e1) (value e2) =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals b SUBSET
                         (radicals e1 UNION radicals e2) DELETE r /\
                         radicals r SUBSET
                         (radicals e1 UNION radicals e2) DELETE r) [157]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) MP_TAC (MATCH_MP RADICAL_CANONICAL_TRIVIAL)))),11,10,126,125,124,123,156;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,126,125,124,123,157;
              (r IN radicals e1 /\
               wellformed e1 /\
               (!s. s IN radicals e1 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value e1 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals e1 DELETE r /\
                        radicals b SUBSET radicals e1 DELETE r /\
                        radicals r SUBSET radicals e1 DELETE r)) /\
              (r IN radicals e2 /\
               wellformed e2 /\
               (!s. s IN radicals e2 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value e2 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals e2 DELETE r /\
                        radicals b SUBSET radicals e2 DELETE r /\
                        radicals r SUBSET radicals e2 DELETE r))
              ==> (r IN radicals e1 \/ r IN radicals e2) /\
                  (wellformed e1 /\ wellformed e2) /\
                  (!s. s IN radicals e1 ==> ~(r IN radicals s)) /\
                  (!s. s IN radicals e2 ==> ~(r IN radicals s))
              ==> (?a b.
                       wellformed a /\
                       wellformed b /\
                       real_mul (value e1) (value e2) =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET
                       (radicals e1 UNION radicals e2) DELETE r /\
                       radicals b SUBSET
                       (radicals e1 UNION radicals e2) DELETE r /\
                       radicals r SUBSET
                       (radicals e1 UNION radicals e2) DELETE r) [158]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) (MP_TAC th))),11,10,122;
              (r IN radicals e1 /\
               wellformed e1 /\
               (!s. s IN radicals e1 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value e1 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals e1 DELETE r /\
                        radicals b SUBSET radicals e1 DELETE r /\
                        radicals r SUBSET radicals e1 DELETE r)) /\
              (r IN radicals e2 /\
               wellformed e2 /\
               (!s. s IN radicals e2 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value e2 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals e2 DELETE r /\
                        radicals b SUBSET radicals e2 DELETE r /\
                        radicals r SUBSET radicals e2 DELETE r))
              ==> (r IN radicals e1 \/ r IN radicals e2) /\
                  (wellformed e1 /\ wellformed e2) /\
                  (!s.
                       (s IN radicals e1 ==> ~(r IN radicals s)) /\
                       (s IN radicals e2 ==> ~(r IN radicals s)))
              ==> (?a b.
                       wellformed a /\
                       wellformed b /\
                       real_mul (value e1) (value e2) =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET
                       (radicals e1 UNION radicals e2) DELETE r /\
                       radicals b SUBSET
                       (radicals e1 UNION radicals e2) DELETE r /\
                       radicals r SUBSET
                       (radicals e1 UNION radicals e2) DELETE r) [159]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),11,10,158;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),11,10,159;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY (X_GEN_TAC (parse_term "e2:expression"))),11,10,121;
          !a0 a1.
              (r IN radicals a0 /\
               wellformed a0 /\
               (!s. s IN radicals a0 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value a0 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals a0 DELETE r /\
                        radicals b SUBSET radicals a0 DELETE r /\
                        radicals r SUBSET radicals a0 DELETE r)) /\
              (r IN radicals a1 /\
               wellformed a1 /\
               (!s. s IN radicals a1 ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value a1 =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET radicals a1 DELETE r /\
                        radicals b SUBSET radicals a1 DELETE r /\
                        radicals r SUBSET radicals a1 DELETE r))
              ==> (r IN radicals a0 \/ r IN radicals a1) /\
                  (wellformed a0 /\ wellformed a1) /\
                  (!s.
                       s IN radicals a0 \/ s IN radicals a1
                       ==> ~(r IN radicals s))
              ==> (?a b.
                       wellformed a /\
                       wellformed b /\
                       real_mul (value a0) (value a1) =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET
                       (radicals a0 UNION radicals a1) DELETE r /\
                       radicals b SUBSET
                       (radicals a0 UNION radicals a1) DELETE r /\
                       radicals r SUBSET
                       (radicals a0 UNION radicals a1) DELETE r) [160]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "e1:expression")),11,10,120;
          !e1.
              (r IN radicals e1 /\
               wellformed e1 /\
               (!s. s IN radicals e1 ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        value e1 =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET radicals e1 DELETE r /\
                        radicals b SUBSET radicals e1 DELETE r /\
                        radicals r SUBSET radicals e1 DELETE r))
              ==> (r = e1 \/ r IN radicals e1) /\
                  (real_le (real_of_num 0) (value e1) /\ wellformed e1) /\
                  (!s.
                       s = e1 \/ s IN radicals e1
                       ==> ~(r IN radicals s))
              ==> (?a' b.
                       wellformed a' /\
                       wellformed b /\
                       sqrt (value e1) =
                       real_add (value a')
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a' SUBSET
                       (e1 INSERT radicals e1) DELETE r /\
                       radicals b SUBSET
                       (e1 INSERT radicals e1) DELETE r /\
                       radicals r SUBSET
                       (e1 INSERT radicals e1) DELETE r) [161]
          proof
            let e1 be expression;
            (!s. s IN radicals e1 ==> ~(r IN radicals s))
            ==> (!s. s = e1 ==> ~(r IN radicals s))
            ==> wellformed e1
            ==> real_le (real_of_num 0) (value e1)
            ==> r = e1
            ==> (r IN radicals e1 /\
                 wellformed e1 /\
                 (!s. s IN radicals e1 ==> ~(r IN radicals s))
                 ==> (?a' b.
                          wellformed a' /\
                          wellformed b /\
                          value e1 =
                          real_add (value a')
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a' SUBSET radicals e1 DELETE r /\
                          radicals b SUBSET radicals e1 DELETE r /\
                          radicals r SUBSET radicals e1 DELETE r))
            ==> (?a' b.
                     wellformed a' /\
                     wellformed b /\
                     sqrt (value e1) =
                     real_add (value a')
                     (real_mul (value b) (sqrt (value r))) /\
                     radicals a' SUBSET
                     (e1 INSERT radicals e1) DELETE r /\
                     radicals b SUBSET (e1 INSERT radicals e1) DELETE r /\
                     radicals r SUBSET (e1 INSERT radicals e1) DELETE r) [162]
            proof
              assume !s. s IN radicals e1 ==> ~(r IN radicals s) [163];
              assume !s. s = e1 ==> ~(r IN radicals s) [164];
              assume wellformed e1 [165];
              assume real_le (real_of_num 0) (value e1) [166];
              assume r = e1 [167];
              ~(r IN radicals r)
              ==> sqrt (value e1) = sqrt (value r) /\
                  {} SUBSET (e1 INSERT radicals e1) DELETE r /\
                  {} SUBSET (e1 INSERT radicals e1) DELETE r /\
                  radicals r SUBSET (e1 INSERT radicals e1) DELETE r [168]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),11,10,167,166,165,164,163;
              sqrt (value e1) = sqrt (value r) /\
              {} SUBSET (e1 INSERT radicals e1) DELETE r /\
              {} SUBSET (e1 INSERT radicals e1) DELETE r /\
              radicals r SUBSET (e1 INSERT radicals e1) DELETE r [169]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "r:expression") NOT_IN_OWN_RADICALS)),11,10,167,166,165,164,163,168;
              rational (real_of_num 0) /\
              rational (real_of_num 1) /\
              sqrt (value e1) = sqrt (value r) /\
              radicals (Constant (real_of_num 0)) SUBSET
              (e1 INSERT radicals e1) DELETE r /\
              radicals (Constant (real_of_num 1)) SUBSET
              (e1 INSERT radicals e1) DELETE r /\
              radicals r SUBSET (e1 INSERT radicals e1) DELETE r [170]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [radicals; RATIONAL_NUM]),11,10,167,166,165,164,163,169;
              wellformed (Constant (real_of_num 0)) /\
              wellformed (Constant (real_of_num 1)) /\
              sqrt (value e1) =
              real_add (value (Constant (real_of_num 0)))
              (real_mul (value (Constant (real_of_num 1)))
              (sqrt (value r))) /\
              radicals (Constant (real_of_num 0)) SUBSET
              (e1 INSERT radicals e1) DELETE r /\
              radicals (Constant (real_of_num 1)) SUBSET
              (e1 INSERT radicals e1) DELETE r /\
              radicals r SUBSET (e1 INSERT radicals e1) DELETE r [171]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [wellformed; value; REAL_ADD_LID; REAL_MUL_LID]),11,10,167,166,165,164,163,170;
              ?a' b.
                  wellformed a' /\
                  wellformed b /\
                  sqrt (value e1) =
                  real_add (value a')
                  (real_mul (value b) (sqrt (value r))) /\
                  radicals a' SUBSET (e1 INSERT radicals e1) DELETE r /\
                  radicals b SUBSET (e1 INSERT radicals e1) DELETE r /\
                  radicals r SUBSET (e1 INSERT radicals e1) DELETE r [172]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "Constant(&0)"; parse_term "Constant(&1)"]),11,10,167,166,165,164,163,171;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (K ALL_TAC))),11,10,167,166,165,164,163,172;
            (!s. s IN radicals e1 ==> ~(r IN radicals s))
            ==> (!s. s = e1 ==> ~(r IN radicals s))
            ==> wellformed e1
            ==> real_le (real_of_num 0) (value e1)
            ==> r IN radicals e1
            ==> (r IN radicals e1 /\
                 wellformed e1 /\
                 (!s. s IN radicals e1 ==> ~(r IN radicals s))
                 ==> (?a' b.
                          wellformed a' /\
                          wellformed b /\
                          value e1 =
                          real_add (value a')
                          (real_mul (value b) (sqrt (value r))) /\
                          radicals a' SUBSET radicals e1 DELETE r /\
                          radicals b SUBSET radicals e1 DELETE r /\
                          radicals r SUBSET radicals e1 DELETE r))
            ==> (?a' b.
                     wellformed a' /\
                     wellformed b /\
                     sqrt (value e1) =
                     real_add (value a')
                     (real_mul (value b) (sqrt (value r))) /\
                     radicals a' SUBSET
                     (e1 INSERT radicals e1) DELETE r /\
                     radicals b SUBSET (e1 INSERT radicals e1) DELETE r /\
                     radicals r SUBSET (e1 INSERT radicals e1) DELETE r) [173]
            proof
              assume !s. s IN radicals e1 ==> ~(r IN radicals s) [174];
              assume !s. s = e1 ==> ~(r IN radicals s) [175];
              assume wellformed e1 [176];
              assume real_le (real_of_num 0) (value e1) [177];
              assume r IN radicals e1 [178];
              ~(r IN radicals r)
              ==> sqrt (value e1) = sqrt (value r) /\
                  {} SUBSET (e1 INSERT radicals e1) DELETE r /\
                  {} SUBSET (e1 INSERT radicals e1) DELETE r /\
                  radicals r SUBSET (e1 INSERT radicals e1) DELETE r [179]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),11,10,178,177,176,175,174;
              sqrt (value e1) = sqrt (value r) /\
              {} SUBSET (e1 INSERT radicals e1) DELETE r /\
              {} SUBSET (e1 INSERT radicals e1) DELETE r /\
              radicals r SUBSET (e1 INSERT radicals e1) DELETE r [180]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "r:expression") NOT_IN_OWN_RADICALS)),11,10,178,177,176,175,174,179;
              rational (real_of_num 0) /\
              rational (real_of_num 1) /\
              sqrt (value e1) = sqrt (value r) /\
              radicals (Constant (real_of_num 0)) SUBSET
              (e1 INSERT radicals e1) DELETE r /\
              radicals (Constant (real_of_num 1)) SUBSET
              (e1 INSERT radicals e1) DELETE r /\
              radicals r SUBSET (e1 INSERT radicals e1) DELETE r [181]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [radicals; RATIONAL_NUM]),11,10,178,177,176,175,174,180;
              wellformed (Constant (real_of_num 0)) /\
              wellformed (Constant (real_of_num 1)) /\
              sqrt (value e1) =
              real_add (value (Constant (real_of_num 0)))
              (real_mul (value (Constant (real_of_num 1)))
              (sqrt (value r))) /\
              radicals (Constant (real_of_num 0)) SUBSET
              (e1 INSERT radicals e1) DELETE r /\
              radicals (Constant (real_of_num 1)) SUBSET
              (e1 INSERT radicals e1) DELETE r /\
              radicals r SUBSET (e1 INSERT radicals e1) DELETE r [182]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [wellformed; value; REAL_ADD_LID; REAL_MUL_LID]),11,10,178,177,176,175,174,181;
              ?a' b.
                  wellformed a' /\
                  wellformed b /\
                  sqrt (value e1) =
                  real_add (value a')
                  (real_mul (value b) (sqrt (value r))) /\
                  radicals a' SUBSET (e1 INSERT radicals e1) DELETE r /\
                  radicals b SUBSET (e1 INSERT radicals e1) DELETE r /\
                  radicals r SUBSET (e1 INSERT radicals e1) DELETE r [183]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "Constant(&0)"; parse_term "Constant(&1)"]),11,10,178,177,176,175,174,182;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (K ALL_TAC))),11,10,178,177,176,175,174,183;
            (r IN radicals e1 /\
             wellformed e1 /\
             (!s. s IN radicals e1 ==> ~(r IN radicals s))
             ==> (?a' b.
                      wellformed a' /\
                      wellformed b /\
                      value e1 =
                      real_add (value a')
                      (real_mul (value b) (sqrt (value r))) /\
                      radicals a' SUBSET radicals e1 DELETE r /\
                      radicals b SUBSET radicals e1 DELETE r /\
                      radicals r SUBSET radicals e1 DELETE r))
            ==> (r = e1 \/ r IN radicals e1) /\
                (real_le (real_of_num 0) (value e1) /\ wellformed e1) /\
                (!s. s = e1 ==> ~(r IN radicals s)) /\
                (!s. s IN radicals e1 ==> ~(r IN radicals s))
            ==> (?a' b.
                     wellformed a' /\
                     wellformed b /\
                     sqrt (value e1) =
                     real_add (value a')
                     (real_mul (value b) (sqrt (value r))) /\
                     radicals a' SUBSET
                     (e1 INSERT radicals e1) DELETE r /\
                     radicals b SUBSET (e1 INSERT radicals e1) DELETE r /\
                     radicals r SUBSET (e1 INSERT radicals e1) DELETE r) [184]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),11,10,162,173;
            (r IN radicals e1 /\
             wellformed e1 /\
             (!s. s IN radicals e1 ==> ~(r IN radicals s))
             ==> (?a' b.
                      wellformed a' /\
                      wellformed b /\
                      value e1 =
                      real_add (value a')
                      (real_mul (value b) (sqrt (value r))) /\
                      radicals a' SUBSET radicals e1 DELETE r /\
                      radicals b SUBSET radicals e1 DELETE r /\
                      radicals r SUBSET radicals e1 DELETE r))
            ==> (r = e1 \/ r IN radicals e1) /\
                (real_le (real_of_num 0) (value e1) /\ wellformed e1) /\
                (!s.
                     (s = e1 ==> ~(r IN radicals s)) /\
                     (s IN radicals e1 ==> ~(r IN radicals s)))
            ==> (?a' b.
                     wellformed a' /\
                     wellformed b /\
                     sqrt (value e1) =
                     real_add (value a')
                     (real_mul (value b) (sqrt (value r))) /\
                     radicals a' SUBSET
                     (e1 INSERT radicals e1) DELETE r /\
                     radicals b SUBSET (e1 INSERT radicals e1) DELETE r /\
                     radicals r SUBSET (e1 INSERT radicals e1) DELETE r) [185]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),11,10,184;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),11,10,185;
          !a.
              (r IN radicals a /\
               wellformed a /\
               (!s. s IN radicals a ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        value a =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET radicals a DELETE r /\
                        radicals b SUBSET radicals a DELETE r /\
                        radicals r SUBSET radicals a DELETE r))
              ==> (r = a \/ r IN radicals a) /\
                  (real_le (real_of_num 0) (value a) /\ wellformed a) /\
                  (!s. s = a \/ s IN radicals a ==> ~(r IN radicals s))
              ==> (?a' b.
                       wellformed a' /\
                       wellformed b /\
                       sqrt (value a) =
                       real_add (value a')
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a' SUBSET
                       (a INSERT radicals a) DELETE r /\
                       radicals b SUBSET (a INSERT radicals a) DELETE r /\
                       radicals r SUBSET (a INSERT radicals a) DELETE r) [186]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "e1:expression")),11,10,161;
          (!a.
               (r IN radicals a /\
                wellformed a /\
                (!s. s IN radicals a ==> ~(r IN radicals s))
                ==> (?a' b.
                         wellformed a' /\
                         wellformed b /\
                         value a =
                         real_add (value a')
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a' SUBSET radicals a DELETE r /\
                         radicals b SUBSET radicals a DELETE r /\
                         radicals r SUBSET radicals a DELETE r))
               ==> r IN radicals a /\
                   wellformed a /\
                   (!s. s IN radicals a ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        real_neg (value a) =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET radicals a DELETE r /\
                        radicals b SUBSET radicals a DELETE r /\
                        radicals r SUBSET radicals a DELETE r)) /\
          (!a.
               (r IN radicals a /\
                wellformed a /\
                (!s. s IN radicals a ==> ~(r IN radicals s))
                ==> (?a' b.
                         wellformed a' /\
                         wellformed b /\
                         value a =
                         real_add (value a')
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a' SUBSET radicals a DELETE r /\
                         radicals b SUBSET radicals a DELETE r /\
                         radicals r SUBSET radicals a DELETE r))
               ==> r IN radicals a /\
                   (~(value a = (real_of_num 0)) /\ wellformed a) /\
                   (!s. s IN radicals a ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        real_inv (value a) =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET radicals a DELETE r /\
                        radicals b SUBSET radicals a DELETE r /\
                        radicals r SUBSET radicals a DELETE r)) /\
          (!a0 a1.
               (r IN radicals a0 /\
                wellformed a0 /\
                (!s. s IN radicals a0 ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value a0 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET radicals a0 DELETE r /\
                         radicals b SUBSET radicals a0 DELETE r /\
                         radicals r SUBSET radicals a0 DELETE r)) /\
               (r IN radicals a1 /\
                wellformed a1 /\
                (!s. s IN radicals a1 ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value a1 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET radicals a1 DELETE r /\
                         radicals b SUBSET radicals a1 DELETE r /\
                         radicals r SUBSET radicals a1 DELETE r))
               ==> (r IN radicals a0 \/ r IN radicals a1) /\
                   (wellformed a0 /\ wellformed a1) /\
                   (!s.
                        s IN radicals a0 \/ s IN radicals a1
                        ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        real_add (value a0) (value a1) =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET
                        (radicals a0 UNION radicals a1) DELETE r /\
                        radicals b SUBSET
                        (radicals a0 UNION radicals a1) DELETE r /\
                        radicals r SUBSET
                        (radicals a0 UNION radicals a1) DELETE r)) /\
          (!a0 a1.
               (r IN radicals a0 /\
                wellformed a0 /\
                (!s. s IN radicals a0 ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value a0 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET radicals a0 DELETE r /\
                         radicals b SUBSET radicals a0 DELETE r /\
                         radicals r SUBSET radicals a0 DELETE r)) /\
               (r IN radicals a1 /\
                wellformed a1 /\
                (!s. s IN radicals a1 ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value a1 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET radicals a1 DELETE r /\
                         radicals b SUBSET radicals a1 DELETE r /\
                         radicals r SUBSET radicals a1 DELETE r))
               ==> (r IN radicals a0 \/ r IN radicals a1) /\
                   (wellformed a0 /\ wellformed a1) /\
                   (!s.
                        s IN radicals a0 \/ s IN radicals a1
                        ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        real_mul (value a0) (value a1) =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET
                        (radicals a0 UNION radicals a1) DELETE r /\
                        radicals b SUBSET
                        (radicals a0 UNION radicals a1) DELETE r /\
                        radicals r SUBSET
                        (radicals a0 UNION radicals a1) DELETE r)) /\
          (!a.
               (r IN radicals a /\
                wellformed a /\
                (!s. s IN radicals a ==> ~(r IN radicals s))
                ==> (?a' b.
                         wellformed a' /\
                         wellformed b /\
                         value a =
                         real_add (value a')
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a' SUBSET radicals a DELETE r /\
                         radicals b SUBSET radicals a DELETE r /\
                         radicals r SUBSET radicals a DELETE r))
               ==> (r = a \/ r IN radicals a) /\
                   (real_le (real_of_num 0) (value a) /\ wellformed a) /\
                   (!s.
                        s = a \/ s IN radicals a ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        sqrt (value a) =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET
                        (a INSERT radicals a) DELETE r /\
                        radicals b SUBSET
                        (a INSERT radicals a) DELETE r /\
                        radicals r SUBSET
                        (a INSERT radicals a) DELETE r)) [187]
            by MIZ3_HOL_BRANCHES [""; ""] 5 (REPEAT CONJ_TAC),11,10,28,79,119,160,186;
          (!a.
               (r IN radicals a /\
                wellformed a /\
                (!s. s IN radicals a ==> ~(r IN radicals s))
                ==> (?a' b.
                         wellformed a' /\
                         wellformed b /\
                         value a =
                         real_add (value a')
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a' SUBSET radicals a DELETE r /\
                         radicals b SUBSET radicals a DELETE r /\
                         radicals r SUBSET radicals a DELETE r))
               ==> r IN radicals a /\
                   wellformed a /\
                   (!s. s IN radicals a ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        real_neg (value a) =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET radicals a DELETE r /\
                        radicals b SUBSET radicals a DELETE r /\
                        radicals r SUBSET radicals a DELETE r)) /\
          (!a.
               (r IN radicals a /\
                wellformed a /\
                (!s. s IN radicals a ==> ~(r IN radicals s))
                ==> (?a' b.
                         wellformed a' /\
                         wellformed b /\
                         value a =
                         real_add (value a')
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a' SUBSET radicals a DELETE r /\
                         radicals b SUBSET radicals a DELETE r /\
                         radicals r SUBSET radicals a DELETE r))
               ==> r IN radicals a /\
                   (~(value a = (real_of_num 0)) /\ wellformed a) /\
                   (!s. s IN radicals a ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        real_inv (value a) =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET radicals a DELETE r /\
                        radicals b SUBSET radicals a DELETE r /\
                        radicals r SUBSET radicals a DELETE r)) /\
          (!a0 a1.
               (r IN radicals a0 /\
                wellformed a0 /\
                (!s. s IN radicals a0 ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value a0 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET radicals a0 DELETE r /\
                         radicals b SUBSET radicals a0 DELETE r /\
                         radicals r SUBSET radicals a0 DELETE r)) /\
               (r IN radicals a1 /\
                wellformed a1 /\
                (!s. s IN radicals a1 ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value a1 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET radicals a1 DELETE r /\
                         radicals b SUBSET radicals a1 DELETE r /\
                         radicals r SUBSET radicals a1 DELETE r))
               ==> r IN radicals a0 UNION radicals a1 /\
                   (wellformed a0 /\ wellformed a1) /\
                   (!s.
                        s IN radicals a0 UNION radicals a1
                        ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        real_add (value a0) (value a1) =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET
                        (radicals a0 UNION radicals a1) DELETE r /\
                        radicals b SUBSET
                        (radicals a0 UNION radicals a1) DELETE r /\
                        radicals r SUBSET
                        (radicals a0 UNION radicals a1) DELETE r)) /\
          (!a0 a1.
               (r IN radicals a0 /\
                wellformed a0 /\
                (!s. s IN radicals a0 ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value a0 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET radicals a0 DELETE r /\
                         radicals b SUBSET radicals a0 DELETE r /\
                         radicals r SUBSET radicals a0 DELETE r)) /\
               (r IN radicals a1 /\
                wellformed a1 /\
                (!s. s IN radicals a1 ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value a1 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET radicals a1 DELETE r /\
                         radicals b SUBSET radicals a1 DELETE r /\
                         radicals r SUBSET radicals a1 DELETE r))
               ==> r IN radicals a0 UNION radicals a1 /\
                   (wellformed a0 /\ wellformed a1) /\
                   (!s.
                        s IN radicals a0 UNION radicals a1
                        ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        real_mul (value a0) (value a1) =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET
                        (radicals a0 UNION radicals a1) DELETE r /\
                        radicals b SUBSET
                        (radicals a0 UNION radicals a1) DELETE r /\
                        radicals r SUBSET
                        (radicals a0 UNION radicals a1) DELETE r)) /\
          (!a.
               (r IN radicals a /\
                wellformed a /\
                (!s. s IN radicals a ==> ~(r IN radicals s))
                ==> (?a' b.
                         wellformed a' /\
                         wellformed b /\
                         value a =
                         real_add (value a')
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a' SUBSET radicals a DELETE r /\
                         radicals b SUBSET radicals a DELETE r /\
                         radicals r SUBSET radicals a DELETE r))
               ==> r IN a INSERT radicals a /\
                   (real_le (real_of_num 0) (value a) /\ wellformed a) /\
                   (!s.
                        s IN a INSERT radicals a ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        sqrt (value a) =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET
                        (a INSERT radicals a) DELETE r /\
                        radicals b SUBSET
                        (a INSERT radicals a) DELETE r /\
                        radicals r SUBSET
                        (a INSERT radicals a) DELETE r)) [188]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_INSERT; IN_UNION]),11,10,187;
          (!a.
               r IN radicals (Constant a) /\
               wellformed (Constant a) /\
               (!s. s IN radicals (Constant a) ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        value (Constant a) =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET
                        radicals (Constant a) DELETE r /\
                        radicals b SUBSET
                        radicals (Constant a) DELETE r /\
                        radicals r SUBSET
                        radicals (Constant a) DELETE r)) /\
          (!a.
               (r IN radicals a /\
                wellformed a /\
                (!s. s IN radicals a ==> ~(r IN radicals s))
                ==> (?a' b.
                         wellformed a' /\
                         wellformed b /\
                         value a =
                         real_add (value a')
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a' SUBSET radicals a DELETE r /\
                         radicals b SUBSET radicals a DELETE r /\
                         radicals r SUBSET radicals a DELETE r))
               ==> r IN radicals (Negation a) /\
                   wellformed (Negation a) /\
                   (!s.
                        s IN radicals (Negation a)
                        ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        value (Negation a) =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET
                        radicals (Negation a) DELETE r /\
                        radicals b SUBSET
                        radicals (Negation a) DELETE r /\
                        radicals r SUBSET
                        radicals (Negation a) DELETE r)) /\
          (!a.
               (r IN radicals a /\
                wellformed a /\
                (!s. s IN radicals a ==> ~(r IN radicals s))
                ==> (?a' b.
                         wellformed a' /\
                         wellformed b /\
                         value a =
                         real_add (value a')
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a' SUBSET radicals a DELETE r /\
                         radicals b SUBSET radicals a DELETE r /\
                         radicals r SUBSET radicals a DELETE r))
               ==> r IN radicals (Inverse a) /\
                   wellformed (Inverse a) /\
                   (!s.
                        s IN radicals (Inverse a)
                        ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        value (Inverse a) =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET
                        radicals (Inverse a) DELETE r /\
                        radicals b SUBSET radicals (Inverse a) DELETE r /\
                        radicals r SUBSET radicals (Inverse a) DELETE r)) /\
          (!a0 a1.
               (r IN radicals a0 /\
                wellformed a0 /\
                (!s. s IN radicals a0 ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value a0 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET radicals a0 DELETE r /\
                         radicals b SUBSET radicals a0 DELETE r /\
                         radicals r SUBSET radicals a0 DELETE r)) /\
               (r IN radicals a1 /\
                wellformed a1 /\
                (!s. s IN radicals a1 ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value a1 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET radicals a1 DELETE r /\
                         radicals b SUBSET radicals a1 DELETE r /\
                         radicals r SUBSET radicals a1 DELETE r))
               ==> r IN radicals (Addition a0 a1) /\
                   wellformed (Addition a0 a1) /\
                   (!s.
                        s IN radicals (Addition a0 a1)
                        ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value (Addition a0 a1) =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET
                        radicals (Addition a0 a1) DELETE r /\
                        radicals b SUBSET
                        radicals (Addition a0 a1) DELETE r /\
                        radicals r SUBSET
                        radicals (Addition a0 a1) DELETE r)) /\
          (!a0 a1.
               (r IN radicals a0 /\
                wellformed a0 /\
                (!s. s IN radicals a0 ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value a0 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET radicals a0 DELETE r /\
                         radicals b SUBSET radicals a0 DELETE r /\
                         radicals r SUBSET radicals a0 DELETE r)) /\
               (r IN radicals a1 /\
                wellformed a1 /\
                (!s. s IN radicals a1 ==> ~(r IN radicals s))
                ==> (?a b.
                         wellformed a /\
                         wellformed b /\
                         value a1 =
                         real_add (value a)
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a SUBSET radicals a1 DELETE r /\
                         radicals b SUBSET radicals a1 DELETE r /\
                         radicals r SUBSET radicals a1 DELETE r))
               ==> r IN radicals (Multiplication a0 a1) /\
                   wellformed (Multiplication a0 a1) /\
                   (!s.
                        s IN radicals (Multiplication a0 a1)
                        ==> ~(r IN radicals s))
               ==> (?a b.
                        wellformed a /\
                        wellformed b /\
                        value (Multiplication a0 a1) =
                        real_add (value a)
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a SUBSET
                        radicals (Multiplication a0 a1) DELETE r /\
                        radicals b SUBSET
                        radicals (Multiplication a0 a1) DELETE r /\
                        radicals r SUBSET
                        radicals (Multiplication a0 a1) DELETE r)) /\
          (!a.
               (r IN radicals a /\
                wellformed a /\
                (!s. s IN radicals a ==> ~(r IN radicals s))
                ==> (?a' b.
                         wellformed a' /\
                         wellformed b /\
                         value a =
                         real_add (value a')
                         (real_mul (value b) (sqrt (value r))) /\
                         radicals a' SUBSET radicals a DELETE r /\
                         radicals b SUBSET radicals a DELETE r /\
                         radicals r SUBSET radicals a DELETE r))
               ==> r IN radicals (Sqrt a) /\
                   wellformed (Sqrt a) /\
                   (!s. s IN radicals (Sqrt a) ==> ~(r IN radicals s))
               ==> (?a' b.
                        wellformed a' /\
                        wellformed b /\
                        value (Sqrt a) =
                        real_add (value a')
                        (real_mul (value b) (sqrt (value r))) /\
                        radicals a' SUBSET radicals (Sqrt a) DELETE r /\
                        radicals b SUBSET radicals (Sqrt a) DELETE r /\
                        radicals r SUBSET radicals (Sqrt a) DELETE r)) [189]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [wellformed; radicals; value; NOT_IN_EMPTY]),11,10,188;
          !e.
              r IN radicals e /\
              wellformed e /\
              (!s. s IN radicals e ==> ~(r IN radicals s))
              ==> (?a b.
                       wellformed a /\
                       wellformed b /\
                       value e =
                       real_add (value a)
                       (real_mul (value b) (sqrt (value r))) /\
                       radicals a SUBSET radicals e DELETE r /\
                       radicals b SUBSET radicals e DELETE r /\
                       radicals r SUBSET radicals e DELETE r) [190]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC expression_INDUCT),11,10,189;
          r IN radicals e /\
          wellformed e /\
          (!s. s IN radicals e ==> ~(r IN radicals s))
          ==> (?a b.
                   wellformed a /\
                   wellformed b /\
                   value e =
                   real_add (value a)
                   (real_mul (value b) (sqrt (value r))) /\
                   radicals a SUBSET radicals e DELETE r /\
                   radicals b SUBSET radicals e DELETE r /\
                   radicals r SUBSET radicals e DELETE r) [191]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "e:expression"), (parse_term "e:expression"))),11,10,190;
          r IN radicals e
          ==> wellformed e
          ==> (!s. s IN radicals e ==> ~(r IN radicals s))
          ==> (?a b.
                   wellformed (Addition a (Multiplication b (Sqrt r))) /\
                   value e =
                   value (Addition a (Multiplication b (Sqrt r))) /\
                   radicals a SUBSET radicals e DELETE r /\
                   radicals b SUBSET radicals e DELETE r /\
                   radicals r SUBSET radicals e DELETE r) [192]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [IMP_IMP; wellformed; value; GSYM CONJ_ASSOC]),11,10,191;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "wellformed e"; parse_term "r IN radicals e"]),4,7,11,10,192;
        (!s. s IN radicals e ==> ~(r IN radicals s))
        ==> (?a b.
                 wellformed (Addition a (Multiplication b (Sqrt r))) /\
                 value e =
                 value (Addition a (Multiplication b (Sqrt r))) /\
                 radicals a SUBSET radicals e DELETE r /\
                 radicals b SUBSET radicals e DELETE r /\
                 radicals r SUBSET radicals e DELETE r) [193]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "&0 <= value r /\\ wellformed r") STRIP_ASSUME_TAC),4,7,8,9;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,7,193;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,6;
    (?r. r IN radicals e /\ (!s. s IN radicals e ==> ~(r IN radicals s)))
    ==> (?r.
    r IN radicals e /\
    (?a b.
        wellformed (Addition a (Multiplication b (Sqrt r))) /\
        value e = value (Addition a (Multiplication b (Sqrt r))) /\
        radicals a SUBSET radicals e DELETE r /\
        radicals b SUBSET radicals e DELETE r /\
        radicals r SUBSET radicals e DELETE r)) [194]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP RADICAL_TOP))),4,3,194;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now we quite easily get an inductive argument.                            *)
(* ------------------------------------------------------------------------- *)

let CUBIC_ROOT_STEP = Miz3_inline.prove
 (`!a b c. rational a /\ rational b /\ rational c
           ==> !e. wellformed e /\
                   ~(radicals e = {}) /\
                   (value e) pow 3 + a * (value e) pow 2 +
                                     b * (value e) + c = &0
                   ==> ?e'. wellformed e' /\
                            (radicals e') PSUBSET (radicals e) /\
                            (value e') pow 3 + a * (value e') pow 2 +
                                     b * (value e') + c = &0`,
  ("@binding:100/constructible.ml:395:4:CUBIC_ROOT_STEP:0", {miz|!a b c.
    rational a /\ rational b /\ rational c
    ==> (!e.
             wellformed e /\
             ~(radicals e = {}) /\
             real_add (real_pow (value e) 3)
             (real_add (real_mul a (real_pow (value e) 2))
             (real_add (real_mul b (value e)) c)) =
             (real_of_num 0)
             ==> (?e'.
                      wellformed e' /\
                      radicals e' PSUBSET radicals e /\
                      real_add (real_pow (value e') 3)
                      (real_add (real_mul a (real_pow (value e') 2))
                      (real_add (real_mul b (value e')) c)) =
                      (real_of_num 0))) [1]
proof
  !e a b c.
      real_add (real_pow (value e) 3)
      (real_add (real_mul a (real_pow (value e) 2))
      (real_add (real_mul b (value e)) c)) =
      (real_of_num 0)
      ==> ~(radicals e = {})
      ==> wellformed e
      ==> rational c
      ==> rational b
      ==> rational a
      ==> (?e'.
               wellformed e' /\
               radicals e' PSUBSET radicals e /\
               real_add (real_pow (value e') 3)
               (real_add (real_mul a (real_pow (value e') 2))
               (real_add (real_mul b (value e')) c)) =
               (real_of_num 0)) [2]
  proof
    let e be expression;
    let a b c be real;
    assume real_add (real_pow (value e) 3)
           (real_add (real_mul a (real_pow (value e) 2))
           (real_add (real_mul b (value e)) c)) =
           (real_of_num 0) [3];
    assume ~(radicals e = {}) [4];
    assume wellformed e [5];
    assume rational c [6];
    assume rational b [7];
    assume rational a [8];
    !r.
    r IN radicals e
    ==> (?a b.
       wellformed (Addition a (Multiplication b (Sqrt r))) /\
       value e = value (Addition a (Multiplication b (Sqrt r))) /\
       radicals a SUBSET radicals e DELETE r /\
       radicals b SUBSET radicals e DELETE r /\
       radicals r SUBSET radicals e DELETE r)
    ==> (?e'.
       wellformed e' /\
       radicals e' PSUBSET radicals e /\
       real_add (real_pow (value e') 3)
       (real_add (real_mul a (real_pow (value e') 2))
       (real_add (real_mul b (value e')) c)) =
       (real_of_num 0)) [9]
    proof
      let r be expression;
      assume r IN radicals e [10];
      !eu ev.
          wellformed (Addition eu (Multiplication ev (Sqrt r))) /\
          value e = value (Addition eu (Multiplication ev (Sqrt r))) /\
          radicals eu SUBSET radicals e DELETE r /\
          radicals ev SUBSET radicals e DELETE r /\
          radicals r SUBSET radicals e DELETE r
          ==> (?e'.
                   wellformed e' /\
                   radicals e' PSUBSET radicals e /\
                   real_add (real_pow (value e') 3)
                   (real_add (real_mul a (real_pow (value e') 2))
                   (real_add (real_mul b (value e')) c)) =
                   (real_of_num 0)) [11]
      proof
        let eu ev be expression;
        radicals r SUBSET radicals e DELETE r
        ==> radicals ev SUBSET radicals e DELETE r
        ==> radicals eu SUBSET radicals e DELETE r
        ==> value e = value (Addition eu (Multiplication ev (Sqrt r)))
        ==> wellformed (Addition eu (Multiplication ev (Sqrt r)))
        ==> (?e'.
                 wellformed e' /\
                 radicals e' PSUBSET radicals e /\
                 real_add (real_pow (value e') 3)
                 (real_add (real_mul a (real_pow (value e') 2))
                 (real_add (real_mul b (value e')) c)) =
                 (real_of_num 0)) [12]
        proof
          assume radicals r SUBSET radicals e DELETE r [13];
          assume radicals ev SUBSET radicals e DELETE r [14];
          assume radicals eu SUBSET radicals e DELETE r [15];
          assume value e =
                 value (Addition eu (Multiplication ev (Sqrt r))) [16];
          assume wellformed (Addition eu (Multiplication ev (Sqrt r))) [17];
          !n.
              ?ex.
                  wellformed ex /\
                  radicals ex SUBSET radicals e DELETE r /\
                  value ex = (real_of_num n) [18]
          proof
            let n be num;
            wellformed (Constant (real_of_num n)) /\
            radicals (Constant (real_of_num n)) SUBSET
            radicals e DELETE r /\
            value (Constant (real_of_num n)) = (real_of_num n) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [wellformed; radicals; RATIONAL_NUM; value; EMPTY_SUBSET]),8,7,6,5,4,3,10,17,16,15,14,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Constant(&n)")),8,7,6,5,4,3,10,17,16,15,14,13,19;
          !x.
              (?ex.
                   wellformed ex /\
                   radicals ex SUBSET radicals e DELETE r /\
                   value ex = x)
              ==> (?ex.
                       wellformed ex /\
                       radicals ex SUBSET radicals e DELETE r /\
                       value ex = real_neg x) [20]
          proof
            let x be real;
            !ex.
                value ex = x
                ==> radicals ex SUBSET radicals e DELETE r
                ==> wellformed ex
                ==> (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = real_neg x) [21]
            proof
              let ex be expression;
              assume value ex = x [22];
              assume radicals ex SUBSET radicals e DELETE r [23];
              assume wellformed ex [24];
              wellformed (Negation ex) /\
              radicals (Negation ex) SUBSET radicals e DELETE r /\
              value (Negation ex) = real_neg x [25]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [wellformed; radicals; value]),8,7,6,5,4,3,10,17,16,15,14,13,24,23,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Negation ex")),8,7,6,5,4,3,10,17,16,15,14,13,24,23,22,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "ex:expression") STRIP_ASSUME_TAC)),8,7,6,5,4,3,10,17,16,15,14,13,21;
          !x.
              (?ex.
                   wellformed ex /\
                   radicals ex SUBSET radicals e DELETE r /\
                   value ex = x) /\
              ~(x = (real_of_num 0))
              ==> (?ex.
                       wellformed ex /\
                       radicals ex SUBSET radicals e DELETE r /\
                       value ex = real_inv x) [26]
          proof
            let x be real;
            ~(x = (real_of_num 0))
            ==> (?ex.
                     wellformed ex /\
                     radicals ex SUBSET radicals e DELETE r /\
                     value ex = x)
            ==> (?ex.
                     wellformed ex /\
                     radicals ex SUBSET radicals e DELETE r /\
                     value ex = real_inv x) [27]
            proof
              assume ~(x = (real_of_num 0)) [28];
              !ex.
                  value ex = x
                  ==> radicals ex SUBSET radicals e DELETE r
                  ==> wellformed ex
                  ==> (?ex.
                           wellformed ex /\
                           radicals ex SUBSET radicals e DELETE r /\
                           value ex = real_inv x) [29]
              proof
                let ex be expression;
                assume value ex = x [30];
                assume radicals ex SUBSET radicals e DELETE r [31];
                assume wellformed ex [32];
                wellformed (Inverse ex) /\
                radicals (Inverse ex) SUBSET radicals e DELETE r /\
                value (Inverse ex) = real_inv x [33]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [wellformed; radicals; value]),8,7,6,5,4,3,10,17,16,15,14,13,28,32,31,30;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Inverse ex")),8,7,6,5,4,3,10,17,16,15,14,13,28,32,31,30,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "ex:expression") STRIP_ASSUME_TAC)),8,7,6,5,4,3,10,17,16,15,14,13,28,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),8,7,6,5,4,3,10,17,16,15,14,13,27;
          !x y.
              (?ex.
                   wellformed ex /\
                   radicals ex SUBSET radicals e DELETE r /\
                   value ex = x) /\
              (?ex.
                   wellformed ex /\
                   radicals ex SUBSET radicals e DELETE r /\
                   value ex = y)
              ==> (?ex.
                       wellformed ex /\
                       radicals ex SUBSET radicals e DELETE r /\
                       value ex = real_add x y) [34]
          proof
            let x y be real;
            !ey ex.
                value ey = y
                ==> radicals ey SUBSET radicals e DELETE r
                ==> wellformed ey
                ==> value ex = x
                ==> radicals ex SUBSET radicals e DELETE r
                ==> wellformed ex
                ==> (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = real_add x y) [35]
            proof
              let ey ex be expression;
              assume value ey = y [36];
              assume radicals ey SUBSET radicals e DELETE r [37];
              assume wellformed ey [38];
              assume value ex = x [39];
              assume radicals ex SUBSET radicals e DELETE r [40];
              assume wellformed ex [41];
              wellformed (Addition ex ey) /\
              radicals (Addition ex ey) SUBSET radicals e DELETE r /\
              value (Addition ex ey) = real_add x y [42]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [wellformed; radicals; value; UNION_SUBSET]),8,7,6,5,4,3,10,17,16,15,14,13,41,40,39,38,37,36;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Addition ex ey")),8,7,6,5,4,3,10,17,16,15,14,13,41,40,39,38,37,36,42;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (parse_term "ex:expression") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "ey:expression") STRIP_ASSUME_TAC))),8,7,6,5,4,3,10,17,16,15,14,13,35;
          !x y.
              (?ex.
                   wellformed ex /\
                   radicals ex SUBSET radicals e DELETE r /\
                   value ex = x) /\
              (?ex.
                   wellformed ex /\
                   radicals ex SUBSET radicals e DELETE r /\
                   value ex = y)
              ==> (?ex.
                       wellformed ex /\
                       radicals ex SUBSET radicals e DELETE r /\
                       value ex = real_mul x y) [43]
          proof
            let x y be real;
            !ey ex.
                value ey = y
                ==> radicals ey SUBSET radicals e DELETE r
                ==> wellformed ey
                ==> value ex = x
                ==> radicals ex SUBSET radicals e DELETE r
                ==> wellformed ex
                ==> (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = real_mul x y) [44]
            proof
              let ey ex be expression;
              assume value ey = y [45];
              assume radicals ey SUBSET radicals e DELETE r [46];
              assume wellformed ey [47];
              assume value ex = x [48];
              assume radicals ex SUBSET radicals e DELETE r [49];
              assume wellformed ex [50];
              wellformed (Multiplication ex ey) /\
              radicals (Multiplication ex ey) SUBSET
              radicals e DELETE r /\
              value (Multiplication ex ey) = real_mul x y [51]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [wellformed; radicals; value; UNION_SUBSET]),8,7,6,5,4,3,10,17,16,15,14,13,50,49,48,47,46,45;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Multiplication ex ey")),8,7,6,5,4,3,10,17,16,15,14,13,50,49,48,47,46,45,51;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (parse_term "ex:expression") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "ey:expression") STRIP_ASSUME_TAC))),8,7,6,5,4,3,10,17,16,15,14,13,44;
          (!n.
               ?ex.
                   wellformed ex /\
                   radicals ex SUBSET radicals e DELETE r /\
                   value ex = (real_of_num n)) /\
          (!x.
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = x)
               ==> (?ex.
                        wellformed ex /\
                        radicals ex SUBSET radicals e DELETE r /\
                        value ex = real_neg x)) /\
          (!x.
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = x) /\
               ~(x = (real_of_num 0))
               ==> (?ex.
                        wellformed ex /\
                        radicals ex SUBSET radicals e DELETE r /\
                        value ex = real_inv x)) /\
          (!x y.
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = x) /\
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = y)
               ==> (?ex.
                        wellformed ex /\
                        radicals ex SUBSET radicals e DELETE r /\
                        value ex = real_add x y)) /\
          (!x y.
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = x) /\
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = y)
               ==> (?ex.
                        wellformed ex /\
                        radicals ex SUBSET radicals e DELETE r /\
                        value ex = real_mul x y)) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 5 (REPEAT CONJ_TAC),8,7,6,5,4,3,10,17,16,15,14,13,18,20,26,34,43;
          wellformed (Constant a) /\
          radicals (Constant a) SUBSET radicals e DELETE r /\
          value (Constant a) = a [53]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [wellformed; radicals; EMPTY_SUBSET; value]),8,7,6,5,4,3,10,17,16,15,14,13;
          ?ex.
              wellformed ex /\
              radicals ex SUBSET radicals e DELETE r /\
              value ex = a [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Constant a")),8,7,6,5,4,3,10,17,16,15,14,13,53;
          wellformed (Constant b) /\
          radicals (Constant b) SUBSET radicals e DELETE r /\
          value (Constant b) = b [55]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [wellformed; radicals; EMPTY_SUBSET; value]),8,7,6,5,4,3,10,17,16,15,14,13;
          ?ex.
              wellformed ex /\
              radicals ex SUBSET radicals e DELETE r /\
              value ex = b [56]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Constant b")),8,7,6,5,4,3,10,17,16,15,14,13,55;
          wellformed (Constant c) /\
          radicals (Constant c) SUBSET radicals e DELETE r /\
          value (Constant c) = c [57]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [wellformed; radicals; EMPTY_SUBSET; value]),8,7,6,5,4,3,10,17,16,15,14,13;
          ?ex.
              wellformed ex /\
              radicals ex SUBSET radicals e DELETE r /\
              value ex = c [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Constant c")),8,7,6,5,4,3,10,17,16,15,14,13,57;
          radicals r SUBSET radicals e DELETE r
          ==> radicals ev SUBSET radicals e DELETE r
          ==> radicals eu SUBSET radicals e DELETE r
          ==> value e =
              value (Addition eu (Multiplication ev (Sqrt r)))
          ==> wellformed eu /\
              wellformed ev /\
              real_le (real_of_num 0) (value r) /\
              wellformed r
          ==> real_add (real_pow (value e) 3)
              (real_add (real_mul a (real_pow (value e) 2))
              (real_add (real_mul b (value e)) c)) =
              (real_of_num 0) /\
              (?ex.
                   wellformed ex /\
                   radicals ex SUBSET radicals e DELETE r /\
                   value ex = value eu) /\
              (?ex.
                   wellformed ex /\
                   radicals ex SUBSET radicals e DELETE r /\
                   value ex = value ev) /\
              (?ex.
                   wellformed ex /\
                   radicals ex SUBSET radicals e DELETE r /\
                   value ex = value r) /\
              real_le (real_of_num 0) (value r) /\
              value e =
              real_add (value eu)
              (real_mul (value ev) (sqrt (value r))) [59]
          proof
            assume radicals r SUBSET radicals e DELETE r [60];
            assume radicals ev SUBSET radicals e DELETE r [61];
            assume radicals eu SUBSET radicals e DELETE r [62];
            assume value e =
                   value (Addition eu (Multiplication ev (Sqrt r))) [63];
            assume wellformed eu /\
                   wellformed ev /\
                   real_le (real_of_num 0) (value r) /\
                   wellformed r [64];
            (?ex.
                 wellformed ex /\
                 radicals ex SUBSET radicals e DELETE r /\
                 value ex = value eu) /\
            (?ex.
                 wellformed ex /\
                 radicals ex SUBSET radicals e DELETE r /\
                 value ex = value ev) /\
            (?ex.
                 wellformed ex /\
                 radicals ex SUBSET radicals e DELETE r /\
                 value ex = value r) [65]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,5,4,3,10,64,63,62,61,60;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [value]),8,7,6,5,4,3,10,64,63,62,61,60,65;
          real_add (real_pow (value e) 3)
          (real_add (real_mul a (real_pow (value e) 2))
          (real_add (real_mul b (value e)) c)) =
          (real_of_num 0) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = value eu) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = value ev) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = value r) /\
          real_le (real_of_num 0) (value r) /\
          value e =
          real_add (value eu) (real_mul (value ev) (sqrt (value r))) [66]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [wellformed])),8,7,6,5,4,3,10,17,16,15,14,13,59;
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = c) /\
          real_add (real_pow (value e) 3)
          (real_add (real_mul a (real_pow (value e) 2))
          (real_add (real_mul b (value e)) c)) =
          (real_of_num 0) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = value eu) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = value ev) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = value r) /\
          real_le (real_of_num 0) (value r) /\
          value e =
          real_add (value eu) (real_mul (value ev) (sqrt (value r))) [67]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,10,17,16,15,14,13,58,66;
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = b) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = c) /\
          real_add (real_pow (value e) 3)
          (real_add (real_mul a (real_pow (value e) 2))
          (real_add (real_mul b (value e)) c)) =
          (real_of_num 0) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = value eu) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = value ev) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = value r) /\
          real_le (real_of_num 0) (value r) /\
          value e =
          real_add (value eu) (real_mul (value ev) (sqrt (value r))) [68]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,10,17,16,15,14,13,56,67;
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = a) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = b) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = c) /\
          real_add (real_pow (value e) 3)
          (real_add (real_mul a (real_pow (value e) 2))
          (real_add (real_mul b (value e)) c)) =
          (real_of_num 0) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = value eu) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = value ev) /\
          (?ex.
               wellformed ex /\
               radicals ex SUBSET radicals e DELETE r /\
               value ex = value r) /\
          real_le (real_of_num 0) (value r) /\
          value e =
          real_add (value eu) (real_mul (value ev) (sqrt (value r))) [69]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,10,17,16,15,14,13,54,68;
          !w.
              real_add (real_pow w 3)
              (real_add (real_mul a (real_pow w 2))
              (real_add (real_mul b w) c)) =
              (real_of_num 0)
              ==> (?ex.
                       wellformed ex /\
                       radicals ex SUBSET radicals e DELETE r /\
                       value ex = w)
              ==> (?e'.
                       wellformed e' /\
                       radicals e' PSUBSET radicals e /\
                       real_add (real_pow (value e') 3)
                       (real_add (real_mul a (real_pow (value e') 2))
                       (real_add (real_mul b (value e')) c)) =
                       (real_of_num 0)) [70]
          proof
            let w be real;
            assume real_add (real_pow w 3)
                   (real_add (real_mul a (real_pow w 2))
                   (real_add (real_mul b w) c)) =
                   (real_of_num 0) [71];
            !e'.
                wellformed e' /\
                radicals e' SUBSET radicals e DELETE r /\
                value e' = w
                ==> wellformed e' /\
                    radicals e' PSUBSET radicals e /\
                    real_add (real_pow (value e') 3)
                    (real_add (real_mul a (real_pow (value e') 2))
                    (real_add (real_mul b (value e')) c)) =
                    (real_of_num 0) [72]
            proof
              let e' be expression;
              wellformed e' /\
              radicals e' SUBSET radicals e DELETE r /\
              value e' = w
              ==> radicals e' PSUBSET radicals e [73]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),8,7,6,5,4,3,10,17,16,15,14,13,71;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),8,7,6,5,4,3,10,17,16,15,14,13,71,73;
            !ex.
                wellformed ex /\
                radicals ex SUBSET radicals e DELETE r /\
                value ex = w
                ==> wellformed ex /\
                    radicals ex PSUBSET radicals e /\
                    real_add (real_pow (value ex) 3)
                    (real_add (real_mul a (real_pow (value ex) 2))
                    (real_add (real_mul b (value ex)) c)) =
                    (real_of_num 0) [74]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "e':expression")),8,7,6,5,4,3,10,17,16,15,14,13,71,72;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),8,7,6,5,4,3,10,17,16,15,14,13,71,74;
          (?w.
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = w) /\
               real_add (real_pow w 3)
               (real_add (real_mul a (real_pow w 2))
               (real_add (real_mul b w) c)) =
               (real_of_num 0))
          ==> (?e'.
                   wellformed e' /\
                   radicals e' PSUBSET radicals e /\
                   real_add (real_pow (value e') 3)
                   (real_add (real_mul a (real_pow (value e') 2))
                   (real_add (real_mul b (value e')) c)) =
                   (real_of_num 0)) [75]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))),8,7,6,5,4,3,10,17,16,15,14,13,70;
          ((?ex.
                wellformed ex /\
                radicals ex SUBSET radicals e DELETE r /\
                value ex = a) /\
           (?ex.
                wellformed ex /\
                radicals ex SUBSET radicals e DELETE r /\
                value ex = b) /\
           (?ex.
                wellformed ex /\
                radicals ex SUBSET radicals e DELETE r /\
                value ex = c) /\
           real_add (real_pow (value e) 3)
           (real_add (real_mul a (real_pow (value e) 2))
           (real_add (real_mul b (value e)) c)) =
           (real_of_num 0) /\
           (?ex.
                wellformed ex /\
                radicals ex SUBSET radicals e DELETE r /\
                value ex = value eu) /\
           (?ex.
                wellformed ex /\
                radicals ex SUBSET radicals e DELETE r /\
                value ex = value ev) /\
           (?ex.
                wellformed ex /\
                radicals ex SUBSET radicals e DELETE r /\
                value ex = value r) /\
           real_le (real_of_num 0) (value r) /\
           value e =
           real_add (value eu) (real_mul (value ev) (sqrt (value r)))
           ==> (?w.
                    (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = w) /\
                    real_add (real_pow w 3)
                    (real_add (real_mul a (real_pow w 2))
                    (real_add (real_mul b w) c)) =
                    (real_of_num 0)))
          ==> (?e'.
                   wellformed e' /\
                   radicals e' PSUBSET radicals e /\
                   real_add (real_pow (value e') 3)
                   (real_add (real_mul a (real_pow (value e') 2))
                   (real_add (real_mul b (value e')) c)) =
                   (real_of_num 0)) [76]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),8,7,6,5,4,3,10,17,16,15,14,13,69,75;
          (!a b c z u v s.
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = a) /\
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = b) /\
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = c) /\
               real_add (real_pow z 3)
               (real_add (real_mul a (real_pow z 2))
               (real_add (real_mul b z) c)) =
               (real_of_num 0) /\
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = u) /\
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = v) /\
               (?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = s) /\
               real_le (real_of_num 0) s /\
               z = real_add u (real_mul v (sqrt s))
               ==> (?w.
                        (?ex.
                             wellformed ex /\
                             radicals ex SUBSET radicals e DELETE r /\
                             value ex = w) /\
                        real_add (real_pow w 3)
                        (real_add (real_mul a (real_pow w 2))
                        (real_add (real_mul b w) c)) =
                        (real_of_num 0)))
          ==> (?e'.
                   wellformed e' /\
                   radicals e' PSUBSET radicals e /\
                   real_add (real_pow (value e') 3)
                   (real_add (real_mul a (real_pow (value e') 2))
                   (real_add (real_mul b (value e')) c)) =
                   (real_of_num 0)) [77] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "a:real";
        parse_term "b:real";
        parse_term "c:real";
        parse_term "value e";
        parse_term "value eu";
        parse_term "value ev";
        parse_term "value r"]))),8,7,6,5,4,3,10,17,16,15,14,13,76;
          ((!n.
                ?ex.
                    wellformed ex /\
                    radicals ex SUBSET radicals e DELETE r /\
                    value ex = (real_of_num n)) /\
           (!x.
                (?ex.
                     wellformed ex /\
                     radicals ex SUBSET radicals e DELETE r /\
                     value ex = x)
                ==> (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = real_neg x)) /\
           (!x.
                (?ex.
                     wellformed ex /\
                     radicals ex SUBSET radicals e DELETE r /\
                     value ex = x) /\
                ~(x = (real_of_num 0))
                ==> (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = real_inv x)) /\
           (!x y.
                (?ex.
                     wellformed ex /\
                     radicals ex SUBSET radicals e DELETE r /\
                     value ex = x) /\
                (?ex.
                     wellformed ex /\
                     radicals ex SUBSET radicals e DELETE r /\
                     value ex = y)
                ==> (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = real_add x y)) /\
           (!x y.
                (?ex.
                     wellformed ex /\
                     radicals ex SUBSET radicals e DELETE r /\
                     value ex = x) /\
                (?ex.
                     wellformed ex /\
                     radicals ex SUBSET radicals e DELETE r /\
                     value ex = y)
                ==> (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = real_mul x y))
           ==> (!a b c z u v s.
                    (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = a) /\
                    (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = b) /\
                    (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = c) /\
                    real_add (real_pow z 3)
                    (real_add (real_mul a (real_pow z 2))
                    (real_add (real_mul b z) c)) =
                    (real_of_num 0) /\
                    (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = u) /\
                    (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = v) /\
                    (?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = s) /\
                    real_le (real_of_num 0) s /\
                    z = real_add u (real_mul v (sqrt s))
                    ==> (?w.
                             (?ex.
                                  wellformed ex /\
                                  radicals ex SUBSET
                                  radicals e DELETE r /\
                                  value ex = w) /\
                             real_add (real_pow w 3)
                             (real_add (real_mul a (real_pow w 2))
                             (real_add (real_mul b w) c)) =
                             (real_of_num 0))))
          ==> (?e'.
                   wellformed e' /\
                   radicals e' PSUBSET radicals e /\
                   real_add (real_pow (value e') 3)
                   (real_add (real_mul a (real_pow (value e') 2))
                   (real_add (real_mul b (value e')) c)) =
                   (real_of_num 0)) [78]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),8,7,6,5,4,3,10,17,16,15,14,13,52,77;
          ((!n.
                (\x.
                     ?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = x)
                (real_of_num n)) /\
           (!x.
                (\x.
                     ?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = x)
                x
                ==> (\x.
                         ?ex.
                             wellformed ex /\
                             radicals ex SUBSET radicals e DELETE r /\
                             value ex = x)
                    (real_neg x)) /\
           (!x.
                (\x.
                     ?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = x)
                x /\
                ~(x = (real_of_num 0))
                ==> (\x.
                         ?ex.
                             wellformed ex /\
                             radicals ex SUBSET radicals e DELETE r /\
                             value ex = x)
                    (real_inv x)) /\
           (!x y.
                (\x.
                     ?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = x)
                x /\
                (\x.
                     ?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = x)
                y
                ==> (\x.
                         ?ex.
                             wellformed ex /\
                             radicals ex SUBSET radicals e DELETE r /\
                             value ex = x)
                    (real_add x y)) /\
           (!x y.
                (\x.
                     ?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = x)
                x /\
                (\x.
                     ?ex.
                         wellformed ex /\
                         radicals ex SUBSET radicals e DELETE r /\
                         value ex = x)
                y
                ==> (\x.
                         ?ex.
                             wellformed ex /\
                             radicals ex SUBSET radicals e DELETE r /\
                             value ex = x)
                    (real_mul x y))
           ==> (!a b c z u v s.
                    (\x.
                         ?ex.
                             wellformed ex /\
                             radicals ex SUBSET radicals e DELETE r /\
                             value ex = x)
                    a /\
                    (\x.
                         ?ex.
                             wellformed ex /\
                             radicals ex SUBSET radicals e DELETE r /\
                             value ex = x)
                    b /\
                    (\x.
                         ?ex.
                             wellformed ex /\
                             radicals ex SUBSET radicals e DELETE r /\
                             value ex = x)
                    c /\
                    real_add (real_pow z 3)
                    (real_add (real_mul a (real_pow z 2))
                    (real_add (real_mul b z) c)) =
                    (real_of_num 0) /\
                    (\x.
                         ?ex.
                             wellformed ex /\
                             radicals ex SUBSET radicals e DELETE r /\
                             value ex = x)
                    u /\
                    (\x.
                         ?ex.
                             wellformed ex /\
                             radicals ex SUBSET radicals e DELETE r /\
                             value ex = x)
                    v /\
                    (\x.
                         ?ex.
                             wellformed ex /\
                             radicals ex SUBSET radicals e DELETE r /\
                             value ex = x)
                    s /\
                    real_le (real_of_num 0) s /\
                    z = real_add u (real_mul v (sqrt s))
                    ==> (?w.
                             (\x.
                                  ?ex.
                                      wellformed ex /\
                                      radicals ex SUBSET
                                      radicals e DELETE r /\
                                      value ex = x)
                             w /\
                             real_add (real_pow w 3)
                             (real_add (real_mul a (real_pow w 2))
                             (real_add (real_mul b w) c)) =
                             (real_of_num 0))))
          ==> (?e'.
                   wellformed e' /\
                   radicals e' PSUBSET radicals e /\
                   real_add (real_pow (value e') 3)
                   (real_add (real_mul a (real_pow (value e') 2))
                   (real_add (real_mul b (value e')) c)) =
                   (real_of_num 0)) [79]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),8,7,6,5,4,3,10,17,16,15,14,13,78;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPEC
     (parse_term
        "\\x. ?ex. wellformed ex /\\\n                        radicals ex SUBSET (radicals(e) DELETE r) /\\\n                        value ex = x")
     STEP_LEMMA_SQRT)),8,7,6,5,4,3,10,17,16,15,14,13,79;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,12;
      !a' b'.
          wellformed (Addition a' (Multiplication b' (Sqrt r))) /\
          value e = value (Addition a' (Multiplication b' (Sqrt r))) /\
          radicals a' SUBSET radicals e DELETE r /\
          radicals b' SUBSET radicals e DELETE r /\
          radicals r SUBSET radicals e DELETE r
          ==> (?e'.
                   wellformed e' /\
                   radicals e' PSUBSET radicals e /\
                   real_add (real_pow (value e') 3)
                   (real_add (real_mul a (real_pow (value e') 2))
                   (real_add (real_mul b (value e')) c)) =
                   (real_of_num 0)) [80]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "eu:expression"; parse_term "ev:expression"]),8,7,6,5,4,3,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),8,7,6,5,4,3,10,80;
    (?r.
    r IN radicals e /\
    (?a b.
    wellformed (Addition a (Multiplication b (Sqrt r))) /\
    value e = value (Addition a (Multiplication b (Sqrt r))) /\
    radicals a SUBSET radicals e DELETE r /\
    radicals b SUBSET radicals e DELETE r /\
    radicals r SUBSET radicals e DELETE r))
    ==> (?e'.
    wellformed e' /\
    radicals e' PSUBSET radicals e /\
    real_add (real_pow (value e') 3)
    (real_add (real_mul a (real_pow (value e') 2))
    (real_add (real_mul b (value e')) c)) =
    (real_of_num 0)) [81] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:expression")
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),8,7,6,5,4,3,9;
    (wellformed e /\ ~(radicals e = {})
    ==> (?r.
    r IN radicals e /\
    (?a b.
         wellformed (Addition a (Multiplication b (Sqrt r))) /\
         value e = value (Addition a (Multiplication b (Sqrt r))) /\
         radicals a SUBSET radicals e DELETE r /\
         radicals b SUBSET radicals e DELETE r /\
         radicals r SUBSET radicals e DELETE r)))
    ==> (?e'.
    wellformed e' /\
    radicals e' PSUBSET radicals e /\
    real_add (real_pow (value e') 3)
    (real_add (real_mul a (real_pow (value e') 2))
    (real_add (real_mul b (value e')) c)) =
    (real_of_num 0)) [82]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,81;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "e:expression") RADICAL_CANONICAL)),8,7,6,5,4,3,82;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the main result.                                                    *)
(* ------------------------------------------------------------------------- *)

let CUBIC_ROOT_RADICAL_INDUCT = Miz3_inline.prove
 (`!a b c. rational a /\ rational b /\ rational c
           ==> !n e. wellformed e /\ CARD (radicals e) = n /\
                     (value e) pow 3 + a * (value e) pow 2 +
                                b * (value e) + c = &0
                 ==> ?x. rational x /\
                         x pow 3 + a * x pow 2 + b * x + c = &0`,
  ("@binding:100/constructible.ml:468:4:CUBIC_ROOT_RADICAL_INDUCT:0", {miz|!a b c. (rational a /\ rational b /\ rational c
==> (forall n e.
         wellformed e /\
         CARD (radicals e) = n /\
         value e pow 3 + a * value e pow 2 + b * value e + c = &0
         ==> (exists x.
                  rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0)))
proof
  let a b c be real;
  assume rational a /\ rational b /\ rational c [hyp];
  rational a [part] by MESON_TAC, hyp;
  rational b [part2] by MESON_TAC, hyp;
  rational c [part3] by MESON_TAC, hyp;
  forall n.
      (forall m.
           m < n
           ==> (forall e.
                    wellformed e /\
                    CARD (radicals e) = m /\
                    value e pow 3 + a * value e pow 2 + b * value e + c =
                    &0
                    ==> (exists x.
                             rational x /\
                             x pow 3 + a * x pow 2 + b * x + c = &0)))
      ==> (forall e.
               wellformed e /\
               CARD (radicals e) = n /\
               value e pow 3 + a * value e pow 2 + b * value e + c = &0
               ==> (exists x.
                        rational x /\
                        x pow 3 + a * x pow 2 + b * x + c = &0)) [sufficient]
  proof
    let n be num;
    assume forall m.
        m < n
        ==> (forall e.
                 wellformed e /\
                 CARD (radicals e) = m /\
                 value e pow 3 + a * value e pow 2 + b * value e + c = &0
                 ==> (exists x.
                          rational x /\
                          x pow 3 + a * x pow 2 + b * x + c = &0)) [hyp2];
    let e be expression;
    assume wellformed e /\
    CARD (radicals e) = n /\
    value e pow 3 + a * value e pow 2 + b * value e + c = &0 [hyp3];
    wellformed e [part4] by MESON_TAC, hyp3;
    CARD (radicals e) = n [part5] by MESON_TAC, hyp3;
    value e pow 3 + a * value e pow 2 + b * value e + c = &0 [part6] by MESON_TAC, hyp3;
    cases;
    suppose radicals e = {} [case_hyp];
    qed by ASM_MESON_TAC [RADICALS_EMPTY_RATIONAL], part, part2, part3, hyp2, part4, part5, part6, case_hyp;
    suppose ~(radicals e = {}) [case_hyp2];
      now [sufficient6]
        let e' be expression;
        assume wellformed e' [hyp4];
        assume radicals e' PSUBSET radicals e [hyp5];
        assume value e' pow 3 + a * value e' pow 2 + b * value e' + c = &0 [hyp6];
        thus exists x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0
        proof
          CARD (radicals e') < n
          ==> (forall e.
                   wellformed e /\
                   CARD (radicals e) = CARD (radicals e') /\
                   value e pow 3 + a * value e pow 2 + b * value e + c = &0
                   ==> (exists x.
                            rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0)) [fact] by SPEC `CARD(radicals e')`, hyp2;
          CARD (radicals e') < n [first]
          proof
            radicals e' PSUBSET radicals e /\ FINITE (radicals e) [sufficient9] by ASM_REWRITE_TAC [FINITE_RADICALS], part, part2, part3, part4, part5, part6, case_hyp2, hyp4, hyp5, hyp6;
            CARD (radicals e') < CARD (radicals e) [sufficient8] by MATCH_MP_TAC CARD_PSUBSET, sufficient9;
          qed by REWRITE_TAC [SYM (ASSUME `CARD(radicals e) = n`)], sufficient8;
          (forall e.
               wellformed e /\
               CARD (radicals e) = CARD (radicals e') /\
               value e pow 3 + a * value e pow 2 + b * value e + c = &0
               ==> (exists x.
                        rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0))
          ==> (exists x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0) [second]
          proof
            exists e.
                wellformed e /\
                CARD (radicals e) = CARD (radicals e') /\
                value e pow 3 + a * value e pow 2 + b * value e + c = &0 [sufficient10]
            proof
              take e';
            qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, case_hyp2, hyp4, hyp5, hyp6;
          qed by DISCH_THEN MATCH_MP_TAC, part, part2, part3, part4, part5, part6, case_hyp2, hyp4, hyp5, hyp6, sufficient10;
          (CARD (radicals e') < n
           ==> (forall e.
                    wellformed e /\
                    CARD (radicals e) = CARD (radicals e') /\
                    value e pow 3 + a * value e pow 2 + b * value e + c = &0
                    ==> (exists x.
                             rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0)))
          ==> (exists x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0) [sufficient7] by ANTS_TAC, part, part2, part3, part4, part5, part6, case_hyp2, hyp4, hyp5, hyp6, first, second;
        qed by MATCH_MP_TAC, sufficient7, fact;
      end;
      (exists e'.
           wellformed e' /\
           radicals e' PSUBSET radicals e /\
           value e' pow 3 + a * value e' pow 2 + b * value e' + c = &0)
      ==> (exists x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0) [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `e':expression` STRIP_ASSUME_TAC), part, part2, part3, hyp2, part4, part5, part6, case_hyp2, sufficient6;
      (wellformed e /\
       ~(radicals e = {}) /\
       value e pow 3 + a * value e pow 2 + b * value e + c = &0
       ==> (exists e'.
                wellformed e' /\
                radicals e' PSUBSET radicals e /\
                value e' pow 3 + a * value e' pow 2 + b * value e' + c = &0))
      ==> (exists x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0) [sufficient4] by ASM_REWRITE_TAC [], part, part2, part3, hyp2, part4, part5, part6, case_hyp2, sufficient5;
      (forall e.
           wellformed e /\
           ~(radicals e = {}) /\
           value e pow 3 + a * value e pow 2 + b * value e + c = &0
           ==> (exists e'.
                    wellformed e' /\
                    radicals e' PSUBSET radicals e /\
                    value e' pow 3 + a * value e' pow 2 + b * value e' + c =
                    &0))
      ==> (exists x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0) [sufficient3] by DISCH_THEN ((o) MP_TAC (SPEC `e:expression`)), part, part2, part3, hyp2, part4, part5, part6, case_hyp2, sufficient4;
      (rational a /\ rational b /\ rational c
       ==> (forall e.
                wellformed e /\
                ~(radicals e = {}) /\
                value e pow 3 + a * value e pow 2 + b * value e + c = &0
                ==> (exists e'.
                         wellformed e' /\
                         radicals e' PSUBSET radicals e /\
                         value e' pow 3 +
                         a * value e' pow 2 +
                         b * value e' +
                         c =
                         &0)))
      ==> (exists x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0) [sufficient2] by ASM_REWRITE_TAC [], part, part2, part3, hyp2, part4, part5, part6, case_hyp2, sufficient3;
    qed by MP_TAC
      (SPECL [`a:real`; `b:real`; `c:real`]
         CUBIC_ROOT_STEP), part, part2, part3, hyp2, part4, part5, part6, case_hyp2, sufficient2;
  end;
qed by MATCH_MP_TAC num_WF, sufficient;
|miz}));;

let CUBIC_ROOT_RATIONAL = Miz3_inline.prove
 (`!a b c. rational a /\ rational b /\ rational c /\
           (?x. radical x /\ x pow 3 + a * x pow 2 + b * x + c = &0)
           ==> (?x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0)`,
  ("@binding:100/constructible.ml:489:4:CUBIC_ROOT_RATIONAL:0", {miz|!a b c. (rational a /\
rational b /\
rational c /\
(exists x. radical x /\ x pow 3 + a * x pow 2 + b * x + c = &0)
==> (exists x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0))
proof
  now [sufficient2]
    let x a b c be real;
    let e be expression;
    assume rational a [hyp];
    assume rational b [hyp2];
    assume rational c [hyp3];
    assume wellformed e [hyp4];
    assume x = value e [hyp5];
    assume x pow 3 + a * x pow 2 + b * x + c = &0 [hyp6];
    thus exists x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0
    proof
      exists n e.
          wellformed e /\
          CARD (radicals e) = n /\
          value e pow 3 + a * value e pow 2 + b * value e + c = &0 [sufficient5] by (MAP_EVERY EXISTS_TAC
        [`CARD(radicals e)`; `e:expression`] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
      (forall n e.
           wellformed e /\
           CARD (radicals e) = n /\
           value e pow 3 + a * value e pow 2 + b * value e + c = &0
           ==> (exists x.
                    rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0))
      ==> (exists x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0) [sufficient4] by DISCH_THEN MATCH_MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient5;
      (rational a /\ rational b /\ rational c
       ==> (forall n e.
                wellformed e /\
                CARD (radicals e) = n /\
                value e pow 3 + a * value e pow 2 + b * value e + c = &0
                ==> (exists x.
                         rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0)))
      ==> (exists x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0) [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient4;
    qed by MP_TAC
      (SPECL [`a:real`; `b:real`; `c:real`]
         CUBIC_ROOT_RADICAL_INDUCT), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient3;
  end;
  forall a b c.
      rational a /\
      rational b /\
      rational c /\
      (exists x.
           (exists e. wellformed e /\ x = value e) /\
           x pow 3 + a * x pow 2 + b * x + c = &0)
      ==> (exists x.
               rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [RADICAL_EXPRESSION], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now go further to an *integer*, since the polynomial is monic.            *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

let RATIONAL_LOWEST_LEMMA = Miz3_inline.prove
 (`!p q. ~(q = 0) ==> ?p' q'. ~(q' = 0) /\ coprime(p',q') /\ p * q' = p' * q`,
  ("@binding:100/constructible.ml:505:4:RATIONAL_LOWEST_LEMMA:0", {miz|!p q.
    ~(q = 0)
    ==> (?p' q'. ~(q' = 0) /\ num_coprime (p',q') /\ p * q' = p' * q) [1]
proof
  !q.
      (!m.
           m < q
           ==> (!p.
                    ~(m = 0)
                    ==> (?p' q'.
                             ~(q' = 0) /\
                             num_coprime (p',q') /\
                             p * q' = p' * m)))
      ==> (!p.
               ~(q = 0)
               ==> (?p' q'.
                        ~(q' = 0) /\
                        num_coprime (p',q') /\
                        p * q' = p' * q)) [2]
  proof
    let q be num;
    (!m.
    m < q
    ==> (!p.
        ~(m = 0)
        ==> (?p' q'.
                 ~(q' = 0) /\ num_coprime (p',q') /\ p * q' = p' * m)))
    ==> (!p.
    ~(q = 0)
    ==> (?p' q'. ~(q' = 0) /\ num_coprime (p',q') /\ p * q' = p' * q)) [3]
    proof
      assume !m.
                 m < q
                 ==> (!p.
                          ~(m = 0)
                          ==> (?p' q'.
                                   ~(q' = 0) /\
                                   num_coprime (p',q') /\
                                   p * q' = p' * m)) [4];
      !p.
          ~(q = 0)
          ==> (?p' q'.
                   ~(q' = 0) /\ num_coprime (p',q') /\ p * q' = p' * q) [5]
      proof
        let p be num;
        ~(q = 0)
        ==> (?p' q'.
                 ~(q' = 0) /\ num_coprime (p',q') /\ p * q' = p' * q) [6]
        proof
          assume ~(q = 0) [7];
          num_coprime (p,q)
          ==> (?p' q'.
                   ~(q' = 0) /\ num_coprime (p',q') /\ p * q' = p' * q) [8]
          proof
            assume num_coprime (p,q) [9];
          qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,7,9;
          ~num_coprime (p,q)
          ==> (?p' q'.
                   ~(q' = 0) /\ num_coprime (p',q') /\ p * q' = p' * q) [10]
          proof
            assume ~num_coprime (p,q) [11];
            !d.
                num_divides d p /\ num_divides d q /\ ~(d = 1)
                ==> (?p' q'.
                         ~(q' = 0) /\
                         num_coprime (p',q') /\
                         p * q' = p' * q) [12]
            proof
              let d be num;
              d = 0
              ==> num_divides d p /\ num_divides d q /\ ~(d = 1)
              ==> (?p' q'.
                       ~(q' = 0) /\
                       num_coprime (p',q') /\
                       p * q' = p' * q) [13]
              proof
                assume d = 0 [14];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [DIVIDES_ZERO]),4,7,14;
              ~(d = 0)
              ==> num_divides d p /\ num_divides d q /\ ~(d = 1)
              ==> (?p' q'.
                       ~(q' = 0) /\
                       num_coprime (p',q') /\
                       p * q' = p' * q) [15]
              proof
                assume ~(d = 0) [16];
                !p' q'.
                    ~(d = 1)
                    ==> ~(d = 0)
                    ==> ~(d * q' = 0)
                    ==> (!m.
                             m < d * q'
                             ==> (!p.
                                      ~(m = 0)
                                      ==> (?p' q'.
                                               ~(q' = 0) /\
                                               num_coprime (p',q') /\
                                               p * q' = p' * m)))
                    ==> (?p'' q''.
                             ~(q'' = 0) /\
                             num_coprime (p'',q'') /\
                             (d * p') * q'' = p'' * d * q') [17]
                proof
                  let p' q' be num;
                  assume ~(d = 1) [18];
                  assume ~(d = 0) [19];
                  assume ~(d * q' = 0) [20];
                  assume !m.
                             m < d * q'
                             ==> (!p.
                                      ~(m = 0)
                                      ==> (?p' q'.
                                               ~(q' = 0) /\
                                               num_coprime (p',q') /\
                                               p * q' = p' * m)) [21];
                  ~(d = 1)
                  ==> ~(d = 0)
                  ==> ~(d = 0) /\ ~(q' = 0)
                  ==> (q' < d * q'
                       ==> (!p.
                                ~(q' = 0)
                                ==> (?p' q''.
                                         ~(q'' = 0) /\
                                         num_coprime (p',q'') /\
                                         p * q'' = p' * q')))
                  ==> (?p'' q''.
                           ~(q'' = 0) /\
                           num_coprime (p'',q'') /\
                           (d * p') * q'' = p'' * d * q') [22]
                  proof
                    assume ~(d = 1) [23];
                    assume ~(d = 0) [24];
                    assume ~(d = 0) /\ ~(q' = 0) [25];
                    !q'' p''.
                        ~(q'' = 0) /\
                        num_coprime (p'',q'') /\
                        p' * q'' = p'' * q'
                        ==> ~(q'' = 0) /\
                            num_coprime (p'',q'') /\
                            (d * p') * q'' = p'' * d * q' [26]
                    proof
                      let q'' p'' be num;
                      ~(q'' = 0) /\
                      num_coprime (p'',q'') /\
                      p' * q'' = p'' * q'
                      ==> (d * p') * q'' = p'' * d * q' [27]
                        by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC NUM_RING),25,24,23;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC []),25,24,23,27;
                    (?p'' q''.
                         ~(q'' = 0) /\
                         num_coprime (p'',q'') /\
                         p' * q'' = p'' * q')
                    ==> (?p'' q''.
                             ~(q'' = 0) /\
                             num_coprime (p'',q'') /\
                             (d * p') * q'' = p'' * d * q') [28]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC)),25,24,23,26;
                    (!p.
                         ?p' q''.
                             ~(q'' = 0) /\
                             num_coprime (p',q'') /\
                             p * q'' = p' * q')
                    ==> (?p'' q''.
                             ~(q'' = 0) /\
                             num_coprime (p'',q'') /\
                             (d * p') * q'' = p'' * d * q') [29]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p':num")))),25,24,23,28;
                    (1 < d
                     ==> (!p.
                              ?p' q''.
                                  ~(q'' = 0) /\
                                  num_coprime (p',q'') /\
                                  p * q'' = p' * q'))
                    ==> (?p'' q''.
                             ~(q'' = 0) /\
                             num_coprime (p'',q'') /\
                             (d * p') * q'' = p'' * d * q') [30]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(d = 0) /\\ ~(d = 1) ==> 1 < d")]),25,24,23,29;
                    (1 * q' < d * q'
                     ==> (!p.
                              ~(q' = 0)
                              ==> (?p' q''.
                                       ~(q'' = 0) /\
                                       num_coprime (p',q'') /\
                                       p * q'' = p' * q')))
                    ==> (?p'' q''.
                             ~(q'' = 0) /\
                             num_coprime (p'',q'') /\
                             (d * p') * q'' = p'' * d * q') [31]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LT_MULT_RCANCEL]),25,24,23,30;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC (funpow 2 LAND_CONV)
  [ARITH_RULE (parse_term "a < b <=> 1 * a < b")]),25,24,23,31;
                  (q' < d * q'
                   ==> (!p.
                            ~(q' = 0)
                            ==> (?p' q''.
                                     ~(q'' = 0) /\
                                     num_coprime (p',q'') /\
                                     p * q'' = p' * q')))
                  ==> (?p'' q''.
                           ~(q'' = 0) /\
                           num_coprime (p'',q'') /\
                           (d * p') * q'' = p'' * d * q') [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0; DE_MORGAN_THM])),20,19,18,22;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "q':num")))),21,20,19,18,32;
                (?x. p = d * x) /\ (?x. q = d * x) /\ ~(d = 1)
                ==> (?p' q'.
                         ~(q' = 0) /\
                         num_coprime (p',q') /\
                         p * q' = p' * q) [33] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "p':num") SUBST_ALL_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "q':num") SUBST_ALL_TAC)
        ASSUME_TAC))),4,7,16,17;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [divides]),4,7,16,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "d = 0")),4,7,13,15;
            (?d. num_divides d p /\ num_divides d q /\ ~(d = 1))
            ==> (?p' q'.
                     ~(q' = 0) /\
                     num_coprime (p',q') /\
                     p * q' = p' * q) [34]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") MP_TAC)),4,7,12;
            ~(!d. num_divides d p /\ num_divides d q ==> d = 1)
            ==> (?p' q'.
                     ~(q' = 0) /\
                     num_coprime (p',q') /\
                     p * q' = p' * q) [35]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; GSYM CONJ_ASSOC]),4,7,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [coprime]))),4,7,11,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "coprime(p,q)")),4,7,8,10;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "p:num")),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !q p.
      ~(q = 0)
      ==> (?p' q'. ~(q' = 0) /\ num_coprime (p',q') /\ p * q' = p' * q) [36]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),36;
|miz}));;

prioritize_real();;

let RATIONAL_LOWEST = Miz3_inline.prove
 (`!x. rational x <=> ?p q. ~(q = 0) /\ coprime(p,q) /\ abs(x) = &p / &q`,
  ("@binding:100/constructible.ml:528:4:RATIONAL_LOWEST:0", {miz|!x. (rational x <=>
(exists p q. ~(q = 0) /\ coprime (p,q) /\ abs x = &p / &q))
proof
  let x be real;
  (exists p q. ~(q = 0) /\ abs x = &p / &q)
  ==> (exists p q. ~(q = 0) /\ coprime (p,q) /\ abs x = &p / &q) [forward]
  proof
    now [sufficient2]
      let p q be num;
      assume ~(q = 0) [hyp];
      assume abs x = &p / &q [hyp2];
      thus exists p q. ~(q = 0) /\ coprime (p,q) /\ abs x = &p / &q
      proof
        now [sufficient5]
          let p' q' be num;
          thus ~(q' = 0) /\ coprime (p',q') /\ p * q' = p' * q
          ==> ~(q' = 0) /\ coprime (p',q') /\ &p / &q = &p' / &q'
          proof
            ~(&q = &0)
            ==> ~(&q' = &0) /\ coprime (p',q') /\ &(p * q') = &(p' * q)
            ==> &p / &q = &p' / &q' [sufficient7] by (REWRITE_TAC [GSYM REAL_OF_NUM_MUL] THEN CONV_TAC REAL_FIELD), hyp2;
            ~(q = 0)
            ==> ~(q' = 0) /\ coprime (p',q') /\ p * q' = p' * q
            ==> ~(q' = 0) /\ coprime (p',q') /\ &p / &q = &p' / &q' [sufficient6] by SIMP_TAC [GSYM REAL_OF_NUM_EQ], hyp2, sufficient7;
          qed by MATCH_MP_TAC, sufficient6, hyp;
        end;
        (exists p' q'. ~(q' = 0) /\ coprime (p',q') /\ p * q' = p' * q)
        ==> (exists p' q'. ~(q' = 0) /\ coprime (p',q') /\ &p / &q = &p' / &q') [sufficient4] by REPEAT (then_ (MATCH_MP_TAC MONO_EXISTS) GEN_TAC), hyp, hyp2, sufficient5;
        (~(q = 0)
         ==> (exists p' q'. ~(q' = 0) /\ coprime (p',q') /\ p * q' = p' * q))
        ==> (exists p q. ~(q = 0) /\ coprime (p,q) /\ abs x = &p / &q) [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
      qed by MP_TAC (SPECL [`p:num`; `q:num`] RATIONAL_LOWEST_LEMMA), hyp, hyp2, sufficient3;
    end;
  qed by STRIP_TAC, sufficient2;
  (exists p q. ~(q = 0) /\ coprime (p,q) /\ abs x = &p / &q)
  ==> (exists p q. ~(q = 0) /\ abs x = &p / &q) [backward] by MESON_TAC [];
  (exists p q. ~(q = 0) /\ abs x = &p / &q) <=>
  (exists p q. ~(q = 0) /\ coprime (p,q) /\ abs x = &p / &q) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [RATIONAL_ALT], sufficient;
|miz}));;

let RATIONAL_ROOT_INTEGER = Miz3_inline.prove
 (`!a b c x. integer a /\ integer b /\ integer c /\ rational x /\
             x pow 3 + a * x pow 2 + b * x + c = &0
             ==> integer x`,
  ("@binding:100/constructible.ml:537:4:RATIONAL_ROOT_INTEGER:0", {miz|!a b c x. (integer a /\
integer b /\
integer c /\
rational x /\
x pow 3 + a * x pow 2 + b * x + c = &0
==> integer x)
proof
  now [sufficient2]
    let p q be num;
    let c b a x be real;
    assume integer a [hyp];
    assume integer b [hyp2];
    assume integer c [hyp3];
    assume ~(&q = &0) [hyp4];
    assume coprime (p,q) [hyp5];
    assume abs x = &p / &q [hyp6];
    assume x pow 3 + a * x pow 2 + b * x + c = &0 [hyp7];
    thus integer x
    proof
      x = &p / &q \/ x = --(&p / &q) [fact] by MATCH_MP (REAL_ARITH `abs x = a ==> x = a \/ x = --a`), hyp6;
      now [first]
        assume (&p / &q) pow 3 + a * (&p / &q) pow 2 + b * &p / &q + c = &0 [hyp8];
        thus integer (&p / &q)
        proof
          (exists n. abs (--(a * &p pow 2 + b * &p * &q + c * &q pow 2)) = &n)
          ==> &p pow 3 = &q * --(a * &p pow 2 + b * &p * &q + c * &q pow 2)
          ==> (exists n. abs (&p / &q) = &n) [sufficient7]
          proof
            assume exists n. abs (--(a * &p pow 2 + b * &p * &q + c * &q pow 2)) = &n [given];
            consider i such that abs (--(a * &p pow 2 + b * &p * &q + c * &q pow 2)) = &i [given_fact] by MESON_TAC, given;
            (q divides q /\ q divides p EXP 3 ==> q = 1)
            ==> p EXP 3 = q * i
            ==> (exists n. abs (&p / &q) = &n) [sufficient15]
            proof
              cases;
              suppose q = 1 [case_hyp];
              qed by ASM_SIMP_TAC [REAL_DIV_1; REAL_ABS_NUM; REAL_OF_NUM_EQ; GSYM EXISTS_REFL], hyp, hyp2, hyp3, hyp4, hyp5, given_fact, case_hyp;
              suppose ~(q = 1) [case_hyp2];
              qed by (ASM_SIMP_TAC [REAL_DIV_1; REAL_ABS_NUM; REAL_OF_NUM_EQ; GSYM EXISTS_REFL] THEN MESON_TAC [divides; DIVIDES_REFL]), hyp, hyp2, hyp3, hyp4, hyp5, given_fact, case_hyp2;
            end;
            (forall d. d divides q /\ d divides p EXP 3 ==> d = 1)
            ==> p EXP 3 = q * i
            ==> (exists n. abs (&p / &q) = &n) [sufficient14] by DISCH_THEN ((o) MP_TAC (SPEC `q:num`)), hyp, hyp2, hyp3, hyp4, hyp5, given_fact, sufficient15;
            coprime (q,p EXP 3)
            ==> p EXP 3 = q * i
            ==> (exists n. abs (&p / &q) = &n) [sufficient13] by REWRITE_TAC [coprime], sufficient14;
            coprime (q,p) ==> p EXP 3 = q * i ==> (exists n. abs (&p / &q) = &n) [sufficient12] by DISCH_THEN ((o) ((o) MP_TAC (SPEC `3`)) (MATCH_MP COPRIME_EXP)), hyp, hyp2, hyp3, hyp4, hyp5, given_fact, sufficient13;
            p EXP 3 = q * i ==> (exists n. abs (&p / &q) = &n) [sufficient11] by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [COPRIME_SYM])), hyp, hyp2, hyp3, hyp4, hyp5, given_fact, sufficient12;
            &p pow 3 = &(q * i) ==> (exists n. abs (&p / &q) = &n) [sufficient10] by REWRITE_TAC [REAL_OF_NUM_POW; REAL_OF_NUM_EQ], sufficient11;
            abs (&p pow 3) = abs (&q) * &i ==> (exists n. abs (&p / &q) = &n) [sufficient9] by REWRITE_TAC [REAL_ABS_POW; REAL_ABS_NUM; REAL_OF_NUM_MUL], sufficient10;
            abs (&p pow 3) =
            abs (&q * --(a * &p pow 2 + b * &p * &q + c * &q pow 2))
            ==> (exists n. abs (&p / &q) = &n) [sufficient8] by ASM_REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_NEG], hyp, hyp2, hyp3, hyp4, hyp5, given_fact, sufficient9;
          qed by DISCH_THEN ((o) MP_TAC (AP_TERM `abs`)), hyp, hyp2, hyp3, hyp4, hyp5, given_fact, sufficient8;
          integer (--(a * &p pow 2 + b * &p * &q + c * &q pow 2))
          ==> &p pow 3 = &q * --(a * &p pow 2 + b * &p * &q + c * &q pow 2)
          ==> integer (&p / &q) [sufficient6] by REWRITE_TAC [integer], sufficient7;
          &p pow 3 = &q * --(a * &p pow 2 + b * &p * &q + c * &q pow 2)
          ==> integer (&p / &q) [sufficient5] by W
            (fun (asl, w) ->
               thenl_
                 (SUBGOAL_THEN
                    (mk_comb (`integer`, (rand (rand (lhand w))))) MP_TAC)
                 [then_
                    (REPEAT
                       (then_ (MAP_FIRST MATCH_MP_TAC (tl (CONJUNCTS INTEGER_CLOSED)))
                          (REPEAT CONJ_TAC))) (ASM_REWRITE_TAC [INTEGER_CLOSED]);
                 ALL_TAC]), hyp, hyp2, hyp3, hyp4, hyp5, sufficient6;
          (&p / &q) pow 3 + a * (&p / &q) pow 2 + b * &p / &q + c = &0
          ==> integer (&p / &q) [sufficient4] by ASM_SIMP_TAC
            [REAL_FIELD
               `~(q = &0)
               ==> ((p / q) pow 3 + a * (p / q) pow 2 + b * (p / q) + c = &0 <=>
                    (p pow 3 = q * --(a * p pow 2 + b * p * q + c * q pow 2))) /\
                   ((--(p / q)) pow 3 + a * (--(p / q)) pow 2 +
                     b * (--(p / q)) + c = &0 <=>
                    p pow 3 = q * (a * p pow 2 - b * p * q + c * q pow 2))`], hyp, hyp2, hyp3, hyp4, hyp5, sufficient5;
        qed by MATCH_MP_TAC, sufficient4, hyp8;
      end;
      now [second]
        assume --(&p / &q) pow 3 + a * --(&p / &q) pow 2 + b * --(&p / &q) + c = &0 [hyp9];
        thus integer (--(&p / &q))
        proof
          (exists n. abs (a * &p pow 2 - b * &p * &q + c * &q pow 2) = &n)
          ==> &p pow 3 = &q * (a * &p pow 2 - b * &p * &q + c * &q pow 2)
          ==> (exists n. abs (--(&p / &q)) = &n) [sufficient19]
          proof
            assume exists n. abs (a * &p pow 2 - b * &p * &q + c * &q pow 2) = &n [given2];
            consider i such that abs (a * &p pow 2 - b * &p * &q + c * &q pow 2) = &i [given_fact2] by MESON_TAC, given2;
            (q divides q /\ q divides p EXP 3 ==> q = 1)
            ==> p EXP 3 = q * i
            ==> (exists n. abs (&p / &q) = &n) [sufficient27]
            proof
              cases;
              suppose q = 1 [case_hyp3];
              qed by ASM_SIMP_TAC [REAL_DIV_1; REAL_ABS_NUM; REAL_OF_NUM_EQ; GSYM EXISTS_REFL], hyp, hyp2, hyp3, hyp4, hyp5, given_fact2, case_hyp3;
              suppose ~(q = 1) [case_hyp4];
              qed by (ASM_SIMP_TAC [REAL_DIV_1; REAL_ABS_NUM; REAL_OF_NUM_EQ; GSYM EXISTS_REFL] THEN MESON_TAC [divides; DIVIDES_REFL]), hyp, hyp2, hyp3, hyp4, hyp5, given_fact2, case_hyp4;
            end;
            (forall d. d divides q /\ d divides p EXP 3 ==> d = 1)
            ==> p EXP 3 = q * i
            ==> (exists n. abs (&p / &q) = &n) [sufficient26] by DISCH_THEN ((o) MP_TAC (SPEC `q:num`)), hyp, hyp2, hyp3, hyp4, hyp5, given_fact2, sufficient27;
            coprime (q,p EXP 3)
            ==> p EXP 3 = q * i
            ==> (exists n. abs (&p / &q) = &n) [sufficient25] by REWRITE_TAC [coprime], sufficient26;
            coprime (q,p) ==> p EXP 3 = q * i ==> (exists n. abs (&p / &q) = &n) [sufficient24] by DISCH_THEN ((o) ((o) MP_TAC (SPEC `3`)) (MATCH_MP COPRIME_EXP)), hyp, hyp2, hyp3, hyp4, hyp5, given_fact2, sufficient25;
            p EXP 3 = q * i ==> (exists n. abs (&p / &q) = &n) [sufficient23] by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [COPRIME_SYM])), hyp, hyp2, hyp3, hyp4, hyp5, given_fact2, sufficient24;
            &p pow 3 = &(q * i) ==> (exists n. abs (&p / &q) = &n) [sufficient22] by REWRITE_TAC [REAL_OF_NUM_POW; REAL_OF_NUM_EQ], sufficient23;
            abs (&p pow 3) = abs (&q) * &i ==> (exists n. abs (&p / &q) = &n) [sufficient21] by REWRITE_TAC [REAL_ABS_POW; REAL_ABS_NUM; REAL_OF_NUM_MUL], sufficient22;
            abs (&p pow 3) = abs (&q * (a * &p pow 2 - b * &p * &q + c * &q pow 2))
            ==> (exists n. abs (--(&p / &q)) = &n) [sufficient20] by ASM_REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_NEG], hyp, hyp2, hyp3, hyp4, hyp5, given_fact2, sufficient21;
          qed by DISCH_THEN ((o) MP_TAC (AP_TERM `abs`)), hyp, hyp2, hyp3, hyp4, hyp5, given_fact2, sufficient20;
          integer (a * &p pow 2 - b * &p * &q + c * &q pow 2)
          ==> &p pow 3 = &q * (a * &p pow 2 - b * &p * &q + c * &q pow 2)
          ==> integer (--(&p / &q)) [sufficient18] by REWRITE_TAC [integer], sufficient19;
          &p pow 3 = &q * (a * &p pow 2 - b * &p * &q + c * &q pow 2)
          ==> integer (--(&p / &q)) [sufficient17] by W
            (fun (asl, w) ->
               thenl_
                 (SUBGOAL_THEN
                    (mk_comb (`integer`, (rand (rand (lhand w))))) MP_TAC)
                 [then_
                    (REPEAT
                       (then_ (MAP_FIRST MATCH_MP_TAC (tl (CONJUNCTS INTEGER_CLOSED)))
                          (REPEAT CONJ_TAC))) (ASM_REWRITE_TAC [INTEGER_CLOSED]);
                 ALL_TAC]), hyp, hyp2, hyp3, hyp4, hyp5, sufficient18;
          --(&p / &q) pow 3 + a * --(&p / &q) pow 2 + b * --(&p / &q) + c = &0
          ==> integer (--(&p / &q)) [sufficient16] by ASM_SIMP_TAC
            [REAL_FIELD
               `~(q = &0)
               ==> ((p / q) pow 3 + a * (p / q) pow 2 + b * (p / q) + c = &0 <=>
                    (p pow 3 = q * --(a * p pow 2 + b * p * q + c * q pow 2))) /\
                   ((--(p / q)) pow 3 + a * (--(p / q)) pow 2 +
                     b * (--(p / q)) + c = &0 <=>
                    p pow 3 = q * (a * p pow 2 - b * p * q + c * q pow 2))`], hyp, hyp2, hyp3, hyp4, hyp5, sufficient17;
        qed by MATCH_MP_TAC, sufficient16, hyp9;
      end;
      x = &p / &q \/ x = --(&p / &q) ==> integer x [sufficient3] by DISCH_THEN (DISJ_CASES_THEN SUBST_ALL_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp7, first, second;
    qed by MATCH_MP_TAC, sufficient3, fact;
  end;
  forall a b c x.
      integer a /\
      integer b /\
      integer c /\
      (exists p q. ~(&q = &0) /\ coprime (p,q) /\ abs x = &p / &q) /\
      x pow 3 + a * x pow 2 + b * x + c = &0
      ==> integer x [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [RATIONAL_LOWEST; GSYM REAL_OF_NUM_EQ], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence we have our big final theorem.                                      *)
(* ------------------------------------------------------------------------- *)

let CUBIC_ROOT_INTEGER = Miz3_inline.prove
 (`!a b c. integer a /\ integer b /\ integer c /\
           (?x. radical x /\ x pow 3 + a * x pow 2 + b * x + c = &0)
           ==> (?x. integer x /\ x pow 3 + a * x pow 2 + b * x + c = &0)`,
  ("@binding:100/constructible.ml:576:4:CUBIC_ROOT_INTEGER:0", {miz|!a b c. (integer a /\
integer b /\
integer c /\
(exists x. radical x /\ x pow 3 + a * x pow 2 + b * x + c = &0)
==> (exists x. integer x /\ x pow 3 + a * x pow 2 + b * x + c = &0))
proof
  now [sufficient]
    let x a b c be real;
    assume integer a [hyp];
    assume integer b [hyp2];
    assume integer c [hyp3];
    assume radical x [hyp4];
    assume x pow 3 + a * x pow 2 + b * x + c = &0 [hyp5];
    thus exists x. integer x /\ x pow 3 + a * x pow 2 + b * x + c = &0
    proof
      (rational a /\
       rational b /\
       rational c /\
       (exists x. radical x /\ x pow 3 + a * x pow 2 + b * x + c = &0)
       ==> (exists x. rational x /\ x pow 3 + a * x pow 2 + b * x + c = &0))
      ==> (exists x. integer x /\ x pow 3 + a * x pow 2 + b * x + c = &0) [sufficient2] by (ASM_SIMP_TAC [RATIONAL_INTEGER] THEN ASM_MESON_TAC [RATIONAL_ROOT_INTEGER]), hyp, hyp2, hyp3, hyp4, hyp5;
    qed by MP_TAC
      (SPECL [`a:real`; `b:real`; `c:real`]
         CUBIC_ROOT_RATIONAL), hyp, hyp2, hyp3, hyp4, hyp5, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Geometrical definitions.                                                  *)
(* ------------------------------------------------------------------------- *)

let length = new_definition
  `length(a:real^2,b:real^2) = norm(b - a)`;;

let parallel = new_definition
 `parallel (a:real^2,b:real^2) (c:real^2,d:real^2) <=>
        (a$1 - b$1) * (c$2 - d$2) = (a$2 - b$2) * (c$1 - d$1)`;;

let collinear3 = new_definition
  `collinear3 (a:real^2) b c <=> parallel (a,b) (a,c)`;;

let is_intersection = new_definition
  `is_intersection p (a,b) (c,d) <=> collinear3 a p b /\ collinear3 c p d`;;

let on_circle = new_definition
 `on_circle x (centre,pt) <=> length(centre,x) = length(centre,pt)`;;

(* ------------------------------------------------------------------------- *)
(* A trivial lemma.                                                          *)
(* ------------------------------------------------------------------------- *)

let SQRT_CASES_LEMMA = Miz3_inline.prove
 (`!x y. y pow 2 = x ==> &0 <= x /\ (sqrt(x) = y \/ sqrt(x) = --y)`,
  ("@binding:100/constructible.ml:609:4:SQRT_CASES_LEMMA:0", {miz|forall x y. y pow 2 = x ==> &0 <= x /\ (sqrt x = y \/ sqrt x = --y)
proof
  let x y be real;
  (&0 <= --y ==> sqrt (--y pow 2) = --y)
  ==> (&0 <= y ==> sqrt (y pow 2) = y)
  ==> sqrt (y * y) = y \/ sqrt (y * y) = --y [sufficient4] by (REWRITE_TAC [GSYM REAL_POW_2; REAL_POW_NEG; ARITH] THEN REAL_ARITH_TAC);
  (&0 <= y ==> sqrt (y pow 2) = y)
  ==> sqrt (y * y) = y \/ sqrt (y * y) = --y [sufficient3] by MP_TAC (SPEC `--y` (GEN_ALL POW_2_SQRT)), sufficient4;
  sqrt (y * y) = y \/ sqrt (y * y) = --y [sufficient2] by MP_TAC (SPEC `y:real` (GEN_ALL POW_2_SQRT)), sufficient3;
  &0 <= y pow 2 /\ (sqrt (y pow 2) = y \/ sqrt (y pow 2) = --y) [sufficient] by REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE], sufficient2;
qed by DISCH_THEN ((o) SUBST1_TAC SYM), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that solutions to certain classes of equations are radical.          *)
(* ------------------------------------------------------------------------- *)

let RADICAL_LINEAR_EQUATION = Miz3_inline.prove
 (`!a b x. radical a /\ radical b /\ ~(a = &0 /\ b = &0) /\ a * x + b = &0
           ==> radical x`,
  ("@binding:100/constructible.ml:621:4:RADICAL_LINEAR_EQUATION:0", {miz|!a b x.
    radical a /\
    radical b /\
    ~(a = (real_of_num 0) /\ b = (real_of_num 0)) /\
    real_add (real_mul a x) b = (real_of_num 0)
    ==> radical x [1]
proof
  !b a x.
      real_add (real_mul a x) b = (real_of_num 0)
      ==> ~(a = (real_of_num 0) /\ b = (real_of_num 0))
      ==> radical b
      ==> radical a
      ==> radical x [2]
  proof
    let b a x be real;
    assume real_add (real_mul a x) b = (real_of_num 0) [3];
    assume ~(a = (real_of_num 0) /\ b = (real_of_num 0)) [4];
    assume radical b [5];
    assume radical a [6];
    radical a
    ==> radical b
    ==> ~(a = (real_of_num 0) /\ b = (real_of_num 0))
    ==> real_add (real_mul a x) b = (real_of_num 0)
    ==> ~(a = (real_of_num 0)) /\ x = real_div (real_neg b) a [7]
      from CONV_TAC REAL_FIELD;
    ~(a = (real_of_num 0)) /\ x = real_div (real_neg b) a [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,5,4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "~(a = &0) /\\ x = --b / a")
  (fun th -> ASM_SIMP_TAC [th; RADICAL_RULES])),6,5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RADICAL_SIMULTANEOUS_LINEAR_EQUATION = Miz3_inline.prove
 (`!a b c d e f x.
        radical a /\ radical b /\ radical c /\
        radical d /\ radical e /\ radical f /\
        ~(a * e = b * d /\ a * f = c * d /\ e * c = b * f) /\
        a * x + b * y = c /\ d * x + e * y = f
        ==> radical(x) /\ radical(y)`,
  ("@binding:100/constructible.ml:629:4:RADICAL_SIMULTANEOUS_LINEAR_EQUATION:0", {miz|parameter y be real;
!a b c d e f x.
    radical a /\
    radical b /\
    radical c /\
    radical d /\
    radical e /\
    radical f /\
    ~(real_mul a e = real_mul b d /\
      real_mul a f = real_mul c d /\
      real_mul e c = real_mul b f) /\
    real_add (real_mul a x) (real_mul b y) = c /\
    real_add (real_mul d x) (real_mul e y) = f
    ==> radical x /\ radical y [1]
proof
  let a b c d e f x be real;
  real_add (real_mul d x) (real_mul e y) = f
  ==> real_add (real_mul a x) (real_mul b y) = c
  ==> ~(real_mul a e = real_mul b d /\
        real_mul a f = real_mul c d /\
        real_mul e c = real_mul b f)
  ==> radical f
  ==> radical e
  ==> radical d
  ==> radical c
  ==> radical b
  ==> radical a
  ==> radical x /\ radical y [2]
  proof
    assume real_add (real_mul d x) (real_mul e y) = f [3];
    assume real_add (real_mul a x) (real_mul b y) = c [4];
    assume ~(real_mul a e = real_mul b d /\
             real_mul a f = real_mul c d /\
             real_mul e c = real_mul b f) [5];
    assume radical f [6];
    assume radical e [7];
    assume radical d [8];
    assume radical c [9];
    assume radical b [10];
    assume radical a [11];
    radical a
    ==> radical b
    ==> radical c
    ==> radical d
    ==> radical e
    ==> radical f
    ==> ~(real_mul a e = real_mul b d /\
    real_mul a f = real_mul c d /\
    real_mul e c = real_mul b f)
    ==> real_add (real_mul a x) (real_mul b y) = c
    ==> real_add (real_mul d x) (real_mul e y) = f
    ==> ~(real_sub (real_mul a e) (real_mul b d) = (real_of_num 0)) /\
    x =
    real_div (real_sub (real_mul e c) (real_mul b f))
    (real_sub (real_mul a e) (real_mul b d)) /\
    y =
    real_div (real_sub (real_mul a f) (real_mul d c))
    (real_sub (real_mul a e) (real_mul b d)) [12]
      from CONV_TAC REAL_FIELD;
    ~(real_sub (real_mul a e) (real_mul b d) = (real_of_num 0)) /\
    x =
    real_div (real_sub (real_mul e c) (real_mul b f))
    (real_sub (real_mul a e) (real_mul b d)) /\
    y =
    real_div (real_sub (real_mul a f) (real_mul d c))
    (real_sub (real_mul a e) (real_mul b d)) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),11,10,9,8,7,6,5,4,3,12;
    y =
    real_div (real_sub (real_mul a f) (real_mul d c))
    (real_sub (real_mul a e) (real_mul b d))
    ==> x =
    real_div (real_sub (real_mul e c) (real_mul b f))
    (real_sub (real_mul a e) (real_mul b d))
    ==> ~(real_sub (real_mul a e) (real_mul b d) = (real_of_num 0))
    ==> radical x /\ radical y [14]
    proof
      assume y =
             real_div (real_sub (real_mul a f) (real_mul d c))
             (real_sub (real_mul a e) (real_mul b d)) [15];
      assume x =
             real_div (real_sub (real_mul e c) (real_mul b f))
             (real_sub (real_mul a e) (real_mul b d)) [16];
      assume ~(real_sub (real_mul a e) (real_mul b d) =
               (real_of_num 0)) [17];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [RADICAL_RULES]),11,10,9,8,7,6,5,4,3,17,16,15;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~(a * e - b * d = &0) /\\\n    x = (e * c - b * f) / (a * e - b * d) /\\\n    y = (a * f - d * c) / (a * e - b * d)")
  STRIP_ASSUME_TAC),11,10,9,8,7,6,5,4,3,13,14;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let RADICAL_QUADRATIC_EQUATION = Miz3_inline.prove
 (`!a b c x. radical a /\ radical b /\ radical c /\
             a * x pow 2 + b * x + c = &0 /\
             ~(a = &0 /\ b = &0 /\ c = &0)
             ==> radical x`,
  ("@binding:100/constructible.ml:644:4:RADICAL_QUADRATIC_EQUATION:0", {miz|!a b c x. (radical a /\
radical b /\
radical c /\
a * x pow 2 + b * x + c = &0 /\
~(a = &0 /\ b = &0 /\ c = &0)
==> radical x)
proof
  let a b c x be real;
  cases;
  suppose a = &0 [case_hyp];
    radical (&0) /\
    radical b /\
    radical c /\
    &0 * x pow 2 + b * x + c = &0 /\
    ~(b = &0 /\ c = &0)
    ==> radical x [sufficient] by (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_ADD_LID] THEN MESON_TAC [RADICAL_LINEAR_EQUATION]), case_hyp;
  qed by ASM_REWRITE_TAC [], case_hyp, sufficient;
  suppose ~(a = &0) [case_hyp2];
    radical a /\ radical b /\ radical c /\ a * x pow 2 + b * x + c = &0
    ==> radical x [sufficient2]
    proof
      assume radical a /\ radical b /\ radical c /\ a * x pow 2 + b * x + c = &0 [hyp];
      radical a [part] by MESON_TAC, hyp;
      radical b [part2] by MESON_TAC, hyp;
      radical c [part3] by MESON_TAC, hyp;
      a * x pow 2 + b * x + c = &0 [part4] by MESON_TAC, hyp;
      exists a b.
          radical a /\ radical b /\ ~(a = &0 /\ b = &0) /\ a * x + b = &0 [sufficient3]
      proof
        take &2 * a;
        &0 <= b pow 2 - &4 * a * c /\
        ((&2 * a) * x + b - sqrt (b pow 2 - &4 * a * c) = &0 \/
         (&2 * a) * x + b + sqrt (b pow 2 - &4 * a * c) = &0) [first]
        proof
          &0 = a * x pow 2 + b * x + c
          ==> ((&2 * a) * x + b) pow 2 = b pow 2 + --(&4 * a * c) [sufficient8] by CONV_TAC REAL_RING, case_hyp2, part, part2, part3;
          ((&2 * a) * x + b) pow 2 = b pow 2 + --(&4 * a * c) [sufficient7] by FIRST_X_ASSUM ((o) MP_TAC SYM), case_hyp2, part, part2, part3, part4, sufficient8;
          &0 <= b pow 2 + --(&4 * a * c) /\
          (sqrt (b pow 2 + --(&4 * a * c)) = (&2 * a) * x + b \/
           sqrt (b pow 2 + --(&4 * a * c)) = --((&2 * a) * x + b)) [sufficient6] by MATCH_MP_TAC SQRT_CASES_LEMMA, sufficient7;
          &0 <= b pow 2 + --(&4 * a * c) /\
          (--sqrt (b pow 2 + --(&4 * a * c)) = --((&2 * a) * x + b) \/
           sqrt (b pow 2 + --(&4 * a * c)) = --((&2 * a) * x + b)) [sufficient5] by REWRITE_TAC [REAL_EQ_NEG2], sufficient6;
        qed by REWRITE_TAC
          [real_sub; REAL_ARITH `a + (b + c) = &0 <=> c = --(a + b)`], sufficient5;
        &0 <= b pow 2 - &4 * a * c /\
        ((&2 * a) * x + b - sqrt (b pow 2 - &4 * a * c) = &0 \/
         (&2 * a) * x + b + sqrt (b pow 2 - &4 * a * c) = &0)
        ==> (exists b. radical b /\ (&2 * a) * x + b = &0) [second]
        proof
          now [first2]
            assume &0 <= b pow 2 - &4 * a * c [hyp2];
            assume (&2 * a) * x + b - sqrt (b pow 2 - &4 * a * c) = &0 [hyp3];
            thus exists b. radical b /\ (&2 * a) * x + b = &0
            proof
              take b - sqrt (b pow 2 - &4 * a * c);
              radical (b - sqrt (b pow 2 - &4 * a * c)) [sufficient9] by RADICAL_TAC, case_hyp2, part, part2, part3, part4, hyp2, hyp3, part2, part2, part, part3, hyp2;
            qed by ASM_REWRITE_TAC [], case_hyp2, part, part2, part3, part4, hyp2, hyp3, sufficient9;
          end;
          now [second2]
            assume &0 <= b pow 2 - &4 * a * c [hyp4];
            assume (&2 * a) * x + b + sqrt (b pow 2 - &4 * a * c) = &0 [hyp5];
            thus exists b. radical b /\ (&2 * a) * x + b = &0
            proof
              take b + sqrt (b pow 2 - &4 * a * c);
              radical (b + sqrt (b pow 2 - &4 * a * c)) [sufficient10] by RADICAL_TAC, case_hyp2, part, part2, part3, part4, hyp4, hyp5, part2, part2, part, part3, hyp4;
            qed by ASM_REWRITE_TAC [], case_hyp2, part, part2, part3, part4, hyp4, hyp5, sufficient10;
          end;
        qed by STRIP_TAC, case_hyp2, part, part2, part3, part4, first2, second2;
        exists b. radical b /\ (&2 * a) * x + b = &0 [sufficient4] by SUBGOAL_THEN
          `&0 <= b pow 2 - &4 * a * c /\
                        ((&2 * a) * x + (b - sqrt(b pow 2 - &4 * a * c)) = &0 \/
                         (&2 * a) * x + (b + sqrt(b pow 2 - &4 * a * c)) = &0)`
          MP_TAC, case_hyp2, part, part2, part3, part4, first, second;
      qed by ASM_SIMP_TAC [RADICAL_RULES; REAL_ENTIRE; REAL_OF_NUM_EQ; ARITH_EQ], case_hyp2, part, part2, part3, part4, sufficient4;
    qed by MATCH_MP_TAC RADICAL_LINEAR_EQUATION, sufficient3;
  qed by ASM_REWRITE_TAC [], case_hyp2, sufficient2;
end;
|miz}));;

let RADICAL_SIMULTANEOUS_LINEAR_QUADRATIC = Miz3_inline.prove
 (`!a b c d e f x.
        radical a /\ radical b /\ radical c /\
        radical d /\ radical e /\ radical f /\
        ~(d = &0 /\ e = &0 /\ f = &0) /\
        (x - a) pow 2 + (y - b) pow 2 = c /\ d * x + e * y = f
        ==> radical x /\ radical y`,
  ("@binding:100/constructible.ml:668:4:RADICAL_SIMULTANEOUS_LINEAR_QUADRATIC:0", {miz|parameter y be real;
forall a b c d e f x.
    radical a /\
    radical b /\
    radical c /\
    radical d /\
    radical e /\
    radical f /\
    ~(d = &0 /\ e = &0 /\ f = &0) /\
    (x - a) pow 2 + (y - b) pow 2 = c /\
    d * x + e * y = f
    ==> radical x /\ radical y
proof
  now [first]
    let f e d c b a x be real;
    assume radical a [hyp];
    assume radical b [hyp2];
    assume radical c [hyp3];
    assume radical d [hyp4];
    assume radical e [hyp5];
    assume radical f [hyp6];
    assume ~(d = &0 /\ e = &0 /\ f = &0) [hyp7];
    assume (x - a) pow 2 + (y - b) pow 2 = c [hyp8];
    assume d * x + e * y = f [hyp9];
    thus radical x
    proof
      exists b c.
          radical (d pow 2 + e pow 2) /\
          radical b /\
          radical c /\
          (d pow 2 + e pow 2) * x pow 2 + b * x + c = &0 /\
          ~(d pow 2 + e pow 2 = &0 /\ b = &0 /\ c = &0) [sufficient2]
      proof
        take &2 * b * d * e - &2 * a * e pow 2 - &2 * d * f;
        take b pow 2 * e pow 2 +
        a pow 2 * e pow 2 +
        f pow 2 - c * e pow 2 - &2 * b * e * f;
      qed by then_
        (then_
           (then_
              (thenl_
                 (then_
                    (REPLICATE_TAC 3
                       (thenl_ CONJ_TAC
                          [then_ RADICAL_TAC (ASM_REWRITE_TAC []); ALL_TAC]))
                    CONJ_TAC)
                 [then_ (REPEAT (POP_ASSUM MP_TAC)) (CONV_TAC REAL_RING); ALL_TAC])
              (REWRITE_TAC [REAL_SOS_EQ_0])) (REPEAT (POP_ASSUM MP_TAC)))
        (CONV_TAC REAL_RING), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
      (forall b c x.
           radical (d pow 2 + e pow 2) /\
           radical b /\
           radical c /\
           (d pow 2 + e pow 2) * x pow 2 + b * x + c = &0 /\
           ~(d pow 2 + e pow 2 = &0 /\ b = &0 /\ c = &0)
           ==> radical x)
      ==> radical x [sufficient] by DISCH_THEN MATCH_MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient2;
    qed by MP_TAC (SPEC `d pow 2 + e pow 2` RADICAL_QUADRATIC_EQUATION), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient;
  end;
  now [second]
    let x f e d c b a be real;
    assume radical a [hyp10];
    assume radical b [hyp11];
    assume radical c [hyp12];
    assume radical d [hyp13];
    assume radical e [hyp14];
    assume radical f [hyp15];
    assume ~(d = &0 /\ e = &0 /\ f = &0) [hyp16];
    assume (x - a) pow 2 + (y - b) pow 2 = c [hyp17];
    assume d * x + e * y = f [hyp18];
    thus radical y
    proof
      exists b c.
          radical (d pow 2 + e pow 2) /\
          radical b /\
          radical c /\
          (d pow 2 + e pow 2) * y pow 2 + b * y + c = &0 /\
          ~(d pow 2 + e pow 2 = &0 /\ b = &0 /\ c = &0) [sufficient4]
      proof
        take &2 * a * d * e - &2 * b * d pow 2 - &2 * f * e;
        take a pow 2 * d pow 2 +
        b pow 2 * d pow 2 +
        f pow 2 - c * d pow 2 - &2 * a * d * f;
      qed by then_
        (then_
           (then_
              (thenl_
                 (then_
                    (REPLICATE_TAC 3
                       (thenl_ CONJ_TAC
                          [then_ RADICAL_TAC (ASM_REWRITE_TAC []); ALL_TAC]))
                    CONJ_TAC)
                 [then_ (REPEAT (POP_ASSUM MP_TAC)) (CONV_TAC REAL_RING); ALL_TAC])
              (REWRITE_TAC [REAL_SOS_EQ_0])) (REPEAT (POP_ASSUM MP_TAC)))
        (CONV_TAC REAL_RING), hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18;
      (forall b c x.
           radical (d pow 2 + e pow 2) /\
           radical b /\
           radical c /\
           (d pow 2 + e pow 2) * x pow 2 + b * x + c = &0 /\
           ~(d pow 2 + e pow 2 = &0 /\ b = &0 /\ c = &0)
           ==> radical x)
      ==> radical y [sufficient3] by DISCH_THEN MATCH_MP_TAC, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, sufficient4;
    qed by MP_TAC (SPEC `d pow 2 + e pow 2` RADICAL_QUADRATIC_EQUATION), hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, sufficient3;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

let RADICAL_SIMULTANEOUS_QUADRATIC_QUADRATIC = Miz3_inline.prove
 (`!a b c d e f x.
        radical a /\ radical b /\ radical c /\
        radical d /\ radical e /\ radical f /\
        ~(a = d /\ b = e /\ c = f) /\
        (x - a) pow 2 + (y - b) pow 2 = c /\
        (x - d) pow 2 + (y - e) pow 2 = f
        ==> radical x /\ radical y`,
  ("@binding:100/constructible.ml:691:4:RADICAL_SIMULTANEOUS_QUADRATIC_QUADRATIC:0", {miz|parameter y be real;
!a b c d e f x.
    radical a /\
    radical b /\
    radical c /\
    radical d /\
    radical e /\
    radical f /\
    ~(a = d /\ b = e /\ c = f) /\
    real_add (real_pow (real_sub x a) 2) (real_pow (real_sub y b) 2) =
    c /\
    real_add (real_pow (real_sub x d) 2) (real_pow (real_sub y e) 2) =
    f
    ==> radical x /\ radical y [1]
proof
  let a b c d e f x be real;
  real_add (real_pow (real_sub x d) 2) (real_pow (real_sub y e) 2) = f
  ==> real_add (real_pow (real_sub x a) 2) (real_pow (real_sub y b) 2) =
      c
  ==> ~(a = d /\ b = e /\ c = f)
  ==> radical f
  ==> radical e
  ==> radical d
  ==> radical c
  ==> radical b
  ==> radical a
  ==> radical x /\ radical y [2]
  proof
    assume real_add (real_pow (real_sub x d) 2)
           (real_pow (real_sub y e) 2) =
           f [3];
    assume real_add (real_pow (real_sub x a) 2)
           (real_pow (real_sub y b) 2) =
           c [4];
    assume ~(a = d /\ b = e /\ c = f) [5];
    assume radical f [6];
    assume radical e [7];
    assume radical d [8];
    assume radical c [9];
    assume radical b [10];
    assume radical a [11];
    radical a
    ==> radical b
    ==> radical c
    ==> radical d
    ==> radical e
    ==> radical f
    ==> ~(a = d /\ b = e /\ c = f)
    ==> real_add (real_pow (real_sub x a) 2) (real_pow (real_sub y b) 2) = c
    ==> real_add (real_pow (real_sub x d) 2) (real_pow (real_sub y e) 2) = f
    ==> ~(real_mul (real_of_num 2) (real_sub d a) = (real_of_num 0) /\
    real_mul (real_of_num 2) (real_sub e b) = (real_of_num 0) /\
    real_add (real_sub (real_pow d 2) (real_pow a 2))
    (real_add (real_sub (real_pow e 2) (real_pow b 2)) (real_sub c f)) =
    (real_of_num 0)) /\
    real_add (real_mul (real_mul (real_of_num 2) (real_sub d a)) x)
    (real_mul (real_mul (real_of_num 2) (real_sub e b)) y) =
    real_add (real_sub (real_pow d 2) (real_pow a 2))
    (real_add (real_sub (real_pow e 2) (real_pow b 2)) (real_sub c f)) [12]
      from CONV_TAC REAL_RING;
    ~(real_mul (real_of_num 2) (real_sub d a) = (real_of_num 0) /\
    real_mul (real_of_num 2) (real_sub e b) = (real_of_num 0) /\
    real_add (real_sub (real_pow d 2) (real_pow a 2))
    (real_add (real_sub (real_pow e 2) (real_pow b 2)) (real_sub c f)) =
    (real_of_num 0)) /\
    real_add (real_mul (real_mul (real_of_num 2) (real_sub d a)) x)
    (real_mul (real_mul (real_of_num 2) (real_sub e b)) y) =
    real_add (real_sub (real_pow d 2) (real_pow a 2))
    (real_add (real_sub (real_pow e 2) (real_pow b 2)) (real_sub c f)) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),11,10,9,8,7,6,5,4,3,12;
    radical (real_mul (real_of_num 2) (real_sub d a)) /\
    radical (real_mul (real_of_num 2) (real_sub e b)) /\
    radical
    (real_add (real_sub (real_pow d 2) (real_pow a 2))
    (real_add (real_sub (real_pow e 2) (real_pow b 2)) (real_sub c f))) /\
    ~(real_mul (real_of_num 2) (real_sub d a) = (real_of_num 0) /\
    real_mul (real_of_num 2) (real_sub e b) = (real_of_num 0) /\
    real_add (real_sub (real_pow d 2) (real_pow a 2))
    (real_add (real_sub (real_pow e 2) (real_pow b 2)) (real_sub c f)) =
    (real_of_num 0)) /\
    real_add (real_mul (real_mul (real_of_num 2) (real_sub d a)) x)
    (real_mul (real_mul (real_of_num 2) (real_sub e b)) y) =
    real_add (real_sub (real_pow d 2) (real_pow a 2))
    (real_add (real_sub (real_pow e 2) (real_pow b 2)) (real_sub c f)) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 3
  (thenl_ CONJ_TAC [then_ RADICAL_TAC (ASM_REWRITE_TAC []); ALL_TAC])),11,10,9,8,7,6,5,4,3,13;
    radical a /\
    radical b /\
    radical c /\
    radical (real_mul (real_of_num 2) (real_sub d a)) /\
    radical (real_mul (real_of_num 2) (real_sub e b)) /\
    radical
    (real_add (real_sub (real_pow d 2) (real_pow a 2))
    (real_add (real_sub (real_pow e 2) (real_pow b 2)) (real_sub c f))) /\
    ~(real_mul (real_of_num 2) (real_sub d a) = (real_of_num 0) /\
    real_mul (real_of_num 2) (real_sub e b) = (real_of_num 0) /\
    real_add (real_sub (real_pow d 2) (real_pow a 2))
    (real_add (real_sub (real_pow e 2) (real_pow b 2)) (real_sub c f)) =
    (real_of_num 0)) /\
    real_add (real_pow (real_sub x a) 2) (real_pow (real_sub y b) 2) = c /\
    real_add (real_mul (real_mul (real_of_num 2) (real_sub d a)) x)
    (real_mul (real_mul (real_of_num 2) (real_sub e b)) y) =
    real_add (real_sub (real_pow d 2) (real_pow a 2))
    (real_add (real_sub (real_pow e 2) (real_pow b 2)) (real_sub c f)) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,8,7,6,5,4,3,14;
    ?a b c d e f.
    radical a /\
    radical b /\
    radical c /\
    radical d /\
    radical e /\
    radical f /\
    ~(d = (real_of_num 0) /\ e = (real_of_num 0) /\ f = (real_of_num 0)) /\
    real_add (real_pow (real_sub x a) 2) (real_pow (real_sub y b) 2) = c /\
    real_add (real_mul d x) (real_mul e y) = f [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "a:real";
  parse_term "b:real";
  parse_term "c:real";
  parse_term "&2 * (d - a)";
  parse_term "&2 * (e - b)";
  parse_term "(d pow 2 - a pow 2) + (e pow 2 - b pow 2) + (c - f)"]),11,10,9,8,7,6,5,4,3,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RADICAL_SIMULTANEOUS_LINEAR_QUADRATIC),11,10,9,8,7,6,5,4,3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Analytic criterion for constructibility.                                  *)
(* ------------------------------------------------------------------------- *)

let constructible_RULES,constructible_INDUCT,constructible_CASES =
 new_inductive_definition
  `(!x:real^2. rational(x$1) /\ rational(x$2) ==> constructible x) /\
// Intersection of two non-parallel lines AB and CD
  (!a b c d x. constructible a /\ constructible b /\
               constructible c /\ constructible d /\
               ~parallel (a,b) (c,d) /\ is_intersection x (a,b) (c,d)
               ==> constructible x) /\
// Intersection of a nontrivial line AB and circle with centre C, radius DE
  (!a b c d e x. constructible a /\ constructible b /\
                 constructible c /\ constructible d /\
                 constructible e /\
                 ~(a = b) /\ collinear3 a x b /\ length (c,x) = length(d,e)
                 ==> constructible x) /\
// Intersection of distinct circles with centres A and D, radii BD and EF
  (!a b c d e f x. constructible a /\ constructible b /\
                   constructible c /\ constructible d /\
                   constructible e /\ constructible f /\
                   ~(a = d /\ length (b,c) = length (e,f)) /\
                   length (a,x) = length (b,c) /\ length (d,x) = length (e,f)
                   ==> constructible x)`;;

(* ------------------------------------------------------------------------- *)
(* Some "coordinate geometry" lemmas.                                        *)
(* ------------------------------------------------------------------------- *)

let RADICAL_LINE_LINE_INTERSECTION = Miz3_inline.prove
 (`!a b c d x.
        radical(a$1) /\ radical(a$2) /\
        radical(b$1) /\ radical(b$2) /\
        radical(c$1) /\ radical(c$2) /\
        radical(d$1) /\ radical(d$2) /\
        ~(parallel (a,b) (c,d)) /\ is_intersection x (a,b) (c,d)
        ==> radical(x$1) /\ radical(x$2)`,
  ("@binding:100/constructible.ml:739:4:RADICAL_LINE_LINE_INTERSECTION:0", {miz|!a b c d x.
    radical (a$1) /\
    radical (a$2) /\
    radical (b$1) /\
    radical (b$2) /\
    radical (c$1) /\
    radical (c$2) /\
    radical (d$1) /\
    radical (d$2) /\
    ~parallel (a,b) (c,d) /\
    is_intersection x (a,b) (c,d)
    ==> radical (x$1) /\ radical (x$2) [1]
proof
  let a b c d x be real^2;
  real_mul (real_sub (c$1) (x$1)) (real_sub (c$2) (d$2)) =
  real_mul (real_sub (c$2) (x$2)) (real_sub (c$1) (d$1))
  ==> real_mul (real_sub (a$1) (x$1)) (real_sub (a$2) (b$2)) =
      real_mul (real_sub (a$2) (x$2)) (real_sub (a$1) (b$1))
  ==> ~(real_mul (real_sub (a$1) (b$1)) (real_sub (c$2) (d$2)) =
        real_mul (real_sub (a$2) (b$2)) (real_sub (c$1) (d$1)))
  ==> radical (d$2)
  ==> radical (d$1)
  ==> radical (c$2)
  ==> radical (c$1)
  ==> radical (b$2)
  ==> radical (b$1)
  ==> radical (a$2)
  ==> radical (a$1)
  ==> radical (x$1) /\ radical (x$2) [2]
  proof
    assume real_mul (real_sub (c$1) (x$1)) (real_sub (c$2) (d$2)) =
           real_mul (real_sub (c$2) (x$2)) (real_sub (c$1) (d$1)) [3];
    assume real_mul (real_sub (a$1) (x$1)) (real_sub (a$2) (b$2)) =
           real_mul (real_sub (a$2) (x$2)) (real_sub (a$1) (b$1)) [4];
    assume ~(real_mul (real_sub (a$1) (b$1)) (real_sub (c$2) (d$2)) =
             real_mul (real_sub (a$2) (b$2)) (real_sub (c$1) (d$1))) [5];
    assume radical (d$2) [6];
    assume radical (d$1) [7];
    assume radical (c$2) [8];
    assume radical (c$1) [9];
    assume radical (b$2) [10];
    assume radical (b$1) [11];
    assume radical (a$2) [12];
    assume radical (a$1) [13];
    radical (a$1)
    ==> radical (a$2)
    ==> radical (b$1)
    ==> radical (b$2)
    ==> radical (c$1)
    ==> radical (c$2)
    ==> radical (d$1)
    ==> radical (d$2)
    ==> ~(real_mul (real_sub (a$1) (b$1)) (real_sub (c$2) (d$2)) =
    real_mul (real_sub (a$2) (b$2)) (real_sub (c$1) (d$1)))
    ==> real_mul (real_sub (a$1) (x$1)) (real_sub (a$2) (b$2)) =
    real_mul (real_sub (a$2) (x$2)) (real_sub (a$1) (b$1))
    ==> real_mul (real_sub (c$1) (x$1)) (real_sub (c$2) (d$2)) =
    real_mul (real_sub (c$2) (x$2)) (real_sub (c$1) (d$1))
    ==> ~(real_mul (real_sub (b$2) (a$2)) (real_sub (c$1) (d$1)) =
    real_mul (real_sub (a$1) (b$1)) (real_sub (d$2) (c$2)) /\
    real_mul (real_sub (b$2) (a$2))
    (real_sub (real_mul (c$2) (real_sub (c$1) (d$1)))
    (real_mul (c$1) (real_sub (c$2) (d$2)))) =
    real_mul
    (real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2))))
    (real_sub (d$2) (c$2)) /\
    real_mul (real_sub (c$1) (d$1))
    (real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2)))) =
    real_mul (real_sub (a$1) (b$1))
    (real_sub (real_mul (c$2) (real_sub (c$1) (d$1)))
    (real_mul (c$1) (real_sub (c$2) (d$2))))) /\
    real_add (real_mul (real_sub (b$2) (a$2)) (x$1))
    (real_mul (real_sub (a$1) (b$1)) (x$2)) =
    real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2))) /\
    real_add (real_mul (real_sub (d$2) (c$2)) (x$1))
    (real_mul (real_sub (c$1) (d$1)) (x$2)) =
    real_sub (real_mul (c$2) (real_sub (c$1) (d$1)))
    (real_mul (c$1) (real_sub (c$2) (d$2))) [14] from CONV_TAC REAL_RING;
    ~(real_mul (real_sub (b$2) (a$2)) (real_sub (c$1) (d$1)) =
    real_mul (real_sub (a$1) (b$1)) (real_sub (d$2) (c$2)) /\
    real_mul (real_sub (b$2) (a$2))
    (real_sub (real_mul (c$2) (real_sub (c$1) (d$1)))
    (real_mul (c$1) (real_sub (c$2) (d$2)))) =
    real_mul
    (real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2))))
    (real_sub (d$2) (c$2)) /\
    real_mul (real_sub (c$1) (d$1))
    (real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2)))) =
    real_mul (real_sub (a$1) (b$1))
    (real_sub (real_mul (c$2) (real_sub (c$1) (d$1)))
    (real_mul (c$1) (real_sub (c$2) (d$2))))) /\
    real_add (real_mul (real_sub (b$2) (a$2)) (x$1))
    (real_mul (real_sub (a$1) (b$1)) (x$2)) =
    real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2))) /\
    real_add (real_mul (real_sub (d$2) (c$2)) (x$1))
    (real_mul (real_sub (c$1) (d$1)) (x$2)) =
    real_sub (real_mul (c$2) (real_sub (c$1) (d$1)))
    (real_mul (c$1) (real_sub (c$2) (d$2))) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),13,12,11,10,9,8,7,6,5,4,3,14;
    radical (real_sub (b$2) (a$2)) /\
    radical (real_sub (a$1) (b$1)) /\
    radical
    (real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2)))) /\
    radical (real_sub (d$2) (c$2)) /\
    radical (real_sub (c$1) (d$1)) /\
    radical
    (real_sub (real_mul (c$2) (real_sub (c$1) (d$1)))
    (real_mul (c$1) (real_sub (c$2) (d$2)))) /\
    ~(real_mul (real_sub (b$2) (a$2)) (real_sub (c$1) (d$1)) =
    real_mul (real_sub (a$1) (b$1)) (real_sub (d$2) (c$2)) /\
    real_mul (real_sub (b$2) (a$2))
    (real_sub (real_mul (c$2) (real_sub (c$1) (d$1)))
    (real_mul (c$1) (real_sub (c$2) (d$2)))) =
    real_mul
    (real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2))))
    (real_sub (d$2) (c$2)) /\
    real_mul (real_sub (c$1) (d$1))
    (real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2)))) =
    real_mul (real_sub (a$1) (b$1))
    (real_sub (real_mul (c$2) (real_sub (c$1) (d$1)))
    (real_mul (c$1) (real_sub (c$2) (d$2))))) /\
    real_add (real_mul (real_sub (b$2) (a$2)) (x$1))
    (real_mul (real_sub (a$1) (b$1)) (x$2)) =
    real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2))) /\
    real_add (real_mul (real_sub (d$2) (c$2)) (x$1))
    (real_mul (real_sub (c$1) (d$1)) (x$2)) =
    real_sub (real_mul (c$2) (real_sub (c$1) (d$1)))
    (real_mul (c$1) (real_sub (c$2) (d$2))) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 6
  (thenl_ CONJ_TAC [then_ RADICAL_TAC (ASM_REWRITE_TAC []); ALL_TAC])),13,12,11,10,9,8,7,6,5,4,3,15;
    ?a b c d e f.
    radical a /\
    radical b /\
    radical c /\
    radical d /\
    radical e /\
    radical f /\
    ~(real_mul a e = real_mul b d /\
    real_mul a f = real_mul c d /\
    real_mul e c = real_mul b f) /\
    real_add (real_mul a (x$1)) (real_mul b (x$2)) = c /\
    real_add (real_mul d (x$1)) (real_mul e (x$2)) = f [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(b:real^2)$2 - (a:real^2)$2";
  parse_term "(a:real^2)$1 - (b:real^2)$1";
  parse_term
    "(a:real^2)$2 * (a$1 - (b:real^2)$1) - (a:real^2)$1 * (a$2 - b$2)";
  parse_term "(d:real^2)$2 - (c:real^2)$2";
  parse_term "(c:real^2)$1 - (d:real^2)$1";
  parse_term
    "(c:real^2)$2 * (c$1 - (d:real^2)$1) - (c:real^2)$1 * (c$2 - d$2)"]),13,12,11,10,9,8,7,6,5,4,3,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RADICAL_SIMULTANEOUS_LINEAR_EQUATION),13,12,11,10,9,8,7,6,5,4,3,17;
  radical (a$1) /\
  radical (a$2) /\
  radical (b$1) /\
  radical (b$2) /\
  radical (c$1) /\
  radical (c$2) /\
  radical (d$1) /\
  radical (d$2) /\
  ~(real_mul (real_sub (a$1) (b$1)) (real_sub (c$2) (d$2)) =
    real_mul (real_sub (a$2) (b$2)) (real_sub (c$1) (d$1))) /\
  real_mul (real_sub (a$1) (x$1)) (real_sub (a$2) (b$2)) =
  real_mul (real_sub (a$2) (x$2)) (real_sub (a$1) (b$1)) /\
  real_mul (real_sub (c$1) (x$1)) (real_sub (c$2) (d$2)) =
  real_mul (real_sub (c$2) (x$2)) (real_sub (c$1) (d$1))
  ==> radical (x$1) /\ radical (x$2) [18]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [parallel; collinear3; is_intersection]),18;
|miz}));;

let RADICAL_LINE_CIRCLE_INTERSECTION = Miz3_inline.prove
 (`!a b c d e x.
        radical(a$1) /\ radical(a$2) /\
        radical(b$1) /\ radical(b$2) /\
        radical(c$1) /\ radical(c$2) /\
        radical(d$1) /\ radical(d$2) /\
        radical(e$1) /\ radical(e$2) /\
        ~(a = b) /\ collinear3 a x b /\ length(c,x) = length(d,e)
        ==> radical(x$1) /\ radical(x$2)`,
  ("@binding:100/constructible.ml:759:4:RADICAL_LINE_CIRCLE_INTERSECTION:0", {miz|!a b c d e x.
    radical (a$1) /\
    radical (a$2) /\
    radical (b$1) /\
    radical (b$2) /\
    radical (c$1) /\
    radical (c$2) /\
    radical (d$1) /\
    radical (d$2) /\
    radical (e$1) /\
    radical (e$2) /\
    ~(a = b) /\
    collinear3 a x b /\
    length (c,x) = length (d,e)
    ==> radical (x$1) /\ radical (x$2) [1]
proof
  let a b c d e x be real^2;
  real_add (real_pow (real_sub (x$1) (c$1)) 2)
  (real_pow (real_sub (x$2) (c$2)) 2) =
  real_add (real_pow (real_sub (e$1) (d$1)) 2)
  (real_pow (real_sub (e$2) (d$2)) 2)
  ==> real_mul (real_sub (a$1) (x$1)) (real_sub (a$2) (b$2)) =
      real_mul (real_sub (a$2) (x$2)) (real_sub (a$1) (b$1))
  ==> ~(a$1 = b$1 /\ a$2 = b$2)
  ==> radical (e$2)
  ==> radical (e$1)
  ==> radical (d$2)
  ==> radical (d$1)
  ==> radical (c$2)
  ==> radical (c$1)
  ==> radical (b$2)
  ==> radical (b$1)
  ==> radical (a$2)
  ==> radical (a$1)
  ==> radical (x$1) /\ radical (x$2) [2]
  proof
    assume real_add (real_pow (real_sub (x$1) (c$1)) 2)
           (real_pow (real_sub (x$2) (c$2)) 2) =
           real_add (real_pow (real_sub (e$1) (d$1)) 2)
           (real_pow (real_sub (e$2) (d$2)) 2) [3];
    assume real_mul (real_sub (a$1) (x$1)) (real_sub (a$2) (b$2)) =
           real_mul (real_sub (a$2) (x$2)) (real_sub (a$1) (b$1)) [4];
    assume ~(a$1 = b$1 /\ a$2 = b$2) [5];
    assume radical (e$2) [6];
    assume radical (e$1) [7];
    assume radical (d$2) [8];
    assume radical (d$1) [9];
    assume radical (c$2) [10];
    assume radical (c$1) [11];
    assume radical (b$2) [12];
    assume radical (b$1) [13];
    assume radical (a$2) [14];
    assume radical (a$1) [15];
    radical (a$1)
    ==> radical (a$2)
    ==> radical (b$1)
    ==> radical (b$2)
    ==> radical (c$1)
    ==> radical (c$2)
    ==> radical (d$1)
    ==> radical (d$2)
    ==> radical (e$1)
    ==> radical (e$2)
    ==> ~(a$1 = b$1 /\ a$2 = b$2)
    ==> real_mul (real_sub (a$1) (x$1)) (real_sub (a$2) (b$2)) =
    real_mul (real_sub (a$2) (x$2)) (real_sub (a$1) (b$1))
    ==> real_add (real_pow (real_sub (x$1) (c$1)) 2)
    (real_pow (real_sub (x$2) (c$2)) 2) =
    real_add (real_pow (real_sub (e$1) (d$1)) 2)
    (real_pow (real_sub (e$2) (d$2)) 2)
    ==> ~(real_sub (b$2) (a$2) = (real_of_num 0) /\
    real_sub (a$1) (b$1) = (real_of_num 0) /\
    real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2))) =
    (real_of_num 0)) /\
    real_add (real_pow (real_sub (x$1) (c$1)) 2)
    (real_pow (real_sub (x$2) (c$2)) 2) =
    real_add (real_pow (real_sub (e$1) (d$1)) 2)
    (real_pow (real_sub (e$2) (d$2)) 2) /\
    real_add (real_mul (real_sub (b$2) (a$2)) (x$1))
    (real_mul (real_sub (a$1) (b$1)) (x$2)) =
    real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2))) [16] from CONV_TAC REAL_RING;
    ~(real_sub (b$2) (a$2) = (real_of_num 0) /\
    real_sub (a$1) (b$1) = (real_of_num 0) /\
    real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2))) =
    (real_of_num 0)) /\
    real_add (real_pow (real_sub (x$1) (c$1)) 2)
    (real_pow (real_sub (x$2) (c$2)) 2) =
    real_add (real_pow (real_sub (e$1) (d$1)) 2)
    (real_pow (real_sub (e$2) (d$2)) 2) /\
    real_add (real_mul (real_sub (b$2) (a$2)) (x$1))
    (real_mul (real_sub (a$1) (b$1)) (x$2)) =
    real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2))) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),15,14,13,12,11,10,9,8,7,6,5,4,3,16;
    radical (c$1) /\
    radical (c$2) /\
    radical
    (real_add (real_pow (real_sub (e$1) (d$1)) 2)
    (real_pow (real_sub (e$2) (d$2)) 2)) /\
    radical (real_sub (b$2) (a$2)) /\
    radical (real_sub (a$1) (b$1)) /\
    radical
    (real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2)))) /\
    ~(real_sub (b$2) (a$2) = (real_of_num 0) /\
    real_sub (a$1) (b$1) = (real_of_num 0) /\
    real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2))) =
    (real_of_num 0)) /\
    real_add (real_pow (real_sub (x$1) (c$1)) 2)
    (real_pow (real_sub (x$2) (c$2)) 2) =
    real_add (real_pow (real_sub (e$1) (d$1)) 2)
    (real_pow (real_sub (e$2) (d$2)) 2) /\
    real_add (real_mul (real_sub (b$2) (a$2)) (x$1))
    (real_mul (real_sub (a$1) (b$1)) (x$2)) =
    real_sub (real_mul (a$2) (real_sub (a$1) (b$1)))
    (real_mul (a$1) (real_sub (a$2) (b$2))) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 6
  (thenl_ CONJ_TAC [then_ RADICAL_TAC (ASM_REWRITE_TAC []); ALL_TAC])),15,14,13,12,11,10,9,8,7,6,5,4,3,17;
    ?a b c d e f.
    radical a /\
    radical b /\
    radical c /\
    radical d /\
    radical e /\
    radical f /\
    ~(d = (real_of_num 0) /\ e = (real_of_num 0) /\ f = (real_of_num 0)) /\
    real_add (real_pow (real_sub (x$1) a) 2) (real_pow (real_sub (x$2) b) 2) =
    c /\
    real_add (real_mul d (x$1)) (real_mul e (x$2)) = f [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(c:real^2)$1";
  parse_term "(c:real^2)$2";
  parse_term "((e:real^2)$1 - (d:real^2)$1) pow 2 + (e$2 - d$2) pow 2";
  parse_term "(b:real^2)$2 - (a:real^2)$2";
  parse_term "(a:real^2)$1 - (b:real^2)$1";
  parse_term "a$2 * ((a:real^2)$1 - (b:real^2)$1) - a$1 * (a$2 - b$2)"]),15,14,13,12,11,10,9,8,7,6,5,4,3,18;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RADICAL_SIMULTANEOUS_LINEAR_QUADRATIC),15,14,13,12,11,10,9,8,7,6,5,4,3,19;
  radical (a$1) /\
  radical (a$2) /\
  radical (b$1) /\
  radical (b$2) /\
  radical (c$1) /\
  radical (c$2) /\
  radical (d$1) /\
  radical (d$2) /\
  radical (e$1) /\
  radical (e$2) /\
  ~(a$1 = b$1 /\ a$2 = b$2) /\
  real_mul (real_sub (a$1) (x$1)) (real_sub (a$2) (b$2)) =
  real_mul (real_sub (a$2) (x$2)) (real_sub (a$1) (b$1)) /\
  real_add (real_pow (real_sub (x$1) (c$1)) 2)
  (real_pow (real_sub (x$2) (c$2)) 2) =
  real_add (real_pow (real_sub (e$1) (d$1)) 2)
  (real_pow (real_sub (e$2) (d$2)) 2)
  ==> radical (x$1) /\ radical (x$2) [20]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  radical (a$1) /\
  radical (a$2) /\
  radical (b$1) /\
  radical (b$2) /\
  radical (c$1) /\
  radical (c$2) /\
  radical (d$1) /\
  radical (d$2) /\
  radical (e$1) /\
  radical (e$2) /\
  ~(a = b) /\
  real_mul (real_sub (a$1) (x$1)) (real_sub (a$2) (b$2)) =
  real_mul (real_sub (a$2) (x$2)) (real_sub (a$1) (b$1)) /\
  vector_sub x c dot vector_sub x c = vector_sub e d dot vector_sub e d
  ==> radical (x$1) /\ radical (x$2) [21] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [CART_EQ;
  FORALL_2;
  dot;
  SUM_2;
  DIMINDEX_2;
  VECTOR_SUB_COMPONENT;
  GSYM REAL_POW_2]),20;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [length; NORM_EQ; collinear3; parallel]),21;
|miz}));;

let RADICAL_CIRCLE_CIRCLE_INTERSECTION = Miz3_inline.prove
 (`!a b c d e f x.
        radical(a$1) /\ radical(a$2) /\
        radical(b$1) /\ radical(b$2) /\
        radical(c$1) /\ radical(c$2) /\
        radical(d$1) /\ radical(d$2) /\
        radical(e$1) /\ radical(e$2) /\
        radical(f$1) /\ radical(f$2) /\
        length(a,x) = length(b,c) /\
        length(d,x) = length(e,f) /\
        ~(a = d /\ length(b,c) = length(e,f))
        ==> radical(x$1) /\ radical(x$2)`,
  ("@binding:100/constructible.ml:783:4:RADICAL_CIRCLE_CIRCLE_INTERSECTION:0", {miz|!a b c d e f x.
    radical (a$1) /\
    radical (a$2) /\
    radical (b$1) /\
    radical (b$2) /\
    radical (c$1) /\
    radical (c$2) /\
    radical (d$1) /\
    radical (d$2) /\
    radical (e$1) /\
    radical (e$2) /\
    radical (f$1) /\
    radical (f$2) /\
    length (a,x) = length (b,c) /\
    length (d,x) = length (e,f) /\
    ~(a = d /\ length (b,c) = length (e,f))
    ==> radical (x$1) /\ radical (x$2) [1]
proof
  !a d b c e f x.
      radical (a$1) /\
      radical (a$2) /\
      radical (b$1) /\
      radical (b$2) /\
      radical (c$1) /\
      radical (c$2) /\
      radical (d$1) /\
      radical (d$2) /\
      radical (e$1) /\
      radical (e$2) /\
      radical (f$1) /\
      radical (f$2) /\
      length (a,x) = length (b,c) /\
      length (d,x) = length (e,f) /\
      ~(a = d /\ length (b,c) = length (e,f))
      ==> radical (x$1) /\ radical (x$2) [2]
  proof
    let a d b c e f x be real^2;
    ~((a$1 = d$1 /\ a$2 = d$2) /\
    real_add (real_pow (real_sub (c$1) (b$1)) 2)
    (real_pow (real_sub (c$2) (b$2)) 2) =
    real_add (real_pow (real_sub (f$1) (e$1)) 2)
    (real_pow (real_sub (f$2) (e$2)) 2))
    ==> real_add (real_pow (real_sub (x$1) (d$1)) 2)
    (real_pow (real_sub (x$2) (d$2)) 2) =
    real_add (real_pow (real_sub (f$1) (e$1)) 2)
    (real_pow (real_sub (f$2) (e$2)) 2)
    ==> real_add (real_pow (real_sub (x$1) (a$1)) 2)
    (real_pow (real_sub (x$2) (a$2)) 2) =
    real_add (real_pow (real_sub (c$1) (b$1)) 2)
    (real_pow (real_sub (c$2) (b$2)) 2)
    ==> radical (f$2)
    ==> radical (f$1)
    ==> radical (e$2)
    ==> radical (e$1)
    ==> radical (d$2)
    ==> radical (d$1)
    ==> radical (c$2)
    ==> radical (c$1)
    ==> radical (b$2)
    ==> radical (b$1)
    ==> radical (a$2)
    ==> radical (a$1)
    ==> radical (x$1) /\ radical (x$2) [3]
    proof
      assume ~((a$1 = d$1 /\ a$2 = d$2) /\
               real_add (real_pow (real_sub (c$1) (b$1)) 2)
               (real_pow (real_sub (c$2) (b$2)) 2) =
               real_add (real_pow (real_sub (f$1) (e$1)) 2)
               (real_pow (real_sub (f$2) (e$2)) 2)) [4];
      assume real_add (real_pow (real_sub (x$1) (d$1)) 2)
             (real_pow (real_sub (x$2) (d$2)) 2) =
             real_add (real_pow (real_sub (f$1) (e$1)) 2)
             (real_pow (real_sub (f$2) (e$2)) 2) [5];
      assume real_add (real_pow (real_sub (x$1) (a$1)) 2)
             (real_pow (real_sub (x$2) (a$2)) 2) =
             real_add (real_pow (real_sub (c$1) (b$1)) 2)
             (real_pow (real_sub (c$2) (b$2)) 2) [6];
      assume radical (f$2) [7];
      assume radical (f$1) [8];
      assume radical (e$2) [9];
      assume radical (e$1) [10];
      assume radical (d$2) [11];
      assume radical (d$1) [12];
      assume radical (c$2) [13];
      assume radical (c$1) [14];
      assume radical (b$2) [15];
      assume radical (b$1) [16];
      assume radical (a$2) [17];
      assume radical (a$1) [18];
      radical (a$1)
      ==> radical (a$2)
      ==> radical (b$1)
      ==> radical (b$2)
      ==> radical (c$1)
      ==> radical (c$2)
      ==> radical (d$1)
      ==> radical (d$2)
      ==> radical (e$1)
      ==> radical (e$2)
      ==> radical (f$1)
      ==> radical (f$2)
      ==> real_add (real_pow (real_sub (x$1) (a$1)) 2)
          (real_pow (real_sub (x$2) (a$2)) 2) =
          real_add (real_pow (real_sub (c$1) (b$1)) 2)
          (real_pow (real_sub (c$2) (b$2)) 2)
      ==> real_add (real_pow (real_sub (x$1) (d$1)) 2)
          (real_pow (real_sub (x$2) (d$2)) 2) =
          real_add (real_pow (real_sub (f$1) (e$1)) 2)
          (real_pow (real_sub (f$2) (e$2)) 2)
      ==> ~((a$1 = d$1 /\ a$2 = d$2) /\
            real_add (real_pow (real_sub (c$1) (b$1)) 2)
            (real_pow (real_sub (c$2) (b$2)) 2) =
            real_add (real_pow (real_sub (f$1) (e$1)) 2)
            (real_pow (real_sub (f$2) (e$2)) 2))
      ==> ~(a$1 = d$1 /\
            a$2 = d$2 /\
            real_add (real_pow (real_sub (c$1) (b$1)) 2)
            (real_pow (real_sub (c$2) (b$2)) 2) =
            real_add (real_pow (real_sub (f$1) (e$1)) 2)
            (real_pow (real_sub (f$2) (e$2)) 2)) /\
          real_add (real_pow (real_sub (x$1) (a$1)) 2)
          (real_pow (real_sub (x$2) (a$2)) 2) =
          real_add (real_pow (real_sub (c$1) (b$1)) 2)
          (real_pow (real_sub (c$2) (b$2)) 2) /\
          real_add (real_pow (real_sub (x$1) (d$1)) 2)
          (real_pow (real_sub (x$2) (d$2)) 2) =
          real_add (real_pow (real_sub (f$1) (e$1)) 2)
          (real_pow (real_sub (f$2) (e$2)) 2) [19]
        from CONV_TAC REAL_RING;
      ~(a$1 = d$1 /\
        a$2 = d$2 /\
        real_add (real_pow (real_sub (c$1) (b$1)) 2)
        (real_pow (real_sub (c$2) (b$2)) 2) =
        real_add (real_pow (real_sub (f$1) (e$1)) 2)
        (real_pow (real_sub (f$2) (e$2)) 2)) /\
      real_add (real_pow (real_sub (x$1) (a$1)) 2)
      (real_pow (real_sub (x$2) (a$2)) 2) =
      real_add (real_pow (real_sub (c$1) (b$1)) 2)
      (real_pow (real_sub (c$2) (b$2)) 2) /\
      real_add (real_pow (real_sub (x$1) (d$1)) 2)
      (real_pow (real_sub (x$2) (d$2)) 2) =
      real_add (real_pow (real_sub (f$1) (e$1)) 2)
      (real_pow (real_sub (f$2) (e$2)) 2) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,19;
      radical (a$1) /\
      radical (a$2) /\
      radical
      (real_add (real_pow (real_sub (c$1) (b$1)) 2)
      (real_pow (real_sub (c$2) (b$2)) 2)) /\
      radical (d$1) /\
      radical (d$2) /\
      radical
      (real_add (real_pow (real_sub (f$1) (e$1)) 2)
      (real_pow (real_sub (f$2) (e$2)) 2)) /\
      ~(a$1 = d$1 /\
        a$2 = d$2 /\
        real_add (real_pow (real_sub (c$1) (b$1)) 2)
        (real_pow (real_sub (c$2) (b$2)) 2) =
        real_add (real_pow (real_sub (f$1) (e$1)) 2)
        (real_pow (real_sub (f$2) (e$2)) 2)) /\
      real_add (real_pow (real_sub (x$1) (a$1)) 2)
      (real_pow (real_sub (x$2) (a$2)) 2) =
      real_add (real_pow (real_sub (c$1) (b$1)) 2)
      (real_pow (real_sub (c$2) (b$2)) 2) /\
      real_add (real_pow (real_sub (x$1) (d$1)) 2)
      (real_pow (real_sub (x$2) (d$2)) 2) =
      real_add (real_pow (real_sub (f$1) (e$1)) 2)
      (real_pow (real_sub (f$2) (e$2)) 2) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 6
  (thenl_ CONJ_TAC [then_ RADICAL_TAC (ASM_REWRITE_TAC []); ALL_TAC])),18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,20;
      ?a b c d e f.
          radical a /\
          radical b /\
          radical c /\
          radical d /\
          radical e /\
          radical f /\
          ~(a = d /\ b = e /\ c = f) /\
          real_add (real_pow (real_sub (x$1) a) 2)
          (real_pow (real_sub (x$2) b) 2) =
          c /\
          real_add (real_pow (real_sub (x$1) d) 2)
          (real_pow (real_sub (x$2) e) 2) =
          f [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(a:real^2)$1";
  parse_term "(a:real^2)$2";
  parse_term "((c:real^2)$1 - (b:real^2)$1) pow 2 + (c$2 - b$2) pow 2";
  parse_term "(d:real^2)$1";
  parse_term "(d:real^2)$2";
  parse_term "((f:real^2)$1 - (e:real^2)$1) pow 2 + (f$2 - e$2) pow 2"]),18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RADICAL_SIMULTANEOUS_QUADRATIC_QUADRATIC),18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,22;
    radical (a$1) /\
    radical (a$2) /\
    radical (b$1) /\
    radical (b$2) /\
    radical (c$1) /\
    radical (c$2) /\
    radical (d$1) /\
    radical (d$2) /\
    radical (e$1) /\
    radical (e$2) /\
    radical (f$1) /\
    radical (f$2) /\
    real_add (real_pow (real_sub (x$1) (a$1)) 2)
    (real_pow (real_sub (x$2) (a$2)) 2) =
    real_add (real_pow (real_sub (c$1) (b$1)) 2)
    (real_pow (real_sub (c$2) (b$2)) 2) /\
    real_add (real_pow (real_sub (x$1) (d$1)) 2)
    (real_pow (real_sub (x$2) (d$2)) 2) =
    real_add (real_pow (real_sub (f$1) (e$1)) 2)
    (real_pow (real_sub (f$2) (e$2)) 2) /\
    ~((a$1 = d$1 /\ a$2 = d$2) /\
    real_add (real_pow (real_sub (c$1) (b$1)) 2)
    (real_pow (real_sub (c$2) (b$2)) 2) =
    real_add (real_pow (real_sub (f$1) (e$1)) 2)
    (real_pow (real_sub (f$2) (e$2)) 2))
    ==> radical (x$1) /\ radical (x$2) [23]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
    radical (a$1) /\
    radical (a$2) /\
    radical (b$1) /\
    radical (b$2) /\
    radical (c$1) /\
    radical (c$2) /\
    radical (d$1) /\
    radical (d$2) /\
    radical (e$1) /\
    radical (e$2) /\
    radical (f$1) /\
    radical (f$2) /\
    vector_sub x a dot vector_sub x a = vector_sub c b dot vector_sub c b /\
    vector_sub x d dot vector_sub x d = vector_sub f e dot vector_sub f e /\
    ~(a = d /\
    vector_sub c b dot vector_sub c b = vector_sub f e dot vector_sub f e)
    ==> radical (x$1) /\ radical (x$2) [24] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [CART_EQ;
  FORALL_2;
  dot;
  SUM_2;
  DIMINDEX_2;
  VECTOR_SUB_COMPONENT;
  GSYM REAL_POW_2]),23;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [length; NORM_EQ; collinear3; parallel]),24;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* So constructible points have radical coordinates.                         *)
(* ------------------------------------------------------------------------- *)

let CONSTRUCTIBLE_RADICAL = Miz3_inline.prove
 (`!x. constructible x ==> radical(x$1) /\ radical(x$2)`,
  ("@binding:100/constructible.ml:813:4:CONSTRUCTIBLE_RADICAL:0", {miz|forall x. constructible x ==> radical (x$1) /\ radical (x$2)
proof
  forall (x :real^2).
      rational ((x :real^2)$1) /\ rational ((x :real^2)$2)
      ==> radical ((x :real^2)$1) /\ radical ((x :real^2)$2) [branch]
  proof
    let x be real^2;
    assume rational (x$1) /\ rational (x$2) [hyp];
  qed by ASM_SIMP_TAC [RADICAL_RULES], hyp;
  forall a b c d x.
      (radical (a$1) /\ radical (a$2)) /\
      (radical (b$1) /\ radical (b$2)) /\
      (radical (c$1) /\ radical (c$2)) /\
      (radical (d$1) /\ radical (d$2)) /\
      ~parallel (a,b) (c,d) /\
      is_intersection x (a,b) (c,d)
      ==> radical (x$1) /\ radical (x$2) [branch2]
  proof
    let a b c d x be real^2;
    assume (radical (a$1) /\ radical (a$2)) /\
    (radical (b$1) /\ radical (b$2)) /\
    (radical (c$1) /\ radical (c$2)) /\
    (radical (d$1) /\ radical (d$2)) /\
    ~parallel (a,b) (c,d) /\
    is_intersection x (a,b) (c,d) [hyp2];
    exists a b c d.
        radical (a$1) /\
        radical (a$2) /\
        radical (b$1) /\
        radical (b$2) /\
        radical (c$1) /\
        radical (c$2) /\
        radical (d$1) /\
        radical (d$2) /\
        ~parallel (a,b) (c,d) /\
        is_intersection x (a,b) (c,d) [sufficient2] by ASM_MESON_TAC [], hyp2;
  qed by MATCH_MP_TAC RADICAL_LINE_LINE_INTERSECTION, sufficient2;
  forall a b c d e x.
      (radical (a$1) /\ radical (a$2)) /\
      (radical (b$1) /\ radical (b$2)) /\
      (radical (c$1) /\ radical (c$2)) /\
      (radical (d$1) /\ radical (d$2)) /\
      (radical (e$1) /\ radical (e$2)) /\
      ~(a = b) /\
      collinear3 a x b /\
      length (c,x) = length (d,e)
      ==> radical (x$1) /\ radical (x$2) [branch3]
  proof
    let a b c d e x be real^2;
    assume (radical (a$1) /\ radical (a$2)) /\
    (radical (b$1) /\ radical (b$2)) /\
    (radical (c$1) /\ radical (c$2)) /\
    (radical (d$1) /\ radical (d$2)) /\
    (radical (e$1) /\ radical (e$2)) /\
    ~(a = b) /\
    collinear3 a x b /\
    length (c,x) = length (d,e) [hyp3];
    exists a b c d e.
        radical (a$1) /\
        radical (a$2) /\
        radical (b$1) /\
        radical (b$2) /\
        radical (c$1) /\
        radical (c$2) /\
        radical (d$1) /\
        radical (d$2) /\
        radical (e$1) /\
        radical (e$2) /\
        ~(a = b) /\
        collinear3 a x b /\
        length (c,x) = length (d,e) [sufficient3] by ASM_MESON_TAC [], hyp3;
  qed by MATCH_MP_TAC RADICAL_LINE_CIRCLE_INTERSECTION, sufficient3;
  forall a b c d e f x.
      (radical (a$1) /\ radical (a$2)) /\
      (radical (b$1) /\ radical (b$2)) /\
      (radical (c$1) /\ radical (c$2)) /\
      (radical (d$1) /\ radical (d$2)) /\
      (radical (e$1) /\ radical (e$2)) /\
      (radical (f$1) /\ radical (f$2)) /\
      ~(a = d /\ length (b,c) = length (e,f)) /\
      length (a,x) = length (b,c) /\
      length (d,x) = length (e,f)
      ==> radical (x$1) /\ radical (x$2) [branch4]
  proof
    let a b c d e f x be real^2;
    assume (radical (a$1) /\ radical (a$2)) /\
    (radical (b$1) /\ radical (b$2)) /\
    (radical (c$1) /\ radical (c$2)) /\
    (radical (d$1) /\ radical (d$2)) /\
    (radical (e$1) /\ radical (e$2)) /\
    (radical (f$1) /\ radical (f$2)) /\
    ~(a = d /\ length (b,c) = length (e,f)) /\
    length (a,x) = length (b,c) /\
    length (d,x) = length (e,f) [hyp4];
    exists a b c d e f.
        radical (a$1) /\
        radical (a$2) /\
        radical (b$1) /\
        radical (b$2) /\
        radical (c$1) /\
        radical (c$2) /\
        radical (d$1) /\
        radical (d$2) /\
        radical (e$1) /\
        radical (e$2) /\
        radical (f$1) /\
        radical (f$2) /\
        length (a,x) = length (b,c) /\
        length (d,x) = length (e,f) /\
        ~(a = d /\ length (b,c) = length (e,f)) [sufficient4] by ASM_MESON_TAC [], hyp4;
  qed by MATCH_MP_TAC RADICAL_CIRCLE_CIRCLE_INTERSECTION, sufficient4;
  (forall (x :real^2).
       rational ((x :real^2)$1) /\ rational ((x :real^2)$2)
       ==> radical ((x :real^2)$1) /\ radical ((x :real^2)$2)) /\
  (forall a b c d (x :real^2).
       (radical (a$1) /\ radical (a$2)) /\
       (radical (b$1) /\ radical (b$2)) /\
       (radical (c$1) /\ radical (c$2)) /\
       (radical (d$1) /\ radical (d$2)) /\
       ~parallel (a,b) (c,d) /\
       is_intersection (x :real^2) (a,b) (c,d)
       ==> radical ((x :real^2)$1) /\ radical ((x :real^2)$2)) /\
  (forall a b c d e (x :real^2).
       (radical (a$1) /\ radical (a$2)) /\
       (radical (b$1) /\ radical (b$2)) /\
       (radical (c$1) /\ radical (c$2)) /\
       (radical (d$1) /\ radical (d$2)) /\
       (radical (e$1) /\ radical (e$2)) /\
       ~(a = b) /\
       collinear3 a (x :real^2) b /\
       length (c,(x :real^2)) = length (d,e)
       ==> radical ((x :real^2)$1) /\ radical ((x :real^2)$2)) /\
  (forall a b c d e f (x :real^2).
       (radical (a$1) /\ radical (a$2)) /\
       (radical (b$1) /\ radical (b$2)) /\
       (radical (c$1) /\ radical (c$2)) /\
       (radical (d$1) /\ radical (d$2)) /\
       (radical (e$1) /\ radical (e$2)) /\
       (radical (f$1) /\ radical (f$2)) /\
       ~(a = d /\ length (b,c) = length (e,f)) /\
       length (a,(x :real^2)) = length (b,c) /\
       length (d,(x :real^2)) = length (e,f)
       ==> radical ((x :real^2)$1) /\ radical ((x :real^2)$2)) [sufficient] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4;
qed by MATCH_MP_TAC constructible_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Impossibility of doubling the cube.                                       *)
(* ------------------------------------------------------------------------- *)

let DOUBLE_THE_CUBE_ALGEBRA = Miz3_inline.prove
 (`~(?x. radical x /\ x pow 3 = &2)`,
  ("@binding:100/constructible.ml:826:4:DOUBLE_THE_CUBE_ALGEBRA:0", {miz|~(exists x. radical x /\ x pow 3 = &2)
proof
  now [sufficient]
    let x be real;
    assume radical x [hyp];
    assume x pow 3 = &2 [hyp2];
    thus false
    proof
      (exists x. radical x /\ x pow 3 = &2) /\
      ~(exists x. integer x /\ x pow 3 = &2) [sufficient5]
      proof
        thus exists x. radical x /\ x pow 3 = &2 by ASM_MESON_TAC [], hyp, hyp2;
        thus ~(exists x. integer x /\ x pow 3 = &2)
        proof
          now [sufficient7]
            let x be real;
            assume integer x [hyp3];
            assume x pow 3 = &2 [hyp4];
            thus false
            proof
              abs (x pow 3) = abs (&2) [fact] by AP_TERM `abs`, hyp4;
              now [sufficient10]
                let n be num;
                thus ~(&n pow 3 = abs (&2))
                proof
                  n EXP 3 <= 1 EXP 3 \/ 2 EXP 3 <= n EXP 3 [sufficient12] by (REWRITE_TAC [num_CONV `3`; EXP_MONO_LE; NOT_SUC] THEN ARITH_TAC);
                  ~(n EXP 3 = 2) [sufficient11] by MATCH_MP_TAC
                    (ARITH_RULE
                       `n EXP 3 <= 1 EXP 3 \/ 2 EXP 3 <= n EXP 3 ==> ~(n EXP 3 = 2)`), sufficient12;
                qed by REWRITE_TAC [REAL_ABS_NUM; REAL_OF_NUM_POW; REAL_OF_NUM_EQ], sufficient11;
              end;
              ~(abs x pow 3 = abs (&2)) [sufficient9] by FIRST_X_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [integer])), hyp3, sufficient10;
              abs (x pow 3) = abs (&2) ==> false [sufficient8] by REWRITE_TAC [REAL_ABS_POW], sufficient9;
            qed by MATCH_MP_TAC, sufficient8, fact;
          end;
          ~(exists x. integer x /\ x pow 3 = &2) [sufficient6] by STRIP_TAC, sufficient7;
        qed by POP_ASSUM_LIST (K ALL_TAC), hyp, hyp2, sufficient6;
      end;
      (exists x. radical x /\ x pow 3 + -- &2 = &0) /\
      ~(exists x. integer x /\ x pow 3 + -- &2 = &0) [sufficient4] by REWRITE_TAC [GSYM real_sub; REAL_SUB_0], sufficient5;
      (exists x. radical x /\ x pow 3 + &0 * x pow 2 + &0 * x + -- &2 = &0) /\
      ~(exists x. integer x /\ x pow 3 + &0 * x pow 2 + &0 * x + -- &2 = &0) [sufficient3] by REWRITE_TAC [REAL_MUL_LZERO; REAL_ADD_LID], sufficient4;
      (integer (&0) /\
       integer (&0) /\
       integer (-- &2) /\
       (exists x. radical x /\ x pow 3 + &0 * x pow 2 + &0 * x + -- &2 = &0)
       ==> (exists x.
                integer x /\ x pow 3 + &0 * x pow 2 + &0 * x + -- &2 = &0))
      ==> false [sufficient2] by SIMP_TAC [INTEGER_CLOSED; NOT_IMP], hyp, hyp2, sufficient3;
    qed by MP_TAC
      (SPECL [`&0`; `&0`; `-- &2`]
         CUBIC_ROOT_INTEGER), hyp, hyp2, sufficient2;
  end;
qed by STRIP_TAC, sufficient;
|miz}));;

let DOUBLE_THE_CUBE = Miz3_inline.prove
 (`!x. x pow 3 = &2 ==> ~(constructible(vector[x; &0]))`,
  ("@binding:100/constructible.ml:842:4:DOUBLE_THE_CUBE:0", {miz|forall x. x pow 3 = &2 ==> ~constructible (vector [x; &0])
proof
  let x be real;
  assume x pow 3 = &2 [hyp];
  radical ((vector :(real)list->real^2) [x; &0]$1) /\
  radical ((vector :(real)list->real^2) [x; &0]$2)
  ==> false [sufficient] by (REWRITE_TAC [VECTOR_2; RADICAL_RULES] THEN ASM_MESON_TAC [DOUBLE_THE_CUBE_ALGEBRA]), hyp;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP CONSTRUCTIBLE_RADICAL)), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Impossibility of trisecting                                               *)
(* ------------------------------------------------------------------------- *)

let COS_TRIPLE = Miz3_inline.prove
 (`!x. cos(&3 * x) = &4 * cos(x) pow 3 - &3 * cos(x)`,
  ("@binding:100/constructible.ml:853:4:COS_TRIPLE:0", {miz|forall x. cos (&3 * x) = &4 * cos x pow 3 - &3 * cos x
proof
  let x be real;
  cos x * (cos x * cos x - sin x * sin x) -
  sin x * (sin x * cos x + cos x * sin x) =
  &4 * cos x pow 3 - (cos x + cos x + cos x) [sufficient] by (MP_TAC (SPEC `x:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING);
qed by REWRITE_TAC [REAL_ARITH `&3 * x = x + x + x`; SIN_ADD; COS_ADD], sufficient;
|miz}));;

let COS_PI3 = Miz3_inline.prove
 (`cos(pi / &3) = &1 / &2`,
  ("@binding:100/constructible.ml:859:4:COS_PI3:0", {miz|cos (pi / &3) = &1 / &2
proof
  (--(pi / &2) < pi / &3 /\ pi / &3 < pi / &2 ==> &0 < cos (pi / &3))
  ==> cos (pi / &3) = -- &1
  ==> cos (pi / &3) = &1 / &2 [sufficient5] by (MP_TAC PI_POS THEN REAL_ARITH_TAC);
  cos (pi / &3) = -- &1 ==> cos (pi / &3) = &1 / &2 [sufficient4] by MP_TAC (SPEC `pi / &3` COS_POS_PI), sufficient5;
  cos (pi / &3) = &1 / &2 \/ cos (pi / &3) = -- &1
  ==> cos (pi / &3) = &1 / &2 [sufficient3] by DISCH_THEN (DISJ_CASES_THEN2 ACCEPT_TAC MP_TAC), sufficient4;
  -- &1 = &4 * cos (pi / &3) pow 3 - &3 * cos (pi / &3)
  ==> cos (pi / &3) = &1 / &2 [sufficient2] by REWRITE_TAC
    [REAL_RING
       `-- &1 = &4 * c pow 3 - &3 * c <=> c = &1 / &2 \/ c = -- &1`], sufficient3;
  cos (&3 * pi / &3) = &4 * cos (pi / &3) pow 3 - &3 * cos (pi / &3)
  ==> cos (pi / &3) = &1 / &2 [sufficient] by SIMP_TAC [REAL_DIV_LMUL; REAL_OF_NUM_EQ; ARITH; COS_PI], sufficient2;
qed by MP_TAC (SPEC `pi / &3` COS_TRIPLE), sufficient;
|miz}));;

let TRISECT_60_DEGREES_ALGEBRA = Miz3_inline.prove
 (`~(?x. radical x /\ x pow 3 - &3 * x - &1 = &0)`,
  ("@binding:100/constructible.ml:868:4:TRISECT_60_DEGREES_ALGEBRA:0", {miz|~(exists x. radical x /\ x pow 3 - &3 * x - &1 = &0)
proof
  now [sufficient]
    let x be real;
    assume radical x [hyp];
    assume x pow 3 - &3 * x - &1 = &0 [hyp2];
    thus false
    proof
      (exists x. radical x /\ x pow 3 - &3 * x - &1 = &0) /\
      ~(exists x. integer x /\ x pow 3 - &3 * x - &1 = &0) [sufficient5]
      proof
        thus exists x. radical x /\ x pow 3 - &3 * x - &1 = &0 by ASM_MESON_TAC [], hyp, hyp2;
        thus ~(exists x. integer x /\ x pow 3 - &3 * x - &1 = &0)
        proof
          now [sufficient8]
            let x be real;
            assume integer x [hyp3];
            assume x * (x pow 2 - &3) = &1 [hyp4];
            thus false
            proof
              abs (x * (x pow 2 - &3)) = abs (&1) [fact] by AP_TERM `abs`, hyp4;
              now [sufficient12]
                let n be num;
                thus ~(&n * abs (&n pow 2 - &3) = &1)
                proof
                  ~(&0 * abs (&0 pow 2 - &3) = &1) [branch] by CONV_TAC REAL_RAT_REDUCE_CONV;
                  ~(&1 * abs (&1 pow 2 - &3) = &1) [branch2] by CONV_TAC REAL_RAT_REDUCE_CONV;
                  ~(&(2 + n - 2) * abs (&(2 + n - 2) pow 2 - &3) = &1) [branch3]
                  proof
                    ~((&2 + &(n - 2)) * abs (&(n - 2) pow 2 + &4 * &(n - 2) + &1) = &1) [sufficient14] by (REWRITE_TAC
                      [REAL_OF_NUM_ADD;
                      REAL_OF_NUM_MUL;
                      REAL_OF_NUM_POW;
                      REAL_ABS_NUM;
                      REAL_OF_NUM_EQ;
                      MULT_EQ_1] THEN ARITH_TAC);
                    ~((&2 + &(n - 2)) * abs ((&2 + &(n - 2)) pow 2 - &3) = &1) [sufficient13] by REWRITE_TAC
                      [REAL_ARITH `(&2 + m) pow 2 - &3 = m pow 2 + &4 * m + &1`], sufficient14;
                  qed by REWRITE_TAC [GSYM REAL_OF_NUM_ADD], sufficient13;
                qed by REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC
                  (ARITH_RULE `n = 0 \/ n = 1 \/ n = 2 + (n - 2)`), branch, branch2, branch3;
              end;
              ~(abs x * abs (abs x pow 2 - &3) = &1) [sufficient11] by FIRST_X_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [integer])), hyp3, sufficient12;
              ~(abs x * abs (x pow 2 - &3) = &1) [sufficient10] by ONCE_REWRITE_TAC [GSYM REAL_POW2_ABS], sufficient11;
              abs (x * (x pow 2 - &3)) = abs (&1) ==> false [sufficient9] by REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_NUM], sufficient10;
            qed by MATCH_MP_TAC, sufficient9, fact;
          end;
          ~(exists x. integer x /\ x * (x pow 2 - &3) = &1) [sufficient7] by STRIP_TAC, sufficient8;
          ~(exists x. integer x /\ x * (x pow 2 - &3) = &1) [sufficient6] by POP_ASSUM_LIST (K ALL_TAC), hyp, hyp2, sufficient7;
        qed by REWRITE_TAC
          [REAL_ARITH
             `x pow 3 - &3 * x - &1 = &0 <=> x * (x pow 2 - &3) = &1`], sufficient6;
      end;
      (exists x.
           radical x /\ ((x pow 3 + &0 * x pow 2) + -- &3 * x) + -- &1 = &0) /\
      ~(exists x.
            integer x /\ ((x pow 3 + &0 * x pow 2) + -- &3 * x) + -- &1 = &0) [sufficient4] by REWRITE_TAC [REAL_MUL_LZERO; REAL_ADD_RID; REAL_MUL_LNEG; GSYM real_sub], sufficient5;
      (exists x.
           radical x /\ x pow 3 + &0 * x pow 2 + -- &3 * x + -- &1 = &0) /\
      ~(exists x.
            integer x /\ x pow 3 + &0 * x pow 2 + -- &3 * x + -- &1 = &0) [sufficient3] by REWRITE_TAC [REAL_ADD_ASSOC], sufficient4;
      (integer (&0) /\
       integer (-- &3) /\
       integer (-- &1) /\
       (exists x.
            radical x /\ x pow 3 + &0 * x pow 2 + -- &3 * x + -- &1 = &0)
       ==> (exists x.
                integer x /\ x pow 3 + &0 * x pow 2 + -- &3 * x + -- &1 = &0))
      ==> false [sufficient2] by SIMP_TAC [INTEGER_CLOSED; NOT_IMP], hyp, hyp2, sufficient3;
    qed by MP_TAC
      (SPECL [`&0`; `-- &3`; `-- &1`]
         CUBIC_ROOT_INTEGER), hyp, hyp2, sufficient2;
  end;
qed by STRIP_TAC, sufficient;
|miz}));;

let TRISECT_60_DEGREES = Miz3_inline.prove
 (`!y. ~(constructible(vector[cos(pi / &9); y]))`,
  ("@binding:100/constructible.ml:889:4:TRISECT_60_DEGREES:0", {miz|forall y. ~constructible (vector [cos (pi / &9); y])
proof
  let y be real;
  now [sufficient4]
    assume radical (cos (pi / &9)) [hyp];
    thus false
    proof
      ~((&2 * cos (pi / &9)) pow 3 - &3 * &2 * cos (pi / &9) - &1 = &0) [sufficient7] by ASM_MESON_TAC [TRISECT_60_DEGREES_ALGEBRA; RADICAL_RULES], hyp;
      ~(&1 / &2 = &4 * cos (pi / &9) pow 3 - &3 * cos (pi / &9)) [sufficient6] by REWRITE_TAC
        [REAL_ARITH
           `&1 / &2 = &4 * c pow 3 - &3 * c <=>
          (&2 * c) pow 3 - &3 * (&2 * c) - &1 = &0`], sufficient7;
      cos (&3 * pi / &9) = &4 * cos (pi / &9) pow 3 - &3 * cos (pi / &9)
      ==> false [sufficient5] by SIMP_TAC [REAL_ARITH `&3 * x / &9 = x / &3`; COS_PI3], hyp, sufficient6;
    qed by MP_TAC (SPEC `pi / &9` COS_TRIPLE), hyp, sufficient5;
  end;
  ~radical (cos (pi / &9)) [sufficient3] by DISCH_TAC, sufficient4;
  radical ((vector :(real)list->real^2) [cos (pi / &9); y]$1) ==> false [sufficient2] by REWRITE_TAC [VECTOR_2], sufficient3;
  radical ((vector :(real)list->real^2) [cos (pi / &9); y]$1) /\
  radical ((vector :(real)list->real^2) [cos (pi / &9); y]$2)
  ==> false [sufficient] by DISCH_THEN ((o) MP_TAC CONJUNCT1), sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP CONSTRUCTIBLE_RADICAL)), sufficient;
|miz}));;

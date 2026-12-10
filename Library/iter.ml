(* ========================================================================= *)
(* Iterated application of a function, ITER n f x = f^n(x).                  *)
(*                                                                           *)
(* (c) Marco Maggesi, Graziano Gentili and Gianni Ciolli, 2008.              *)
(* ========================================================================= *)

let ITER = define
  `(!f. ITER 0 f x = x) /\
   (!f n. ITER (SUC n) f x = f (ITER n f x))`;;

let ITER_POINTLESS = Miz3_inline.prove
  (`(!f. ITER 0 f = I) /\
    (!f n. ITER (SUC n) f = f o ITER n f)`,
   ("@binding:Library/iter.ml:11:4:ITER_POINTLESS:0", {miz|(!(f:?156975->?156975).
     (ITER:num->(?156975->?156975)->?156975->?156975) 0
     (f:?156975->?156975) =
     (I:?156975->?156975)) /\
(!(f:?156998->?156998) (n:num).
     (ITER:num->(?156998->?156998)->?156998->?156998)
     ((SUC:num->num) (n:num))
     (f:?156998->?156998) =
     (f:?156998->?156998) o
     (ITER:num->(?156998->?156998)->?156998->?156998) (n:num)
     (f:?156998->?156998)) [1] by REWRITE_TAC [FUN_EQ_THM; I_THM; o_THM; ITER];
|miz}));;

let ITER_ALT = Miz3_inline.prove
  (`(!f x. ITER 0 f x = x) /\
    (!f n x. ITER (SUC n) f x = ITER n f (f x))`,
   ("@binding:Library/iter.ml:16:4:ITER_ALT:0", {miz|(!(f:?157010->?157010) (x:?157010).
     (ITER:num->(?157010->?157010)->?157010->?157010) 0
     (f:?157010->?157010)
     (x:?157010) =
     (x:?157010)) /\
(!(f:?157041->?157041) (n:num) (x:?157041).
     (ITER:num->(?157041->?157041)->?157041->?157041)
     ((SUC:num->num) (n:num))
     (f:?157041->?157041)
     (x:?157041) =
     (ITER:num->(?157041->?157041)->?157041->?157041) (n:num)
     (f:?157041->?157041)
     ((f:?157041->?157041) (x:?157041))) [1]
proof
  !(f:?157041->?157041) (n:num) (x:?157041).
      (f:?157041->?157041)
      ((ITER:num->(?157041->?157041)->?157041->?157041) (n:num)
       (f:?157041->?157041)
      (x:?157041)) =
      (ITER:num->(?157041->?157041)->?157041->?157041) (n:num)
      (f:?157041->?157041)
      ((f:?157041->?157041) (x:?157041)) [2]
  proof
    let f be ?157041->?157041;
    !(x:?157041).
        (f:?157041->?157041)
        ((ITER:num->(?157041->?157041)->?157041->?157041) 0
         (f:?157041->?157041)
        (x:?157041)) =
        (ITER:num->(?157041->?157041)->?157041->?157041) 0
        (f:?157041->?157041)
        ((f:?157041->?157041) (x:?157041)) [3] by ASM_REWRITE_TAC [ITER];
    !(n:num).
        (!(x:?157041).
             (f:?157041->?157041)
             ((ITER:num->(?157041->?157041)->?157041->?157041) (n:num)
              (f:?157041->?157041)
             (x:?157041)) =
             (ITER:num->(?157041->?157041)->?157041->?157041) (n:num)
             (f:?157041->?157041)
             ((f:?157041->?157041) (x:?157041)))
        ==> (!(x:?157041).
                 (f:?157041->?157041)
                 ((ITER:num->(?157041->?157041)->?157041->?157041)
                  ((SUC:num->num) (n:num))
                  (f:?157041->?157041)
                 (x:?157041)) =
                 (ITER:num->(?157041->?157041)->?157041->?157041)
                 ((SUC:num->num) (n:num))
                 (f:?157041->?157041)
                 ((f:?157041->?157041) (x:?157041))) [4]
    proof
      let n be num;
      assume !(x:?157041).
                 (f:?157041->?157041)
                 ((ITER:num->(?157041->?157041)->?157041->?157041)
                  (n:num)
                  (f:?157041->?157041)
                 (x:?157041)) =
                 (ITER:num->(?157041->?157041)->?157041->?157041)
                 (n:num)
                 (f:?157041->?157041)
                 ((f:?157041->?157041) (x:?157041)) [5];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ITER]),5;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ITER]),2;
|miz}));;

let ITER_ALT_POINTLESS = Miz3_inline.prove
  (`(!f. ITER 0 f = I) /\
    (!f n. ITER (SUC n) f = ITER n f o f)`,
   ("@binding:Library/iter.ml:22:4:ITER_ALT_POINTLESS:0", {miz|(!(f:?157055->?157055).
     (ITER:num->(?157055->?157055)->?157055->?157055) 0
     (f:?157055->?157055) =
     (I:?157055->?157055)) /\
(!(f:?157078->?157078) (n:num).
     (ITER:num->(?157078->?157078)->?157078->?157078)
     ((SUC:num->num) (n:num))
     (f:?157078->?157078) =
     (ITER:num->(?157078->?157078)->?157078->?157078) (n:num)
     (f:?157078->?157078) o
     (f:?157078->?157078)) [1] by REWRITE_TAC [FUN_EQ_THM; I_THM; o_THM; ITER_ALT];
|miz}));;

let ITER_1 = Miz3_inline.prove
 (`!f x. ITER 1 f x = f x`,
  ("@binding:Library/iter.ml:27:4:ITER_1:0", {miz|!(f:?157096->?157096) (x:?157096).
    (ITER:num->(?157096->?157096)->?157096->?157096) 1
    (f:?157096->?157096)
    (x:?157096) =
    (f:?157096->?157096) (x:?157096) [1] by REWRITE_TAC [num_CONV (parse_term "1"); ITER];
|miz}));;

let ITER_ADD = Miz3_inline.prove
  (`!f n m x. ITER n f (ITER m f x) = ITER (n + m) f x`,
   ("@binding:Library/iter.ml:31:4:ITER_ADD:0", {miz|!(f:?157114->?157114) (n:num) (m:num) (x:?157114).
    (ITER:num->(?157114->?157114)->?157114->?157114) (n:num)
    (f:?157114->?157114)
    ((ITER:num->(?157114->?157114)->?157114->?157114) (m:num)
     (f:?157114->?157114)
    (x:?157114)) =
    (ITER:num->(?157114->?157114)->?157114->?157114)
    ((n:num) + (m:num))
    (f:?157114->?157114)
    (x:?157114) [1]
proof
  let f be ?157114->?157114;
  !(m:num) (x:?157114).
      (ITER:num->(?157114->?157114)->?157114->?157114) 0
      (f:?157114->?157114)
      ((ITER:num->(?157114->?157114)->?157114->?157114) (m:num)
       (f:?157114->?157114)
      (x:?157114)) =
      (ITER:num->(?157114->?157114)->?157114->?157114) (0 + (m:num))
      (f:?157114->?157114)
      (x:?157114) [2] by ASM_REWRITE_TAC [ITER; ADD];
  !(n:num).
      (!(m:num) (x:?157114).
           (ITER:num->(?157114->?157114)->?157114->?157114) (n:num)
           (f:?157114->?157114)
           ((ITER:num->(?157114->?157114)->?157114->?157114) (m:num)
            (f:?157114->?157114)
           (x:?157114)) =
           (ITER:num->(?157114->?157114)->?157114->?157114)
           ((n:num) + (m:num))
           (f:?157114->?157114)
           (x:?157114))
      ==> (!(m:num) (x:?157114).
               (ITER:num->(?157114->?157114)->?157114->?157114)
               ((SUC:num->num) (n:num))
               (f:?157114->?157114)
               ((ITER:num->(?157114->?157114)->?157114->?157114)
                (m:num)
                (f:?157114->?157114)
               (x:?157114)) =
               (ITER:num->(?157114->?157114)->?157114->?157114)
               ((SUC:num->num) (n:num) + (m:num))
               (f:?157114->?157114)
               (x:?157114)) [3]
  proof
    let n be num;
    assume !(m:num) (x:?157114).
               (ITER:num->(?157114->?157114)->?157114->?157114) (n:num)
               (f:?157114->?157114)
               ((ITER:num->(?157114->?157114)->?157114->?157114)
                (m:num)
                (f:?157114->?157114)
               (x:?157114)) =
               (ITER:num->(?157114->?157114)->?157114->?157114)
               ((n:num) + (m:num))
               (f:?157114->?157114)
               (x:?157114) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ITER; ADD]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let ITER_ADD_POINTLESS = Miz3_inline.prove
 (`!m n. ITER (m + n) f = ITER m f o ITER n f`,
  ("@binding:Library/iter.ml:35:4:ITER_ADD_POINTLESS:0", {miz|parameter f be ?157160->?157160;
!(m:num) (n:num).
    (ITER:num->(?157160->?157160)->?157160->?157160)
    ((m:num) + (n:num))
    (f:?157160->?157160) =
    (ITER:num->(?157160->?157160)->?157160->?157160) (m:num)
    (f:?157160->?157160) o
    (ITER:num->(?157160->?157160)->?157160->?157160) (n:num)
    (f:?157160->?157160) [1] by REWRITE_TAC [FUN_EQ_THM; o_THM; ITER_ADD];
|miz}));;

let ITER_MUL = Miz3_inline.prove
  (`!f n m x. ITER n (ITER m f) x = ITER (n * m) f x`,
   ("@binding:Library/iter.ml:39:4:ITER_MUL:0", {miz|!(f:?157187->?157187) (n:num) (m:num) (x:?157187).
    (ITER:num->(?157187->?157187)->?157187->?157187) (n:num)
    ((ITER:num->(?157187->?157187)->?157187->?157187) (m:num)
    (f:?157187->?157187))
    (x:?157187) =
    (ITER:num->(?157187->?157187)->?157187->?157187)
    ((n:num) * (m:num))
    (f:?157187->?157187)
    (x:?157187) [1]
proof
  let f be ?157187->?157187;
  !(m:num) (x:?157187).
      (ITER:num->(?157187->?157187)->?157187->?157187) 0
      ((ITER:num->(?157187->?157187)->?157187->?157187) (m:num)
      (f:?157187->?157187))
      (x:?157187) =
      (ITER:num->(?157187->?157187)->?157187->?157187) (0 * (m:num))
      (f:?157187->?157187)
      (x:?157187) [2] by ASM_REWRITE_TAC [ITER; MULT; ITER_ADD; ADD_AC];
  !(n:num).
      (!(m:num) (x:?157187).
           (ITER:num->(?157187->?157187)->?157187->?157187) (n:num)
           ((ITER:num->(?157187->?157187)->?157187->?157187) (m:num)
           (f:?157187->?157187))
           (x:?157187) =
           (ITER:num->(?157187->?157187)->?157187->?157187)
           ((n:num) * (m:num))
           (f:?157187->?157187)
           (x:?157187))
      ==> (!(m:num) (x:?157187).
               (ITER:num->(?157187->?157187)->?157187->?157187)
               ((SUC:num->num) (n:num))
               ((ITER:num->(?157187->?157187)->?157187->?157187)
                (m:num)
               (f:?157187->?157187))
               (x:?157187) =
               (ITER:num->(?157187->?157187)->?157187->?157187)
               ((SUC:num->num) (n:num) * (m:num))
               (f:?157187->?157187)
               (x:?157187)) [3]
  proof
    let n be num;
    assume !(m:num) (x:?157187).
               (ITER:num->(?157187->?157187)->?157187->?157187) (n:num)
               ((ITER:num->(?157187->?157187)->?157187->?157187)
                (m:num)
               (f:?157187->?157187))
               (x:?157187) =
               (ITER:num->(?157187->?157187)->?157187->?157187)
               ((n:num) * (m:num))
               (f:?157187->?157187)
               (x:?157187) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ITER; MULT; ITER_ADD; ADD_AC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let ITER_FIXPOINT = Miz3_inline.prove
  (`!f n x. f x = x ==> ITER n f x = x`,
   ("@binding:Library/iter.ml:44:4:ITER_FIXPOINT:0", {miz|!(f:?157210->?157210) (n:num) (x:?157210).
    (f:?157210->?157210) (x:?157210) = (x:?157210)
    ==> (ITER:num->(?157210->?157210)->?157210->?157210) (n:num)
        (f:?157210->?157210)
        (x:?157210) =
        (x:?157210) [1]
proof
  let f be ?157210->?157210;
  !(x:?157210).
      (f:?157210->?157210) (x:?157210) = (x:?157210)
      ==> (ITER:num->(?157210->?157210)->?157210->?157210) 0
          (f:?157210->?157210)
          (x:?157210) =
          (x:?157210) [2] by ASM_SIMP_TAC [ITER_ALT];
  !(n:num).
      (!(x:?157210).
           (f:?157210->?157210) (x:?157210) = (x:?157210)
           ==> (ITER:num->(?157210->?157210)->?157210->?157210) (n:num)
               (f:?157210->?157210)
               (x:?157210) =
               (x:?157210))
      ==> (!(x:?157210).
               (f:?157210->?157210) (x:?157210) = (x:?157210)
               ==> (ITER:num->(?157210->?157210)->?157210->?157210)
                   ((SUC:num->num) (n:num))
                   (f:?157210->?157210)
                   (x:?157210) =
                   (x:?157210)) [3]
  proof
    let n be num;
    assume !(x:?157210).
               (f:?157210->?157210) (x:?157210) = (x:?157210)
               ==> (ITER:num->(?157210->?157210)->?157210->?157210)
                   (n:num)
                   (f:?157210->?157210)
                   (x:?157210) =
                   (x:?157210) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [ITER_ALT]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Existence of "order" or "characteristic" in a general setting.            *)
(* ------------------------------------------------------------------------- *)

let ORDER_EXISTENCE_GEN = Miz3_inline.prove
 (`!P f:num->A.
         P(f 0) /\ (!m n. P(f m) /\ ~(m = 0) ==> (P(f(m + n)) <=> P(f n)))
         ==> ?d. !n. P(f n) <=> d divides n`,
  ("@binding:Library/iter.ml:52:4:ORDER_EXISTENCE_GEN:0", {miz|!(P:A->bool) (f:num->A).
    (P:A->bool) ((f:num->A) 0) /\
    (!(m:num) (n:num).
         (P:A->bool) ((f:num->A) (m:num)) /\ ~((m:num) = 0)
         ==> (P:A->bool) ((f:num->A) ((m:num) + (n:num))) =
             (P:A->bool) ((f:num->A) (n:num)))
    ==> (?(d:num).
             !(n:num).
                 (P:A->bool) ((f:num->A) (n:num)) =
                 (num_divides:num->num->bool) (d:num) (n:num)) [1]
proof
  !(P:A->bool) (f:num->A).
      (!(m:num) (n:num).
           (P:A->bool) ((f:num->A) (m:num)) /\ ~((m:num) = 0)
           ==> (P:A->bool) ((f:num->A) ((m:num) + (n:num))) =
               (P:A->bool) ((f:num->A) (n:num)))
      ==> (P:A->bool) ((f:num->A) 0)
      ==> (?(d:num).
               !(n:num).
                   (P:A->bool) ((f:num->A) (n:num)) =
                   (num_divides:num->num->bool) (d:num) (n:num)) [2]
  proof
    let P be A->bool;
    let f be num->A;
    assume !(m:num) (n:num).
               (P:A->bool) ((f:num->A) (m:num)) /\ ~((m:num) = 0)
               ==> (P:A->bool) ((f:num->A) ((m:num) + (n:num))) =
                   (P:A->bool) ((f:num->A) (n:num)) [3];
    assume (P:A->bool) ((f:num->A) 0) [4];
    (!(n:num). ~((n:num) = 0) ==> ~(P:A->bool) ((f:num->A) (n:num)))
    ==> (?(d:num).
             !(n:num).
                 (P:A->bool) ((f:num->A) (n:num)) =
                 (num_divides:num->num->bool) (d:num) (n:num)) [5]
    proof
      assume !(n:num).
                 ~((n:num) = 0) ==> ~(P:A->bool) ((f:num->A) (n:num)) [6];
      !(n:num). (P:A->bool) ((f:num->A) (n:num)) = (n:num) = 0 [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,3,6;
      !(n:num).
          (P:A->bool) ((f:num->A) (n:num)) =
          (num_divides:num->num->bool) 0 (n:num) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NUMBER_RULE (parse_term "0 divides n <=> n = 0")]),4,3,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),4,3,6,8;
    ~(!(n:num). ~((n:num) = 0) ==> ~(P:A->bool) ((f:num->A) (n:num)))
    ==> (?(d:num).
             !(n:num).
                 (P:A->bool) ((f:num->A) (n:num)) =
                 (num_divides:num->num->bool) (d:num) (n:num)) [9]
    proof
      assume ~(!(n:num).
                   ~((n:num) = 0) ==> ~(P:A->bool) ((f:num->A) (n:num))) [10];
      !(d:num).
          ~(~((d:num) = 0) ==> ~(P:A->bool) ((f:num->A) (d:num))) /\
          (!(m:num).
               (m:num) < (d:num)
               ==> ~ ~(~((m:num) = 0)
                       ==> ~(P:A->bool) ((f:num->A) (m:num))))
          ==> (!(n':num).
                   (P:A->bool) ((f:num->A) (n':num)) =
                   (num_divides:num->num->bool) (d:num) (n':num)) [11]
      proof
        let d be num;
        (!(m:num).
             ~((m:num) = 0) /\ (m:num) < (d:num)
             ==> ~(P:A->bool) ((f:num->A) (m:num)))
        ==> (P:A->bool) ((f:num->A) (d:num))
        ==> ~((d:num) = 0)
        ==> (!(n':num).
                 (P:A->bool) ((f:num->A) (n':num)) =
                 (num_divides:num->num->bool) (d:num) (n':num)) [12]
        proof
          assume !(m:num).
                     ~((m:num) = 0) /\ (m:num) < (d:num)
                     ==> ~(P:A->bool) ((f:num->A) (m:num)) [13];
          assume (P:A->bool) ((f:num->A) (d:num)) [14];
          assume ~((d:num) = 0) [15];
          !(n:num).
              (!(m:num).
                   (m:num) < (n:num)
                   ==> (P:A->bool) ((f:num->A) (m:num)) =
                       (num_divides:num->num->bool) (d:num) (m:num))
              ==> (P:A->bool) ((f:num->A) (n:num)) =
                  (num_divides:num->num->bool) (d:num) (n:num) [16]
          proof
            let n be num;
            (!(m:num).
                 (m:num) < (n:num)
                 ==> (P:A->bool) ((f:num->A) (m:num)) =
                     (num_divides:num->num->bool) (d:num) (m:num))
            ==> (P:A->bool) ((f:num->A) (n:num)) =
                (num_divides:num->num->bool) (d:num) (n:num) [17]
            proof
              assume !(m:num).
                         (m:num) < (n:num)
                         ==> (P:A->bool) ((f:num->A) (m:num)) =
                             (num_divides:num->num->bool) (d:num)
                             (m:num) [18];
              (n:num) = 0
              ==> (P:A->bool) ((f:num->A) (n:num)) =
                  (num_divides:num->num->bool) (d:num) (n:num) [19]
              proof
                assume (n:num) = 0 [20];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NUMBER_RULE (parse_term "n divides 0")]),4,3,15,14,13,18,20;
              ~((n:num) = 0)
              ==> (P:A->bool) ((f:num->A) (n:num)) =
                  (num_divides:num->num->bool) (d:num) (n:num) [21]
              proof
                assume ~((n:num) = 0) [22];
                (d:num) <= (n:num)
                ==> (P:A->bool) ((f:num->A) (n:num)) =
                    (num_divides:num->num->bool) (d:num) (n:num) [23]
                proof
                  assume (d:num) <= (n:num) [24];
                  (n:num) = (n:num) - (d:num) + (d:num) [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,15,14,13,18,22,24;
                  !(m:num).
                      (n:num) - (d:num) = (m:num)
                      ==> (P:A->bool) ((f:num->A) ((m:num) + (d:num))) =
                          (num_divides:num->num->bool) (d:num)
                          ((m:num) + (d:num)) [26]
                  proof
                    let m be num;
                    assume (n:num) - (d:num) = (m:num) [27];
                    (m:num) < (n:num) [28]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,15,14,13,22,24,27;
                    (P:A->bool) ((f:num->A) (m:num)) =
                    (num_divides:num->num->bool) (d:num) (m:num)
                    ==> (P:A->bool) ((f:num->A) ((m:num) + (d:num))) =
                        (num_divides:num->num->bool) (d:num) (m:num) [29]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ADD_SYM]),4,3,15,14,13,22,24,27;
                    ((m:num) < (n:num)
                     ==> (P:A->bool) ((f:num->A) (m:num)) =
                         (num_divides:num->num->bool) (d:num) (m:num))
                    ==> (P:A->bool) ((f:num->A) ((m:num) + (d:num))) =
                        (num_divides:num->num->bool) (d:num) (m:num) [30]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,15,14,13,22,24,27,28,29;
                    (P:A->bool) ((f:num->A) ((m:num) + (d:num))) =
                    (num_divides:num->num->bool) (d:num) (m:num) [31]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),4,3,15,14,13,18,22,24,27,30;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [NUMBER_RULE (parse_term "(d:num) divides m + d <=> d divides m")]),4,3,15,14,13,18,22,24,27,31;
                  (P:A->bool)
                  ((f:num->A) ((n:num) - (d:num) + (d:num))) =
                  (num_divides:num->num->bool) (d:num)
                  ((n:num) - (d:num) + (d:num)) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "m:num = n - d")),4,3,15,14,13,18,22,24,26;
                  (P:A->bool) ((f:num->A) (n:num)) =
                  (num_divides:num->num->bool) (d:num) (n:num) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "n:num = (n - d) + d") SUBST1_TAC),4,3,15,14,13,18,22,24,25,32;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,15,14,13,18,22,24,33;
                ~((d:num) <= (n:num))
                ==> (P:A->bool) ((f:num->A) (n:num)) =
                    (num_divides:num->num->bool) (d:num) (n:num) [34]
                proof
                  assume ~((d:num) <= (n:num)) [35];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NOT_LT; DIVIDES_LE]),4,3,15,14,13,18,22,35;
                (P:A->bool) ((f:num->A) (n:num)) =
                (num_divides:num->num->bool) (d:num) (n:num) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "d <= n:num")),4,3,15,14,13,18,22,23,34;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,15,14,13,18,22,36;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,3,15,14,13,18,19,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,15,14,13,17;
          !(n':num).
              (!(m:num).
                   (m:num) < (n':num)
                   ==> (P:A->bool) ((f:num->A) (m:num)) =
                       (num_divides:num->num->bool) (d:num) (m:num))
              ==> (P:A->bool) ((f:num->A) (n':num)) =
                  (num_divides:num->num->bool) (d:num) (n':num) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),4,3,15,14,13,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC num_WF),4,3,15,14,13,37;
        (~((d:num) = 0) /\ (P:A->bool) ((f:num->A) (d:num))) /\
        (!(m:num).
             ~((m:num) = 0) /\ (m:num) < (d:num)
             ==> ~(P:A->bool) ((f:num->A) (m:num)))
        ==> (!(n':num).
                 (P:A->bool) ((f:num->A) (n':num)) =
                 (num_divides:num->num->bool) (d:num) (n':num)) [38]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,12;
        (~((d:num) = 0) /\ (P:A->bool) ((f:num->A) (d:num))) /\
        (!(m:num).
             (m:num) < (d:num)
             ==> ~((m:num) = 0)
             ==> ~(P:A->bool) ((f:num->A) (m:num)))
        ==> (!(n':num).
                 (P:A->bool) ((f:num->A) (n':num)) =
                 (num_divides:num->num->bool) (d:num) (n':num)) [39]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM IMP_CONJ_ALT]),4,3,38;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_IMP]),4,3,39;
      !(n:num).
          ~(~((n:num) = 0) ==> ~(P:A->bool) ((f:num->A) (n:num))) /\
          (!(m:num).
               (m:num) < (n:num)
               ==> ~ ~(~((m:num) = 0)
                       ==> ~(P:A->bool) ((f:num->A) (m:num))))
          ==> (!(n':num).
                   (P:A->bool) ((f:num->A) (n':num)) =
                   (num_divides:num->num->bool) (n:num) (n':num)) [40]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "d:num")),4,3,11;
      (?(n:num).
           ~(~((n:num) = 0) ==> ~(P:A->bool) ((f:num->A) (n:num))) /\
           (!(m:num).
                (m:num) < (n:num)
                ==> ~ ~(~((m:num) = 0)
                        ==> ~(P:A->bool) ((f:num->A) (m:num)))))
      ==> (?(d:num).
               !(n:num).
                   (P:A->bool) ((f:num->A) (n:num)) =
                   (num_divides:num->num->bool) (d:num) (n:num)) [41]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,40;
      (?(n:num).
           ~(~((n:num) = 0) ==> ~(P:A->bool) ((f:num->A) (n:num))))
      ==> (?(d:num).
               !(n:num).
                   (P:A->bool) ((f:num->A) (n:num)) =
                   (num_divides:num->num->bool) (d:num) (n:num)) [42]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [num_WOP]),4,3,41;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_FORALL_THM]))),4,3,10,42;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "!n. ~(n = 0) ==> ~P(f n:A)")),4,3,5,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ORDER_EXISTENCE_ITER = Miz3_inline.prove
 (`!R f z:A.
        R z z /\
        (!x y. R x y ==> R y x) /\
        (!x y z. R x y /\ R y z ==> R x z) /\
        (!x y. R x y ==> R (f x) (f y))
        ==> ?d. !n. R (ITER n f z) z <=> d divides n`,
  ("@binding:Library/iter.ml:75:4:ORDER_EXISTENCE_ITER:0", {miz|!(R:A->A->bool) (f:A->A) (z:A).
    (R:A->A->bool) (z:A) (z:A) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
         ==> (R:A->A->bool) (x:A) (z:A)) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A)
         ==> (R:A->A->bool) ((f:A->A) (x:A)) ((f:A->A) (y:A)))
    ==> (?(d:num).
             !(n:num).
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                 (z:A) =
                 (num_divides:num->num->bool) (d:num) (n:num)) [1]
proof
  !(R:A->A->bool) (f:A->A) (z:A).
      (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A)
           ==> (R:A->A->bool) ((f:A->A) (x:A)) ((f:A->A) (y:A)))
      ==> (!(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A))
      ==> (!(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (R:A->A->bool) (y:A) (x:A))
      ==> (R:A->A->bool) (z:A) (z:A)
      ==> (?(d:num).
               !(n:num).
                   (R:A->A->bool)
                   ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                   (z:A) =
                   (num_divides:num->num->bool) (d:num) (n:num)) [2]
  proof
    let R be A->A->bool;
    let f be A->A;
    let z be A;
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (R:A->A->bool) ((f:A->A) (x:A)) ((f:A->A) (y:A)) [3];
    assume !(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A) [4];
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (R:A->A->bool) (y:A) (x:A) [5];
    assume (R:A->A->bool) (z:A) (z:A) [6];
    !(m:num).
        (R:A->A->bool)
        ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
        (z:A) /\
        ~((m:num) = 0)
        ==> (!(n:num).
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) ((m:num) + (n:num)) (f:A->A)
                 (z:A))
                 (z:A) =
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                 (z:A)) [7]
    proof
      let m be num;
      ~((m:num) = 0)
      ==> (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
          (z:A)
      ==> (!(n:num).
               (R:A->A->bool)
               ((ITER:num->(A->A)->A->A) ((m:num) + (n:num)) (f:A->A)
               (z:A))
               (z:A) =
               (R:A->A->bool)
               ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
               (z:A)) [8]
      proof
        assume ~((m:num) = 0) [9];
        assume (R:A->A->bool)
               ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
               (z:A) [10];
        (R:A->A->bool)
        ((ITER:num->(A->A)->A->A) 0 (f:A->A)
        ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A)))
        ((ITER:num->(A->A)->A->A) 0 (f:A->A) (z:A)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ITER]),6,5,4,3,10,9;
        !(n:num).
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A)
            ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A)))
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
            ==> (R:A->A->bool)
                ((ITER:num->(A->A)->A->A) ((SUC:num->num) (n:num))
                 (f:A->A)
                ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A)))
                ((ITER:num->(A->A)->A->A) ((SUC:num->num) (n:num))
                 (f:A->A)
                (z:A)) [12]
        proof
          let n be num;
          assume (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (n:num) (f:A->A)
                 ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A)))
                 ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) [13];
          (R:A->A->bool)
          ((f:A->A)
          ((ITER:num->(A->A)->A->A) (n:num) (f:A->A)
          ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))))
          ((f:A->A) ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,10,9,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ITER]),6,5,4,3,10,9,13,14;
        !(n:num).
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A)
            ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A)))
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),6,5,4,3,10,9,11,12;
        (!(x:A) (y:A).
             (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
        (!(x:A) (y:A) (z:A).
             (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
             ==> (R:A->A->bool) (x:A) (z:A)) /\
        (!(n:num).
             (R:A->A->bool)
             ((ITER:num->(A->A)->A->A) (n:num) (f:A->A)
             ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A)))
             ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,10,9,15;
        (!(a:num->A) (b:num->A).
             (!(x:A) (y:A).
                  (R:A->A->bool) (x:A) (y:A)
                  ==> (R:A->A->bool) (y:A) (x:A)) /\
             (!(x:A) (y:A) (z:A).
                  (R:A->A->bool) (x:A) (y:A) /\
                  (R:A->A->bool) (y:A) (z:A)
                  ==> (R:A->A->bool) (x:A) (z:A)) /\
             (!(n:num).
                  (R:A->A->bool) ((a:num->A) (n:num))
                  ((b:num->A) (n:num)))
             ==> (!(n:num).
                      (R:A->A->bool) ((a:num->A) (n:num)) (z:A) =
                      (R:A->A->bool) ((b:num->A) (n:num)) (z:A)))
        ==> (!(n:num).
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (n:num) (f:A->A)
                 ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A)))
                 (z:A) =
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                 (z:A)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),6,5,4,3,10,9,16;
        !(n:num).
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A)
            ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A)))
            (z:A) =
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
            (z:A) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (MESON []
     (parse_term
        "!a b:num->A. (!x y. R x y ==> R y x) /\\\n          (!x y z. R x y /\\ R y z ==> R x z) /\\\n          (!n. R (a n) (b n))\n          ==> (!n. R (a n) z <=> R (b n) z)"))),6,5,4,3,10,9,17;
        !(n:num).
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) ((n:num) + (m:num)) (f:A->A)
            (z:A))
            (z:A) =
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
            (z:A) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ITER_ADD]),6,5,4,3,10,9,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),6,5,4,3,10,9,19;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,8;
    !(m:num) (n:num).
        (R:A->A->bool)
        ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
        (z:A) /\
        ~((m:num) = 0)
        ==> (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) ((m:num) + (n:num)) (f:A->A)
            (z:A))
            (z:A) =
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
            (z:A) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),6,5,4,3,7;
    ((!(m:num) (n:num).
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
          (z:A) /\
          ~((m:num) = 0)
          ==> (R:A->A->bool)
              ((ITER:num->(A->A)->A->A) ((m:num) + (n:num)) (f:A->A)
              (z:A))
              (z:A) =
              (R:A->A->bool)
              ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
              (z:A))
     ==> (?(d:num).
              !(n:num).
                  (R:A->A->bool)
                  ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                  (z:A) =
                  (num_divides:num->num->bool) (d:num) (n:num)))
    ==> (?(d:num).
             !(n:num).
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                 (z:A) =
                 (num_divides:num->num->bool) (d:num) (n:num)) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),6,5,4,3,20;
    ((\(x:A). (R:A->A->bool) (x:A) (z:A))
     ((\(n:num). (ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) 0) /\
     (!(m:num) (n:num).
          (\(x:A). (R:A->A->bool) (x:A) (z:A))
          ((\(n:num). (ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
          (m:num)) /\
          ~((m:num) = 0)
          ==> (\(x:A). (R:A->A->bool) (x:A) (z:A))
              ((\(n:num).
                    (ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
              ((m:num) + (n:num))) =
              (\(x:A). (R:A->A->bool) (x:A) (z:A))
              ((\(n:num).
                    (ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
              (n:num)))
     ==> (?(d:num).
              !(n:num).
                  (\(x:A). (R:A->A->bool) (x:A) (z:A))
                  ((\(n:num).
                        (ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                  (n:num)) =
                  (num_divides:num->num->bool) (d:num) (n:num)))
    ==> (?(d:num).
             !(n:num).
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                 (z:A) =
                 (num_divides:num->num->bool) (d:num) (n:num)) [22]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ITER])),6,5,4,3,21;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\x. (R:A->A->bool) x z"; parse_term "\\n. ITER n f (z:A)"]
     ORDER_EXISTENCE_GEN)),6,5,4,3,22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ORDER_EXISTENCE_CARD = Miz3_inline.prove
 (`!R f z:A k.
     FINITE { R(ITER n f z) | n IN (:num)} /\
     CARD { R(ITER n f z) | n IN (:num)} <= k /\
     R z z /\
     (!x y. R x y ==> R y x) /\
     (!x y z. R x y /\ R y z ==> R x z) /\
     (!x y. R (f x) (f y) <=> R x y)
     ==> ?d. 0 < d /\ d <= k /\ !n. R (ITER n f z) z <=> d divides n`,
  ("@binding:Library/iter.ml:97:4:ORDER_EXISTENCE_CARD:0", {miz|(((!) :((A->A->bool)->bool)->bool)
 (\(R :A->A->bool).
  (((!) :((A->A)->bool)->bool)
   (\(f :A->A).
    (((!) :(A->bool)->bool)
     (\(z :A).
      (((!) :(num->bool)->bool)
       (\(k :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((FINITE :((A->bool)->bool)->bool)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :(num->bool)->bool)
                (\(n :num).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                    (v :A->bool))
                   ((((IN) :num->(num->bool)->bool) (n :num))
                    (UNIV :num->bool)))
                  ((R :A->A->bool)
                   ((((ITER :num->(A->A)->A->A) (n :num)) (f :A->A))
                    (z :A))))))))))
           ((((/\) :bool->bool->bool)
             ((((<=) :num->num->bool)
               ((CARD :((A->bool)->bool)->num)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :(num->bool)->bool)
                   (\(n :num).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((IN) :num->(num->bool)->bool) (n :num))
                       (UNIV :num->bool)))
                     ((R :A->A->bool)
                      ((((ITER :num->(A->A)->A->A) (n :num)) (f :A->A))
                       (z :A)))))))))) (k :num)))
            ((((/\) :bool->bool->bool)
              (((R :A->A->bool) (z :A)) (z :A)))
             ((((/\) :bool->bool->bool)
               (((!) :(A->bool)->bool)
                (\(x :A).
                 (((!) :(A->bool)->bool)
                  (\(y :A).
                   ((((==>) :bool->bool->bool)
                     (((R :A->A->bool) (x :A)) (y :A)))
                    (((R :A->A->bool) (y :A)) (x :A))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(A->bool)->bool)
                 (\(x :A).
                  (((!) :(A->bool)->bool)
                   (\(y :A).
                    (((!) :(A->bool)->bool)
                     (\(z :A).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          (((R :A->A->bool) (x :A)) (y :A)))
                         (((R :A->A->bool) (y :A)) (z :A))))
                       (((R :A->A->bool) (x :A)) (z :A))))))))))
               (((!) :(A->bool)->bool)
                (\(x :A).
                 (((!) :(A->bool)->bool)
                  (\(y :A).
                   ((((=) :bool->bool->bool)
                     (((R :A->A->bool) ((f :A->A) (x :A)))
                      ((f :A->A) (y :A))))
                    (((R :A->A->bool) (x :A)) (y :A)))))))))))))
         (((?) :(num->bool)->bool)
          (\(d :num).
           ((((/\) :bool->bool->bool)
             ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              (d :num)))
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool) (d :num)) (k :num)))
             (((!) :(num->bool)->bool)
              (\(n :num).
               ((((=) :bool->bool->bool)
                 (((R :A->A->bool)
                   ((((ITER :num->(A->A)->A->A) (n :num)) (f :A->A))
                    (z :A))) (z :A)))
                (((num_divides :num->num->bool) (d :num)) (n :num)))))))))))))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(k :num).
    (((!) :((A->A->bool)->bool)->bool)
     (\(R :A->A->bool).
      (((!) :((A->A)->bool)->bool)
       (\(f :A->A).
        (((!) :(A->bool)->bool)
         (\(z :A).
          ((((==>) :bool->bool->bool)
            (((!) :(A->bool)->bool)
             (\(x :A).
              (((!) :(A->bool)->bool)
               (\(y :A).
                ((((=) :bool->bool->bool)
                  (((R :A->A->bool) ((f :A->A) (x :A)))
                   ((f :A->A) (y :A))))
                 (((R :A->A->bool) (x :A)) (y :A))))))))
           ((((==>) :bool->bool->bool)
             (((!) :(A->bool)->bool)
              (\(x :A).
               (((!) :(A->bool)->bool)
                (\(y :A).
                 (((!) :(A->bool)->bool)
                  (\(z :A).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       (((R :A->A->bool) (x :A)) (y :A)))
                      (((R :A->A->bool) (y :A)) (z :A))))
                    (((R :A->A->bool) (x :A)) (z :A))))))))))
            ((((==>) :bool->bool->bool)
              (((!) :(A->bool)->bool)
               (\(x :A).
                (((!) :(A->bool)->bool)
                 (\(y :A).
                  ((((==>) :bool->bool->bool)
                    (((R :A->A->bool) (x :A)) (y :A)))
                   (((R :A->A->bool) (y :A)) (x :A))))))))
             ((((==>) :bool->bool->bool)
               (((R :A->A->bool) (z :A)) (z :A)))
              ((((==>) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((CARD :((A->bool)->bool)->num)
                   ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                    (\(v :A->bool).
                     (((?) :(num->bool)->bool)
                      (\(n :num).
                       ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                          (v :A->bool))
                         ((((IN) :num->(num->bool)->bool) (n :num))
                          (UNIV :num->bool)))
                        ((R :A->A->bool)
                         ((((ITER :num->(A->A)->A->A) (n :num))
                           (f :A->A)) (z :A)))))))))) (k :num)))
               ((((==>) :bool->bool->bool)
                 ((FINITE :((A->bool)->bool)->bool)
                  ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                   (\(v :A->bool).
                    (((?) :(num->bool)->bool)
                     (\(n :num).
                      ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                         (v :A->bool))
                        ((((IN) :num->(num->bool)->bool) (n :num))
                         (UNIV :num->bool)))
                       ((R :A->A->bool)
                        ((((ITER :num->(A->A)->A->A) (n :num))
                          (f :A->A)) (z :A))))))))))
                (((?) :(num->bool)->bool)
                 (\(d :num).
                  ((((/\) :bool->bool->bool)
                    ((((<) :num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (d :num)))
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool) (d :num)) (k :num)))
                    (((!) :(num->bool)->bool)
                     (\(n :num).
                      ((((=) :bool->bool->bool)
                        (((R :A->A->bool)
                          ((((ITER :num->(A->A)->A->A) (n :num))
                            (f :A->A)) (z :A))) (z :A)))
                       (((num_divides :num->num->bool) (d :num))
                        (n :num))))))))))))))))))))))) [2]
  proof
    let k be num;
    let R be A->A->bool;
    let f be A->A;
    let z be A;
    assume !(x:A) (y:A).
               (R:A->A->bool) ((f:A->A) (x:A)) ((f:A->A) (y:A)) =
               (R:A->A->bool) (x:A) (y:A) [3];
    assume !(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A) [4];
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (R:A->A->bool) (y:A) (x:A) [5];
    assume (R:A->A->bool) (z:A) (z:A) [6];
    assume (CARD:((A->bool)->bool)->num)
           {(R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) | (n:num) IN
                                                                (:num)} <=
           (k:num) [7];
    assume (FINITE:((A->bool)->bool)->bool)
           {(R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) | (n:num) IN
                                                                (:num)} [8];
    (IMAGE:(num->A->bool)->(num->bool)->(A->bool)->bool)
    (\(n:num).
         (R:A->A->bool)
         ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)))
    (0..(k:num)) SUBSET
    {(R:A->A->bool) ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) | 
    (n:num) IN
    (:num)} [9]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),8,6,5,4,3;
    ((((/\) :bool->bool->bool)
    ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
    (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
      (\(n :num).
       ((R :A->A->bool)
        ((((ITER :num->(A->A)->A->A) (n :num)) (f :A->A)) (z :A)))))
     ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
      (k :num))))
    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
    (\(v :A->bool).
     (((?) :(num->bool)->bool)
      (\(n :num).
       ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
         ((((IN) :num->(num->bool)->bool) (n :num)) (UNIV :num->bool)))
        ((R :A->A->bool)
         ((((ITER :num->(A->A)->A->A) (n :num)) (f :A->A)) (z :A))))))))))
    ((FINITE :((A->bool)->bool)->bool)
    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
    (\(v :A->bool).
    (((?) :(num->bool)->bool)
     (\(n :num).
      ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
        ((((IN) :num->(num->bool)->bool) (n :num)) (UNIV :num->bool)))
       ((R :A->A->bool)
        ((((ITER :num->(A->A)->A->A) (n :num)) (f :A->A)) (z :A)))))))))) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,6,5,4,3,9;
    (CARD:((A->bool)->bool)->num)
    ((IMAGE:(num->A->bool)->(num->bool)->(A->bool)->bool)
     (\(n:num).
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)))
    (0..(k:num))) <=
    (CARD:((A->bool)->bool)->num)
    {(R:A->A->bool) ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) | 
    (n:num) IN
    (:num)} [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),8,6,5,4,3,10;
    ~((CARD:((A->bool)->bool)->num)
      ((IMAGE:(num->A->bool)->(num->bool)->(A->bool)->bool)
       (\(n:num).
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)))
      (0..(k:num))) =
      (k:num) + 1) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (ARITH_RULE (parse_term "c <= k ==> s <= c ==> ~(s = k + 1)"))))),8,7,6,5,4,3,11;
    !(x:num) (n:num).
        (((x:num) IN 0..(k:num) /\
          (n:num) IN 0..(k:num) /\
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A)) =
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))) /\
         ~((x:num) = (n:num))
         ==> (?(m:num).
                  0 < (m:num) /\
                  (m:num) <= (k:num) /\
                  (R:A->A->bool)
                  ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
                  (z:A))) =
        (((n:num) IN 0..(k:num) /\
          (x:num) IN 0..(k:num) /\
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) =
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A))) /\
         ~((n:num) = (x:num))
         ==> (?(m:num).
                  0 < (m:num) /\
                  (m:num) <= (k:num) /\
                  (R:A->A->bool)
                  ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
                  (z:A))) [13]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),8,7,6,5,4,3;
    !(p:num) (q:num).
        (p:num) < (q:num)
        ==> ((p:num) IN 0..(k:num) /\
             (q:num) IN 0..(k:num) /\
             (R:A->A->bool)
             ((ITER:num->(A->A)->A->A) (p:num) (f:A->A) (z:A)) =
             (R:A->A->bool)
             ((ITER:num->(A->A)->A->A) (q:num) (f:A->A) (z:A))) /\
            ~((p:num) = (q:num))
        ==> (?(m:num).
                 0 < (m:num) /\
                 (m:num) <= (k:num) /\
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
                 (z:A)) [14]
    proof
      let p q be num;
      ~((p:num) = (q:num))
      ==> (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (p:num) (f:A->A) (z:A)) =
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (q:num) (f:A->A) (z:A))
      ==> (q:num) <= (k:num)
      ==> 0 <= (q:num)
      ==> (p:num) <= (k:num)
      ==> 0 <= (p:num)
      ==> (p:num) < (q:num)
      ==> (?(m:num).
               0 < (m:num) /\
               (m:num) <= (k:num) /\
               (R:A->A->bool)
               ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
               (z:A)) [15]
      proof
        assume ~((p:num) = (q:num)) [16];
        assume (R:A->A->bool)
               ((ITER:num->(A->A)->A->A) (p:num) (f:A->A) (z:A)) =
               (R:A->A->bool)
               ((ITER:num->(A->A)->A->A) (q:num) (f:A->A) (z:A)) [17];
        assume (q:num) <= (k:num) [18];
        assume 0 <= (q:num) [19];
        assume (p:num) <= (k:num) [20];
        assume 0 <= (p:num) [21];
        assume (p:num) < (q:num) [22];
        (R:A->A->bool) ((ITER:num->(A->A)->A->A) 0 (f:A->A) (z:A))
        ((ITER:num->(A->A)->A->A) 0 (f:A->A) (z:A)) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ITER]),8,7,6,5,4,3,22,21,20,19,18,17,16;
        !(q':num).
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (q':num) (f:A->A) (z:A))
            ((ITER:num->(A->A)->A->A) (q':num) (f:A->A) (z:A))
            ==> (R:A->A->bool)
                ((ITER:num->(A->A)->A->A) ((SUC:num->num) (q':num))
                 (f:A->A)
                (z:A))
                ((ITER:num->(A->A)->A->A) ((SUC:num->num) (q':num))
                 (f:A->A)
                (z:A)) [24]
        proof
          let q' be num;
          assume (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (q':num) (f:A->A) (z:A))
                 ((ITER:num->(A->A)->A->A) (q':num) (f:A->A) (z:A)) [25];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ITER]),8,7,6,5,4,3,22,21,20,19,18,17,16,25;
        !(q:num).
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (q:num) (f:A->A) (z:A))
            ((ITER:num->(A->A)->A->A) (q:num) (f:A->A) (z:A)) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),8,7,6,5,4,3,22,21,20,19,18,17,16,23,24;
        (R:A->A->bool)
        ((ITER:num->(A->A)->A->A) (q:num) (f:A->A) (z:A))
        ((ITER:num->(A->A)->A->A) (q:num) (f:A->A) (z:A)) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "q:num"), (parse_term "q:num"))),8,7,6,5,4,3,22,21,20,19,18,17,16,26;
        0 <= (p:num)
        ==> (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) ((p:num) - 0) (f:A->A) (z:A))
            ((ITER:num->(A->A)->A->A) ((q:num) - 0) (f:A->A) (z:A)) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUB_0]),8,7,6,5,4,3,22,21,20,19,18,17,16,27;
        !(d:num).
            ((d:num) <= (p:num)
             ==> (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) ((p:num) - (d:num)) (f:A->A)
                 (z:A))
                 ((ITER:num->(A->A)->A->A) ((q:num) - (d:num)) (f:A->A)
                 (z:A)))
            ==> (SUC:num->num) (d:num) <= (p:num)
            ==> (R:A->A->bool)
                ((ITER:num->(A->A)->A->A)
                 ((p:num) - (SUC:num->num) (d:num))
                 (f:A->A)
                (z:A))
                ((ITER:num->(A->A)->A->A)
                 ((q:num) - (SUC:num->num) (d:num))
                 (f:A->A)
                (z:A)) [29]
        proof
          let d be num;
          assume (d:num) <= (p:num)
                 ==> (R:A->A->bool)
                     ((ITER:num->(A->A)->A->A) ((p:num) - (d:num))
                      (f:A->A)
                     (z:A))
                     ((ITER:num->(A->A)->A->A) ((q:num) - (d:num))
                      (f:A->A)
                     (z:A)) [30];
          (SUC:num->num) (d:num) <= (p:num)
          ==> (R:A->A->bool)
              ((ITER:num->(A->A)->A->A)
               ((p:num) - (SUC:num->num) (d:num))
               (f:A->A)
              (z:A))
              ((ITER:num->(A->A)->A->A)
               ((q:num) - (SUC:num->num) (d:num))
               (f:A->A)
              (z:A)) [31]
          proof
            assume (SUC:num->num) (d:num) <= (p:num) [32];
            (d:num) <= (p:num) [33]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),8,7,6,5,4,3,22,21,20,19,18,17,16,32;
            (q:num) - (d:num) =
            (SUC:num->num) ((q:num) - (SUC:num->num) (d:num)) /\
            (p:num) - (d:num) =
            (SUC:num->num) ((p:num) - (SUC:num->num) (d:num)) [34]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),8,7,6,5,4,3,22,21,20,19,18,17,16,32;
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A)
             ((SUC:num->num) ((p:num) - (SUC:num->num) (d:num)))
             (f:A->A)
            (z:A))
            ((ITER:num->(A->A)->A->A)
             ((SUC:num->num) ((q:num) - (SUC:num->num) (d:num)))
             (f:A->A)
            (z:A))
            ==> (R:A->A->bool)
                ((ITER:num->(A->A)->A->A)
                 ((p:num) - (SUC:num->num) (d:num))
                 (f:A->A)
                (z:A))
                ((ITER:num->(A->A)->A->A)
                 ((q:num) - (SUC:num->num) (d:num))
                 (f:A->A)
                (z:A)) [35]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ITER]),8,7,6,5,4,3,22,21,20,19,18,17,16,32;
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) ((p:num) - (d:num)) (f:A->A)
            (z:A))
            ((ITER:num->(A->A)->A->A) ((q:num) - (d:num)) (f:A->A)
            (z:A))
            ==> (R:A->A->bool)
                ((ITER:num->(A->A)->A->A)
                 ((p:num) - (SUC:num->num) (d:num))
                 (f:A->A)
                (z:A))
                ((ITER:num->(A->A)->A->A)
                 ((q:num) - (SUC:num->num) (d:num))
                 (f:A->A)
                (z:A)) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "q - d = SUC(q - SUC d) /\\ p - d = SUC(p - SUC d)")
  (fun th -> REWRITE_TAC [th])),8,7,6,5,4,3,22,21,20,19,18,17,16,32,34,35;
            ((d:num) <= (p:num)
             ==> (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) ((p:num) - (d:num)) (f:A->A)
                 (z:A))
                 ((ITER:num->(A->A)->A->A) ((q:num) - (d:num)) (f:A->A)
                 (z:A)))
            ==> (R:A->A->bool)
                ((ITER:num->(A->A)->A->A)
                 ((p:num) - (SUC:num->num) (d:num))
                 (f:A->A)
                (z:A))
                ((ITER:num->(A->A)->A->A)
                 ((q:num) - (SUC:num->num) (d:num))
                 (f:A->A)
                (z:A)) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),8,7,6,5,4,3,22,21,20,19,18,17,16,32,33,36;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_imp concl)))),8,7,6,5,4,3,22,21,20,19,18,17,16,30,32,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUB_0]),8,7,6,5,4,3,22,21,20,19,18,17,16,30,31;
        !(d:num).
            (d:num) <= (p:num)
            ==> (R:A->A->bool)
                ((ITER:num->(A->A)->A->A) ((p:num) - (d:num)) (f:A->A)
                (z:A))
                ((ITER:num->(A->A)->A->A) ((q:num) - (d:num)) (f:A->A)
                (z:A)) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),8,7,6,5,4,3,22,21,20,19,18,17,16,28,29;
        (R:A->A->bool) (z:A)
        ((ITER:num->(A->A)->A->A) ((q:num) - (p:num)) (f:A->A) (z:A))
        ==> (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) ((q:num) - (p:num)) (f:A->A)
            (z:A))
            (z:A) [39]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,5,4,3,22,21,20,19,18,17,16;
        ((p:num) <= (p:num)
         ==> (R:A->A->bool)
             ((ITER:num->(A->A)->A->A) ((p:num) - (p:num)) (f:A->A)
             (z:A))
             ((ITER:num->(A->A)->A->A) ((q:num) - (p:num)) (f:A->A)
             (z:A)))
        ==> (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) ((q:num) - (p:num)) (f:A->A)
            (z:A))
            (z:A) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_REFL; SUB_REFL; ITER]),8,7,6,5,4,3,22,21,20,19,18,17,16,39;
        (!(d:num).
             (d:num) <= (p:num)
             ==> (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) ((p:num) - (d:num)) (f:A->A)
                 (z:A))
                 ((ITER:num->(A->A)->A->A) ((q:num) - (d:num)) (f:A->A)
                 (z:A)))
        ==> (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) ((q:num) - (p:num)) (f:A->A)
            (z:A))
            (z:A) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p:num")))),8,7,6,5,4,3,22,21,20,19,18,17,16,40;
        (R:A->A->bool)
        ((ITER:num->(A->A)->A->A) ((q:num) - (p:num)) (f:A->A) (z:A))
        (z:A) [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!d. d <= p\n             ==> (R:A->A->bool) (ITER (p - d) f z) (ITER (q - d) f z)")
  MP_TAC),8,7,6,5,4,3,22,21,20,19,18,17,16,38,41;
        0 < (q:num) - (p:num) /\
        (q:num) - (p:num) <= (k:num) /\
        (R:A->A->bool)
        ((ITER:num->(A->A)->A->A) ((q:num) - (p:num)) (f:A->A) (z:A))
        (z:A) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM_ARITH_TAC; ALL_TAC])),8,7,6,5,4,3,22,21,20,19,18,17,16,42;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "q - p:num")),8,7,6,5,4,3,22,21,20,19,18,17,16,43;
      (p:num) < (q:num)
      ==> ((0 <= (p:num) /\ (p:num) <= (k:num)) /\
           (0 <= (q:num) /\ (q:num) <= (k:num)) /\
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (p:num) (f:A->A) (z:A)) =
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (q:num) (f:A->A) (z:A))) /\
          ~((p:num) = (q:num))
      ==> (?(m:num).
               0 < (m:num) /\
               (m:num) <= (k:num) /\
               (R:A->A->bool)
               ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
               (z:A)) [44]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),8,7,6,5,4,3,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG]),8,7,6,5,4,3,44;
    !(x:num) (n:num).
        (x:num) < (n:num)
        ==> ((x:num) IN 0..(k:num) /\
             (n:num) IN 0..(k:num) /\
             (R:A->A->bool)
             ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A)) =
             (R:A->A->bool)
             ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))) /\
            ~((x:num) = (n:num))
        ==> (?(m:num).
                 0 < (m:num) /\
                 (m:num) <= (k:num) /\
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
                 (z:A)) [45]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "q:num"]),8,7,6,5,4,3,14;
    (!(x:num) (n:num).
         (((x:num) IN 0..(k:num) /\
           (n:num) IN 0..(k:num) /\
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A)) =
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))) /\
          ~((x:num) = (n:num))
          ==> (?(m:num).
                   0 < (m:num) /\
                   (m:num) <= (k:num) /\
                   (R:A->A->bool)
                   ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
                   (z:A))) =
         (((n:num) IN 0..(k:num) /\
           (x:num) IN 0..(k:num) /\
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) =
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A))) /\
          ~((n:num) = (x:num))
          ==> (?(m:num).
                   0 < (m:num) /\
                   (m:num) <= (k:num) /\
                   (R:A->A->bool)
                   ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
                   (z:A)))) /\
    (!(x:num) (n:num).
         (x:num) < (n:num)
         ==> ((x:num) IN 0..(k:num) /\
              (n:num) IN 0..(k:num) /\
              (R:A->A->bool)
              ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A)) =
              (R:A->A->bool)
              ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))) /\
             ~((x:num) = (n:num))
         ==> (?(m:num).
                  0 < (m:num) /\
                  (m:num) <= (k:num) /\
                  (R:A->A->bool)
                  ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
                  (z:A))) [46]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,13,45;
    (!(x:num).
         ((x:num) IN 0..(k:num) /\
          (x:num) IN 0..(k:num) /\
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A)) =
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A))) /\
         ~((x:num) = (x:num))
         ==> (?(m:num).
                  0 < (m:num) /\
                  (m:num) <= (k:num) /\
                  (R:A->A->bool)
                  ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
                  (z:A))) /\
    (!(x:num) (n:num).
         (((x:num) IN 0..(k:num) /\
           (n:num) IN 0..(k:num) /\
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A)) =
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))) /\
          ~((x:num) = (n:num))
          ==> (?(m:num).
                   0 < (m:num) /\
                   (m:num) <= (k:num) /\
                   (R:A->A->bool)
                   ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
                   (z:A))) =
         (((n:num) IN 0..(k:num) /\
           (x:num) IN 0..(k:num) /\
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) =
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A))) /\
          ~((n:num) = (x:num))
          ==> (?(m:num).
                   0 < (m:num) /\
                   (m:num) <= (k:num) /\
                   (R:A->A->bool)
                   ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
                   (z:A)))) /\
    (!(x:num) (n:num).
         (x:num) < (n:num)
         ==> ((x:num) IN 0..(k:num) /\
              (n:num) IN 0..(k:num) /\
              (R:A->A->bool)
              ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A)) =
              (R:A->A->bool)
              ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))) /\
             ~((x:num) = (n:num))
         ==> (?(m:num).
                  0 < (m:num) /\
                  (m:num) <= (k:num) /\
                  (R:A->A->bool)
                  ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
                  (z:A))) [47]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),8,7,6,5,4,3,46;
    !(x:num) (y:num).
        ((x:num) IN 0..(k:num) /\
         (y:num) IN 0..(k:num) /\
         (R:A->A->bool)
         ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A)) =
         (R:A->A->bool)
         ((ITER:num->(A->A)->A->A) (y:num) (f:A->A) (z:A))) /\
        ~((x:num) = (y:num))
        ==> (?(m:num).
                 0 < (m:num) /\
                 (m:num) <= (k:num) /\
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
                 (z:A)) [48]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WLOG_LT),8,7,6,5,4,3,47;
    ~(!(x:num) (y:num).
          (x:num) IN 0..(k:num) /\
          (y:num) IN 0..(k:num) /\
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A)) =
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (y:num) (f:A->A) (z:A))
          ==> (x:num) = (y:num))
    ==> (?(m:num).
             0 < (m:num) /\
             (m:num) <= (k:num) /\
             (R:A->A->bool)
             ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
             (z:A)) [49]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM]),8,7,6,5,4,3,48;
    ~((CARD:((A->bool)->bool)->num)
      ((IMAGE:(num->A->bool)->(num->bool)->(A->bool)->bool)
       (\(n:num).
            (R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)))
      (0..(k:num))) =
      (k:num) + 1) /\
    (~(!(x:num) (y:num).
           (x:num) IN 0..(k:num) /\
           (y:num) IN 0..(k:num) /\
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A)) =
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (y:num) (f:A->A) (z:A))
           ==> (x:num) = (y:num))
     ==> (?(m:num).
              0 < (m:num) /\
              (m:num) <= (k:num) /\
              (R:A->A->bool)
              ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
              (z:A))) [50]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,5,4,3,12,49;
    ((CARD:((A->bool)->bool)->num)
     ((IMAGE:(num->A->bool)->(num->bool)->(A->bool)->bool)
      (\(n:num).
           (R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)))
     (0..(k:num))) =
     (k:num) + 1) =
    (!(x:num) (y:num).
         (x:num) IN 0..(k:num) /\
         (y:num) IN 0..(k:num) /\
         (R:A->A->bool)
         ((ITER:num->(A->A)->A->A) (x:num) (f:A->A) (z:A)) =
         (R:A->A->bool)
         ((ITER:num->(A->A)->A->A) (y:num) (f:A->A) (z:A))
         ==> (x:num) = (y:num))
    ==> (?(m:num).
             0 < (m:num) /\
             (m:num) <= (k:num) /\
             (R:A->A->bool)
             ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
             (z:A)) [51]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~p /\\ (~q ==> r) ==> (p <=> q) ==> r"))),8,7,6,5,4,3,50;
    ((FINITE:(num->bool)->bool) (0..(k:num))
     ==> ((CARD:((A->bool)->bool)->num)
          ((IMAGE:(num->A->bool)->(num->bool)->(A->bool)->bool)
           (\(n:num).
                (R:A->A->bool)
                ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)))
          (0..(k:num))) =
          (CARD:(num->bool)->num) (0..(k:num))) =
         (!(x:num) (y:num).
              (x:num) IN 0..(k:num) /\
              (y:num) IN 0..(k:num) /\
              (\(n:num).
                   (R:A->A->bool)
                   ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)))
              (x:num) =
              (\(n:num).
                   (R:A->A->bool)
                   ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)))
              (y:num)
              ==> (x:num) = (y:num)))
    ==> (?(m:num).
             0 < (m:num) /\
             (m:num) <= (k:num) /\
             (R:A->A->bool)
             ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
             (z:A)) [52]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; CARD_NUMSEG; SUB_0])),8,7,6,5,4,3,51;
    ?(m:num).
        0 < (m:num) /\
        (m:num) <= (k:num) /\
        (R:A->A->bool)
        ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
        (z:A) [53] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "\\n. (R:A->A->bool) (ITER n f z)"; parse_term "0..k"]
     CARD_IMAGE_EQ_INJ)),8,7,6,5,4,3,52;
    !(m:num).
        (R:A->A->bool)
        ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
        (z:A)
        ==> (m:num) <= (k:num)
        ==> 0 < (m:num)
        ==> (?(d:num).
                 0 < (d:num) /\
                 (d:num) <= (k:num) /\
                 (!(n:num).
                      (R:A->A->bool)
                      ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                      (z:A) =
                      (num_divides:num->num->bool) (d:num) (n:num))) [54]
    proof
      let m be num;
      assume (R:A->A->bool)
             ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
             (z:A) [55];
      assume (m:num) <= (k:num) [56];
      assume 0 < (m:num) [57];
      !(d:num).
          (!(n:num).
               (R:A->A->bool)
               ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
               (z:A) =
               (num_divides:num->num->bool) (d:num) (n:num))
          ==> 0 < (d:num) /\
              (d:num) <= (k:num) /\
              (!(n:num).
                   (R:A->A->bool)
                   ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                   (z:A) =
                   (num_divides:num->num->bool) (d:num) (n:num)) [58]
      proof
        let d be num;
        (d:num) = 0
        ==> (!(n:num).
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                 (z:A) =
                 (num_divides:num->num->bool) (d:num) (n:num))
        ==> 0 < (d:num) /\
            (d:num) <= (k:num) /\
            (!(n:num).
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                 (z:A) =
                 (num_divides:num->num->bool) (d:num) (n:num)) [59]
        proof
          assume (d:num) = 0 [60];
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
          (z:A) =
          (num_divides:num->num->bool) 0 (m:num)
          ==> 0 < 0 /\ 0 <= (k:num) [61]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LE_1; NUMBER_RULE (parse_term "!n. 0 divides n <=> n = 0")]),8,7,6,5,4,3,57,56,55,60;
          (!(n:num).
               (R:A->A->bool)
               ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
               (z:A) =
               (num_divides:num->num->bool) 0 (n:num))
          ==> 0 < 0 /\ 0 <= (k:num) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "m:num")))),8,7,6,5,4,3,57,56,55,60,61;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),8,7,6,5,4,3,57,56,55,60,62;
        ~((d:num) = 0)
        ==> (!(n:num).
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                 (z:A) =
                 (num_divides:num->num->bool) (d:num) (n:num))
        ==> 0 < (d:num) /\
            (d:num) <= (k:num) /\
            (!(n:num).
                 (R:A->A->bool)
                 ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                 (z:A) =
                 (num_divides:num->num->bool) (d:num) (n:num)) [63]
        proof
          assume ~((d:num) = 0) [64];
          (d:num) <= (m:num) \/ (m:num) = 0 ==> (d:num) <= (k:num) [65]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),8,7,6,5,4,3,57,56,55,64;
          (num_divides:num->num->bool) (d:num) (m:num)
          ==> (d:num) <= (k:num) [66]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))),8,7,6,5,4,3,57,56,55,64,65;
          (R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (m:num) (f:A->A) (z:A))
          (z:A) =
          (num_divides:num->num->bool) (d:num) (m:num)
          ==> 0 < (d:num) /\ (d:num) <= (k:num) [67]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LE_1; NUMBER_RULE (parse_term "!n. 0 divides n <=> n = 0")]),8,7,6,5,4,3,57,56,55,64,66;
          (!(n:num).
               (R:A->A->bool)
               ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
               (z:A) =
               (num_divides:num->num->bool) (d:num) (n:num))
          ==> 0 < (d:num) /\ (d:num) <= (k:num) [68]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "m:num")))),8,7,6,5,4,3,57,56,55,64,67;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),8,7,6,5,4,3,57,56,55,64,68;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "d = 0")),8,7,6,5,4,3,57,56,55,59,63;
      (?(d:num).
           !(n:num).
               (R:A->A->bool)
               ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
               (z:A) =
               (num_divides:num->num->bool) (d:num) (n:num))
      ==> (?(d:num).
               0 < (d:num) /\
               (d:num) <= (k:num) /\
               (!(n:num).
                    (R:A->A->bool)
                    ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                    (z:A) =
                    (num_divides:num->num->bool) (d:num) (n:num))) [69]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),8,7,6,5,4,3,57,56,55,58;
      ((R:A->A->bool) (z:A) (z:A) /\
       (!(x:A) (y:A).
            (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
       (!(x:A) (y:A) (z:A).
            (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
            ==> (R:A->A->bool) (x:A) (z:A)) /\
       (!(x:A) (y:A).
            (R:A->A->bool) (x:A) (y:A)
            ==> (R:A->A->bool) ((f:A->A) (x:A)) ((f:A->A) (y:A)))
       ==> (?(d:num).
                !(n:num).
                    (R:A->A->bool)
                    ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                    (z:A) =
                    (num_divides:num->num->bool) (d:num) (n:num)))
      ==> (?(d:num).
               0 < (d:num) /\
               (d:num) <= (k:num) /\
               (!(n:num).
                    (R:A->A->bool)
                    ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                    (z:A) =
                    (num_divides:num->num->bool) (d:num) (n:num))) [70]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,57,56,55,69;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "R:A->A->bool"; parse_term "f:A->A"; parse_term "z:A"]
     ORDER_EXISTENCE_ITER)),8,7,6,5,4,3,57,56,55,70;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?m. 0 < m /\\ m <= k /\\ (R:A->A->bool) (ITER m f z) z")
  STRIP_ASSUME_TAC),8,7,6,5,4,3,53,54;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ORDER_EXISTENCE_FINITE = Miz3_inline.prove
 (`!R f z:A.
     FINITE { R(ITER n f z) | n IN (:num)} /\
     R z z /\
     (!x y. R x y ==> R y x) /\
     (!x y z. R x y /\ R y z ==> R x z) /\
     (!x y. R (f x) (f y) <=> R x y)
     ==> ?d. 0 < d /\ !n. R (ITER n f z) z <=> d divides n`,
  ("@binding:Library/iter.ml:146:4:ORDER_EXISTENCE_FINITE:0", {miz|!(R:A->A->bool) (f:A->A) (z:A).
    (FINITE:((A->bool)->bool)->bool)
    {(R:A->A->bool) ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) | 
    (n:num) IN
    (:num)} /\
    (R:A->A->bool) (z:A) (z:A) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (R:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
         ==> (R:A->A->bool) (x:A) (z:A)) /\
    (!(x:A) (y:A).
         (R:A->A->bool) ((f:A->A) (x:A)) ((f:A->A) (y:A)) =
         (R:A->A->bool) (x:A) (y:A))
    ==> (?(d:num).
             0 < (d:num) /\
             (!(n:num).
                  (R:A->A->bool)
                  ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                  (z:A) =
                  (num_divides:num->num->bool) (d:num) (n:num))) [1]
proof
  !(R:A->A->bool) (f:A->A) (z:A).
      (!(x:A) (y:A).
           (R:A->A->bool) ((f:A->A) (x:A)) ((f:A->A) (y:A)) =
           (R:A->A->bool) (x:A) (y:A))
      ==> (!(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A))
      ==> (!(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (R:A->A->bool) (y:A) (x:A))
      ==> (R:A->A->bool) (z:A) (z:A)
      ==> (FINITE:((A->bool)->bool)->bool)
          {(R:A->A->bool)
           ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) | 
          (n:num) IN
          (:num)}
      ==> (?(d:num).
               0 < (d:num) /\
               (!(n:num).
                    (R:A->A->bool)
                    ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                    (z:A) =
                    (num_divides:num->num->bool) (d:num) (n:num))) [2]
  proof
    let R be A->A->bool;
    let f be A->A;
    let z be A;
    assume !(x:A) (y:A).
               (R:A->A->bool) ((f:A->A) (x:A)) ((f:A->A) (y:A)) =
               (R:A->A->bool) (x:A) (y:A) [3];
    assume !(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A) [4];
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (R:A->A->bool) (y:A) (x:A) [5];
    assume (R:A->A->bool) (z:A) (z:A) [6];
    assume (FINITE:((A->bool)->bool)->bool)
           {(R:A->A->bool)
            ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) | (n:num) IN
                                                                (:num)} [7];
    (?(d:num).
         0 < (d:num) /\
         (d:num) <=
         (CARD:((A->bool)->bool)->num)
         {(R:A->A->bool)
          ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A)) | 
         (n:num) IN
         (:num)} /\
         (!(n:num).
              (R:A->A->bool)
              ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
              (z:A) =
              (num_divides:num->num->bool) (d:num) (n:num)))
    ==> (?(d:num).
             0 < (d:num) /\
             (!(n:num).
                  (R:A->A->bool)
                  ((ITER:num->(A->A)->A->A) (n:num) (f:A->A) (z:A))
                  (z:A) =
                  (num_divides:num->num->bool) (d:num) (n:num))) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),7,6,5,4,3;
    ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((FINITE :((A->bool)->bool)->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool)))
              ((R :A->A->bool)
               ((((ITER :num->(A->A)->A->A) (n :num)) (f :A->A))
                (z :A))))))))))
       ((((/\) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((CARD :((A->bool)->bool)->num)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((IN) :num->(num->bool)->bool) (n :num))
                   (UNIV :num->bool)))
                 ((R :A->A->bool)
                  ((((ITER :num->(A->A)->A->A) (n :num)) (f :A->A))
                   (z :A))))))))))
          ((CARD :((A->bool)->bool)->num)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((IN) :num->(num->bool)->bool) (n :num))
                  (UNIV :num->bool)))
                ((R :A->A->bool)
                 ((((ITER :num->(A->A)->A->A) (n :num)) (f :A->A))
                  (z :A)))))))))))
        ((((/\) :bool->bool->bool) (((R :A->A->bool) (z :A)) (z :A)))
         ((((/\) :bool->bool->bool)
           (((!) :(A->bool)->bool)
            (\(x :A).
             (((!) :(A->bool)->bool)
              (\(y :A).
               ((((==>) :bool->bool->bool)
                 (((R :A->A->bool) (x :A)) (y :A)))
                (((R :A->A->bool) (y :A)) (x :A))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(A->bool)->bool)
             (\(x :A).
              (((!) :(A->bool)->bool)
               (\(y :A).
                (((!) :(A->bool)->bool)
                 (\(z :A).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((R :A->A->bool) (x :A)) (y :A)))
                     (((R :A->A->bool) (y :A)) (z :A))))
                   (((R :A->A->bool) (x :A)) (z :A))))))))))
           (((!) :(A->bool)->bool)
            (\(x :A).
             (((!) :(A->bool)->bool)
              (\(y :A).
               ((((=) :bool->bool->bool)
                 (((R :A->A->bool) ((f :A->A) (x :A)))
                  ((f :A->A) (y :A))))
                (((R :A->A->bool) (x :A)) (y :A)))))))))))))
     (((?) :(num->bool)->bool)
      (\(d :num).
       ((((/\) :bool->bool->bool)
         ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
          (d :num)))
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool) (d :num))
           ((CARD :((A->bool)->bool)->num)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((IN) :num->(num->bool)->bool) (n :num))
                   (UNIV :num->bool)))
                 ((R :A->A->bool)
                  ((((ITER :num->(A->A)->A->A) (n :num)) (f :A->A))
                   (z :A)))))))))))
         (((!) :(num->bool)->bool)
          (\(n :num).
           ((((=) :bool->bool->bool)
             (((R :A->A->bool)
               ((((ITER :num->(A->A)->A->A) (n :num)) (f :A->A))
                (z :A))) (z :A)))
            (((num_divides :num->num->bool) (d :num)) (n :num)))))))))))
    (((?) :(num->bool)->bool)
    (\(d :num).
     ((((/\) :bool->bool->bool)
       ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
        (d :num)))
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((=) :bool->bool->bool)
          (((R :A->A->bool)
            ((((ITER :num->(A->A)->A->A) (n :num)) (f :A->A)) (z :A)))
           (z :A)))
         (((num_divides :num->num->bool) (d :num)) (n :num))))))))) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_REFL]),7,6,5,4,3,8;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "R:A->A->bool";
     parse_term "f:A->A";
     parse_term "z:A";
     parse_term "CARD {(R:A->A->bool)(ITER n f z) | n IN (:num)}"]
     ORDER_EXISTENCE_CARD)),7,6,5,4,3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

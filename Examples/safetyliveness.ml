(* ========================================================================= *)
(* Formal definition of "safety" and "liveness" for properties of traces.    *)
(* Proof that any property of traces can be decomposed into the conjunction  *)
(* of a safety and a liveness property, following Fred Schneider's paper     *)
(* "Decomposing Properties into Safety and Liveness using Predicate Logic".  *)
(*                                                                           *)
(*         https://apps.dtic.mil/dtic/tr/fulltext/u2/a187556.pdf             *)
(* ========================================================================= *)

let safety = new_definition
 `safety (p:(num->S)->bool) <=>
        !s. ~(p s) ==> ?n. !s'. (!m. m <= n ==> s(m) = s'(m)) ==> ~(p s')`;;

let liveness = new_definition
 `liveness (p:(num->S)->bool) <=>
        !s n. ?s'. (!m. m <= n ==> s(m) = s'(m)) /\ p s'`;;

(* ------------------------------------------------------------------------- *)
(* It doesn't matter whether we take strict or non-strict subsequences.      *)
(* ------------------------------------------------------------------------- *)

let SAFETY = Miz3_inline.prove
 (`!p:(num->S)->bool.
        safety p <=>
        !s. ~(p s) ==> ?n. !s'. (!m. m < n ==> s(m) = s'(m)) ==> ~(p s')`,
  ("@binding:Examples/safetyliveness.ml:22:4:SAFETY:0", {miz|!(p:(num->S)->bool).
    (safety:((num->S)->bool)->bool) (p:(num->S)->bool) =
    (!(s:num->S).
         ~(p:(num->S)->bool) (s:num->S)
         ==> (?(n:num).
                  !(s':num->S).
                      (!(m:num).
                           (m:num) < (n:num)
                           ==> (s:num->S) (m:num) = (s':num->S) (m:num))
                      ==> ~(p:(num->S)->bool) (s':num->S))) [1]
proof
  let p be (num->S)->bool;
  (!(s:num->S).
       ~(p:(num->S)->bool) (s:num->S)
       ==> (?(n:num).
                !(s':num->S).
                    (!(m:num).
                         (m:num) < (SUC:num->num) (n:num)
                         ==> (s:num->S) (m:num) = (s':num->S) (m:num))
                    ==> ~(p:(num->S)->bool) (s':num->S))) =
  (!(s:num->S).
       ~(p:(num->S)->bool) (s:num->S)
       ==> (?(n:num).
                !(s':num->S).
                    (!(m:num).
                         (m:num) < (n:num)
                         ==> (s:num->S) (m:num) = (s':num->S) (m:num))
                    ==> ~(p:(num->S)->bool) (s':num->S))) [2]
    by MESON_TAC [ARITH_RULE (parse_term "m < n ==> m < SUC n")];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [safety; GSYM LT_SUC_LE]),2;
|miz}));;

let LIVENESS = Miz3_inline.prove
 (`!p:(num->S)->bool.
        liveness p <=>
        !s n. ?s'. (!m. m < n ==> s(m) = s'(m)) /\ p s'`,
  ("@binding:Examples/safetyliveness.ml:29:4:LIVENESS:0", {miz|!(p:(num->S)->bool).
    (liveness:((num->S)->bool)->bool) (p:(num->S)->bool) =
    (!(s:num->S) (n:num).
         ?(s':num->S).
             (!(m:num).
                  (m:num) < (n:num)
                  ==> (s:num->S) (m:num) = (s':num->S) (m:num)) /\
             (p:(num->S)->bool) (s':num->S)) [1]
proof
  let p be (num->S)->bool;
  (!(s:num->S) (n:num).
       ?(s':num->S).
           (!(m:num).
                (m:num) < (SUC:num->num) (n:num)
                ==> (s:num->S) (m:num) = (s':num->S) (m:num)) /\
           (p:(num->S)->bool) (s':num->S)) =
  (!(s:num->S) (n:num).
       ?(s':num->S).
           (!(m:num).
                (m:num) < (n:num)
                ==> (s:num->S) (m:num) = (s':num->S) (m:num)) /\
           (p:(num->S)->bool) (s':num->S)) [2]
    by MESON_TAC [ARITH_RULE (parse_term "m < n ==> m < SUC n")];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [liveness; GSYM LT_SUC_LE]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Decomposition theorem (following top level of Schneider's proof).         *)
(* ------------------------------------------------------------------------- *)

let SAFETY_LIVENESS_DECOMPOSITION = Miz3_inline.prove
 (`!P:(num->S)->bool.
      ?S L. safety S /\ liveness L /\ (!x. S x /\ L x <=> P x)`,
  ("@binding:Examples/safetyliveness.ml:40:4:SAFETY_LIVENESS_DECOMPOSITION:0", {miz|!(P:(num->S)->bool).
    ?(S:(num->S)->bool) (L:(num->S)->bool).
        (safety:((num->S)->bool)->bool) (S:(num->S)->bool) /\
        (liveness:((num->S)->bool)->bool) (L:(num->S)->bool) /\
        (!(x:num->S).
             ((S:(num->S)->bool) (x:num->S) /\
              (L:(num->S)->bool) (x:num->S)) =
             (P:(num->S)->bool) (x:num->S)) [1]
proof
  let P be (num->S)->bool;
  !(Q:(num->S)->bool).
      (\(s:num->S).
           !(i:num).
               ?(b:num->S).
                   (!(j:num).
                        (j:num) <= (i:num)
                        ==> (b:num->S) (j:num) = (s:num->S) (j:num)) /\
                   (P:(num->S)->bool) (b:num->S)) =
      (Q:(num->S)->bool)
      ==> (?(S:(num->S)->bool) (L:(num->S)->bool).
               (safety:((num->S)->bool)->bool) (S:(num->S)->bool) /\
               (liveness:((num->S)->bool)->bool) (L:(num->S)->bool) /\
               (!(x:num->S).
                    ((S:(num->S)->bool) (x:num->S) /\
                     (L:(num->S)->bool) (x:num->S)) =
                    (P:(num->S)->bool) (x:num->S))) [2]
  proof
    let Q be (num->S)->bool;
    assume (\(s:num->S).
                !(i:num).
                    ?(b:num->S).
                        (!(j:num).
                             (j:num) <= (i:num)
                             ==> (b:num->S) (j:num) =
                                 (s:num->S) (j:num)) /\
                        (P:(num->S)->bool) (b:num->S)) =
           (Q:(num->S)->bool) [3];
    !(s:num->S).
        ~(P:(num->S)->bool) (s:num->S)
        ==> (?(i:num).
                 ~(?(b:num->S).
                       (!(j:num).
                            (j:num) <= (i:num)
                            ==> (b:num->S) (j:num) = (s:num->S) (j:num)) /\
                       (P:(num->S)->bool) (b:num->S)))
        ==> (?(n:num).
                 !(s':num->S).
                     (!(m:num).
                          (m:num) <= (n:num)
                          ==> (s:num->S) (m:num) = (s':num->S) (m:num))
                     ==> ~(P:(num->S)->bool) (s':num->S) /\
                         (?(i:num).
                              ~(?(b:num->S).
                                    (!(j:num).
                                         (j:num) <= (i:num)
                                         ==> (b:num->S) (j:num) =
                                             (s':num->S) (j:num)) /\
                                    (P:(num->S)->bool) (b:num->S)))) [4]
    proof
      let s be num->S;
      assume ~(P:(num->S)->bool) (s:num->S) [5];
      !(i:num).
          ~(?(b:num->S).
                (!(j:num).
                     (j:num) <= (i:num)
                     ==> (b:num->S) (j:num) = (s:num->S) (j:num)) /\
                (P:(num->S)->bool) (b:num->S))
          ==> (!(s':num->S).
                   (!(m:num).
                        (m:num) <= (i:num)
                        ==> (s:num->S) (m:num) = (s':num->S) (m:num))
                   ==> ~(P:(num->S)->bool) (s':num->S) /\
                       (?(i':num).
                            ~(?(b:num->S).
                                  (!(j:num).
                                       (j:num) <= (i':num)
                                       ==> (b:num->S) (j:num) =
                                           (s':num->S) (j:num)) /\
                                  (P:(num->S)->bool) (b:num->S)))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),3,5;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,5,6;
    !(s:num->S) (n:num).
        ?(s':num->S).
            (!(m:num).
                 (m:num) <= (n:num)
                 ==> (s:num->S) (m:num) = (s':num->S) (m:num)) /\
            ((P:(num->S)->bool) (s':num->S) \/
             (?(i:num).
                  ~(?(b:num->S).
                        (!(j:num).
                             (j:num) <= (i:num)
                             ==> (b:num->S) (j:num) =
                                 (s':num->S) (j:num)) /\
                        (P:(num->S)->bool) (b:num->S)))) [8]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),3;
    (!(s:num->S).
         ~(P:(num->S)->bool) (s:num->S)
         ==> (?(i:num).
                  ~(?(b:num->S).
                        (!(j:num).
                             (j:num) <= (i:num)
                             ==> (b:num->S) (j:num) =
                                 (s:num->S) (j:num)) /\
                        (P:(num->S)->bool) (b:num->S)))
         ==> (?(n:num).
                  !(s':num->S).
                      (!(m:num).
                           (m:num) <= (n:num)
                           ==> (s:num->S) (m:num) = (s':num->S) (m:num))
                      ==> ~(P:(num->S)->bool) (s':num->S) /\
                          (?(i:num).
                               ~(?(b:num->S).
                                     (!(j:num).
                                          (j:num) <= (i:num)
                                          ==> (b:num->S) (j:num) =
                                              (s':num->S) (j:num)) /\
                                     (P:(num->S)->bool) (b:num->S))))) /\
    (!(s:num->S) (n:num).
         ?(s':num->S).
             (!(m:num).
                  (m:num) <= (n:num)
                  ==> (s:num->S) (m:num) = (s':num->S) (m:num)) /\
             ((P:(num->S)->bool) (s':num->S) \/
              (?(i:num).
                   ~(?(b:num->S).
                         (!(j:num).
                              (j:num) <= (i:num)
                              ==> (b:num->S) (j:num) =
                                  (s':num->S) (j:num)) /\
                         (P:(num->S)->bool) (b:num->S))))) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,4,8;
    (!(s:num->S).
         ~((P:(num->S)->bool) (s:num->S) \/
           (!(i:num).
                ?(b:num->S).
                    (!(j:num).
                         (j:num) <= (i:num)
                         ==> (b:num->S) (j:num) = (s:num->S) (j:num)) /\
                    (P:(num->S)->bool) (b:num->S)))
         ==> (?(n:num).
                  !(s':num->S).
                      (!(m:num).
                           (m:num) <= (n:num)
                           ==> (s:num->S) (m:num) = (s':num->S) (m:num))
                      ==> ~((P:(num->S)->bool) (s':num->S) \/
                            (!(i:num).
                                 ?(b:num->S).
                                     (!(j:num).
                                          (j:num) <= (i:num)
                                          ==> (b:num->S) (j:num) =
                                              (s':num->S) (j:num)) /\
                                     (P:(num->S)->bool) (b:num->S))))) /\
    (!(s:num->S) (n:num).
         ?(s':num->S).
             (!(m:num).
                  (m:num) <= (n:num)
                  ==> (s:num->S) (m:num) = (s':num->S) (m:num)) /\
             ((P:(num->S)->bool) (s':num->S) \/
              ~(!(i:num).
                    ?(b:num->S).
                        (!(j:num).
                             (j:num) <= (i:num)
                             ==> (b:num->S) (j:num) =
                                 (s':num->S) (j:num)) /\
                        (P:(num->S)->bool) (b:num->S)))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [DE_MORGAN_THM; IMP_CONJ; NOT_FORALL_THM]),3,9;
    (safety:((num->S)->bool)->bool)
    (\(s:num->S).
         (P:(num->S)->bool) (s:num->S) \/
         (!(i:num).
              ?(b:num->S).
                  (!(j:num).
                       (j:num) <= (i:num)
                       ==> (b:num->S) (j:num) = (s:num->S) (j:num)) /\
                  (P:(num->S)->bool) (b:num->S))) /\
    (liveness:((num->S)->bool)->bool)
    (\(s:num->S).
         (P:(num->S)->bool) (s:num->S) \/
         ~(!(i:num).
               ?(b:num->S).
                   (!(j:num).
                        (j:num) <= (i:num)
                        ==> (b:num->S) (j:num) = (s:num->S) (j:num)) /\
                   (P:(num->S)->bool) (b:num->S))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [safety; liveness]),3,10;
    (safety:((num->S)->bool)->bool)
    (\(s:num->S).
         (P:(num->S)->bool) (s:num->S) \/ (Q:(num->S)->bool) (s:num->S)) /\
    (liveness:((num->S)->bool)->bool)
    (\(s:num->S).
         (P:(num->S)->bool) (s:num->S) \/
         ~(Q:(num->S)->bool) (s:num->S)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (EXPAND_TAC "Q"),3,11;
    !(x:num->S).
        (((P:(num->S)->bool) (x:num->S) \/
          (Q:(num->S)->bool) (x:num->S)) /\
         ((P:(num->S)->bool) (x:num->S) \/
          ~(Q:(num->S)->bool) (x:num->S))) =
        (P:(num->S)->bool) (x:num->S) [13]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),3;
    ((safety:((num->S)->bool)->bool)
     (\(s:num->S).
          (P:(num->S)->bool) (s:num->S) \/
          (Q:(num->S)->bool) (s:num->S)) /\
     (liveness:((num->S)->bool)->bool)
     (\(s:num->S).
          (P:(num->S)->bool) (s:num->S) \/
          ~(Q:(num->S)->bool) (s:num->S))) /\
    (!(x:num->S).
         (((P:(num->S)->bool) (x:num->S) \/
           (Q:(num->S)->bool) (x:num->S)) /\
          ((P:(num->S)->bool) (x:num->S) \/
           ~(Q:(num->S)->bool) (x:num->S))) =
         (P:(num->S)->bool) (x:num->S)) [14]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,12,13;
    (safety:((num->S)->bool)->bool)
    (\(s:num->S).
         (P:(num->S)->bool) (s:num->S) \/ (Q:(num->S)->bool) (s:num->S)) /\
    (liveness:((num->S)->bool)->bool)
    (\(s:num->S).
         (P:(num->S)->bool) (s:num->S) \/
         ~(Q:(num->S)->bool) (s:num->S)) /\
    (!(x:num->S).
         ((\(s:num->S).
               (P:(num->S)->bool) (s:num->S) \/
               (Q:(num->S)->bool) (s:num->S))
          (x:num->S) /\
          (\(s:num->S).
               (P:(num->S)->bool) (s:num->S) \/
               ~(Q:(num->S)->bool) (s:num->S))
          (x:num->S)) =
         (P:(num->S)->bool) (x:num->S)) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJ_ASSOC]),3,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "\\s:num->S. P s \\/ Q s";
  parse_term "\\s:num->S. P s \\/ ~Q s"]),3,15;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ABBREV_TAC
  (parse_term "Q = \\s:num->S. !i. ?b. (!j. j <= i ==> b j = s j) /\\ P b")),2;
|miz}));;

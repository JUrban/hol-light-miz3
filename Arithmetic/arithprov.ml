(* ========================================================================= *)
(* Proof that provability is definable; weak form of Godel's theorem.        *)
(* ========================================================================= *)

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Auxiliary predicate: all numbers in an iterated-pair "list".              *)
(* ------------------------------------------------------------------------- *)

let ALLN_DEF =
  let th = Miz3_inline.prove
   (`!P. ?ALLN. !z.
         ALLN z <=>
                if ?x y. z = NPAIR x y
                then P (@x. ?y. NPAIR x y = z) /\
                     ALLN (@y. ?x. NPAIR x y = z)
                else T`,
    ("@binding:Arithmetic/arithprov.ml:12:11:__miz3_local_528:0", {miz|!P. (exists ALLN.
    forall z.
        ALLN z <=>
        (if exists x y. z = NPAIR x y
         then P (@x. exists y. NPAIR x y = z) /\
              ALLN (@y. exists x. NPAIR x y = z)
         else true))
proof
  let P be num->bool;
  now [sufficient2]
    let ALLN' g be num->bool;
    let z be num;
    assume forall z'. z' < z ==> (ALLN' z' <=> g z') [hyp];
    thus (if exists x y. z = NPAIR x y
     then P (@x. exists y. NPAIR x y = z) /\
          ALLN' (@y. exists x. NPAIR x y = z)
     else true) <=>
    (if exists x y. z = NPAIR x y
     then P (@x. exists y. NPAIR x y = z) /\
          g (@y. exists x. NPAIR x y = z)
     else true)
    proof
      cases;
      suppose exists x y. z = NPAIR x y [case_hyp];
        P (@x. exists y. NPAIR x y = z) <=> P (@x. exists y. NPAIR x y = z) [first]
        proof
          now [sufficient4]
            let x y be num;
            thus P (@x'. exists y'. NPAIR x' y' = NPAIR x y) <=>
            P (@x'. exists y'. NPAIR x' y' = NPAIR x y) by REWRITE_TAC
              [NPAIR_INJ;
              RIGHT_EXISTS_AND_THM;
              EXISTS_REFL;
              SELECT_REFL;
              NPAIR_LT;
              LEFT_EXISTS_AND_THM];
          end;
        qed by FIRST_ASSUM (REPEAT_TCL CHOOSE_THEN SUBST1_TAC), hyp, case_hyp, sufficient4;
        ALLN' (@y. exists x. NPAIR x y = z) <=> g (@y. exists x. NPAIR x y = z) [second]
        proof
          now [sufficient6]
            let x y be num;
            thus (@y'. exists x'. NPAIR x' y' = NPAIR x y) < NPAIR x y by REWRITE_TAC
              [NPAIR_INJ;
              RIGHT_EXISTS_AND_THM;
              EXISTS_REFL;
              SELECT_REFL;
              NPAIR_LT;
              LEFT_EXISTS_AND_THM];
          end;
          (@y. exists x. NPAIR x y = z) < z [sufficient5] by FIRST_ASSUM (REPEAT_TCL CHOOSE_THEN SUBST1_TAC), hyp, case_hyp, sufficient6;
        qed by FIRST_ASSUM MATCH_MP_TAC, hyp, case_hyp, sufficient5;
        P (@x. exists y. NPAIR x y = z) /\ ALLN' (@y. exists x. NPAIR x y = z) <=>
        P (@x. exists y. NPAIR x y = z) /\ g (@y. exists x. NPAIR x y = z) [sufficient3] by BINOP_TAC, hyp, case_hyp, first, second;
        P (@x. exists y. NPAIR x y = z) /\ ALLN' (@y. exists x. NPAIR x y = z) <=>
        (if true
         then P (@x. exists y. NPAIR x y = z) /\
              g (@y. exists x. NPAIR x y = z)
         else true) [reduced] by ASM_REWRITE_TAC [], hyp, case_hyp, sufficient3;
      qed by REWRITE_TAC, case_hyp, reduced;
      suppose ~(exists x y. z = NPAIR x y) [case_hyp2];
      qed by REWRITE_TAC, case_hyp2;
    end;
  end;
  forall ALLN g z.
      (forall z'. z' < z ==> (ALLN z' <=> g z'))
      ==> ((if exists x y. z = NPAIR x y
            then P (@x. exists y. NPAIR x y = z) /\
                 ALLN (@y. exists x. NPAIR x y = z)
            else true) <=>
           (if exists x y. z = NPAIR x y
            then P (@x. exists y. NPAIR x y = z) /\
                 g (@y. exists x. NPAIR x y = z)
            else true)) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by MATCH_MP_TAC (MATCH_MP WF_REC WF_num), sufficient;
|miz})) in
  new_specification ["ALLN"] (REWRITE_RULE[SKOLEM_THM] th);;

let ALLN = Miz3_inline.prove
 (`(ALLN P 0 <=> T) /\
   (ALLN P (NPAIR x y) <=> P x /\ ALLN P y)`,
  ("@binding:Arithmetic/arithprov.ml:27:4:ALLN:0", {miz|parameter x y be num;
parameter P be num->bool;
(ALLN:(num->bool)->num->bool) (P:num->bool) 0 = (T:bool) /\
(ALLN:(num->bool)->num->bool) (P:num->bool)
((NPAIR:num->num->num) (x:num) (y:num)) =
((P:num->bool) (x:num) /\
 (ALLN:(num->bool)->num->bool) (P:num->bool) (y:num)) [1]
proof
  (if ?(x:num) (y:num). 0 = (NPAIR:num->num->num) (x:num) (y:num)
   then (P:num->bool)
        (@(x:num). ?(y:num). (NPAIR:num->num->num) (x:num) (y:num) = 0) /\
        (ALLN:(num->bool)->num->bool) (P:num->bool)
        (@(y:num). ?(x:num). (NPAIR:num->num->num) (x:num) (y:num) = 0)
   else (T:bool)) =
  (T:bool) [2] by REWRITE_TAC [NPAIR_NONZERO];
  (ALLN:(num->bool)->num->bool) (P:num->bool) 0 = (T:bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [ALLN_DEF]),2;
  (if (?(x':num). (x:num) = (x':num)) /\
      (?(y':num). (y:num) = (y':num))
   then (P:num->bool)
        (@(x':num).
             (x':num) = (x:num) /\ (?(y':num). (y':num) = (y:num))) /\
        (ALLN:(num->bool)->num->bool) (P:num->bool)
        (@(y':num).
             (?(x':num). (x':num) = (x:num)) /\ (y':num) = (y:num))
   else (T:bool)) =
  ((P:num->bool) (x:num) /\
   (ALLN:(num->bool)->num->bool) (P:num->bool) (y:num)) [4]
    from REWRITE_TAC [EXISTS_REFL; GSYM EXISTS_REFL];
  (if ?(x':num) (y':num).
          (NPAIR:num->num->num) (x:num) (y:num) =
          (NPAIR:num->num->num) (x':num) (y':num)
   then (P:num->bool)
        (@(x':num).
             ?(y':num).
                 (NPAIR:num->num->num) (x':num) (y':num) =
                 (NPAIR:num->num->num) (x:num) (y:num)) /\
        (ALLN:(num->bool)->num->bool) (P:num->bool)
        (@(y':num).
             ?(x':num).
                 (NPAIR:num->num->num) (x':num) (y':num) =
                 (NPAIR:num->num->num) (x:num) (y:num))
   else (T:bool)) =
  ((P:num->bool) (x:num) /\
   (ALLN:(num->bool)->num->bool) (P:num->bool) (y:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NPAIR_INJ; LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM]),4;
  (ALLN:(num->bool)->num->bool) (P:num->bool)
  ((NPAIR:num->num->num) (x:num) (y:num)) =
  ((P:num->bool) (x:num) /\
   (ALLN:(num->bool)->num->bool) (P:num->bool) (y:num)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [ALLN_DEF]),5;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),3,6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Valid term.                                                               *)
(* ------------------------------------------------------------------------- *)

let TERM1 = new_definition
  `TERM1 x y <=>
        (?l u. (x = l) /\ (y = NPAIR (NPAIR 0 u) l)) \/
        (?l. (x = l) /\ (y = NPAIR (NPAIR 1 0) l)) \/
        (?t l. (x = NPAIR t l) /\ (y = NPAIR (NPAIR 2 t) l)) \/
        (?n s t l. ((n = 3) \/ (n = 4)) /\
                   (x = NPAIR s (NPAIR t l)) /\
                   (y = NPAIR (NPAIR n (NPAIR s t)) l))`;;

let TERM = new_definition
  `TERM n <=> RTC TERM1 0 (NPAIR n 0)`;;

let isagterm = new_definition
  `isagterm n <=> ?t. n = gterm t`;;

let TERM_LEMMA1 = Miz3_inline.prove
 (`!x y. TERM1 x y ==> ALLN isagterm x ==> ALLN isagterm y`,
  ("@binding:Arithmetic/arithprov.ml:54:4:TERM_LEMMA1:0", {miz|!(x:num) (y:num).
    (TERM1:num->num->bool) (x:num) (y:num)
    ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
    ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (y:num) [1]
proof
  let x y be num;
  (!(l:num) (u:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 (u:num)) (l:num)
       ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (l:num)
       ==> (?(t:term).
                (NPAIR:num->num->num) 0 (u:num) =
                (gterm:term->num) (t:term))) /\
  (!(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 1 0) (l:num)
       ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (l:num)
       ==> (?(t:term).
                (NPAIR:num->num->num) 1 0 = (gterm:term->num) (t:term))) /\
  (!(t:num) (l:num).
       (x:num) = (NPAIR:num->num->num) (t:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 2 (t:num)) (l:num)
       ==> (?(t':term). (t:num) = (gterm:term->num) (t':term)) /\
           (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (l:num)
       ==> (?(t':term).
                (NPAIR:num->num->num) 2 (t:num) =
                (gterm:term->num) (t':term))) /\
  (!(n:num) (s:num) (t:num) (l:num).
       ((n:num) = 3 \/ (n:num) = 4) /\
       (x:num) =
       (NPAIR:num->num->num) (s:num)
       ((NPAIR:num->num->num) (t:num) (l:num)) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (s:num) (t:num)))
       (l:num)
       ==> (?(t:term). (s:num) = (gterm:term->num) (t:term)) /\
           (?(t':term). (t:num) = (gterm:term->num) (t':term)) /\
           (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (l:num)
       ==> (?(t':term).
                (NPAIR:num->num->num) (n:num)
                ((NPAIR:num->num->num) (s:num) (t:num)) =
                (gterm:term->num) (t':term))) [2]
    by MESON_TAC [gterm; NUMBER_SURJ];
  ((?(l:num) (u:num).
        (x:num) = (l:num) /\
        (y:num) =
        (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 (u:num)) (l:num))
   ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
   ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (y:num)) /\
  ((?(l:num).
        (x:num) = (l:num) /\
        (y:num) =
        (NPAIR:num->num->num) ((NPAIR:num->num->num) 1 0) (l:num))
   ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
   ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (y:num)) /\
  ((?(t:num) (l:num).
        (x:num) = (NPAIR:num->num->num) (t:num) (l:num) /\
        (y:num) =
        (NPAIR:num->num->num) ((NPAIR:num->num->num) 2 (t:num)) (l:num))
   ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
   ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (y:num)) /\
  ((?(n:num) (s:num) (t:num) (l:num).
        ((n:num) = 3 \/ (n:num) = 4) /\
        (x:num) =
        (NPAIR:num->num->num) (s:num)
        ((NPAIR:num->num->num) (t:num) (l:num)) /\
        (y:num) =
        (NPAIR:num->num->num)
        ((NPAIR:num->num->num) (n:num)
        ((NPAIR:num->num->num) (s:num) (t:num)))
        (l:num))
   ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
   ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (y:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM; ALLN; isagterm]),2;
  (?(l:num) (u:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 (u:num)) (l:num)) \/
  (?(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 1 0) (l:num)) \/
  (?(t:num) (l:num).
       (x:num) = (NPAIR:num->num->num) (t:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 2 (t:num)) (l:num)) \/
  (?(n:num) (s:num) (t:num) (l:num).
       ((n:num) = 3 \/ (n:num) = 4) /\
       (x:num) =
       (NPAIR:num->num->num) (s:num)
       ((NPAIR:num->num->num) (t:num) (l:num)) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (s:num) (t:num)))
       (l:num))
  ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
  ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (y:num) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TERM1]),4;
|miz}));;

let TERM_LEMMA2 = Miz3_inline.prove
 (`!t a. RTC TERM1 a (NPAIR (gterm t) a)`,
  ("@binding:Arithmetic/arithprov.ml:61:4:TERM_LEMMA2:0", {miz|!(t:term) (a:num).
    (RTC:(num->num->bool)->num->num->bool) (TERM1:num->num->bool)
    (a:num)
    ((NPAIR:num->num->num) ((gterm:term->num) (t:term)) (a:num)) [1]
proof
  (!(a:num).
       (RTC:(num->num->bool)->num->num->bool) (TERM1:num->num->bool)
       (a:num)
       ((NPAIR:num->num->num) ((NPAIR:num->num->num) 1 0) (a:num))) /\
  (!(a:num) (a':num).
       (RTC:(num->num->bool)->num->num->bool) (TERM1:num->num->bool)
       (a':num)
       ((NPAIR:num->num->num)
        ((NPAIR:num->num->num) 0 ((number:num->num) (a:num)))
       (a':num))) /\
  (!(a:term).
       (!(a':num).
            (RTC:(num->num->bool)->num->num->bool)
            (TERM1:num->num->bool)
            (a':num)
            ((NPAIR:num->num->num) ((gterm:term->num) (a:term))
            (a':num)))
       ==> (!(a':num).
                (RTC:(num->num->bool)->num->num->bool)
                (TERM1:num->num->bool)
                (a':num)
                ((NPAIR:num->num->num)
                 ((NPAIR:num->num->num) 2 ((gterm:term->num) (a:term)))
                (a':num)))) /\
  (!(a0:term) (a1:term).
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (TERM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
            (a:num))) /\
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (TERM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
            (a:num)))
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                (TERM1:num->num->bool)
                (a:num)
                ((NPAIR:num->num->num)
                 ((NPAIR:num->num->num) 3
                 ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
                 ((gterm:term->num) (a1:term))))
                (a:num)))) /\
  (!(a0:term) (a1:term).
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (TERM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
            (a:num))) /\
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (TERM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
            (a:num)))
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                (TERM1:num->num->bool)
                (a:num)
                ((NPAIR:num->num->num)
                 ((NPAIR:num->num->num) 4
                 ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
                 ((gterm:term->num) (a1:term))))
                (a:num)))) [2] by MESON_TAC [RTC_INC; RTC_TRANS; TERM1];
  (!(a:num).
       (RTC:(num->num->bool)->num->num->bool) (TERM1:num->num->bool)
       (a:num)
       ((NPAIR:num->num->num) ((gterm:term->num) (Z:term)) (a:num))) /\
  (!(a:num) (a':num).
       (RTC:(num->num->bool)->num->num->bool) (TERM1:num->num->bool)
       (a':num)
       ((NPAIR:num->num->num)
        ((gterm:term->num) ((V:num->term) (a:num)))
       (a':num))) /\
  (!(a:term).
       (!(a':num).
            (RTC:(num->num->bool)->num->num->bool)
            (TERM1:num->num->bool)
            (a':num)
            ((NPAIR:num->num->num) ((gterm:term->num) (a:term))
            (a':num)))
       ==> (!(a':num).
                (RTC:(num->num->bool)->num->num->bool)
                (TERM1:num->num->bool)
                (a':num)
                ((NPAIR:num->num->num)
                 ((gterm:term->num) ((Suc:term->term) (a:term)))
                (a':num)))) /\
  (!(a0:term) (a1:term).
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (TERM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
            (a:num))) /\
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (TERM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
            (a:num)))
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                (TERM1:num->num->bool)
                (a:num)
                ((NPAIR:num->num->num)
                 ((gterm:term->num) ((a0:term) ++ (a1:term)))
                (a:num)))) /\
  (!(a0:term) (a1:term).
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (TERM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
            (a:num))) /\
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (TERM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
            (a:num)))
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                (TERM1:num->num->bool)
                (a:num)
                ((NPAIR:num->num->num)
                 ((gterm:term->num) ((a0:term) ** (a1:term)))
                (a:num)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [gterm]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),3;
|miz}));;

let TERM_THM = Miz3_inline.prove
 (`!n. TERM n <=> ?t. n = gterm t`,
  ("@binding:Arithmetic/arithprov.ml:66:4:TERM_THM:0", {miz|!(n:num).
    (TERM:num->bool) (n:num) =
    (?(t:term). (n:num) = (gterm:term->num) (t:term)) [1]
proof
  let n be num;
  !(x:num) (y:num) (z:num).
      ((ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
       ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (y:num)) /\
      ((ALLN:(num->bool)->num->bool) (isagterm:num->bool) (y:num)
       ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (z:num))
      ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
      ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (z:num) [2]
    by MESON_TAC [];
  (!(x:num) (y:num).
       (TERM1:num->num->bool) (x:num) (y:num)
       ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
       ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (y:num)) /\
  (!(x:num).
       (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
       ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)) /\
  (!(x:num) (y:num) (z:num).
       ((ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
        ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (y:num)) /\
       ((ALLN:(num->bool)->num->bool) (isagterm:num->bool) (y:num)
        ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (z:num))
       ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
       ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (z:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TERM_LEMMA1]),2;
  !(x:num) (y:num).
      (RTC:(num->num->bool)->num->num->bool) (TERM1:num->num->bool)
      (x:num)
      (y:num)
      ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (x:num)
      ==> (ALLN:(num->bool)->num->bool) (isagterm:num->bool) (y:num) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC RTC_INDUCT),3;
  (RTC:(num->num->bool)->num->num->bool) (TERM1:num->num->bool) 0
  ((NPAIR:num->num->num) (n:num) 0)
  ==> (?(t:term). (n:num) = (gterm:term->num) (t:term)) [5] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term "!x y. RTC TERM1 x y ==> ALLN isagterm x ==> ALLN isagterm y")
  (fun th -> MESON_TAC [ALLN; isagterm; th])),4;
  (?(t:term). (n:num) = (gterm:term->num) (t:term))
  ==> (RTC:(num->num->bool)->num->num->bool) (TERM1:num->num->bool) 0
      ((NPAIR:num->num->num) (n:num) 0) [6] from MESON_TAC [TERM_LEMMA2];
  (RTC:(num->num->bool)->num->num->bool) (TERM1:num->num->bool) 0
  ((NPAIR:num->num->num) (n:num) 0) =
  (?(t:term). (n:num) = (gterm:term->num) (t:term)) [7]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TERM]),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Valid formula.                                                            *)
(* ------------------------------------------------------------------------- *)

let FORM1 = new_definition
  `FORM1 x y <=>
        (?l. (x = l) /\ (y = NPAIR (NPAIR 0 0) l)) \/
        (?l. (x = l) /\ (y = NPAIR (NPAIR 0 1) l)) \/
        (?n s t l. ((n = 1) \/ (n = 2) \/ (n = 3)) /\
                   TERM s /\ TERM t /\
                   (x = l) /\
                   (y = NPAIR (NPAIR n (NPAIR s t)) l)) \/
        (?p l. (x = NPAIR p l) /\
               (y = NPAIR (NPAIR 4 p) l)) \/
        (?n p q l. ((n = 5) \/ (n = 6) \/ (n = 7) \/ (n = 8)) /\
                   (x = NPAIR p (NPAIR q l)) /\
                   (y = NPAIR (NPAIR n (NPAIR p q)) l)) \/
        (?n u p l. ((n = 9) \/ (n = 10)) /\
                   (x = NPAIR p l) /\
                   (y = NPAIR (NPAIR n (NPAIR u p)) l))`;;

let FORM = new_definition
  `FORM n <=> RTC FORM1 0 (NPAIR n 0)`;;

let isagform = new_definition
  `isagform n <=> ?t. n = gform t`;;

let FORM_LEMMA1 = Miz3_inline.prove
 (`!x y. FORM1 x y ==> ALLN isagform x ==> ALLN isagform y`,
  ("@binding:Arithmetic/arithprov.ml:101:4:FORM_LEMMA1:0", {miz|!(x:num) (y:num).
    (FORM1:num->num->bool) (x:num) (y:num)
    ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
    ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num) [1]
proof
  let x y be num;
  (!(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (l:num)
       ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (l:num)
       ==> (?(t:form).
                (NPAIR:num->num->num) 0 0 = (gform:form->num) (t:form))) /\
  (!(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (l:num)
       ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (l:num)
       ==> (?(t:form).
                (NPAIR:num->num->num) 0 1 = (gform:form->num) (t:form))) /\
  (!(n:num) (s:num) (t:num) (l:num).
       ((n:num) = 1 \/ (n:num) = 2 \/ (n:num) = 3) /\
       (TERM:num->bool) (s:num) /\
       (TERM:num->bool) (t:num) /\
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (s:num) (t:num)))
       (l:num)
       ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (l:num)
       ==> (?(t':form).
                (NPAIR:num->num->num) (n:num)
                ((NPAIR:num->num->num) (s:num) (t:num)) =
                (gform:form->num) (t':form))) /\
  (!(p:num) (l:num).
       (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num)) (l:num)
       ==> (?(t:form). (p:num) = (gform:form->num) (t:form)) /\
           (ALLN:(num->bool)->num->bool) (isagform:num->bool) (l:num)
       ==> (?(t:form).
                (NPAIR:num->num->num) 4 (p:num) =
                (gform:form->num) (t:form))) /\
  (!(n:num) (p:num) (q:num) (l:num).
       ((n:num) = 5 \/ (n:num) = 6 \/ (n:num) = 7 \/ (n:num) = 8) /\
       (x:num) =
       (NPAIR:num->num->num) (p:num)
       ((NPAIR:num->num->num) (q:num) (l:num)) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (p:num) (q:num)))
       (l:num)
       ==> (?(t:form). (p:num) = (gform:form->num) (t:form)) /\
           (?(t:form). (q:num) = (gform:form->num) (t:form)) /\
           (ALLN:(num->bool)->num->bool) (isagform:num->bool) (l:num)
       ==> (?(t:form).
                (NPAIR:num->num->num) (n:num)
                ((NPAIR:num->num->num) (p:num) (q:num)) =
                (gform:form->num) (t:form))) /\
  (!(n:num) (u:num) (p:num) (l:num).
       ((n:num) = 9 \/ (n:num) = 10) /\
       (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (u:num) (p:num)))
       (l:num)
       ==> (?(t:form). (p:num) = (gform:form->num) (t:form)) /\
           (ALLN:(num->bool)->num->bool) (isagform:num->bool) (l:num)
       ==> (?(t:form).
                (NPAIR:num->num->num) (n:num)
                ((NPAIR:num->num->num) (u:num) (p:num)) =
                (gform:form->num) (t:form))) [2]
    by MESON_TAC [gform; TERM_THM; NUMBER_SURJ];
  ((?(l:num).
        (x:num) = (l:num) /\
        (y:num) =
        (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (l:num))
   ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
   ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num)) /\
  ((?(l:num).
        (x:num) = (l:num) /\
        (y:num) =
        (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (l:num))
   ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
   ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num)) /\
  ((?(n:num) (s:num) (t:num) (l:num).
        ((n:num) = 1 \/ (n:num) = 2 \/ (n:num) = 3) /\
        (TERM:num->bool) (s:num) /\
        (TERM:num->bool) (t:num) /\
        (x:num) = (l:num) /\
        (y:num) =
        (NPAIR:num->num->num)
        ((NPAIR:num->num->num) (n:num)
        ((NPAIR:num->num->num) (s:num) (t:num)))
        (l:num))
   ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
   ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num)) /\
  ((?(p:num) (l:num).
        (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
        (y:num) =
        (NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num)) (l:num))
   ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
   ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num)) /\
  ((?(n:num) (p:num) (q:num) (l:num).
        ((n:num) = 5 \/ (n:num) = 6 \/ (n:num) = 7 \/ (n:num) = 8) /\
        (x:num) =
        (NPAIR:num->num->num) (p:num)
        ((NPAIR:num->num->num) (q:num) (l:num)) /\
        (y:num) =
        (NPAIR:num->num->num)
        ((NPAIR:num->num->num) (n:num)
        ((NPAIR:num->num->num) (p:num) (q:num)))
        (l:num))
   ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
   ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num)) /\
  ((?(n:num) (u:num) (p:num) (l:num).
        ((n:num) = 9 \/ (n:num) = 10) /\
        (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
        (y:num) =
        (NPAIR:num->num->num)
        ((NPAIR:num->num->num) (n:num)
        ((NPAIR:num->num->num) (u:num) (p:num)))
        (l:num))
   ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
   ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM; ALLN; isagform]),2;
  (?(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (l:num)) \/
  (?(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (l:num)) \/
  (?(n:num) (s:num) (t:num) (l:num).
       ((n:num) = 1 \/ (n:num) = 2 \/ (n:num) = 3) /\
       (TERM:num->bool) (s:num) /\
       (TERM:num->bool) (t:num) /\
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (s:num) (t:num)))
       (l:num)) \/
  (?(p:num) (l:num).
       (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num)) (l:num)) \/
  (?(n:num) (p:num) (q:num) (l:num).
       ((n:num) = 5 \/ (n:num) = 6 \/ (n:num) = 7 \/ (n:num) = 8) /\
       (x:num) =
       (NPAIR:num->num->num) (p:num)
       ((NPAIR:num->num->num) (q:num) (l:num)) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (p:num) (q:num)))
       (l:num)) \/
  (?(n:num) (u:num) (p:num) (l:num).
       ((n:num) = 9 \/ (n:num) = 10) /\
       (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (u:num) (p:num)))
       (l:num))
  ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
  ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORM1]),4;
|miz}));;

(*** Following really blows up if we just use FORM1
 *** instead of manually breaking up the conjuncts
 ***)

let FORM_LEMMA2 = Miz3_inline.prove
 (`!p a. RTC FORM1 a (NPAIR (gform p) a)`,
  ("@binding:Arithmetic/arithprov.ml:112:4:FORM_LEMMA2:0", {miz|!(p:form) (a:num).
    (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool)
    (a:num)
    ((NPAIR:num->num->num) ((gform:form->num) (p:form)) (a:num)) [1]
proof
  !(a:num).
      (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool)
      (a:num)
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (a:num)) [2] by MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  TERM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]
    (snd (EQ_IMP_RULE (SPEC_ALL FORM1)))];
  !(a:num).
      (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool)
      (a:num)
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (a:num)) [3] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  TERM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]
    (snd (EQ_IMP_RULE (SPEC_ALL FORM1)))];
  !(a0:term) (a1:term) (a:num).
      (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool)
      (a:num)
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
       ((gterm:term->num) (a1:term))))
      (a:num)) [4] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  TERM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]
    (snd (EQ_IMP_RULE (SPEC_ALL FORM1)))];
  !(a0:term) (a1:term) (a:num).
      (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool)
      (a:num)
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 2
       ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
       ((gterm:term->num) (a1:term))))
      (a:num)) [5] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  TERM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]
    (snd (EQ_IMP_RULE (SPEC_ALL FORM1)))];
  !(a0:term) (a1:term) (a:num).
      (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool)
      (a:num)
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 3
       ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
       ((gterm:term->num) (a1:term))))
      (a:num)) [6] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  TERM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]
    (snd (EQ_IMP_RULE (SPEC_ALL FORM1)))];
  !(a:form).
      (!(a':num).
           (RTC:(num->num->bool)->num->num->bool)
           (FORM1:num->num->bool)
           (a':num)
           ((NPAIR:num->num->num) ((gform:form->num) (a:form))
           (a':num)))
      ==> (!(a':num).
               (RTC:(num->num->bool)->num->num->bool)
               (FORM1:num->num->bool)
               (a':num)
               ((NPAIR:num->num->num)
                ((NPAIR:num->num->num) 4 ((gform:form->num) (a:form)))
               (a':num))) [7] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  TERM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]
    (snd (EQ_IMP_RULE (SPEC_ALL FORM1)))];
  !(a0:form) (a1:form).
      (!(a:num).
           (RTC:(num->num->bool)->num->num->bool)
           (FORM1:num->num->bool)
           (a:num)
           ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
           (a:num))) /\
      (!(a:num).
           (RTC:(num->num->bool)->num->num->bool)
           (FORM1:num->num->bool)
           (a:num)
           ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
           (a:num)))
      ==> (!(a:num).
               (RTC:(num->num->bool)->num->num->bool)
               (FORM1:num->num->bool)
               (a:num)
               ((NPAIR:num->num->num)
                ((NPAIR:num->num->num) 5
                ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                ((gform:form->num) (a1:form))))
               (a:num))) [8] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  TERM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]
    (snd (EQ_IMP_RULE (SPEC_ALL FORM1)))];
  !(a0:form) (a1:form).
      (!(a:num).
           (RTC:(num->num->bool)->num->num->bool)
           (FORM1:num->num->bool)
           (a:num)
           ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
           (a:num))) /\
      (!(a:num).
           (RTC:(num->num->bool)->num->num->bool)
           (FORM1:num->num->bool)
           (a:num)
           ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
           (a:num)))
      ==> (!(a:num).
               (RTC:(num->num->bool)->num->num->bool)
               (FORM1:num->num->bool)
               (a:num)
               ((NPAIR:num->num->num)
                ((NPAIR:num->num->num) 6
                ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                ((gform:form->num) (a1:form))))
               (a:num))) [9] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  TERM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]
    (snd (EQ_IMP_RULE (SPEC_ALL FORM1)))];
  !(a0:form) (a1:form).
      (!(a:num).
           (RTC:(num->num->bool)->num->num->bool)
           (FORM1:num->num->bool)
           (a:num)
           ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
           (a:num))) /\
      (!(a:num).
           (RTC:(num->num->bool)->num->num->bool)
           (FORM1:num->num->bool)
           (a:num)
           ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
           (a:num)))
      ==> (!(a:num).
               (RTC:(num->num->bool)->num->num->bool)
               (FORM1:num->num->bool)
               (a:num)
               ((NPAIR:num->num->num)
                ((NPAIR:num->num->num) 7
                ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                ((gform:form->num) (a1:form))))
               (a:num))) [10] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  TERM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]
    (snd (EQ_IMP_RULE (SPEC_ALL FORM1)))];
  !(a0:form) (a1:form).
      (!(a:num).
           (RTC:(num->num->bool)->num->num->bool)
           (FORM1:num->num->bool)
           (a:num)
           ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
           (a:num))) /\
      (!(a:num).
           (RTC:(num->num->bool)->num->num->bool)
           (FORM1:num->num->bool)
           (a:num)
           ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
           (a:num)))
      ==> (!(a:num).
               (RTC:(num->num->bool)->num->num->bool)
               (FORM1:num->num->bool)
               (a:num)
               ((NPAIR:num->num->num)
                ((NPAIR:num->num->num) 8
                ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                ((gform:form->num) (a1:form))))
               (a:num))) [11] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  TERM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]
    (snd (EQ_IMP_RULE (SPEC_ALL FORM1)))];
  !(a0:num) (a1:form).
      (!(a:num).
           (RTC:(num->num->bool)->num->num->bool)
           (FORM1:num->num->bool)
           (a:num)
           ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
           (a:num)))
      ==> (!(a:num).
               (RTC:(num->num->bool)->num->num->bool)
               (FORM1:num->num->bool)
               (a:num)
               ((NPAIR:num->num->num)
                ((NPAIR:num->num->num) 9
                ((NPAIR:num->num->num) ((number:num->num) (a0:num))
                ((gform:form->num) (a1:form))))
               (a:num))) [12] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  TERM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]
    (snd (EQ_IMP_RULE (SPEC_ALL FORM1)))];
  !(a0:num) (a1:form).
      (!(a:num).
           (RTC:(num->num->bool)->num->num->bool)
           (FORM1:num->num->bool)
           (a:num)
           ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
           (a:num)))
      ==> (!(a:num).
               (RTC:(num->num->bool)->num->num->bool)
               (FORM1:num->num->bool)
               (a:num)
               ((NPAIR:num->num->num)
                ((NPAIR:num->num->num) 10
                ((NPAIR:num->num->num) ((number:num->num) (a0:num))
                ((gform:form->num) (a1:form))))
               (a:num))) [13] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  TERM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]
    (snd (EQ_IMP_RULE (SPEC_ALL FORM1)))];
  (!(a:num).
       (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool)
       (a:num)
       ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (a:num))) /\
  (!(a:num).
       (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool)
       (a:num)
       ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (a:num))) /\
  (!(a0:term) (a1:term) (a:num).
       (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool)
       (a:num)
       ((NPAIR:num->num->num)
        ((NPAIR:num->num->num) 1
        ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
        ((gterm:term->num) (a1:term))))
       (a:num))) /\
  (!(a0:term) (a1:term) (a:num).
       (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool)
       (a:num)
       ((NPAIR:num->num->num)
        ((NPAIR:num->num->num) 2
        ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
        ((gterm:term->num) (a1:term))))
       (a:num))) /\
  (!(a0:term) (a1:term) (a:num).
       (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool)
       (a:num)
       ((NPAIR:num->num->num)
        ((NPAIR:num->num->num) 3
        ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
        ((gterm:term->num) (a1:term))))
       (a:num))) /\
  (!(a:form).
       (!(a':num).
            (RTC:(num->num->bool)->num->num->bool)
            (FORM1:num->num->bool)
            (a':num)
            ((NPAIR:num->num->num) ((gform:form->num) (a:form))
            (a':num)))
       ==> (!(a':num).
                (RTC:(num->num->bool)->num->num->bool)
                (FORM1:num->num->bool)
                (a':num)
                ((NPAIR:num->num->num)
                 ((NPAIR:num->num->num) 4 ((gform:form->num) (a:form)))
                (a':num)))) /\
  (!(a0:form) (a1:form).
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (FORM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
            (a:num))) /\
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (FORM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
            (a:num)))
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                (FORM1:num->num->bool)
                (a:num)
                ((NPAIR:num->num->num)
                 ((NPAIR:num->num->num) 5
                 ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                 ((gform:form->num) (a1:form))))
                (a:num)))) /\
  (!(a0:form) (a1:form).
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (FORM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
            (a:num))) /\
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (FORM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
            (a:num)))
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                (FORM1:num->num->bool)
                (a:num)
                ((NPAIR:num->num->num)
                 ((NPAIR:num->num->num) 6
                 ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                 ((gform:form->num) (a1:form))))
                (a:num)))) /\
  (!(a0:form) (a1:form).
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (FORM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
            (a:num))) /\
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (FORM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
            (a:num)))
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                (FORM1:num->num->bool)
                (a:num)
                ((NPAIR:num->num->num)
                 ((NPAIR:num->num->num) 7
                 ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                 ((gform:form->num) (a1:form))))
                (a:num)))) /\
  (!(a0:form) (a1:form).
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (FORM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
            (a:num))) /\
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (FORM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
            (a:num)))
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                (FORM1:num->num->bool)
                (a:num)
                ((NPAIR:num->num->num)
                 ((NPAIR:num->num->num) 8
                 ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                 ((gform:form->num) (a1:form))))
                (a:num)))) /\
  (!(a0:num) (a1:form).
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (FORM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
            (a:num)))
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                (FORM1:num->num->bool)
                (a:num)
                ((NPAIR:num->num->num)
                 ((NPAIR:num->num->num) 9
                 ((NPAIR:num->num->num) ((number:num->num) (a0:num))
                 ((gform:form->num) (a1:form))))
                (a:num)))) /\
  (!(a0:num) (a1:form).
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            (FORM1:num->num->bool)
            (a:num)
            ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
            (a:num)))
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                (FORM1:num->num->bool)
                (a:num)
                ((NPAIR:num->num->num)
                 ((NPAIR:num->num->num) 10
                 ((NPAIR:num->num->num) ((number:num->num) (a0:num))
                 ((gform:form->num) (a1:form))))
                (a:num)))) [14]
    by MIZ3_HOL_BRANCHES [] 12 (REPEAT CONJ_TAC),2,3,4,5,6,7,8,9,10,11,12,13;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(a :num).
      ((((RTC :(num->num->bool)->num->num->bool)
         (FORM1 :num->num->bool)) (a :num))
       (((NPAIR :num->num->num) ((gform :form->num) (False :form)))
        (a :num))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(a :num).
       ((((RTC :(num->num->bool)->num->num->bool)
          (FORM1 :num->num->bool)) (a :num))
        (((NPAIR :num->num->num) ((gform :form->num) (True :form)))
         (a :num))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          (((!) :(num->bool)->bool)
           (\(a :num).
            ((((RTC :(num->num->bool)->num->num->bool)
               (FORM1 :num->num->bool)) (a :num))
             (((NPAIR :num->num->num)
               ((gform :form->num)
                ((((===) :term->term->form) (a0 :term)) (a1 :term))))
              (a :num))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           (((!) :(num->bool)->bool)
            (\(a :num).
             ((((RTC :(num->num->bool)->num->num->bool)
                (FORM1 :num->num->bool)) (a :num))
              (((NPAIR :num->num->num)
                ((gform :form->num)
                 ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
               (a :num))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            (((!) :(num->bool)->bool)
             (\(a :num).
              ((((RTC :(num->num->bool)->num->num->bool)
                 (FORM1 :num->num->bool)) (a :num))
               (((NPAIR :num->num->num)
                 ((gform :form->num)
                  ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
                (a :num))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(a' :num).
               ((((RTC :(num->num->bool)->num->num->bool)
                  (FORM1 :num->num->bool)) (a' :num))
                (((NPAIR :num->num->num)
                  ((gform :form->num) (a :form))) (a' :num))))))
            (((!) :(num->bool)->bool)
             (\(a' :num).
              ((((RTC :(num->num->bool)->num->num->bool)
                 (FORM1 :num->num->bool)) (a' :num))
               (((NPAIR :num->num->num)
                 ((gform :form->num) ((Not :form->form) (a :form))))
                (a' :num)))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(a :num).
                    ((((RTC :(num->num->bool)->num->num->bool)
                       (FORM1 :num->num->bool)) (a :num))
                     (((NPAIR :num->num->num)
                       ((gform :form->num) (a0 :form))) (a :num))))))
                 (((!) :(num->bool)->bool)
                  (\(a :num).
                   ((((RTC :(num->num->bool)->num->num->bool)
                      (FORM1 :num->num->bool)) (a :num))
                    (((NPAIR :num->num->num)
                      ((gform :form->num) (a1 :form))) (a :num)))))))
               (((!) :(num->bool)->bool)
                (\(a :num).
                 ((((RTC :(num->num->bool)->num->num->bool)
                    (FORM1 :num->num->bool)) (a :num))
                  (((NPAIR :num->num->num)
                    ((gform :form->num)
                     ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
                   (a :num)))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     ((((RTC :(num->num->bool)->num->num->bool)
                        (FORM1 :num->num->bool)) (a :num))
                      (((NPAIR :num->num->num)
                        ((gform :form->num) (a0 :form))) (a :num))))))
                  (((!) :(num->bool)->bool)
                   (\(a :num).
                    ((((RTC :(num->num->bool)->num->num->bool)
                       (FORM1 :num->num->bool)) (a :num))
                     (((NPAIR :num->num->num)
                       ((gform :form->num) (a1 :form))) (a :num)))))))
                (((!) :(num->bool)->bool)
                 (\(a :num).
                  ((((RTC :(num->num->bool)->num->num->bool)
                     (FORM1 :num->num->bool)) (a :num))
                   (((NPAIR :num->num->num)
                     ((gform :form->num)
                      ((((||) :form->form->form) (a0 :form))
                       (a1 :form)))) (a :num)))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(a :num).
                      ((((RTC :(num->num->bool)->num->num->bool)
                         (FORM1 :num->num->bool)) (a :num))
                       (((NPAIR :num->num->num)
                         ((gform :form->num) (a0 :form))) (a :num))))))
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     ((((RTC :(num->num->bool)->num->num->bool)
                        (FORM1 :num->num->bool)) (a :num))
                      (((NPAIR :num->num->num)
                        ((gform :form->num) (a1 :form))) (a :num)))))))
                 (((!) :(num->bool)->bool)
                  (\(a :num).
                   ((((RTC :(num->num->bool)->num->num->bool)
                      (FORM1 :num->num->bool)) (a :num))
                    (((NPAIR :num->num->num)
                      ((gform :form->num)
                       ((((-->) :form->form->form) (a0 :form))
                        (a1 :form)))) (a :num)))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(a :num).
                       ((((RTC :(num->num->bool)->num->num->bool)
                          (FORM1 :num->num->bool)) (a :num))
                        (((NPAIR :num->num->num)
                          ((gform :form->num) (a0 :form))) (a :num))))))
                    (((!) :(num->bool)->bool)
                     (\(a :num).
                      ((((RTC :(num->num->bool)->num->num->bool)
                         (FORM1 :num->num->bool)) (a :num))
                       (((NPAIR :num->num->num)
                         ((gform :form->num) (a1 :form))) (a :num)))))))
                  (((!) :(num->bool)->bool)
                   (\(a :num).
                    ((((RTC :(num->num->bool)->num->num->bool)
                       (FORM1 :num->num->bool)) (a :num))
                     (((NPAIR :num->num->num)
                       ((gform :form->num)
                        ((((<->) :form->form->form) (a0 :form))
                         (a1 :form)))) (a :num)))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(a :num).
                      ((((RTC :(num->num->bool)->num->num->bool)
                         (FORM1 :num->num->bool)) (a :num))
                       (((NPAIR :num->num->num)
                         ((gform :form->num) (a1 :form))) (a :num))))))
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     ((((RTC :(num->num->bool)->num->num->bool)
                        (FORM1 :num->num->bool)) (a :num))
                      (((NPAIR :num->num->num)
                        ((gform :form->num)
                         (((!! :num->form->form) (a0 :num)) (a1 :form))))
                       (a :num)))))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     ((((RTC :(num->num->bool)->num->num->bool)
                        (FORM1 :num->num->bool)) (a :num))
                      (((NPAIR :num->num->num)
                        ((gform :form->num) (a1 :form))) (a :num))))))
                  (((!) :(num->bool)->bool)
                   (\(a :num).
                    ((((RTC :(num->num->bool)->num->num->bool)
                       (FORM1 :num->num->bool)) (a :num))
                     (((NPAIR :num->num->num)
                       ((gform :form->num)
                        (((?? :num->form->form) (a0 :num)) (a1 :form))))
                      (a :num))))))))))))))))))))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [gform]),14;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),15;
|miz}));;

let FORM_THM = Miz3_inline.prove
 (`!n. FORM n <=> ?p. n = gform p`,
  ("@binding:Arithmetic/arithprov.ml:120:4:FORM_THM:0", {miz|!(n:num).
    (FORM:num->bool) (n:num) =
    (?(p:form). (n:num) = (gform:form->num) (p:form)) [1]
proof
  let n be num;
  !(x:num) (y:num) (z:num).
      ((ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
       ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num)) /\
      ((ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num)
       ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (z:num))
      ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
      ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (z:num) [2]
    by MESON_TAC [];
  (!(x:num) (y:num).
       (FORM1:num->num->bool) (x:num) (y:num)
       ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
       ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num)) /\
  (!(x:num).
       (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
       ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)) /\
  (!(x:num) (y:num) (z:num).
       ((ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
        ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num)) /\
       ((ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num)
        ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (z:num))
       ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
       ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (z:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORM_LEMMA1]),2;
  !(x:num) (y:num).
      (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool)
      (x:num)
      (y:num)
      ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (x:num)
      ==> (ALLN:(num->bool)->num->bool) (isagform:num->bool) (y:num) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC RTC_INDUCT),3;
  (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool) 0
  ((NPAIR:num->num->num) (n:num) 0)
  ==> (?(p:form). (n:num) = (gform:form->num) (p:form)) [5] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term "!x y. RTC FORM1 x y ==> ALLN isagform x ==> ALLN isagform y")
  (fun th -> MESON_TAC [ALLN; isagform; th])),4;
  (?(p:form). (n:num) = (gform:form->num) (p:form))
  ==> (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool) 0
      ((NPAIR:num->num->num) (n:num) 0) [6] from MESON_TAC [FORM_LEMMA2];
  (RTC:(num->num->bool)->num->num->bool) (FORM1:num->num->bool) 0
  ((NPAIR:num->num->num) (n:num) 0) =
  (?(p:form). (n:num) = (gform:form->num) (p:form)) [7]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORM]),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Term without particular variable.                                         *)
(* ------------------------------------------------------------------------- *)

let FREETERM1 = new_definition
  `FREETERM1 m x y <=>
        (?l u. ~(u = m) /\ (x = l) /\ (y = NPAIR (NPAIR 0 u) l)) \/
        (?l. (x = l) /\ (y = NPAIR (NPAIR 1 0) l)) \/
        (?t l. (x = NPAIR t l) /\ (y = NPAIR (NPAIR 2 t) l)) \/
        (?n s t l. ((n = 3) \/ (n = 4)) /\
                   (x = NPAIR s (NPAIR t l)) /\
                   (y = NPAIR (NPAIR n (NPAIR s t)) l))`;;

let FREETERM = new_definition
  `FREETERM m n <=> RTC (FREETERM1 m) 0 (NPAIR n 0)`;;

let isafterm = new_definition
  `isafterm m n <=> ?t. ~(m IN IMAGE number (FVT t)) /\ (n = gterm t)`;;

let ISAFTERM = Miz3_inline.prove
 (`(~(number x = m) ==> isafterm m (NPAIR 0 (number x))) /\
   isafterm m (NPAIR 1 0) /\
   (isafterm m t ==> isafterm m (NPAIR 2 t)) /\
   (isafterm m s /\ isafterm m t ==> isafterm m (NPAIR 3 (NPAIR s t))) /\
   (isafterm m s /\ isafterm m t ==> isafterm m (NPAIR 4 (NPAIR s t)))`,
  ("@binding:Arithmetic/arithprov.ml:147:4:ISAFTERM:0", {miz|parameter x m s t be num;
(~((number:num->num) (x:num) = (m:num))
 ==> (isafterm:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 0 ((number:num->num) (x:num)))) /\
(isafterm:num->num->bool) (m:num) ((NPAIR:num->num->num) 1 0) /\
((isafterm:num->num->bool) (m:num) (t:num)
 ==> (isafterm:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 2 (t:num))) /\
((isafterm:num->num->bool) (m:num) (s:num) /\
 (isafterm:num->num->bool) (m:num) (t:num)
 ==> (isafterm:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 3 ((NPAIR:num->num->num) (s:num) (t:num)))) /\
((isafterm:num->num->bool) (m:num) (s:num) /\
 (isafterm:num->num->bool) (m:num) (t:num)
 ==> (isafterm:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 4 ((NPAIR:num->num->num) (s:num) (t:num)))) [1]
proof
  ~((number:num->num) (x:num) = (m:num))
  ==> (?(t:term).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (t:term))) /\
           (NPAIR:num->num->num) 0 ((number:num->num) (x:num)) =
           (gterm:term->num) (t:term)) [2]
  proof
    assume ~((number:num->num) (x:num) = (m:num)) [3];
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FVT:term->num->bool) ((V:num->term) (x:num)))) /\
    (NPAIR:num->num->num) 0 ((number:num->num) (x:num)) =
    (gterm:term->num) ((V:num->term) (x:num)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [gterm; FVT; IMAGE_UNION; NOT_IN_EMPTY; IN_SING; IN_UNION; IMAGE_CLAUSES]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "V x")),3,4;
  ~((m:num) IN
    (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
    ((FVT:term->num->bool) (Z:term))) /\
  (NPAIR:num->num->num) 1 0 = (gterm:term->num) (Z:term) [5]
    from ASM_REWRITE_TAC
  [gterm; FVT; IMAGE_UNION; NOT_IN_EMPTY; IN_SING; IN_UNION; IMAGE_CLAUSES];
  ?(t:term).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FVT:term->num->bool) (t:term))) /\
      (NPAIR:num->num->num) 1 0 = (gterm:term->num) (t:term) [6]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Z")),5;
  !(t':term).
      (t:num) = (gterm:term->num) (t':term)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (t':term)))
      ==> (?(t':term).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (t':term))) /\
               (NPAIR:num->num->num) 2 (t:num) =
               (gterm:term->num) (t':term)) [7]
  proof
    let t be term;
    assume (t:num) = (gterm:term->num) (t:term) [8];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (t:term))) [9];
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FVT:term->num->bool) ((Suc:term->term) (t:term)))) /\
    (NPAIR:num->num->num) 2 (t:num) =
    (gterm:term->num) ((Suc:term->term) (t:term)) [10]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [gterm; FVT; IMAGE_UNION; NOT_IN_EMPTY; IN_SING; IN_UNION; IMAGE_CLAUSES]),9,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "Suc t")),9,8,10;
  (?(t':term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t':term))) /\
       (t:num) = (gterm:term->num) (t':term))
  ==> (?(t':term).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (t':term))) /\
           (NPAIR:num->num->num) 2 (t:num) =
           (gterm:term->num) (t':term)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:term") STRIP_ASSUME_TAC)),7;
  !(t':term) (s':term).
      (t:num) = (gterm:term->num) (t':term)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (t':term)))
      ==> (s:num) = (gterm:term->num) (s':term)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (s':term)))
      ==> (?(t':term).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (t':term))) /\
               (NPAIR:num->num->num) 3
               ((NPAIR:num->num->num) (s:num) (t:num)) =
               (gterm:term->num) (t':term)) [12]
  proof
    let t s be term;
    assume (t:num) = (gterm:term->num) (t:term) [13];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (t:term))) [14];
    assume (s:num) = (gterm:term->num) (s:term) [15];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (s:term))) [16];
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FVT:term->num->bool) ((s:term) ++ (t:term)))) /\
    (NPAIR:num->num->num) 3 ((NPAIR:num->num->num) (s:num) (t:num)) =
    (gterm:term->num) ((s:term) ++ (t:term)) [17]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC
  [gterm; FVT; IMAGE_UNION; NOT_IN_EMPTY; IN_SING; IN_UNION; IMAGE_CLAUSES]),16,15,14,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s ++ t")),16,15,14,13,17;
  (?(t:term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t:term))) /\
       (s:num) = (gterm:term->num) (t:term)) /\
  (?(t':term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t':term))) /\
       (t:num) = (gterm:term->num) (t':term))
  ==> (?(t':term).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (t':term))) /\
           (NPAIR:num->num->num) 3
           ((NPAIR:num->num->num) (s:num) (t:num)) =
           (gterm:term->num) (t':term)) [18] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "s:term") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "t:term") STRIP_ASSUME_TAC))),12;
  !(t':term) (s':term).
      (t:num) = (gterm:term->num) (t':term)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (t':term)))
      ==> (s:num) = (gterm:term->num) (s':term)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (s':term)))
      ==> (?(t':term).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (t':term))) /\
               (NPAIR:num->num->num) 4
               ((NPAIR:num->num->num) (s:num) (t:num)) =
               (gterm:term->num) (t':term)) [19]
  proof
    let t s be term;
    assume (t:num) = (gterm:term->num) (t:term) [20];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (t:term))) [21];
    assume (s:num) = (gterm:term->num) (s:term) [22];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (s:term))) [23];
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FVT:term->num->bool) ((s:term) ** (t:term)))) /\
    (NPAIR:num->num->num) 4 ((NPAIR:num->num->num) (s:num) (t:num)) =
    (gterm:term->num) ((s:term) ** (t:term)) [24]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC
  [gterm; FVT; IMAGE_UNION; NOT_IN_EMPTY; IN_SING; IN_UNION; IMAGE_CLAUSES]),23,22,21,20;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s ** t")),23,22,21,20,24;
  (?(t:term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t:term))) /\
       (s:num) = (gterm:term->num) (t:term)) /\
  (?(t':term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t':term))) /\
       (t:num) = (gterm:term->num) (t':term))
  ==> (?(t':term).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (t':term))) /\
           (NPAIR:num->num->num) 4
           ((NPAIR:num->num->num) (s:num) (t:num)) =
           (gterm:term->num) (t':term)) [25] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "s:term") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "t:term") STRIP_ASSUME_TAC))),19;
  (~((number:num->num) (x:num) = (m:num))
   ==> (?(t:term).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (t:term))) /\
            (NPAIR:num->num->num) 0 ((number:num->num) (x:num)) =
            (gterm:term->num) (t:term))) /\
  (?(t:term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t:term))) /\
       (NPAIR:num->num->num) 1 0 = (gterm:term->num) (t:term)) /\
  ((?(t':term).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FVT:term->num->bool) (t':term))) /\
        (t:num) = (gterm:term->num) (t':term))
   ==> (?(t':term).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (t':term))) /\
            (NPAIR:num->num->num) 2 (t:num) =
            (gterm:term->num) (t':term))) /\
  ((?(t:term).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FVT:term->num->bool) (t:term))) /\
        (s:num) = (gterm:term->num) (t:term)) /\
   (?(t':term).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FVT:term->num->bool) (t':term))) /\
        (t:num) = (gterm:term->num) (t':term))
   ==> (?(t':term).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (t':term))) /\
            (NPAIR:num->num->num) 3
            ((NPAIR:num->num->num) (s:num) (t:num)) =
            (gterm:term->num) (t':term))) /\
  ((?(t:term).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FVT:term->num->bool) (t:term))) /\
        (s:num) = (gterm:term->num) (t:term)) /\
   (?(t':term).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FVT:term->num->bool) (t':term))) /\
        (t:num) = (gterm:term->num) (t':term))
   ==> (?(t':term).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (t':term))) /\
            (NPAIR:num->num->num) 4
            ((NPAIR:num->num->num) (s:num) (t:num)) =
            (gterm:term->num) (t':term))) [26]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT CONJ_TAC),2,6,11,18,25;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [isafterm; gterm]),26;
|miz}));;

let FREETERM_LEMMA1 = Miz3_inline.prove
 (`!m x y. FREETERM1 m x y ==> ALLN (isafterm m) x ==> ALLN (isafterm m) y`,
  ("@binding:Arithmetic/arithprov.ml:169:4:FREETERM_LEMMA1:0", {miz|!(m:num) (x:num) (y:num).
    (FREETERM1:num->num->num->bool) (m:num) (x:num) (y:num)
    ==> (ALLN:(num->bool)->num->bool)
        ((isafterm:num->num->bool) (m:num))
        (x:num)
    ==> (ALLN:(num->bool)->num->bool)
        ((isafterm:num->num->bool) (m:num))
        (y:num) [1]
proof
  !(x:num) (m:num) (y:num).
      (FREETERM1:num->num->num->bool) (m:num) (x:num) (y:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isafterm:num->num->bool) (m:num))
          (x:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isafterm:num->num->bool) (m:num))
          (y:num) [2]
  proof
    let x m y be num;
    (!(l:num) (u:num).
     ~((u:num) = (m:num)) /\
     (x:num) = (l:num) /\
     (y:num) =
     (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 (u:num)) (l:num)
     ==> (ALLN:(num->bool)->num->bool)
         ((isafterm:num->num->bool) (m:num))
         (l:num)
     ==> (isafterm:num->num->bool) (m:num)
         ((NPAIR:num->num->num) 0 (u:num))) /\
    (!(l:num).
     (x:num) = (l:num) /\
     (y:num) =
     (NPAIR:num->num->num) ((NPAIR:num->num->num) 1 0) (l:num)
     ==> (ALLN:(num->bool)->num->bool)
         ((isafterm:num->num->bool) (m:num))
         (l:num)
     ==> (isafterm:num->num->bool) (m:num) ((NPAIR:num->num->num) 1 0)) /\
    (!(t:num) (l:num).
     (x:num) = (NPAIR:num->num->num) (t:num) (l:num) /\
     (y:num) =
     (NPAIR:num->num->num) ((NPAIR:num->num->num) 2 (t:num)) (l:num)
     ==> (isafterm:num->num->bool) (m:num) (t:num) /\
         (ALLN:(num->bool)->num->bool)
         ((isafterm:num->num->bool) (m:num))
         (l:num)
     ==> (isafterm:num->num->bool) (m:num)
         ((NPAIR:num->num->num) 2 (t:num))) /\
    (!(n:num) (s:num) (t:num) (l:num).
     ((n:num) = 3 \/ (n:num) = 4) /\
     (x:num) =
     (NPAIR:num->num->num) (s:num)
     ((NPAIR:num->num->num) (t:num) (l:num)) /\
     (y:num) =
     (NPAIR:num->num->num)
     ((NPAIR:num->num->num) (n:num)
     ((NPAIR:num->num->num) (s:num) (t:num)))
     (l:num)
     ==> (isafterm:num->num->bool) (m:num) (s:num) /\
         (isafterm:num->num->bool) (m:num) (t:num) /\
         (ALLN:(num->bool)->num->bool)
         ((isafterm:num->num->bool) (m:num))
         (l:num)
     ==> (isafterm:num->num->bool) (m:num)
         ((NPAIR:num->num->num) (n:num)
         ((NPAIR:num->num->num) (s:num) (t:num)))) [3]
      by MESON_TAC [ISAFTERM; NUMBER_SURJ];
    ((?(l:num) (u:num).
          ~((u:num) = (m:num)) /\
          (x:num) = (l:num) /\
          (y:num) =
          (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 (u:num))
          (l:num))
     ==> (ALLN:(num->bool)->num->bool)
         ((isafterm:num->num->bool) (m:num))
         (x:num)
     ==> (ALLN:(num->bool)->num->bool)
         ((isafterm:num->num->bool) (m:num))
         (y:num)) /\
    ((?(l:num).
          (x:num) = (l:num) /\
          (y:num) =
          (NPAIR:num->num->num) ((NPAIR:num->num->num) 1 0) (l:num))
     ==> (ALLN:(num->bool)->num->bool)
         ((isafterm:num->num->bool) (m:num))
         (x:num)
     ==> (ALLN:(num->bool)->num->bool)
         ((isafterm:num->num->bool) (m:num))
         (y:num)) /\
    ((?(t:num) (l:num).
          (x:num) = (NPAIR:num->num->num) (t:num) (l:num) /\
          (y:num) =
          (NPAIR:num->num->num) ((NPAIR:num->num->num) 2 (t:num))
          (l:num))
     ==> (ALLN:(num->bool)->num->bool)
         ((isafterm:num->num->bool) (m:num))
         (x:num)
     ==> (ALLN:(num->bool)->num->bool)
         ((isafterm:num->num->bool) (m:num))
         (y:num)) /\
    ((?(n:num) (s:num) (t:num) (l:num).
          ((n:num) = 3 \/ (n:num) = 4) /\
          (x:num) =
          (NPAIR:num->num->num) (s:num)
          ((NPAIR:num->num->num) (t:num) (l:num)) /\
          (y:num) =
          (NPAIR:num->num->num)
          ((NPAIR:num->num->num) (n:num)
          ((NPAIR:num->num->num) (s:num) (t:num)))
          (l:num))
     ==> (ALLN:(num->bool)->num->bool)
         ((isafterm:num->num->bool) (m:num))
         (x:num)
     ==> (ALLN:(num->bool)->num->bool)
         ((isafterm:num->num->bool) (m:num))
         (y:num)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM; ALLN]),3;
    (?(l:num) (u:num).
         ~((u:num) = (m:num)) /\
         (x:num) = (l:num) /\
         (y:num) =
         (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 (u:num))
         (l:num)) \/
    (?(l:num).
         (x:num) = (l:num) /\
         (y:num) =
         (NPAIR:num->num->num) ((NPAIR:num->num->num) 1 0) (l:num)) \/
    (?(t:num) (l:num).
         (x:num) = (NPAIR:num->num->num) (t:num) (l:num) /\
         (y:num) =
         (NPAIR:num->num->num) ((NPAIR:num->num->num) 2 (t:num))
         (l:num)) \/
    (?(n:num) (s:num) (t:num) (l:num).
         ((n:num) = 3 \/ (n:num) = 4) /\
         (x:num) =
         (NPAIR:num->num->num) (s:num)
         ((NPAIR:num->num->num) (t:num) (l:num)) /\
         (y:num) =
         (NPAIR:num->num->num)
         ((NPAIR:num->num->num) (n:num)
         ((NPAIR:num->num->num) (s:num) (t:num)))
         (l:num))
    ==> (ALLN:(num->bool)->num->bool)
        ((isafterm:num->num->bool) (m:num))
        (x:num)
    ==> (ALLN:(num->bool)->num->bool)
        ((isafterm:num->num->bool) (m:num))
        (y:num) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FREETERM1]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FREETERM_LEMMA2 = Miz3_inline.prove
 (`!m t a. ~(m IN IMAGE number (FVT t))
           ==> RTC (FREETERM1 m) a (NPAIR (gterm t) a)`,
  ("@binding:Arithmetic/arithprov.ml:176:4:FREETERM_LEMMA2:0", {miz|!(m:num) (t:term) (a:num).
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FVT:term->num->bool) (t:term)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREETERM1:num->num->num->bool) (m:num))
        (a:num)
        ((NPAIR:num->num->num) ((gterm:term->num) (t:term)) (a:num)) [1]
proof
  let m be num;
  !(a:num).
      (RTC:(num->num->bool)->num->num->bool)
      ((FREETERM1:num->num->num->bool) (m:num))
      (a:num)
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 1 0) (a:num)) [2]
    by MESON_TAC [RTC_INC; RTC_TRANS; FREETERM1];
  !(a:num) (a':num).
      ~((m:num) = (number:num->num) (a:num))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREETERM1:num->num->num->bool) (m:num))
          (a':num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 0 ((number:num->num) (a:num)))
          (a':num)) [3] from MESON_TAC [RTC_INC; RTC_TRANS; FREETERM1];
  !(a:term) (a':num).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FVT:term->num->bool) (a:term)))
      ==> (!(a':num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (a:term)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREETERM1:num->num->num->bool) (m:num))
                   (a':num)
                   ((NPAIR:num->num->num) ((gterm:term->num) (a:term))
                   (a':num)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREETERM1:num->num->num->bool) (m:num))
          (a':num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 2 ((gterm:term->num) (a:term)))
          (a':num)) [4]
  proof
    let a be term;
    let a' be num;
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (a:term))) [5];
    (!(a':num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREETERM1:num->num->num->bool) (m:num))
         (a':num)
         ((NPAIR:num->num->num) ((gterm:term->num) (a:term)) (a':num)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREETERM1:num->num->num->bool) (m:num))
        (a':num)
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 2 ((gterm:term->num) (a:term)))
        (a':num)) [6]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [RTC_INC; RTC_TRANS; FREETERM1]),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,6;
  !(a:term).
      (!(a':num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (a:term)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREETERM1:num->num->num->bool) (m:num))
               (a':num)
               ((NPAIR:num->num->num) ((gterm:term->num) (a:term))
               (a':num)))
      ==> (!(a':num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (a:term)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREETERM1:num->num->num->bool) (m:num))
                   (a':num)
                   ((NPAIR:num->num->num)
                    ((NPAIR:num->num->num) 2
                    ((gterm:term->num) (a:term)))
                   (a':num))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (TRY
  (then_ (REPEAT GEN_TAC)
     (DISCH_THEN (fun th -> then_ (then_ GEN_TAC STRIP_TAC) (MP_TAC th))))),4;
  !(a0:term) (a1:term) (a:num).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FVT:term->num->bool) (a1:term)))
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (a0:term)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (a0:term)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREETERM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
                   (a:num))) /\
          (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (a1:term)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREETERM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
                   (a:num)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREETERM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 3
           ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
           ((gterm:term->num) (a1:term))))
          (a:num)) [8]
  proof
    let a0 a1 be term;
    let a be num;
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (a1:term))) [9];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (a0:term))) [10];
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREETERM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gterm:term->num) (a0:term)) (a:num))) /\
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREETERM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gterm:term->num) (a1:term)) (a:num)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREETERM1:num->num->num->bool) (m:num))
        (a:num)
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 3
         ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
         ((gterm:term->num) (a1:term))))
        (a:num)) [11]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [RTC_INC; RTC_TRANS; FREETERM1]),10,9;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),10,9,11;
  !(a0:term) (a1:term).
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (a0:term)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREETERM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
               (a:num))) /\
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (a1:term)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREETERM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
               (a:num)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (a0:term))) /\
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (a1:term)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREETERM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num)
                    ((NPAIR:num->num->num) 3
                    ((NPAIR:num->num->num)
                     ((gterm:term->num) (a0:term))
                    ((gterm:term->num) (a1:term))))
                   (a:num))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (TRY
  (then_ (REPEAT GEN_TAC)
     (DISCH_THEN (fun th -> then_ (then_ GEN_TAC STRIP_TAC) (MP_TAC th))))),8;
  !(a0:term) (a1:term) (a:num).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FVT:term->num->bool) (a1:term)))
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (a0:term)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (a0:term)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREETERM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
                   (a:num))) /\
          (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (a1:term)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREETERM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
                   (a:num)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREETERM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 4
           ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
           ((gterm:term->num) (a1:term))))
          (a:num)) [13]
  proof
    let a0 a1 be term;
    let a be num;
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (a1:term))) [14];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (a0:term))) [15];
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREETERM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gterm:term->num) (a0:term)) (a:num))) /\
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREETERM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gterm:term->num) (a1:term)) (a:num)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREETERM1:num->num->num->bool) (m:num))
        (a:num)
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 4
         ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
         ((gterm:term->num) (a1:term))))
        (a:num)) [16]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [RTC_INC; RTC_TRANS; FREETERM1]),15,14;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),15,14,16;
  !(a0:term) (a1:term).
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (a0:term)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREETERM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
               (a:num))) /\
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (a1:term)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREETERM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
               (a:num)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (a0:term))) /\
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FVT:term->num->bool) (a1:term)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREETERM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num)
                    ((NPAIR:num->num->num) 4
                    ((NPAIR:num->num->num)
                     ((gterm:term->num) (a0:term))
                    ((gterm:term->num) (a1:term))))
                   (a:num))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (TRY
  (then_ (REPEAT GEN_TAC)
     (DISCH_THEN (fun th -> then_ (then_ GEN_TAC STRIP_TAC) (MP_TAC th))))),13;
  (!(a:num).
       (RTC:(num->num->bool)->num->num->bool)
       ((FREETERM1:num->num->num->bool) (m:num))
       (a:num)
       ((NPAIR:num->num->num) ((NPAIR:num->num->num) 1 0) (a:num))) /\
  (!(a:num) (a':num).
       ~((m:num) = (number:num->num) (a:num))
       ==> (RTC:(num->num->bool)->num->num->bool)
           ((FREETERM1:num->num->num->bool) (m:num))
           (a':num)
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 0 ((number:num->num) (a:num)))
           (a':num))) /\
  (!(a:term).
       (!(a':num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a':num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a:term))
                (a':num)))
       ==> (!(a':num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) (a:term)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREETERM1:num->num->num->bool) (m:num))
                    (a':num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 2
                     ((gterm:term->num) (a:term)))
                    (a':num)))) /\
  (!(a0:term) (a1:term).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a0:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a1:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) (a0:term))) /\
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) (a1:term)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREETERM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 3
                     ((NPAIR:num->num->num)
                      ((gterm:term->num) (a0:term))
                     ((gterm:term->num) (a1:term))))
                    (a:num)))) /\
  (!(a0:term) (a1:term).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a0:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a1:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) (a0:term))) /\
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) (a1:term)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREETERM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 4
                     ((NPAIR:num->num->num)
                      ((gterm:term->num) (a0:term))
                     ((gterm:term->num) (a1:term))))
                    (a:num)))) [18]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT CONJ_TAC),2,3,7,12,17;
  (!(a:num).
       (RTC:(num->num->bool)->num->num->bool)
       ((FREETERM1:num->num->num->bool) (m:num))
       (a:num)
       ((NPAIR:num->num->num) ((NPAIR:num->num->num) 1 0) (a:num))) /\
  (!(a:num) (a':num).
       ~((m:num) = (number:num->num) (a:num))
       ==> (RTC:(num->num->bool)->num->num->bool)
           ((FREETERM1:num->num->num->bool) (m:num))
           (a':num)
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 0 ((number:num->num) (a:num)))
           (a':num))) /\
  (!(a:term).
       (!(a':num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a':num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a:term))
                (a':num)))
       ==> (!(a':num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) (a:term)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREETERM1:num->num->num->bool) (m:num))
                    (a':num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 2
                     ((gterm:term->num) (a:term)))
                    (a':num)))) /\
  (!(a0:term) (a1:term).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a0:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a1:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) (a0:term)) \/
                  (m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) (a1:term)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREETERM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 3
                     ((NPAIR:num->num->num)
                      ((gterm:term->num) (a0:term))
                     ((gterm:term->num) (a1:term))))
                    (a:num)))) /\
  (!(a0:term) (a1:term).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a0:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a1:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) (a0:term)) \/
                  (m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) (a1:term)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREETERM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 4
                     ((NPAIR:num->num->num)
                      ((gterm:term->num) (a0:term))
                     ((gterm:term->num) (a1:term))))
                    (a:num)))) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DE_MORGAN_THM]),18;
  (!(a:num).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (Z:term)))
       ==> (RTC:(num->num->bool)->num->num->bool)
           ((FREETERM1:num->num->num->bool) (m:num))
           (a:num)
           ((NPAIR:num->num->num) ((gterm:term->num) (Z:term)) (a:num))) /\
  (!(a:num) (a':num).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) ((V:num->term) (a:num))))
       ==> (RTC:(num->num->bool)->num->num->bool)
           ((FREETERM1:num->num->num->bool) (m:num))
           (a':num)
           ((NPAIR:num->num->num)
            ((gterm:term->num) ((V:num->term) (a:num)))
           (a':num))) /\
  (!(a:term).
       (!(a':num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a':num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a:term))
                (a':num)))
       ==> (!(a':num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) ((Suc:term->term) (a:term))))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREETERM1:num->num->num->bool) (m:num))
                    (a':num)
                    ((NPAIR:num->num->num)
                     ((gterm:term->num) ((Suc:term->term) (a:term)))
                    (a':num)))) /\
  (!(a0:term) (a1:term).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a0:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a1:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) ((a0:term) ++ (a1:term))))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREETERM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((gterm:term->num) ((a0:term) ++ (a1:term)))
                    (a:num)))) /\
  (!(a0:term) (a1:term).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a0:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FVT:term->num->bool) (a1:term)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREETERM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gterm:term->num) (a1:term))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) ((a0:term) ** (a1:term))))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREETERM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((gterm:term->num) ((a0:term) ** (a1:term)))
                    (a:num)))) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [gterm; FVT; NOT_IN_EMPTY; IN_SING; IN_UNION; IMAGE_CLAUSES; IMAGE_UNION]),19;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),20;
|miz}));;

let FREETERM_THM = Miz3_inline.prove
 (`!m n. FREETERM m n <=> ?t. ~(m IN IMAGE number (FVT(t))) /\ (n = gterm t)`,
  ("@binding:Arithmetic/arithprov.ml:189:4:FREETERM_THM:0", {miz|!(m:num) (n:num).
    (FREETERM:num->num->bool) (m:num) (n:num) =
    (?(t:term).
         ~((m:num) IN
           (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
           ((FVT:term->num->bool) (t:term))) /\
         (n:num) = (gterm:term->num) (t:term)) [1]
proof
  let m n be num;
  !(x:num) (y:num) (z:num).
      ((ALLN:(num->bool)->num->bool)
       ((isafterm:num->num->bool) (m:num))
       (x:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafterm:num->num->bool) (m:num))
           (y:num)) /\
      ((ALLN:(num->bool)->num->bool)
       ((isafterm:num->num->bool) (m:num))
       (y:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafterm:num->num->bool) (m:num))
           (z:num))
      ==> (ALLN:(num->bool)->num->bool)
          ((isafterm:num->num->bool) (m:num))
          (x:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isafterm:num->num->bool) (m:num))
          (z:num) [2] by MESON_TAC [];
  (!(x:num) (y:num).
       (FREETERM1:num->num->num->bool) (m:num) (x:num) (y:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafterm:num->num->bool) (m:num))
           (x:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafterm:num->num->bool) (m:num))
           (y:num)) /\
  (!(x:num).
       (ALLN:(num->bool)->num->bool)
       ((isafterm:num->num->bool) (m:num))
       (x:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafterm:num->num->bool) (m:num))
           (x:num)) /\
  (!(x:num) (y:num) (z:num).
       ((ALLN:(num->bool)->num->bool)
        ((isafterm:num->num->bool) (m:num))
        (x:num)
        ==> (ALLN:(num->bool)->num->bool)
            ((isafterm:num->num->bool) (m:num))
            (y:num)) /\
       ((ALLN:(num->bool)->num->bool)
        ((isafterm:num->num->bool) (m:num))
        (y:num)
        ==> (ALLN:(num->bool)->num->bool)
            ((isafterm:num->num->bool) (m:num))
            (z:num))
       ==> (ALLN:(num->bool)->num->bool)
           ((isafterm:num->num->bool) (m:num))
           (x:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafterm:num->num->bool) (m:num))
           (z:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FREETERM_LEMMA1]),2;
  !(x:num) (y:num).
      (RTC:(num->num->bool)->num->num->bool)
      ((FREETERM1:num->num->num->bool) (m:num))
      (x:num)
      (y:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isafterm:num->num->bool) (m:num))
          (x:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isafterm:num->num->bool) (m:num))
          (y:num) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC RTC_INDUCT),3;
  (RTC:(num->num->bool)->num->num->bool)
  ((FREETERM1:num->num->num->bool) (m:num))
  0
  ((NPAIR:num->num->num) (n:num) 0)
  ==> (?(t:term).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (t:term))) /\
           (n:num) = (gterm:term->num) (t:term)) [5] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!x y. RTC (FREETERM1 m) x y\n                      ==> ALLN (isafterm m) x ==> ALLN (isafterm m) y")
  (fun th -> MESON_TAC [ALLN; isagterm; isafterm; th])),4;
  (?(t:term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t:term))) /\
       (n:num) = (gterm:term->num) (t:term))
  ==> (RTC:(num->num->bool)->num->num->bool)
      ((FREETERM1:num->num->num->bool) (m:num))
      0
      ((NPAIR:num->num->num) (n:num) 0) [6]
    from MESON_TAC [FREETERM_LEMMA2];
  (RTC:(num->num->bool)->num->num->bool)
  ((FREETERM1:num->num->num->bool) (m:num))
  0
  ((NPAIR:num->num->num) (n:num) 0) =
  (?(t:term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t:term))) /\
       (n:num) = (gterm:term->num) (t:term)) [7]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FREETERM]),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Formula without particular free variable.                                 *)
(* ------------------------------------------------------------------------- *)

let FREEFORM1 = new_definition
  `FREEFORM1 m x y <=>
        (?l. (x = l) /\ (y = NPAIR (NPAIR 0 0) l)) \/
        (?l. (x = l) /\ (y = NPAIR (NPAIR 0 1) l)) \/
        (?n s t l. ((n = 1) \/ (n = 2) \/ (n = 3)) /\
                   FREETERM m s /\ FREETERM m t /\
                   (x = l) /\
                   (y = NPAIR (NPAIR n (NPAIR s t)) l)) \/
        (?p l. (x = NPAIR p l) /\
               (y = NPAIR (NPAIR 4 p) l)) \/
        (?n p q l. ((n = 5) \/ (n = 6) \/ (n = 7) \/ (n = 8)) /\
                   (x = NPAIR p (NPAIR q l)) /\
                   (y = NPAIR (NPAIR n (NPAIR p q)) l)) \/
        (?n u p l. ((n = 9) \/ (n = 10)) /\
                   (x = NPAIR p l) /\
                   (y = NPAIR (NPAIR n (NPAIR u p)) l)) \/
        (?n p l. ((n = 9) \/ (n = 10)) /\
                 (x = l) /\ FORM p /\
                 (y = NPAIR (NPAIR n (NPAIR m p)) l))`;;

let FREEFORM = new_definition
  `FREEFORM m n <=> RTC (FREEFORM1 m) 0 (NPAIR n 0)`;;

let isafform = new_definition
  `isafform m n <=> ?p. ~(m IN IMAGE number (FV p)) /\ (n = gform p)`;;

let ISAFFORM = Miz3_inline.prove
 (`isafform m (NPAIR 0 0) /\
   isafform m (NPAIR 0 1) /\
   (isafterm m s /\ isafterm m t ==> isafform m (NPAIR 1 (NPAIR s t))) /\
   (isafterm m s /\ isafterm m t ==> isafform m (NPAIR 2 (NPAIR s t))) /\
   (isafterm m s /\ isafterm m t ==> isafform m (NPAIR 3 (NPAIR s t))) /\
   (isafform m p ==> isafform m (NPAIR 4 p)) /\
   (isafform m p /\ isafform m q ==> isafform m (NPAIR 5 (NPAIR p q))) /\
   (isafform m p /\ isafform m q ==> isafform m (NPAIR 6 (NPAIR p q))) /\
   (isafform m p /\ isafform m q ==> isafform m (NPAIR 7 (NPAIR p q))) /\
   (isafform m p /\ isafform m q ==> isafform m (NPAIR 8 (NPAIR p q))) /\
   (isafform m p ==> isafform m (NPAIR 9 (NPAIR x p))) /\
   (isafform m p ==> isafform m (NPAIR 10 (NPAIR x p))) /\
   (isagform p ==> isafform m (NPAIR 9 (NPAIR m p))) /\
   (isagform p ==> isafform m (NPAIR 10 (NPAIR m p)))`,
  ("@binding:Arithmetic/arithprov.ml:228:4:ISAFFORM:0", {miz|parameter s t q x m p be num;
(isafform:num->num->bool) (m:num) ((NPAIR:num->num->num) 0 0) /\
(isafform:num->num->bool) (m:num) ((NPAIR:num->num->num) 0 1) /\
((isafterm:num->num->bool) (m:num) (s:num) /\
 (isafterm:num->num->bool) (m:num) (t:num)
 ==> (isafform:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 1 ((NPAIR:num->num->num) (s:num) (t:num)))) /\
((isafterm:num->num->bool) (m:num) (s:num) /\
 (isafterm:num->num->bool) (m:num) (t:num)
 ==> (isafform:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 2 ((NPAIR:num->num->num) (s:num) (t:num)))) /\
((isafterm:num->num->bool) (m:num) (s:num) /\
 (isafterm:num->num->bool) (m:num) (t:num)
 ==> (isafform:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 3 ((NPAIR:num->num->num) (s:num) (t:num)))) /\
((isafform:num->num->bool) (m:num) (p:num)
 ==> (isafform:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 4 (p:num))) /\
((isafform:num->num->bool) (m:num) (p:num) /\
 (isafform:num->num->bool) (m:num) (q:num)
 ==> (isafform:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 5 ((NPAIR:num->num->num) (p:num) (q:num)))) /\
((isafform:num->num->bool) (m:num) (p:num) /\
 (isafform:num->num->bool) (m:num) (q:num)
 ==> (isafform:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 6 ((NPAIR:num->num->num) (p:num) (q:num)))) /\
((isafform:num->num->bool) (m:num) (p:num) /\
 (isafform:num->num->bool) (m:num) (q:num)
 ==> (isafform:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 7 ((NPAIR:num->num->num) (p:num) (q:num)))) /\
((isafform:num->num->bool) (m:num) (p:num) /\
 (isafform:num->num->bool) (m:num) (q:num)
 ==> (isafform:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 8 ((NPAIR:num->num->num) (p:num) (q:num)))) /\
((isafform:num->num->bool) (m:num) (p:num)
 ==> (isafform:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 9 ((NPAIR:num->num->num) (x:num) (p:num)))) /\
((isafform:num->num->bool) (m:num) (p:num)
 ==> (isafform:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 10 ((NPAIR:num->num->num) (x:num) (p:num)))) /\
((isagform:num->bool) (p:num)
 ==> (isafform:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 9 ((NPAIR:num->num->num) (m:num) (p:num)))) /\
((isagform:num->bool) (p:num)
 ==> (isafform:num->num->bool) (m:num)
     ((NPAIR:num->num->num) 10 ((NPAIR:num->num->num) (m:num) (p:num)))) [1]
proof
  ~((m:num) IN
    (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
    ((FV:form->num->bool) (False:form))) /\
  (NPAIR:num->num->num) 0 0 = (gform:form->num) (False:form) [2] by ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION];
  ?(p:form).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FV:form->num->bool) (p:form))) /\
      (NPAIR:num->num->num) 0 0 = (gform:form->num) (p:form) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "False")),2;
  ~((m:num) IN
    (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
    ((FV:form->num->bool) (True:form))) /\
  (NPAIR:num->num->num) 0 1 = (gform:form->num) (True:form) [4] from ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION];
  ?(p:form).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FV:form->num->bool) (p:form))) /\
      (NPAIR:num->num->num) 0 1 = (gform:form->num) (p:form) [5]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "True")),4;
  !(t':term) (s':term).
      (t:num) = (gterm:term->num) (t':term)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (t':term)))
      ==> (s:num) = (gterm:term->num) (s':term)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (s':term)))
      ==> (?(p:form).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (p:form))) /\
               (NPAIR:num->num->num) 1
               ((NPAIR:num->num->num) (s:num) (t:num)) =
               (gform:form->num) (p:form)) [6]
  proof
    let t s be term;
    assume (t:num) = (gterm:term->num) (t:term) [7];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (t:term))) [8];
    assume (s:num) = (gterm:term->num) (s:term) [9];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (s:term))) [10];
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool) ((s:term) === (t:term)))) /\
    (NPAIR:num->num->num) 1 ((NPAIR:num->num->num) (s:num) (t:num)) =
    (gform:form->num) ((s:term) === (t:term)) [11] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION]),10,9,8,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s === t")),10,9,8,7,11;
  (?(t:term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t:term))) /\
       (s:num) = (gterm:term->num) (t:term)) /\
  (?(t':term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t':term))) /\
       (t:num) = (gterm:term->num) (t':term))
  ==> (?(p:form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p:form))) /\
           (NPAIR:num->num->num) 1
           ((NPAIR:num->num->num) (s:num) (t:num)) =
           (gform:form->num) (p:form)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac0 = DISCH_THEN (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\nand tac1 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"s:term\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"t:term\") STRIP_ASSUME_TAC))\nand tac2 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"q:form\") STRIP_ASSUME_TAC)) in\ntac1"),6;
  !(t':term) (s':term).
      (t:num) = (gterm:term->num) (t':term)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (t':term)))
      ==> (s:num) = (gterm:term->num) (s':term)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (s':term)))
      ==> (?(p:form).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (p:form))) /\
               (NPAIR:num->num->num) 2
               ((NPAIR:num->num->num) (s:num) (t:num)) =
               (gform:form->num) (p:form)) [13]
  proof
    let t s be term;
    assume (t:num) = (gterm:term->num) (t:term) [14];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (t:term))) [15];
    assume (s:num) = (gterm:term->num) (s:term) [16];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (s:term))) [17];
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool) ((s:term) << (t:term)))) /\
    (NPAIR:num->num->num) 2 ((NPAIR:num->num->num) (s:num) (t:num)) =
    (gform:form->num) ((s:term) << (t:term)) [18] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION]),17,16,15,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s << t")),17,16,15,14,18;
  (?(t:term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t:term))) /\
       (s:num) = (gterm:term->num) (t:term)) /\
  (?(t':term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t':term))) /\
       (t:num) = (gterm:term->num) (t':term))
  ==> (?(p:form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p:form))) /\
           (NPAIR:num->num->num) 2
           ((NPAIR:num->num->num) (s:num) (t:num)) =
           (gform:form->num) (p:form)) [19]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac0 = DISCH_THEN (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\nand tac1 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"s:term\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"t:term\") STRIP_ASSUME_TAC))\nand tac2 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"q:form\") STRIP_ASSUME_TAC)) in\ntac1"),13;
  !(t':term) (s':term).
      (t:num) = (gterm:term->num) (t':term)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (t':term)))
      ==> (s:num) = (gterm:term->num) (s':term)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (s':term)))
      ==> (?(p:form).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (p:form))) /\
               (NPAIR:num->num->num) 3
               ((NPAIR:num->num->num) (s:num) (t:num)) =
               (gform:form->num) (p:form)) [20]
  proof
    let t s be term;
    assume (t:num) = (gterm:term->num) (t:term) [21];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (t:term))) [22];
    assume (s:num) = (gterm:term->num) (s:term) [23];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (s:term))) [24];
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool) ((s:term) <<= (t:term)))) /\
    (NPAIR:num->num->num) 3 ((NPAIR:num->num->num) (s:num) (t:num)) =
    (gform:form->num) ((s:term) <<= (t:term)) [25] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION]),24,23,22,21;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s <<= t")),24,23,22,21,25;
  (?(t:term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t:term))) /\
       (s:num) = (gterm:term->num) (t:term)) /\
  (?(t':term).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (t':term))) /\
       (t:num) = (gterm:term->num) (t':term))
  ==> (?(p:form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p:form))) /\
           (NPAIR:num->num->num) 3
           ((NPAIR:num->num->num) (s:num) (t:num)) =
           (gform:form->num) (p:form)) [26]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac0 = DISCH_THEN (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\nand tac1 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"s:term\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"t:term\") STRIP_ASSUME_TAC))\nand tac2 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"q:form\") STRIP_ASSUME_TAC)) in\ntac1"),20;
  !(p':form).
      (p:num) = (gform:form->num) (p':form)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (p':form)))
      ==> (?(p':form).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (p':form))) /\
               (NPAIR:num->num->num) 4 (p:num) =
               (gform:form->num) (p':form)) [27]
  proof
    let p be form;
    assume (p:num) = (gform:form->num) (p:form) [28];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p:form))) [29];
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool) ((Not:form->form) (p:form)))) /\
    (NPAIR:num->num->num) 4 (p:num) =
    (gform:form->num) ((Not:form->form) (p:form)) [30] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION]),29,28;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "Not p")),29,28,30;
  (?(p':form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p':form))) /\
       (p:num) = (gform:form->num) (p':form))
  ==> (?(p':form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p':form))) /\
           (NPAIR:num->num->num) 4 (p:num) =
           (gform:form->num) (p':form)) [31]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac0 = DISCH_THEN (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\nand tac1 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"s:term\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"t:term\") STRIP_ASSUME_TAC))\nand tac2 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"q:form\") STRIP_ASSUME_TAC)) in\ntac0"),27;
  !(q':form) (p':form).
      (q:num) = (gform:form->num) (q':form)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (q':form)))
      ==> (p:num) = (gform:form->num) (p':form)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (p':form)))
      ==> (?(p':form).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (p':form))) /\
               (NPAIR:num->num->num) 5
               ((NPAIR:num->num->num) (p:num) (q:num)) =
               (gform:form->num) (p':form)) [32]
  proof
    let q p be form;
    assume (q:num) = (gform:form->num) (q:form) [33];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (q:form))) [34];
    assume (p:num) = (gform:form->num) (p:form) [35];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p:form))) [36];
    ((((/\) :bool->bool->bool)
    (((~) :bool->bool)
     ((((IN) :num->(num->bool)->bool) (m :num))
      (((IMAGE :(num->num)->(num->bool)->num->bool) (number :num->num))
       ((FV :form->num->bool)
        ((((&&) :form->form->form) (p :form)) (q :form)))))))
    ((((=) :num->num->bool)
     (((NPAIR :num->num->num)
       ((NUMERAL :num->num)
        ((BIT1 :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
      (((NPAIR :num->num->num) (p :num)) (q :num))))
    ((gform :form->num)
     ((((&&) :form->form->form) (p :form)) (q :form))))) [37] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION]),36,35,34,33;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p && q")),36,35,34,33,37;
  (?(p':form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p':form))) /\
       (p:num) = (gform:form->num) (p':form)) /\
  (?(p:form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p:form))) /\
       (q:num) = (gform:form->num) (p:form))
  ==> (?(p':form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p':form))) /\
           (NPAIR:num->num->num) 5
           ((NPAIR:num->num->num) (p:num) (q:num)) =
           (gform:form->num) (p':form)) [38]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac0 = DISCH_THEN (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\nand tac1 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"s:term\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"t:term\") STRIP_ASSUME_TAC))\nand tac2 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"q:form\") STRIP_ASSUME_TAC)) in\ntac2"),32;
  !(q':form) (p':form).
      (q:num) = (gform:form->num) (q':form)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (q':form)))
      ==> (p:num) = (gform:form->num) (p':form)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (p':form)))
      ==> (?(p':form).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (p':form))) /\
               (NPAIR:num->num->num) 6
               ((NPAIR:num->num->num) (p:num) (q:num)) =
               (gform:form->num) (p':form)) [39]
  proof
    let q p be form;
    assume (q:num) = (gform:form->num) (q:form) [40];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (q:form))) [41];
    assume (p:num) = (gform:form->num) (p:form) [42];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p:form))) [43];
    ((((/\) :bool->bool->bool)
      (((~) :bool->bool)
       ((((IN) :num->(num->bool)->bool) (m :num))
        (((IMAGE :(num->num)->(num->bool)->num->bool)
          (number :num->num))
         ((FV :form->num->bool)
          ((((||) :form->form->form) (p :form)) (q :form)))))))
     ((((=) :num->num->bool)
       (((NPAIR :num->num->num)
         ((NUMERAL :num->num)
          ((BIT0 :num->num)
           ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
        (((NPAIR :num->num->num) (p :num)) (q :num))))
      ((gform :form->num)
       ((((||) :form->form->form) (p :form)) (q :form))))) [44] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION]),43,42,41,40;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p || q")),43,42,41,40,44;
  (?(p':form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p':form))) /\
       (p:num) = (gform:form->num) (p':form)) /\
  (?(p:form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p:form))) /\
       (q:num) = (gform:form->num) (p:form))
  ==> (?(p':form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p':form))) /\
           (NPAIR:num->num->num) 6
           ((NPAIR:num->num->num) (p:num) (q:num)) =
           (gform:form->num) (p':form)) [45]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac0 = DISCH_THEN (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\nand tac1 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"s:term\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"t:term\") STRIP_ASSUME_TAC))\nand tac2 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"q:form\") STRIP_ASSUME_TAC)) in\ntac2"),39;
  !(q':form) (p':form).
      (q:num) = (gform:form->num) (q':form)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (q':form)))
      ==> (p:num) = (gform:form->num) (p':form)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (p':form)))
      ==> (?(p':form).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (p':form))) /\
               (NPAIR:num->num->num) 7
               ((NPAIR:num->num->num) (p:num) (q:num)) =
               (gform:form->num) (p':form)) [46]
  proof
    let q p be form;
    assume (q:num) = (gform:form->num) (q:form) [47];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (q:form))) [48];
    assume (p:num) = (gform:form->num) (p:form) [49];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p:form))) [50];
    ((((/\) :bool->bool->bool)
      (((~) :bool->bool)
       ((((IN) :num->(num->bool)->bool) (m :num))
        (((IMAGE :(num->num)->(num->bool)->num->bool)
          (number :num->num))
         ((FV :form->num->bool)
          ((((-->) :form->form->form) (p :form)) (q :form)))))))
     ((((=) :num->num->bool)
       (((NPAIR :num->num->num)
         ((NUMERAL :num->num)
          ((BIT1 :num->num)
           ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
        (((NPAIR :num->num->num) (p :num)) (q :num))))
      ((gform :form->num)
       ((((-->) :form->form->form) (p :form)) (q :form))))) [51] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION]),50,49,48,47;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p --> q")),50,49,48,47,51;
  (?(p':form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p':form))) /\
       (p:num) = (gform:form->num) (p':form)) /\
  (?(p:form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p:form))) /\
       (q:num) = (gform:form->num) (p:form))
  ==> (?(p':form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p':form))) /\
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (p:num) (q:num)) =
           (gform:form->num) (p':form)) [52]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac0 = DISCH_THEN (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\nand tac1 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"s:term\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"t:term\") STRIP_ASSUME_TAC))\nand tac2 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"q:form\") STRIP_ASSUME_TAC)) in\ntac2"),46;
  !(q':form) (p':form).
      (q:num) = (gform:form->num) (q':form)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (q':form)))
      ==> (p:num) = (gform:form->num) (p':form)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (p':form)))
      ==> (?(p':form).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (p':form))) /\
               (NPAIR:num->num->num) 8
               ((NPAIR:num->num->num) (p:num) (q:num)) =
               (gform:form->num) (p':form)) [53]
  proof
    let q p be form;
    assume (q:num) = (gform:form->num) (q:form) [54];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (q:form))) [55];
    assume (p:num) = (gform:form->num) (p:form) [56];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p:form))) [57];
    ((((/\) :bool->bool->bool)
      (((~) :bool->bool)
       ((((IN) :num->(num->bool)->bool) (m :num))
        (((IMAGE :(num->num)->(num->bool)->num->bool)
          (number :num->num))
         ((FV :form->num->bool)
          ((((<->) :form->form->form) (p :form)) (q :form)))))))
     ((((=) :num->num->bool)
       (((NPAIR :num->num->num)
         ((NUMERAL :num->num)
          ((BIT0 :num->num)
           ((BIT0 :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        (((NPAIR :num->num->num) (p :num)) (q :num))))
      ((gform :form->num)
       ((((<->) :form->form->form) (p :form)) (q :form))))) [58] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION]),57,56,55,54;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p <-> q")),57,56,55,54,58;
  (?(p':form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p':form))) /\
       (p:num) = (gform:form->num) (p':form)) /\
  (?(p:form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p:form))) /\
       (q:num) = (gform:form->num) (p:form))
  ==> (?(p':form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p':form))) /\
           (NPAIR:num->num->num) 8
           ((NPAIR:num->num->num) (p:num) (q:num)) =
           (gform:form->num) (p':form)) [59]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac0 = DISCH_THEN (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\nand tac1 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"s:term\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"t:term\") STRIP_ASSUME_TAC))\nand tac2 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"q:form\") STRIP_ASSUME_TAC)) in\ntac2"),53;
  !(p':form).
      (p:num) = (gform:form->num) (p':form)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (p':form)))
      ==> (?(p':form).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (p':form))) /\
               (NPAIR:num->num->num) 9
               ((NPAIR:num->num->num) (x:num) (p:num)) =
               (gform:form->num) (p':form)) [60]
  proof
    let p be form;
    assume (p:num) = (gform:form->num) (p:form) [61];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p:form))) [62];
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool) (p:form) DELETE
       (denumber:num->num) (x:num))) [63]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC [NUMBER_DENUMBER]),62,61;
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool)
      ((!! :num->form->form) ((denumber:num->num) (x:num)) (p:form)))) /\
    (NPAIR:num->num->num) 9 ((NPAIR:num->num->num) (x:num) (p:num)) =
    (gform:form->num)
    ((!! :num->form->form) ((denumber:num->num) (x:num)) (p:form)) [64] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION]),62,61,63;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "!!(denumber x) p")),62,61,64;
  (?(p':form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p':form))) /\
       (p:num) = (gform:form->num) (p':form))
  ==> (?(p':form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p':form))) /\
           (NPAIR:num->num->num) 9
           ((NPAIR:num->num->num) (x:num) (p:num)) =
           (gform:form->num) (p':form)) [65]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac0 = DISCH_THEN (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\nand tac1 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"s:term\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"t:term\") STRIP_ASSUME_TAC))\nand tac2 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"q:form\") STRIP_ASSUME_TAC)) in\ntac0"),60;
  !(p':form).
      (p:num) = (gform:form->num) (p':form)
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (p':form)))
      ==> (?(p':form).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (p':form))) /\
               (NPAIR:num->num->num) 10
               ((NPAIR:num->num->num) (x:num) (p:num)) =
               (gform:form->num) (p':form)) [66]
  proof
    let p be form;
    assume (p:num) = (gform:form->num) (p:form) [67];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p:form))) [68];
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool) (p:form) DELETE
       (denumber:num->num) (x:num))) [69]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC [NUMBER_DENUMBER]),68,67;
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool)
      ((?? :num->form->form) ((denumber:num->num) (x:num)) (p:form)))) /\
    (NPAIR:num->num->num) 10 ((NPAIR:num->num->num) (x:num) (p:num)) =
    (gform:form->num)
    ((?? :num->form->form) ((denumber:num->num) (x:num)) (p:form)) [70] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION]),68,67,69;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "??(denumber x) p")),68,67,70;
  (?(p':form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p':form))) /\
       (p:num) = (gform:form->num) (p':form))
  ==> (?(p':form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p':form))) /\
           (NPAIR:num->num->num) 10
           ((NPAIR:num->num->num) (x:num) (p:num)) =
           (gform:form->num) (p':form)) [71]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac0 = DISCH_THEN (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\nand tac1 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"s:term\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"t:term\") STRIP_ASSUME_TAC))\nand tac2 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"q:form\") STRIP_ASSUME_TAC)) in\ntac0"),66;
  !(p':form).
      (p:num) = (gform:form->num) (p':form)
      ==> (?(p':form).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (p':form))) /\
               (NPAIR:num->num->num) 9
               ((NPAIR:num->num->num) (m:num) (p:num)) =
               (gform:form->num) (p':form)) [72]
  proof
    let p be form;
    assume (p:num) = (gform:form->num) (p:form) [73];
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool) (p:form) DELETE
       (denumber:num->num) (m:num))) [74]
      by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC [NUMBER_DENUMBER]),73;
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool)
      ((!! :num->form->form) ((denumber:num->num) (m:num)) (p:form)))) /\
    (NPAIR:num->num->num) 9 ((NPAIR:num->num->num) (m:num) (p:num)) =
    (gform:form->num)
    ((!! :num->form->form) ((denumber:num->num) (m:num)) (p:form)) [75] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION]),73,74;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "!!(denumber m) p")),73,75;
  (?(t:form). (p:num) = (gform:form->num) (t:form))
  ==> (?(p':form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p':form))) /\
           (NPAIR:num->num->num) 9
           ((NPAIR:num->num->num) (m:num) (p:num)) =
           (gform:form->num) (p':form)) [76]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac0 = DISCH_THEN (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\nand tac1 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"s:term\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"t:term\") STRIP_ASSUME_TAC))\nand tac2 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"q:form\") STRIP_ASSUME_TAC)) in\ntac0"),72;
  !(p':form).
      (p:num) = (gform:form->num) (p':form)
      ==> (?(p':form).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (p':form))) /\
               (NPAIR:num->num->num) 10
               ((NPAIR:num->num->num) (m:num) (p:num)) =
               (gform:form->num) (p':form)) [77]
  proof
    let p be form;
    assume (p:num) = (gform:form->num) (p:form) [78];
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool) (p:form) DELETE
       (denumber:num->num) (m:num))) [79]
      by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC [NUMBER_DENUMBER]),78;
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool)
      ((?? :num->form->form) ((denumber:num->num) (m:num)) (p:form)))) /\
    (NPAIR:num->num->num) 10 ((NPAIR:num->num->num) (m:num) (p:num)) =
    (gform:form->num)
    ((?? :num->form->form) ((denumber:num->num) (m:num)) (p:form)) [80] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [FV;
  IN_DELETE;
  NOT_IN_EMPTY;
  IN_SING;
  IN_UNION;
  gform;
  NUMBER_DENUMBER;
  IMAGE_CLAUSES;
  IMAGE_UNION]),78,79;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "??(denumber m) p")),78,80;
  (?(t:form). (p:num) = (gform:form->num) (t:form))
  ==> (?(p':form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p':form))) /\
           (NPAIR:num->num->num) 10
           ((NPAIR:num->num->num) (m:num) (p:num)) =
           (gform:form->num) (p':form)) [81]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tac0 = DISCH_THEN (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\nand tac1 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"s:term\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"t:term\") STRIP_ASSUME_TAC))\nand tac2 =\n  DISCH_THEN\n    (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term \"p:form\") STRIP_ASSUME_TAC)\n       (X_CHOOSE_THEN (parse_term \"q:form\") STRIP_ASSUME_TAC)) in\ntac0"),77;
  (?(p:form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p:form))) /\
       (NPAIR:num->num->num) 0 0 = (gform:form->num) (p:form)) /\
  (?(p:form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p:form))) /\
       (NPAIR:num->num->num) 0 1 = (gform:form->num) (p:form)) /\
  ((?(t:term).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FVT:term->num->bool) (t:term))) /\
        (s:num) = (gterm:term->num) (t:term)) /\
   (?(t':term).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FVT:term->num->bool) (t':term))) /\
        (t:num) = (gterm:term->num) (t':term))
   ==> (?(p:form).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (p:form))) /\
            (NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)) =
            (gform:form->num) (p:form))) /\
  ((?(t:term).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FVT:term->num->bool) (t:term))) /\
        (s:num) = (gterm:term->num) (t:term)) /\
   (?(t':term).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FVT:term->num->bool) (t':term))) /\
        (t:num) = (gterm:term->num) (t':term))
   ==> (?(p:form).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (p:form))) /\
            (NPAIR:num->num->num) 2
            ((NPAIR:num->num->num) (s:num) (t:num)) =
            (gform:form->num) (p:form))) /\
  ((?(t:term).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FVT:term->num->bool) (t:term))) /\
        (s:num) = (gterm:term->num) (t:term)) /\
   (?(t':term).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FVT:term->num->bool) (t':term))) /\
        (t:num) = (gterm:term->num) (t':term))
   ==> (?(p:form).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (p:form))) /\
            (NPAIR:num->num->num) 3
            ((NPAIR:num->num->num) (s:num) (t:num)) =
            (gform:form->num) (p:form))) /\
  ((?(p':form).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FV:form->num->bool) (p':form))) /\
        (p:num) = (gform:form->num) (p':form))
   ==> (?(p':form).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (p':form))) /\
            (NPAIR:num->num->num) 4 (p:num) =
            (gform:form->num) (p':form))) /\
  ((?(p':form).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FV:form->num->bool) (p':form))) /\
        (p:num) = (gform:form->num) (p':form)) /\
   (?(p:form).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FV:form->num->bool) (p:form))) /\
        (q:num) = (gform:form->num) (p:form))
   ==> (?(p':form).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (p':form))) /\
            (NPAIR:num->num->num) 5
            ((NPAIR:num->num->num) (p:num) (q:num)) =
            (gform:form->num) (p':form))) /\
  ((?(p':form).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FV:form->num->bool) (p':form))) /\
        (p:num) = (gform:form->num) (p':form)) /\
   (?(p:form).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FV:form->num->bool) (p:form))) /\
        (q:num) = (gform:form->num) (p:form))
   ==> (?(p':form).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (p':form))) /\
            (NPAIR:num->num->num) 6
            ((NPAIR:num->num->num) (p:num) (q:num)) =
            (gform:form->num) (p':form))) /\
  ((?(p':form).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FV:form->num->bool) (p':form))) /\
        (p:num) = (gform:form->num) (p':form)) /\
   (?(p:form).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FV:form->num->bool) (p:form))) /\
        (q:num) = (gform:form->num) (p:form))
   ==> (?(p':form).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (p':form))) /\
            (NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (p:num) (q:num)) =
            (gform:form->num) (p':form))) /\
  ((?(p':form).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FV:form->num->bool) (p':form))) /\
        (p:num) = (gform:form->num) (p':form)) /\
   (?(p:form).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FV:form->num->bool) (p:form))) /\
        (q:num) = (gform:form->num) (p:form))
   ==> (?(p':form).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (p':form))) /\
            (NPAIR:num->num->num) 8
            ((NPAIR:num->num->num) (p:num) (q:num)) =
            (gform:form->num) (p':form))) /\
  ((?(p':form).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FV:form->num->bool) (p':form))) /\
        (p:num) = (gform:form->num) (p':form))
   ==> (?(p':form).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (p':form))) /\
            (NPAIR:num->num->num) 9
            ((NPAIR:num->num->num) (x:num) (p:num)) =
            (gform:form->num) (p':form))) /\
  ((?(p':form).
        ~((m:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
          ((FV:form->num->bool) (p':form))) /\
        (p:num) = (gform:form->num) (p':form))
   ==> (?(p':form).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (p':form))) /\
            (NPAIR:num->num->num) 10
            ((NPAIR:num->num->num) (x:num) (p:num)) =
            (gform:form->num) (p':form))) /\
  ((?(t:form). (p:num) = (gform:form->num) (t:form))
   ==> (?(p':form).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (p':form))) /\
            (NPAIR:num->num->num) 9
            ((NPAIR:num->num->num) (m:num) (p:num)) =
            (gform:form->num) (p':form))) /\
  ((?(t:form). (p:num) = (gform:form->num) (t:form))
   ==> (?(p':form).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (p':form))) /\
            (NPAIR:num->num->num) 10
            ((NPAIR:num->num->num) (m:num) (p:num)) =
            (gform:form->num) (p':form))) [82]
    by MIZ3_HOL_BRANCHES [] 14 (REPEAT CONJ_TAC),3,5,12,19,26,31,38,45,52,59,65,71,76,81;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [isafform; gform; isagform; isafterm]),82;
|miz}));;

let FREEFORM_LEMMA1 = Miz3_inline.prove
 (`!x y. FREEFORM1 m x y ==> ALLN (isafform m) x ==> ALLN (isafform m) y`,
  ("@binding:Arithmetic/arithprov.ml:271:4:FREEFORM_LEMMA1:0", {miz|parameter m be num;
!(x:num) (y:num).
    (FREEFORM1:num->num->num->bool) (m:num) (x:num) (y:num)
    ==> (ALLN:(num->bool)->num->bool)
        ((isafform:num->num->bool) (m:num))
        (x:num)
    ==> (ALLN:(num->bool)->num->bool)
        ((isafform:num->num->bool) (m:num))
        (y:num) [1]
proof
  let x y be num;
  (!(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (l:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) 0 0)) /\
  (!(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (l:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) 0 1)) /\
  (!(n:num) (s:num) (t:num) (l:num).
       ((n:num) = 1 \/ (n:num) = 2 \/ (n:num) = 3) /\
       (isafterm:num->num->bool) (m:num) (s:num) /\
       (isafterm:num->num->bool) (m:num) (t:num) /\
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (s:num) (t:num)))
       (l:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) (n:num)
           ((NPAIR:num->num->num) (s:num) (t:num)))) /\
  (!(p:num) (l:num).
       (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num)) (l:num)
       ==> (isafform:num->num->bool) (m:num) (p:num) /\
           (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) 4 (p:num))) /\
  (!(n:num) (p:num) (q:num) (l:num).
       ((n:num) = 5 \/ (n:num) = 6 \/ (n:num) = 7 \/ (n:num) = 8) /\
       (x:num) =
       (NPAIR:num->num->num) (p:num)
       ((NPAIR:num->num->num) (q:num) (l:num)) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (p:num) (q:num)))
       (l:num)
       ==> (isafform:num->num->bool) (m:num) (p:num) /\
           (isafform:num->num->bool) (m:num) (q:num) /\
           (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) (n:num)
           ((NPAIR:num->num->num) (p:num) (q:num)))) /\
  (!(n:num) (u:num) (p:num) (l:num).
       ((n:num) = 9 \/ (n:num) = 10) /\
       (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (u:num) (p:num)))
       (l:num)
       ==> (isafform:num->num->bool) (m:num) (p:num) /\
           (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) (n:num)
           ((NPAIR:num->num->num) (u:num) (p:num)))) /\
  (!(n:num) (p:num) (l:num).
       ((n:num) = 9 \/ (n:num) = 10) /\
       (x:num) = (l:num) /\
       (isagform:num->bool) (p:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (m:num) (p:num)))
       (l:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) (n:num)
           ((NPAIR:num->num->num) (m:num) (p:num)))) [2]
    by MESON_TAC [ISAFFORM];
  (!(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (l:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) 0 0)) /\
  (!(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (l:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) 0 1)) /\
  (!(n:num) (s:num) (t:num) (l:num).
       ((n:num) = 1 \/ (n:num) = 2 \/ (n:num) = 3) /\
       (isafterm:num->num->bool) (m:num) (s:num) /\
       (isafterm:num->num->bool) (m:num) (t:num) /\
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (s:num) (t:num)))
       (l:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) (n:num)
           ((NPAIR:num->num->num) (s:num) (t:num)))) /\
  (!(p:num) (l:num).
       (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num)) (l:num)
       ==> (isafform:num->num->bool) (m:num) (p:num) /\
           (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) 4 (p:num))) /\
  (!(n:num) (p:num) (q:num) (l:num).
       ((n:num) = 5 \/ (n:num) = 6 \/ (n:num) = 7 \/ (n:num) = 8) /\
       (x:num) =
       (NPAIR:num->num->num) (p:num)
       ((NPAIR:num->num->num) (q:num) (l:num)) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (p:num) (q:num)))
       (l:num)
       ==> (isafform:num->num->bool) (m:num) (p:num) /\
           (isafform:num->num->bool) (m:num) (q:num) /\
           (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) (n:num)
           ((NPAIR:num->num->num) (p:num) (q:num)))) /\
  (!(n:num) (u:num) (p:num) (l:num).
       ((n:num) = 9 \/ (n:num) = 10) /\
       (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (u:num) (p:num)))
       (l:num)
       ==> (isafform:num->num->bool) (m:num) (p:num) /\
           (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) (n:num)
           ((NPAIR:num->num->num) (u:num) (p:num)))) /\
  (!(n:num) (p:num) (l:num).
       ((n:num) = 9 \/ (n:num) = 10) /\
       (x:num) = (l:num) /\
       (FORM:num->bool) (p:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (m:num) (p:num)))
       (l:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) (n:num)
           ((NPAIR:num->num->num) (m:num) (p:num)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORM_THM; GSYM isagform]),2;
  (!(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (l:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) 0 0)) /\
  (!(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (l:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) 0 1)) /\
  (!(n:num) (s:num) (t:num) (l:num).
       ((n:num) = 1 \/ (n:num) = 2 \/ (n:num) = 3) /\
       (FREETERM:num->num->bool) (m:num) (s:num) /\
       (FREETERM:num->num->bool) (m:num) (t:num) /\
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (s:num) (t:num)))
       (l:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) (n:num)
           ((NPAIR:num->num->num) (s:num) (t:num)))) /\
  (!(p:num) (l:num).
       (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num)) (l:num)
       ==> (isafform:num->num->bool) (m:num) (p:num) /\
           (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) 4 (p:num))) /\
  (!(n:num) (p:num) (q:num) (l:num).
       ((n:num) = 5 \/ (n:num) = 6 \/ (n:num) = 7 \/ (n:num) = 8) /\
       (x:num) =
       (NPAIR:num->num->num) (p:num)
       ((NPAIR:num->num->num) (q:num) (l:num)) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (p:num) (q:num)))
       (l:num)
       ==> (isafform:num->num->bool) (m:num) (p:num) /\
           (isafform:num->num->bool) (m:num) (q:num) /\
           (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) (n:num)
           ((NPAIR:num->num->num) (p:num) (q:num)))) /\
  (!(n:num) (u:num) (p:num) (l:num).
       ((n:num) = 9 \/ (n:num) = 10) /\
       (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (u:num) (p:num)))
       (l:num)
       ==> (isafform:num->num->bool) (m:num) (p:num) /\
           (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) (n:num)
           ((NPAIR:num->num->num) (u:num) (p:num)))) /\
  (!(n:num) (p:num) (l:num).
       ((n:num) = 9 \/ (n:num) = 10) /\
       (x:num) = (l:num) /\
       (FORM:num->bool) (p:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (m:num) (p:num)))
       (l:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (l:num)
       ==> (isafform:num->num->bool) (m:num)
           ((NPAIR:num->num->num) (n:num)
           ((NPAIR:num->num->num) (m:num) (p:num)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FREETERM_THM; GSYM isafterm]),3;
  ((?(l:num).
        (x:num) = (l:num) /\
        (y:num) =
        (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (l:num))
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (x:num)
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (y:num)) /\
  ((?(l:num).
        (x:num) = (l:num) /\
        (y:num) =
        (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (l:num))
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (x:num)
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (y:num)) /\
  ((?(n:num) (s:num) (t:num) (l:num).
        ((n:num) = 1 \/ (n:num) = 2 \/ (n:num) = 3) /\
        (FREETERM:num->num->bool) (m:num) (s:num) /\
        (FREETERM:num->num->bool) (m:num) (t:num) /\
        (x:num) = (l:num) /\
        (y:num) =
        (NPAIR:num->num->num)
        ((NPAIR:num->num->num) (n:num)
        ((NPAIR:num->num->num) (s:num) (t:num)))
        (l:num))
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (x:num)
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (y:num)) /\
  ((?(p:num) (l:num).
        (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
        (y:num) =
        (NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num)) (l:num))
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (x:num)
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (y:num)) /\
  ((?(n:num) (p:num) (q:num) (l:num).
        ((n:num) = 5 \/ (n:num) = 6 \/ (n:num) = 7 \/ (n:num) = 8) /\
        (x:num) =
        (NPAIR:num->num->num) (p:num)
        ((NPAIR:num->num->num) (q:num) (l:num)) /\
        (y:num) =
        (NPAIR:num->num->num)
        ((NPAIR:num->num->num) (n:num)
        ((NPAIR:num->num->num) (p:num) (q:num)))
        (l:num))
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (x:num)
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (y:num)) /\
  ((?(n:num) (u:num) (p:num) (l:num).
        ((n:num) = 9 \/ (n:num) = 10) /\
        (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
        (y:num) =
        (NPAIR:num->num->num)
        ((NPAIR:num->num->num) (n:num)
        ((NPAIR:num->num->num) (u:num) (p:num)))
        (l:num))
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (x:num)
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (y:num)) /\
  ((?(n:num) (p:num) (l:num).
        ((n:num) = 9 \/ (n:num) = 10) /\
        (x:num) = (l:num) /\
        (FORM:num->bool) (p:num) /\
        (y:num) =
        (NPAIR:num->num->num)
        ((NPAIR:num->num->num) (n:num)
        ((NPAIR:num->num->num) (m:num) (p:num)))
        (l:num))
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (x:num)
   ==> (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (y:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM; ALLN]),4;
  (?(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (l:num)) \/
  (?(l:num).
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (l:num)) \/
  (?(n:num) (s:num) (t:num) (l:num).
       ((n:num) = 1 \/ (n:num) = 2 \/ (n:num) = 3) /\
       (FREETERM:num->num->bool) (m:num) (s:num) /\
       (FREETERM:num->num->bool) (m:num) (t:num) /\
       (x:num) = (l:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (s:num) (t:num)))
       (l:num)) \/
  (?(p:num) (l:num).
       (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num)) (l:num)) \/
  (?(n:num) (p:num) (q:num) (l:num).
       ((n:num) = 5 \/ (n:num) = 6 \/ (n:num) = 7 \/ (n:num) = 8) /\
       (x:num) =
       (NPAIR:num->num->num) (p:num)
       ((NPAIR:num->num->num) (q:num) (l:num)) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (p:num) (q:num)))
       (l:num)) \/
  (?(n:num) (u:num) (p:num) (l:num).
       ((n:num) = 9 \/ (n:num) = 10) /\
       (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (u:num) (p:num)))
       (l:num)) \/
  (?(n:num) (p:num) (l:num).
       ((n:num) = 9 \/ (n:num) = 10) /\
       (x:num) = (l:num) /\
       (FORM:num->bool) (p:num) /\
       (y:num) =
       (NPAIR:num->num->num)
       ((NPAIR:num->num->num) (n:num)
       ((NPAIR:num->num->num) (m:num) (p:num)))
       (l:num))
  ==> (ALLN:(num->bool)->num->bool) ((isafform:num->num->bool) (m:num))
      (x:num)
  ==> (ALLN:(num->bool)->num->bool) ((isafform:num->num->bool) (m:num))
      (y:num) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FREEFORM1]),6;
|miz}));;

let FREEFORM_LEMMA2 = Miz3_inline.prove
 (`!m p a. ~(m IN IMAGE number (FV p))
           ==> RTC (FREEFORM1 m) a (NPAIR (gform p) a)`,
  ("@binding:Arithmetic/arithprov.ml:279:4:FREEFORM_LEMMA2:0", {miz|!(m:num) (p:form) (a:num).
    ~((m:num) IN
      (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
      ((FV:form->num->bool) (p:form)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREEFORM1:num->num->num->bool) (m:num))
        (a:num)
        ((NPAIR:num->num->num) ((gform:form->num) (p:form)) (a:num)) [1]
proof
  let m be num;
  !(a:num).
      (RTC:(num->num->bool)->num->num->bool)
      ((FREEFORM1:num->num->num->bool) (m:num))
      (a:num)
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (a:num)) [2] by MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))];
  !(a:num).
      (RTC:(num->num->bool)->num->num->bool)
      ((FREEFORM1:num->num->num->bool) (m:num))
      (a:num)
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (a:num)) [3] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))];
  !(a0:term) (a1:term) (a:num).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FVT:term->num->bool) (a0:term))) /\
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FVT:term->num->bool) (a1:term)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREEFORM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 1
           ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
           ((gterm:term->num) (a1:term))))
          (a:num)) [4] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))];
  !(a0:term) (a1:term) (a:num).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FVT:term->num->bool) (a0:term))) /\
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FVT:term->num->bool) (a1:term)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREEFORM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 2
           ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
           ((gterm:term->num) (a1:term))))
          (a:num)) [5] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))];
  !(a0:term) (a1:term) (a:num).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FVT:term->num->bool) (a0:term))) /\
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FVT:term->num->bool) (a1:term)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREEFORM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 3
           ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
           ((gterm:term->num) (a1:term))))
          (a:num)) [6] from MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))];
  !(a:form) (a':num).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FV:form->num->bool) (a:form)))
      ==> (!(a':num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a':num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a:form))
                   (a':num)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREEFORM1:num->num->num->bool) (m:num))
          (a':num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 4 ((gform:form->num) (a:form)))
          (a':num)) [7]
  proof
    let a be form;
    let a' be num;
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a:form))) [8];
    (!(a':num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREEFORM1:num->num->num->bool) (m:num))
         (a':num)
         ((NPAIR:num->num->num) ((gform:form->num) (a:form)) (a':num)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREEFORM1:num->num->num->bool) (m:num))
        (a':num)
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 4 ((gform:form->num) (a:form)))
        (a':num)) [9] by MIZ3_HOL_CONTEXT [""] (MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))]),8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),8,9;
  !(a:form).
      (!(a':num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a:form)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREEFORM1:num->num->num->bool) (m:num))
               (a':num)
               ((NPAIR:num->num->num) ((gform:form->num) (a:form))
               (a':num)))
      ==> (!(a':num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a':num)
                   ((NPAIR:num->num->num)
                    ((NPAIR:num->num->num) 4
                    ((gform:form->num) (a:form)))
                   (a':num))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (TRY
  (then_ (REPEAT GEN_TAC)
     (DISCH_THEN (fun th -> then_ (then_ GEN_TAC STRIP_TAC) (MP_TAC th))))),7;
  !(a0:form) (a1:form) (a:num).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FV:form->num->bool) (a1:form)))
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (a0:form)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a0:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                   (a:num))) /\
          (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                   (a:num)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREEFORM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 5
           ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
           ((gform:form->num) (a1:form))))
          (a:num)) [11]
  proof
    let a0 a1 be form;
    let a be num;
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a1:form))) [12];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a0:form))) [13];
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREEFORM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gform:form->num) (a0:form)) (a:num))) /\
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREEFORM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gform:form->num) (a1:form)) (a:num)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREEFORM1:num->num->num->bool) (m:num))
        (a:num)
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 5
         ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
         ((gform:form->num) (a1:form))))
        (a:num)) [14] by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))]),13,12;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),13,12,14;
  !(a0:form) (a1:form).
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a0:form)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREEFORM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
               (a:num))) /\
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a1:form)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREEFORM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
               (a:num)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a0:form))) /\
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num)
                    ((NPAIR:num->num->num) 5
                    ((NPAIR:num->num->num)
                     ((gform:form->num) (a0:form))
                    ((gform:form->num) (a1:form))))
                   (a:num))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (TRY
  (then_ (REPEAT GEN_TAC)
     (DISCH_THEN (fun th -> then_ (then_ GEN_TAC STRIP_TAC) (MP_TAC th))))),11;
  !(a0:form) (a1:form) (a:num).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FV:form->num->bool) (a1:form)))
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (a0:form)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a0:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                   (a:num))) /\
          (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                   (a:num)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREEFORM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 6
           ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
           ((gform:form->num) (a1:form))))
          (a:num)) [16]
  proof
    let a0 a1 be form;
    let a be num;
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a1:form))) [17];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a0:form))) [18];
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREEFORM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gform:form->num) (a0:form)) (a:num))) /\
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREEFORM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gform:form->num) (a1:form)) (a:num)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREEFORM1:num->num->num->bool) (m:num))
        (a:num)
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 6
         ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
         ((gform:form->num) (a1:form))))
        (a:num)) [19] by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))]),18,17;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),18,17,19;
  !(a0:form) (a1:form).
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a0:form)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREEFORM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
               (a:num))) /\
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a1:form)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREEFORM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
               (a:num)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a0:form))) /\
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num)
                    ((NPAIR:num->num->num) 6
                    ((NPAIR:num->num->num)
                     ((gform:form->num) (a0:form))
                    ((gform:form->num) (a1:form))))
                   (a:num))) [20]
    by MIZ3_HOL_BRANCHES [] 1 (TRY
  (then_ (REPEAT GEN_TAC)
     (DISCH_THEN (fun th -> then_ (then_ GEN_TAC STRIP_TAC) (MP_TAC th))))),16;
  !(a0:form) (a1:form) (a:num).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FV:form->num->bool) (a1:form)))
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (a0:form)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a0:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                   (a:num))) /\
          (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                   (a:num)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREEFORM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
           ((gform:form->num) (a1:form))))
          (a:num)) [21]
  proof
    let a0 a1 be form;
    let a be num;
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a1:form))) [22];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a0:form))) [23];
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREEFORM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gform:form->num) (a0:form)) (a:num))) /\
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREEFORM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gform:form->num) (a1:form)) (a:num)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREEFORM1:num->num->num->bool) (m:num))
        (a:num)
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
         ((gform:form->num) (a1:form))))
        (a:num)) [24] by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))]),23,22;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),23,22,24;
  !(a0:form) (a1:form).
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a0:form)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREEFORM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
               (a:num))) /\
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a1:form)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREEFORM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
               (a:num)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a0:form))) /\
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num)
                    ((NPAIR:num->num->num) 7
                    ((NPAIR:num->num->num)
                     ((gform:form->num) (a0:form))
                    ((gform:form->num) (a1:form))))
                   (a:num))) [25]
    by MIZ3_HOL_BRANCHES [] 1 (TRY
  (then_ (REPEAT GEN_TAC)
     (DISCH_THEN (fun th -> then_ (then_ GEN_TAC STRIP_TAC) (MP_TAC th))))),21;
  !(a0:form) (a1:form) (a:num).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FV:form->num->bool) (a1:form)))
      ==> ~((m:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (a0:form)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a0:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                   (a:num))) /\
          (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                   (a:num)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREEFORM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 8
           ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
           ((gform:form->num) (a1:form))))
          (a:num)) [26]
  proof
    let a0 a1 be form;
    let a be num;
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a1:form))) [27];
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a0:form))) [28];
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREEFORM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gform:form->num) (a0:form)) (a:num))) /\
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREEFORM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gform:form->num) (a1:form)) (a:num)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREEFORM1:num->num->num->bool) (m:num))
        (a:num)
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 8
         ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
         ((gform:form->num) (a1:form))))
        (a:num)) [29] by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))]),28,27;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),28,27,29;
  !(a0:form) (a1:form).
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a0:form)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREEFORM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
               (a:num))) /\
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a1:form)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREEFORM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
               (a:num)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a0:form))) /\
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num)
                    ((NPAIR:num->num->num) 8
                    ((NPAIR:num->num->num)
                     ((gform:form->num) (a0:form))
                    ((gform:form->num) (a1:form))))
                   (a:num))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (TRY
  (then_ (REPEAT GEN_TAC)
     (DISCH_THEN (fun th -> then_ (then_ GEN_TAC STRIP_TAC) (MP_TAC th))))),26;
  !(a0:num) (a:num) (a1:form).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FV:form->num->bool) (a1:form)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                   (a:num)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREEFORM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 9
           ((NPAIR:num->num->num) ((number:num->num) (a0:num))
           ((gform:form->num) (a1:form))))
          (a:num)) [31]
  proof
    let a0 a be num;
    let a1 be form;
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a1:form))) [32];
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREEFORM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gform:form->num) (a1:form)) (a:num)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREEFORM1:num->num->num->bool) (m:num))
        (a:num)
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 9
         ((NPAIR:num->num->num) ((number:num->num) (a0:num))
         ((gform:form->num) (a1:form))))
        (a:num)) [33] by MIZ3_HOL_CONTEXT [""] (MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))]),32;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),32,33;
  !(a0:num) (a:num) (a1:form).
      (m:num) = (number:num->num) (a0:num)
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                   (a:num)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREEFORM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 9
           ((NPAIR:num->num->num) ((number:num->num) (a0:num))
           ((gform:form->num) (a1:form))))
          (a:num)) [34]
  proof
    let a0 a be num;
    let a1 be form;
    assume (m:num) = (number:num->num) (a0:num) [35];
    (!(a:num).
         ~((number:num->num) (a0:num) IN
           (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
           ((FV:form->num->bool) (a1:form)))
         ==> (RTC:(num->num->bool)->num->num->bool)
             ((FREEFORM1:num->num->num->bool)
             ((number:num->num) (a0:num)))
             (a:num)
             ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
             (a:num)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREEFORM1:num->num->num->bool) ((number:num->num) (a0:num)))
        (a:num)
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 9
         ((NPAIR:num->num->num) ((number:num->num) (a0:num))
         ((gform:form->num) (a1:form))))
        (a:num)) [36] by MIZ3_HOL_CONTEXT [""] (MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))]),35;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),35,36;
  !(a0:num) (a1:form).
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a1:form)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREEFORM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
               (a:num)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form))) \/
               (m:num) = (number:num->num) (a0:num)
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num)
                    ((NPAIR:num->num->num) 9
                    ((NPAIR:num->num->num) ((number:num->num) (a0:num))
                    ((gform:form->num) (a1:form))))
                   (a:num))) [37]
    by MIZ3_HOL_BRANCHES [] 2 (TRY
  (then_ (REPEAT GEN_TAC)
     (DISCH_THEN (fun th -> then_ (then_ GEN_TAC STRIP_TAC) (MP_TAC th))))),31,34;
  !(a0:num) (a:num) (a1:form).
      ~((m:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
        ((FV:form->num->bool) (a1:form)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                   (a:num)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREEFORM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 10
           ((NPAIR:num->num->num) ((number:num->num) (a0:num))
           ((gform:form->num) (a1:form))))
          (a:num)) [38]
  proof
    let a0 a be num;
    let a1 be form;
    assume ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a1:form))) [39];
    (!(a:num).
         (RTC:(num->num->bool)->num->num->bool)
         ((FREEFORM1:num->num->num->bool) (m:num))
         (a:num)
         ((NPAIR:num->num->num) ((gform:form->num) (a1:form)) (a:num)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREEFORM1:num->num->num->bool) (m:num))
        (a:num)
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 10
         ((NPAIR:num->num->num) ((number:num->num) (a0:num))
         ((gform:form->num) (a1:form))))
        (a:num)) [40] by MIZ3_HOL_CONTEXT [""] (MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))]),39;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),39,40;
  !(a0:num) (a:num) (a1:form).
      (m:num) = (number:num->num) (a0:num)
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form)))
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                   (a:num)))
      ==> (RTC:(num->num->bool)->num->num->bool)
          ((FREEFORM1:num->num->num->bool) (m:num))
          (a:num)
          ((NPAIR:num->num->num)
           ((NPAIR:num->num->num) 10
           ((NPAIR:num->num->num) ((number:num->num) (a0:num))
           ((gform:form->num) (a1:form))))
          (a:num)) [41]
  proof
    let a0 a be num;
    let a1 be form;
    assume (m:num) = (number:num->num) (a0:num) [42];
    (!(a:num).
         ~((number:num->num) (a0:num) IN
           (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
           ((FV:form->num->bool) (a1:form)))
         ==> (RTC:(num->num->bool)->num->num->bool)
             ((FREEFORM1:num->num->num->bool)
             ((number:num->num) (a0:num)))
             (a:num)
             ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
             (a:num)))
    ==> (RTC:(num->num->bool)->num->num->bool)
        ((FREEFORM1:num->num->num->bool) ((number:num->num) (a0:num)))
        (a:num)
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 10
         ((NPAIR:num->num->num) ((number:num->num) (a0:num))
         ((gform:form->num) (a1:form))))
        (a:num)) [43] by MIZ3_HOL_CONTEXT [""] (MESON_TAC
  [RTC_INC;
  RTC_TRANS;
  FORM_THM;
  REWRITE_RULE
    [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
    FREETERM_THM] (snd (EQ_IMP_RULE (SPEC_ALL FREEFORM1)))]),42;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),42,43;
  !(a0:num) (a1:form).
      (!(a:num).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (a1:form)))
           ==> (RTC:(num->num->bool)->num->num->bool)
               ((FREEFORM1:num->num->num->bool) (m:num))
               (a:num)
               ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
               (a:num)))
      ==> (!(a:num).
               ~((m:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (number:num->num)
                 ((FV:form->num->bool) (a1:form))) \/
               (m:num) = (number:num->num) (a0:num)
               ==> (RTC:(num->num->bool)->num->num->bool)
                   ((FREEFORM1:num->num->num->bool) (m:num))
                   (a:num)
                   ((NPAIR:num->num->num)
                    ((NPAIR:num->num->num) 10
                    ((NPAIR:num->num->num) ((number:num->num) (a0:num))
                    ((gform:form->num) (a1:form))))
                   (a:num))) [44]
    by MIZ3_HOL_BRANCHES [] 2 (TRY
  (then_ (REPEAT GEN_TAC)
     (DISCH_THEN (fun th -> then_ (then_ GEN_TAC STRIP_TAC) (MP_TAC th))))),38,41;
  (!(a:num).
       (RTC:(num->num->bool)->num->num->bool)
       ((FREEFORM1:num->num->num->bool) (m:num))
       (a:num)
       ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (a:num))) /\
  (!(a:num).
       (RTC:(num->num->bool)->num->num->bool)
       ((FREEFORM1:num->num->num->bool) (m:num))
       (a:num)
       ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (a:num))) /\
  (!(a0:term) (a1:term) (a:num).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (a0:term))) /\
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (a1:term)))
       ==> (RTC:(num->num->bool)->num->num->bool)
           ((FREEFORM1:num->num->num->bool) (m:num))
           (a:num)
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
            ((gterm:term->num) (a1:term))))
           (a:num))) /\
  (!(a0:term) (a1:term) (a:num).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (a0:term))) /\
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (a1:term)))
       ==> (RTC:(num->num->bool)->num->num->bool)
           ((FREEFORM1:num->num->num->bool) (m:num))
           (a:num)
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 2
            ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
            ((gterm:term->num) (a1:term))))
           (a:num))) /\
  (!(a0:term) (a1:term) (a:num).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (a0:term))) /\
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (a1:term)))
       ==> (RTC:(num->num->bool)->num->num->bool)
           ((FREEFORM1:num->num->num->bool) (m:num))
           (a:num)
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 3
            ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
            ((gterm:term->num) (a1:term))))
           (a:num))) /\
  (!(a:form).
       (!(a':num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a':num)
                ((NPAIR:num->num->num) ((gform:form->num) (a:form))
                (a':num)))
       ==> (!(a':num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a:form)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a':num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 4
                     ((gform:form->num) (a:form)))
                    (a':num)))) /\
  (!(a0:form) (a1:form).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a0:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a1:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a0:form))) /\
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a1:form)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 5
                     ((NPAIR:num->num->num)
                      ((gform:form->num) (a0:form))
                     ((gform:form->num) (a1:form))))
                    (a:num)))) /\
  (!(a0:form) (a1:form).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a0:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a1:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a0:form))) /\
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a1:form)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 6
                     ((NPAIR:num->num->num)
                      ((gform:form->num) (a0:form))
                     ((gform:form->num) (a1:form))))
                    (a:num)))) /\
  (!(a0:form) (a1:form).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a0:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a1:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a0:form))) /\
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a1:form)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 7
                     ((NPAIR:num->num->num)
                      ((gform:form->num) (a0:form))
                     ((gform:form->num) (a1:form))))
                    (a:num)))) /\
  (!(a0:form) (a1:form).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a0:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a1:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a0:form))) /\
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a1:form)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 8
                     ((NPAIR:num->num->num)
                      ((gform:form->num) (a0:form))
                     ((gform:form->num) (a1:form))))
                    (a:num)))) /\
  (!(a0:num) (a1:form).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a1:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a1:form))) \/
                (m:num) = (number:num->num) (a0:num)
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 9
                     ((NPAIR:num->num->num)
                      ((number:num->num) (a0:num))
                     ((gform:form->num) (a1:form))))
                    (a:num)))) /\
  (!(a0:num) (a1:form).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a1:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a1:form))) \/
                (m:num) = (number:num->num) (a0:num)
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 10
                     ((NPAIR:num->num->num)
                      ((number:num->num) (a0:num))
                     ((gform:form->num) (a1:form))))
                    (a:num)))) [45]
    by MIZ3_HOL_BRANCHES [] 12 (REPEAT CONJ_TAC),2,3,4,5,6,10,15,20,25,30,37,44;
  (!(a:num).
       (RTC:(num->num->bool)->num->num->bool)
       ((FREEFORM1:num->num->num->bool) (m:num))
       (a:num)
       ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0) (a:num))) /\
  (!(a:num).
       (RTC:(num->num->bool)->num->num->bool)
       ((FREEFORM1:num->num->num->bool) (m:num))
       (a:num)
       ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1) (a:num))) /\
  (!(a0:term) (a1:term) (a:num).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (a0:term)) \/
         (m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (a1:term)))
       ==> (RTC:(num->num->bool)->num->num->bool)
           ((FREEFORM1:num->num->num->bool) (m:num))
           (a:num)
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
            ((gterm:term->num) (a1:term))))
           (a:num))) /\
  (!(a0:term) (a1:term) (a:num).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (a0:term)) \/
         (m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (a1:term)))
       ==> (RTC:(num->num->bool)->num->num->bool)
           ((FREEFORM1:num->num->num->bool) (m:num))
           (a:num)
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 2
            ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
            ((gterm:term->num) (a1:term))))
           (a:num))) /\
  (!(a0:term) (a1:term) (a:num).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (a0:term)) \/
         (m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FVT:term->num->bool) (a1:term)))
       ==> (RTC:(num->num->bool)->num->num->bool)
           ((FREEFORM1:num->num->num->bool) (m:num))
           (a:num)
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 3
            ((NPAIR:num->num->num) ((gterm:term->num) (a0:term))
            ((gterm:term->num) (a1:term))))
           (a:num))) /\
  (!(a:form).
       (!(a':num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a':num)
                ((NPAIR:num->num->num) ((gform:form->num) (a:form))
                (a':num)))
       ==> (!(a':num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a:form)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a':num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 4
                     ((gform:form->num) (a:form)))
                    (a':num)))) /\
  (!(a0:form) (a1:form).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a0:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a1:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a0:form)) \/
                  (m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a1:form)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 5
                     ((NPAIR:num->num->num)
                      ((gform:form->num) (a0:form))
                     ((gform:form->num) (a1:form))))
                    (a:num)))) /\
  (!(a0:form) (a1:form).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a0:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a1:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a0:form)) \/
                  (m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a1:form)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 6
                     ((NPAIR:num->num->num)
                      ((gform:form->num) (a0:form))
                     ((gform:form->num) (a1:form))))
                    (a:num)))) /\
  (!(a0:form) (a1:form).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a0:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a1:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a0:form)) \/
                  (m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a1:form)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 7
                     ((NPAIR:num->num->num)
                      ((gform:form->num) (a0:form))
                     ((gform:form->num) (a1:form))))
                    (a:num)))) /\
  (!(a0:form) (a1:form).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a0:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a0:form))
                (a:num))) /\
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a1:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a0:form)) \/
                  (m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a1:form)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 8
                     ((NPAIR:num->num->num)
                      ((gform:form->num) (a0:form))
                     ((gform:form->num) (a1:form))))
                    (a:num)))) /\
  (!(a0:num) (a1:form).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a1:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a1:form)) /\
                  ~((m:num) = (number:num->num) (a0:num)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 9
                     ((NPAIR:num->num->num)
                      ((number:num->num) (a0:num))
                     ((gform:form->num) (a1:form))))
                    (a:num)))) /\
  (!(a0:num) (a1:form).
       (!(a:num).
            ~((m:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              (number:num->num)
              ((FV:form->num->bool) (a1:form)))
            ==> (RTC:(num->num->bool)->num->num->bool)
                ((FREEFORM1:num->num->num->bool) (m:num))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (a1:form))
                (a:num)))
       ==> (!(a:num).
                ~((m:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (a1:form)) /\
                  ~((m:num) = (number:num->num) (a0:num)))
                ==> (RTC:(num->num->bool)->num->num->bool)
                    ((FREEFORM1:num->num->num->bool) (m:num))
                    (a:num)
                    ((NPAIR:num->num->num)
                     ((NPAIR:num->num->num) 10
                     ((NPAIR:num->num->num)
                      ((number:num->num) (a0:num))
                     ((gform:form->num) (a1:form))))
                    (a:num)))) [46]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DE_MORGAN_THM]),45;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(a :num).
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (m :num))
          (((IMAGE :(num->num)->(num->bool)->num->bool)
            (number :num->num)) ((FV :form->num->bool) (False :form))))))
       ((((RTC :(num->num->bool)->num->num->bool)
          ((FREEFORM1 :num->num->num->bool) (m :num))) (a :num))
        (((NPAIR :num->num->num) ((gform :form->num) (False :form)))
         (a :num)))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(a :num).
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((IN) :num->(num->bool)->bool) (m :num))
           (((IMAGE :(num->num)->(num->bool)->num->bool)
             (number :num->num)) ((FV :form->num->bool) (True :form))))))
        ((((RTC :(num->num->bool)->num->num->bool)
           ((FREEFORM1 :num->num->num->bool) (m :num))) (a :num))
         (((NPAIR :num->num->num) ((gform :form->num) (True :form)))
          (a :num)))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          (((!) :(num->bool)->bool)
           (\(a :num).
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :num->(num->bool)->bool) (m :num))
                (((IMAGE :(num->num)->(num->bool)->num->bool)
                  (number :num->num))
                 ((FV :form->num->bool)
                  ((((===) :term->term->form) (a0 :term)) (a1 :term)))))))
             ((((RTC :(num->num->bool)->num->num->bool)
                ((FREEFORM1 :num->num->num->bool) (m :num))) (a :num))
              (((NPAIR :num->num->num)
                ((gform :form->num)
                 ((((===) :term->term->form) (a0 :term)) (a1 :term))))
               (a :num)))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           (((!) :(num->bool)->bool)
            (\(a :num).
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (m :num))
                 (((IMAGE :(num->num)->(num->bool)->num->bool)
                   (number :num->num))
                  ((FV :form->num->bool)
                   ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))))
              ((((RTC :(num->num->bool)->num->num->bool)
                 ((FREEFORM1 :num->num->num->bool) (m :num))) (a :num))
               (((NPAIR :num->num->num)
                 ((gform :form->num)
                  ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
                (a :num)))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            (((!) :(num->bool)->bool)
             (\(a :num).
              ((((==>) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (m :num))
                  (((IMAGE :(num->num)->(num->bool)->num->bool)
                    (number :num->num))
                   ((FV :form->num->bool)
                    ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))))
               ((((RTC :(num->num->bool)->num->num->bool)
                  ((FREEFORM1 :num->num->num->bool) (m :num)))
                 (a :num))
                (((NPAIR :num->num->num)
                  ((gform :form->num)
                   ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
                 (a :num)))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(a' :num).
               ((((==>) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((IN) :num->(num->bool)->bool) (m :num))
                   (((IMAGE :(num->num)->(num->bool)->num->bool)
                     (number :num->num))
                    ((FV :form->num->bool) (a :form))))))
                ((((RTC :(num->num->bool)->num->num->bool)
                   ((FREEFORM1 :num->num->num->bool) (m :num)))
                  (a' :num))
                 (((NPAIR :num->num->num)
                   ((gform :form->num) (a :form))) (a' :num)))))))
            (((!) :(num->bool)->bool)
             (\(a' :num).
              ((((==>) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (m :num))
                  (((IMAGE :(num->num)->(num->bool)->num->bool)
                    (number :num->num))
                   ((FV :form->num->bool)
                    ((Not :form->form) (a :form)))))))
               ((((RTC :(num->num->bool)->num->num->bool)
                  ((FREEFORM1 :num->num->num->bool) (m :num)))
                 (a' :num))
                (((NPAIR :num->num->num)
                  ((gform :form->num) ((Not :form->form) (a :form))))
                 (a' :num))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(a :num).
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((IN) :num->(num->bool)->bool) (m :num))
                        (((IMAGE :(num->num)->(num->bool)->num->bool)
                          (number :num->num))
                         ((FV :form->num->bool) (a0 :form))))))
                     ((((RTC :(num->num->bool)->num->num->bool)
                        ((FREEFORM1 :num->num->num->bool) (m :num)))
                       (a :num))
                      (((NPAIR :num->num->num)
                        ((gform :form->num) (a0 :form))) (a :num)))))))
                 (((!) :(num->bool)->bool)
                  (\(a :num).
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((IN) :num->(num->bool)->bool) (m :num))
                       (((IMAGE :(num->num)->(num->bool)->num->bool)
                         (number :num->num))
                        ((FV :form->num->bool) (a1 :form))))))
                    ((((RTC :(num->num->bool)->num->num->bool)
                       ((FREEFORM1 :num->num->num->bool) (m :num)))
                      (a :num))
                     (((NPAIR :num->num->num)
                       ((gform :form->num) (a1 :form))) (a :num))))))))
               (((!) :(num->bool)->bool)
                (\(a :num).
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((IN) :num->(num->bool)->bool) (m :num))
                     (((IMAGE :(num->num)->(num->bool)->num->bool)
                       (number :num->num))
                      ((FV :form->num->bool)
                       ((((&&) :form->form->form) (a0 :form))
                        (a1 :form)))))))
                  ((((RTC :(num->num->bool)->num->num->bool)
                     ((FREEFORM1 :num->num->num->bool) (m :num)))
                    (a :num))
                   (((NPAIR :num->num->num)
                     ((gform :form->num)
                      ((((&&) :form->form->form) (a0 :form))
                       (a1 :form)))) (a :num))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((IN) :num->(num->bool)->bool) (m :num))
                         (((IMAGE :(num->num)->(num->bool)->num->bool)
                           (number :num->num))
                          ((FV :form->num->bool) (a0 :form))))))
                      ((((RTC :(num->num->bool)->num->num->bool)
                         ((FREEFORM1 :num->num->num->bool) (m :num)))
                        (a :num))
                       (((NPAIR :num->num->num)
                         ((gform :form->num) (a0 :form))) (a :num)))))))
                  (((!) :(num->bool)->bool)
                   (\(a :num).
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((IN) :num->(num->bool)->bool) (m :num))
                        (((IMAGE :(num->num)->(num->bool)->num->bool)
                          (number :num->num))
                         ((FV :form->num->bool) (a1 :form))))))
                     ((((RTC :(num->num->bool)->num->num->bool)
                        ((FREEFORM1 :num->num->num->bool) (m :num)))
                       (a :num))
                      (((NPAIR :num->num->num)
                        ((gform :form->num) (a1 :form))) (a :num))))))))
                (((!) :(num->bool)->bool)
                 (\(a :num).
                  ((((==>) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((IN) :num->(num->bool)->bool) (m :num))
                      (((IMAGE :(num->num)->(num->bool)->num->bool)
                        (number :num->num))
                       ((FV :form->num->bool)
                        ((((||) :form->form->form) (a0 :form))
                         (a1 :form)))))))
                   ((((RTC :(num->num->bool)->num->num->bool)
                      ((FREEFORM1 :num->num->num->bool) (m :num)))
                     (a :num))
                    (((NPAIR :num->num->num)
                      ((gform :form->num)
                       ((((||) :form->form->form) (a0 :form))
                        (a1 :form)))) (a :num))))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(a :num).
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((IN) :num->(num->bool)->bool) (m :num))
                          (((IMAGE :(num->num)->(num->bool)->num->bool)
                            (number :num->num))
                           ((FV :form->num->bool) (a0 :form))))))
                       ((((RTC :(num->num->bool)->num->num->bool)
                          ((FREEFORM1 :num->num->num->bool) (m :num)))
                         (a :num))
                        (((NPAIR :num->num->num)
                          ((gform :form->num) (a0 :form))) (a :num)))))))
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((IN) :num->(num->bool)->bool) (m :num))
                         (((IMAGE :(num->num)->(num->bool)->num->bool)
                           (number :num->num))
                          ((FV :form->num->bool) (a1 :form))))))
                      ((((RTC :(num->num->bool)->num->num->bool)
                         ((FREEFORM1 :num->num->num->bool) (m :num)))
                        (a :num))
                       (((NPAIR :num->num->num)
                         ((gform :form->num) (a1 :form))) (a :num))))))))
                 (((!) :(num->bool)->bool)
                  (\(a :num).
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((IN) :num->(num->bool)->bool) (m :num))
                       (((IMAGE :(num->num)->(num->bool)->num->bool)
                         (number :num->num))
                        ((FV :form->num->bool)
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form)))))))
                    ((((RTC :(num->num->bool)->num->num->bool)
                       ((FREEFORM1 :num->num->num->bool) (m :num)))
                      (a :num))
                     (((NPAIR :num->num->num)
                       ((gform :form->num)
                        ((((-->) :form->form->form) (a0 :form))
                         (a1 :form)))) (a :num))))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(a :num).
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((IN) :num->(num->bool)->bool) (m :num))
                           (((IMAGE :(num->num)->(num->bool)->num->bool)
                             (number :num->num))
                            ((FV :form->num->bool) (a0 :form))))))
                        ((((RTC :(num->num->bool)->num->num->bool)
                           ((FREEFORM1 :num->num->num->bool) (m :num)))
                          (a :num))
                         (((NPAIR :num->num->num)
                           ((gform :form->num) (a0 :form))) (a :num)))))))
                    (((!) :(num->bool)->bool)
                     (\(a :num).
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((IN) :num->(num->bool)->bool) (m :num))
                          (((IMAGE :(num->num)->(num->bool)->num->bool)
                            (number :num->num))
                           ((FV :form->num->bool) (a1 :form))))))
                       ((((RTC :(num->num->bool)->num->num->bool)
                          ((FREEFORM1 :num->num->num->bool) (m :num)))
                         (a :num))
                        (((NPAIR :num->num->num)
                          ((gform :form->num) (a1 :form))) (a :num))))))))
                  (((!) :(num->bool)->bool)
                   (\(a :num).
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((IN) :num->(num->bool)->bool) (m :num))
                        (((IMAGE :(num->num)->(num->bool)->num->bool)
                          (number :num->num))
                         ((FV :form->num->bool)
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form)))))))
                     ((((RTC :(num->num->bool)->num->num->bool)
                        ((FREEFORM1 :num->num->num->bool) (m :num)))
                       (a :num))
                      (((NPAIR :num->num->num)
                        ((gform :form->num)
                         ((((<->) :form->form->form) (a0 :form))
                          (a1 :form)))) (a :num))))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(a :num).
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((IN) :num->(num->bool)->bool) (m :num))
                          (((IMAGE :(num->num)->(num->bool)->num->bool)
                            (number :num->num))
                           ((FV :form->num->bool) (a1 :form))))))
                       ((((RTC :(num->num->bool)->num->num->bool)
                          ((FREEFORM1 :num->num->num->bool) (m :num)))
                         (a :num))
                        (((NPAIR :num->num->num)
                          ((gform :form->num) (a1 :form))) (a :num)))))))
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((IN) :num->(num->bool)->bool) (m :num))
                         (((IMAGE :(num->num)->(num->bool)->num->bool)
                           (number :num->num))
                          ((FV :form->num->bool)
                           (((!! :num->form->form) (a0 :num))
                            (a1 :form)))))))
                      ((((RTC :(num->num->bool)->num->num->bool)
                         ((FREEFORM1 :num->num->num->bool) (m :num)))
                        (a :num))
                       (((NPAIR :num->num->num)
                         ((gform :form->num)
                          (((!! :num->form->form) (a0 :num))
                           (a1 :form)))) (a :num))))))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(a :num).
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((IN) :num->(num->bool)->bool) (m :num))
                         (((IMAGE :(num->num)->(num->bool)->num->bool)
                           (number :num->num))
                          ((FV :form->num->bool) (a1 :form))))))
                      ((((RTC :(num->num->bool)->num->num->bool)
                         ((FREEFORM1 :num->num->num->bool) (m :num)))
                        (a :num))
                       (((NPAIR :num->num->num)
                         ((gform :form->num) (a1 :form))) (a :num)))))))
                  (((!) :(num->bool)->bool)
                   (\(a :num).
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((IN) :num->(num->bool)->bool) (m :num))
                        (((IMAGE :(num->num)->(num->bool)->num->bool)
                          (number :num->num))
                         ((FV :form->num->bool)
                          (((?? :num->form->form) (a0 :num))
                           (a1 :form)))))))
                     ((((RTC :(num->num->bool)->num->num->bool)
                        ((FREEFORM1 :num->num->num->bool) (m :num)))
                       (a :num))
                      (((NPAIR :num->num->num)
                        ((gform :form->num)
                         (((?? :num->form->form) (a0 :num)) (a1 :form))))
                       (a :num)))))))))))))))))))))) [47]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"m IN IMAGE number (s DELETE k) <=>\\n     m IN IMAGE number s /\\\\ ~(m = number k)\"),\n      (SET_TAC [NUMBER_INJ])) in\nREWRITE_TAC\n  [gform;\n  FV;\n  NOT_IN_EMPTY;\n  IN_DELETE;\n  IN_SING;\n  IN_UNION;\n  lemma;\n  IMAGE_UNION;\n  IMAGE_CLAUSES]"),46;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),47;
|miz}));;

let FREEFORM_THM = Miz3_inline.prove
 (`!m n. FREEFORM m n <=> ?p. ~(m IN IMAGE number (FV p)) /\ (n = gform p)`,
  ("@binding:Arithmetic/arithprov.ml:299:4:FREEFORM_THM:0", {miz|!(m:num) (n:num).
    (FREEFORM:num->num->bool) (m:num) (n:num) =
    (?(p:form).
         ~((m:num) IN
           (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
           ((FV:form->num->bool) (p:form))) /\
         (n:num) = (gform:form->num) (p:form)) [1]
proof
  let m n be num;
  !(x:num) (y:num) (z:num).
      ((ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (x:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (y:num)) /\
      ((ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (y:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (z:num))
      ==> (ALLN:(num->bool)->num->bool)
          ((isafform:num->num->bool) (m:num))
          (x:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isafform:num->num->bool) (m:num))
          (z:num) [2] by MESON_TAC [];
  (!(x:num) (y:num).
       (FREEFORM1:num->num->num->bool) (m:num) (x:num) (y:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (x:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (y:num)) /\
  (!(x:num).
       (ALLN:(num->bool)->num->bool)
       ((isafform:num->num->bool) (m:num))
       (x:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (x:num)) /\
  (!(x:num) (y:num) (z:num).
       ((ALLN:(num->bool)->num->bool)
        ((isafform:num->num->bool) (m:num))
        (x:num)
        ==> (ALLN:(num->bool)->num->bool)
            ((isafform:num->num->bool) (m:num))
            (y:num)) /\
       ((ALLN:(num->bool)->num->bool)
        ((isafform:num->num->bool) (m:num))
        (y:num)
        ==> (ALLN:(num->bool)->num->bool)
            ((isafform:num->num->bool) (m:num))
            (z:num))
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (x:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isafform:num->num->bool) (m:num))
           (z:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FREEFORM_LEMMA1]),2;
  !(x:num) (y:num).
      (RTC:(num->num->bool)->num->num->bool)
      ((FREEFORM1:num->num->num->bool) (m:num))
      (x:num)
      (y:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isafform:num->num->bool) (m:num))
          (x:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isafform:num->num->bool) (m:num))
          (y:num) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC RTC_INDUCT),3;
  (RTC:(num->num->bool)->num->num->bool)
  ((FREEFORM1:num->num->num->bool) (m:num))
  0
  ((NPAIR:num->num->num) (n:num) 0)
  ==> (?(p:form).
           ~((m:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p:form))) /\
           (n:num) = (gform:form->num) (p:form)) [5] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!x y. RTC (FREEFORM1 m) x y\n                      ==> ALLN (isafform m) x ==> ALLN (isafform m) y")
  (fun th -> MESON_TAC [ALLN; isagform; isafform; th])),4;
  (?(p:form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p:form))) /\
       (n:num) = (gform:form->num) (p:form))
  ==> (RTC:(num->num->bool)->num->num->bool)
      ((FREEFORM1:num->num->num->bool) (m:num))
      0
      ((NPAIR:num->num->num) (n:num) 0) [6]
    from MESON_TAC [FREEFORM_LEMMA2];
  (RTC:(num->num->bool)->num->num->bool)
  ((FREEFORM1:num->num->num->bool) (m:num))
  0
  ((NPAIR:num->num->num) (n:num) 0) =
  (?(p:form).
       ~((m:num) IN
         (IMAGE:(num->num)->(num->bool)->num->bool) (number:num->num)
         ((FV:form->num->bool) (p:form))) /\
       (n:num) = (gform:form->num) (p:form)) [7]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FREEFORM]),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Arithmetization of logical axioms --- autogenerated.                      *)
(* ------------------------------------------------------------------------- *)

let AXIOM,AXIOM_THM =
  let th0 = Miz3_inline.prove
   (`((?x p. P (number x) (gform p) /\ ~(x IN FV(p))) <=>
      (?x p. FREEFORM x p /\ P x p)) /\
     ((?x t. P (number x) (gterm t) /\ ~(x IN FVT(t))) <=>
      (?x t. FREETERM x t /\ P x t))`,
    ("@binding:Arithmetic/arithprov.ml:313:12:__miz3_local_13481:0", {miz|parameter P be num->num->bool;
((exists x p. P (number x) (gform p) /\ ~(x IN FV p)) <=>
 (exists x p. FREEFORM x p /\ P x p)) /\
((exists x t. P (number x) (gterm t) /\ ~(x IN FVT t)) <=>
 (exists x t. FREETERM x t /\ P x t))
proof
  ((exists x p. P (number x) (gform p) /\ ~(x IN FV p)) <=>
   (exists x p.
        (exists p'. ~(x IN IMAGE number (FV p')) /\ p = gform p') /\
        P x p)) /\
  ((exists x t. P (number x) (gterm t) /\ ~(x IN FVT t)) <=>
   (exists x t.
        (exists t'. ~(x IN IMAGE number (FVT t')) /\ t = gterm t') /\
        P x t)) [sufficient]
  proof
    thus (exists x p. P (number x) (gform p) /\ ~(x IN FV p)) <=>
    (exists x p.
         (exists p'. ~(x IN IMAGE number (FV p')) /\ p = gform p') /\ P x p)
    proof
      (exists x p. P (number x) (gform p) /\ ~(x IN FV p)) <=>
      (exists x p p'. p' = gform p /\ ~(x IN IMAGE number (FV p)) /\ P x p') [sufficient7] by (REWRITE_TAC [UNWIND_THM2; IN_IMAGE] THEN ASM_MESON_TAC [IN_IMAGE; NUMBER_DENUMBER]);
      (exists x p. P (number x) (gform p) /\ ~(x IN FV p)) <=>
      (exists x p p'. p = gform p' /\ ~(x IN IMAGE number (FV p')) /\ P x p) [sufficient6] by GEN_REWRITE_TAC ((o) RAND_CONV BINDER_CONV) [SWAP_EXISTS_THM], sufficient7;
      (exists x p. P (number x) (gform p) /\ ~(x IN FV p)) <=>
      (exists x p p'.
           (~(x IN IMAGE number (FV p')) /\ p = gform p') /\ P x p) [sufficient5] by ONCE_REWRITE_TAC [TAUT `(a /\ b) /\ c <=> b /\ a /\ c`], sufficient6;
    qed by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient5;
    thus (exists x t. P (number x) (gterm t) /\ ~(x IN FVT t)) <=>
    (exists x t.
         (exists t'. ~(x IN IMAGE number (FVT t')) /\ t = gterm t') /\
         P x t)
    proof
      (exists x t. P (number x) (gterm t) /\ ~(x IN FVT t)) <=>
      (exists x t t'. t' = gterm t /\ ~(x IN IMAGE number (FVT t)) /\ P x t') [sufficient4] by (REWRITE_TAC [UNWIND_THM2; IN_IMAGE] THEN ASM_MESON_TAC [IN_IMAGE; NUMBER_DENUMBER]);
      (exists x t. P (number x) (gterm t) /\ ~(x IN FVT t)) <=>
      (exists x t t'. t = gterm t' /\ ~(x IN IMAGE number (FVT t')) /\ P x t) [sufficient3] by GEN_REWRITE_TAC ((o) RAND_CONV BINDER_CONV) [SWAP_EXISTS_THM], sufficient4;
      (exists x t. P (number x) (gterm t) /\ ~(x IN FVT t)) <=>
      (exists x t t'.
           (~(x IN IMAGE number (FVT t')) /\ t = gterm t') /\ P x t) [sufficient2] by ONCE_REWRITE_TAC [TAUT `(a /\ b) /\ c <=> b /\ a /\ c`], sufficient3;
    qed by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient2;
  end;
qed by REWRITE_TAC [FREETERM_THM; FREEFORM_THM], sufficient;
|miz}))
  and th1 = Miz3_inline.prove
   (`((?p. P(gform p)) <=> (?p. FORM(p) /\ P p)) /\
     ((?t. P(gterm t)) <=> (?t. TERM(t) /\ P t))`,
    ("@binding:Arithmetic/arithprov.ml:324:12:__miz3_local_14023:0", {miz|parameter P be num->bool;
((exists p. P (gform p)) <=> (exists p. FORM p /\ P p)) /\
((exists t. P (gterm t)) <=> (exists t. TERM t /\ P t)) by MESON_TAC [FORM_THM; TERM_THM];
|miz}))
  and th2 = Miz3_inline.prove
   (`(?x. P(number x)) <=> (?x. P x)`,
    ("@binding:Arithmetic/arithprov.ml:328:12:__miz3_local_14179:0", {miz|parameter P be num->bool;
(exists x. P (number x)) <=> (exists x. P x) by MESON_TAC [NUMBER_DENUMBER];
|miz})) in
  let th = (Miz3_inline.theorem "@binding:Arithmetic/arithprov.ml:331:11:__miz3_local_14270:0" {miz|parameter a be form;
((?p q. a = p --> q --> p) \/
 (?p q r. a = (p --> q --> r) --> (p --> q) --> p --> r) \/
 (?p. a = ((p --> False) --> False) --> p) \/
 (?x p q. a = !! x (p --> q) --> !! x p --> !! x q) \/
 (?x p. a = p --> !! x p /\ ~(x IN FV p)) \/
 (?x t. a = ?? x (V x === t) /\ ~(x IN FVT t)) \/
 (?t. a = t === t) \/
 (?s t. a = s === t --> Suc s === Suc t) \/
 (?s t u v. a = s === t --> u === v --> s ++ u === t ++ v) \/
 (?s t u v. a = s === t --> u === v --> s ** u === t ** v) \/
 (?s t u v. a = s === t --> u === v --> s === u --> t === v) \/
 (?s t u v. a = s === t --> u === v --> s << u --> t << v) \/
 (?s t u v. a = s === t --> u === v --> s <<= u --> t <<= v) \/
 (?p q. a = (p <-> q) --> p --> q) \/
 (?p q. a = (p <-> q) --> q --> p) \/
 (?p q. a = (p --> q) --> (q --> p) --> (p <-> q)) \/
 a = True <-> False --> False \/
 (?p. a = Not p <-> p --> False) \/
 (?p q. a = p && q <-> (p --> q --> False) --> False) \/
 (?p q. a = p || q <-> Not (Not p && Not q)) \/
 (?x p. a = ?? x p <-> Not (!! x (Not p)))) =
((?p q.
      FORM p /\
      FORM q /\
      gform a = NPAIR 7 (NPAIR p (NPAIR 7 (NPAIR q p)))) \/
 (?p q r.
      FORM p /\
      FORM q /\
      FORM r /\
      gform a =
      NPAIR 7
      (NPAIR (NPAIR 7 (NPAIR p (NPAIR 7 (NPAIR q r))))
      (NPAIR 7 (NPAIR (NPAIR 7 (NPAIR p q)) (NPAIR 7 (NPAIR p r)))))) \/
 (?p.
      FORM p /\
      gform a =
      NPAIR 7
      (NPAIR
       (NPAIR 7 (NPAIR (NPAIR 7 (NPAIR p (NPAIR 0 0))) (NPAIR 0 0)))
      p)) \/
 (?x p q.
      FORM p /\
      FORM q /\
      gform a =
      NPAIR 7
      (NPAIR (NPAIR 9 (NPAIR x (NPAIR 7 (NPAIR p q))))
      (NPAIR 7 (NPAIR (NPAIR 9 (NPAIR x p)) (NPAIR 9 (NPAIR x q)))))) \/
 (?x p.
      FREEFORM x p /\ gform a = NPAIR 7 (NPAIR p (NPAIR 9 (NPAIR x p)))) \/
 (?x t.
      FREETERM x t /\
      gform a = NPAIR 10 (NPAIR x (NPAIR 1 (NPAIR (NPAIR 0 x) t)))) \/
 (?t. TERM t /\ gform a = NPAIR 1 (NPAIR t t)) \/
 (?s t.
      TERM s /\
      TERM t /\
      gform a =
      NPAIR 7
      (NPAIR (NPAIR 1 (NPAIR s t))
      (NPAIR 1 (NPAIR (NPAIR 2 s) (NPAIR 2 t))))) \/
 (?s t u v.
      TERM s /\
      TERM t /\
      TERM u /\
      TERM v /\
      gform a =
      NPAIR 7
      (NPAIR (NPAIR 1 (NPAIR s t))
      (NPAIR 7
      (NPAIR (NPAIR 1 (NPAIR u v))
      (NPAIR 1 (NPAIR (NPAIR 3 (NPAIR s u)) (NPAIR 3 (NPAIR t v)))))))) \/
 (?s t u v.
      TERM s /\
      TERM t /\
      TERM u /\
      TERM v /\
      gform a =
      NPAIR 7
      (NPAIR (NPAIR 1 (NPAIR s t))
      (NPAIR 7
      (NPAIR (NPAIR 1 (NPAIR u v))
      (NPAIR 1 (NPAIR (NPAIR 4 (NPAIR s u)) (NPAIR 4 (NPAIR t v)))))))) \/
 (?s t u v.
      TERM s /\
      TERM t /\
      TERM u /\
      TERM v /\
      gform a =
      NPAIR 7
      (NPAIR (NPAIR 1 (NPAIR s t))
      (NPAIR 7
      (NPAIR (NPAIR 1 (NPAIR u v))
      (NPAIR 7 (NPAIR (NPAIR 1 (NPAIR s u)) (NPAIR 1 (NPAIR t v)))))))) \/
 (?s t u v.
      TERM s /\
      TERM t /\
      TERM u /\
      TERM v /\
      gform a =
      NPAIR 7
      (NPAIR (NPAIR 1 (NPAIR s t))
      (NPAIR 7
      (NPAIR (NPAIR 1 (NPAIR u v))
      (NPAIR 7 (NPAIR (NPAIR 2 (NPAIR s u)) (NPAIR 2 (NPAIR t v)))))))) \/
 (?s t u v.
      TERM s /\
      TERM t /\
      TERM u /\
      TERM v /\
      gform a =
      NPAIR 7
      (NPAIR (NPAIR 1 (NPAIR s t))
      (NPAIR 7
      (NPAIR (NPAIR 1 (NPAIR u v))
      (NPAIR 7 (NPAIR (NPAIR 3 (NPAIR s u)) (NPAIR 3 (NPAIR t v)))))))) \/
 (?p q.
      FORM p /\
      FORM q /\
      gform a =
      NPAIR 7 (NPAIR (NPAIR 8 (NPAIR p q)) (NPAIR 7 (NPAIR p q)))) \/
 (?p q.
      FORM p /\
      FORM q /\
      gform a =
      NPAIR 7 (NPAIR (NPAIR 8 (NPAIR p q)) (NPAIR 7 (NPAIR q p)))) \/
 (?p q.
      FORM p /\
      FORM q /\
      gform a =
      NPAIR 7
      (NPAIR (NPAIR 7 (NPAIR p q))
      (NPAIR 7 (NPAIR (NPAIR 7 (NPAIR q p)) (NPAIR 8 (NPAIR p q)))))) \/
 gform a =
 NPAIR 8 (NPAIR (NPAIR 0 1) (NPAIR 7 (NPAIR (NPAIR 0 0) (NPAIR 0 0)))) \/
 (?p.
      FORM p /\
      gform a =
      NPAIR 8 (NPAIR (NPAIR 4 p) (NPAIR 7 (NPAIR p (NPAIR 0 0))))) \/
 (?p q.
      FORM p /\
      FORM q /\
      gform a =
      NPAIR 8
      (NPAIR (NPAIR 5 (NPAIR p q))
      (NPAIR 7
      (NPAIR (NPAIR 7 (NPAIR p (NPAIR 7 (NPAIR q (NPAIR 0 0)))))
      (NPAIR 0 0))))) \/
 (?p q.
      FORM p /\
      FORM q /\
      gform a =
      NPAIR 8
      (NPAIR (NPAIR 6 (NPAIR p q))
      (NPAIR 4 (NPAIR 5 (NPAIR (NPAIR 4 p) (NPAIR 4 q)))))) \/
 (?x p.
      FORM p /\
      gform a =
      NPAIR 8
      (NPAIR (NPAIR 10 (NPAIR x p))
      (NPAIR 4 (NPAIR 9 (NPAIR x (NPAIR 4 p))))))) [1] by exec_tactic "ACCEPT_TAC (let th0 =\n  Miz3_import_facts.get\n    \"@binding:Arithmetic/arithprov.ml:313:12:__miz3_local_13481:0\" in\nlet th1 =\n  Miz3_import_facts.get\n    \"@binding:Arithmetic/arithprov.ml:324:12:__miz3_local_14023:0\" in\nlet th2 =\n  Miz3_import_facts.get\n    \"@binding:Arithmetic/arithprov.ml:328:12:__miz3_local_14179:0\" in\nthenc_\n  (thenc_\n     (thenc_\n        (thenc_\n           (thenc_ (REWRITE_CONV [GSYM GFORM_INJ])\n              (REWRITE_CONV [gform; gterm])) (REWRITE_CONV [th0]))\n        (REWRITE_CONV [th1])) (REWRITE_CONV [th2]))\n  (REWRITE_CONV [RIGHT_AND_EXISTS_THM])\n  (rhs (concl (SPEC (parse_term \"a:form\") axiom_CASES))))";
|miz}) in
  let dtm = mk_eq(`(AXIOM:num->bool) a`,
                   subst [`a:num`,`gform a`] (rhs(concl th))) in
  let AXIOM = new_definition dtm in
  let AXIOM_THM = Miz3_inline.prove
   (`!p. AXIOM(gform p) <=> axiom p`,
    ("@binding:Arithmetic/arithprov.ml:340:18:__miz3_local_14699:0", {miz|forall p. AXIOM (gform p) <=> axiom p by exec_tactic "let AXIOM = Miz3_import_facts.definition \"AXIOM\" in\nlet th =\n  Miz3_import_facts.get\n    \"@binding:Arithmetic/arithprov.ml:331:11:__miz3_local_14270:0\" in\nREWRITE_TAC [axiom_CASES; AXIOM; th]";
|miz})) in
  AXIOM,AXIOM_THM;;

(* ------------------------------------------------------------------------- *)
(* Prove also that all AXIOMs are in fact numbers of formulas.               *)
(* ------------------------------------------------------------------------- *)

let GTERM_CASES_ALT = Miz3_inline.prove
 (`(gterm u = NPAIR 0 x <=> u = V(denumber x))`,
  ("@binding:Arithmetic/arithprov.ml:349:4:GTERM_CASES_ALT:0", {miz|parameter u be term;
parameter x be num;
((gterm:term->num) (u:term) = (NPAIR:num->num->num) 0 (x:num)) =
(u:term) =
(V:num->term) ((denumber:num->num) (x:num)) [1] by REWRITE_TAC [GSYM GTERM_CASES; NUMBER_DENUMBER];
|miz}));;

let GFORM_CASES_ALT = Miz3_inline.prove
 (`(gform r = NPAIR 9 (NPAIR x n) <=>
    (?p. r = !!(denumber x) p /\ gform p = n)) /\
   (gform r = NPAIR 10 (NPAIR x n) <=>
    (?p. r = ??(denumber x) p /\ gform p = n))`,
  ("@binding:Arithmetic/arithprov.ml:353:4:GFORM_CASES_ALT:0", {miz|parameter r be form;
parameter x n be num;
((gform:form->num) (r:form) =
 (NPAIR:num->num->num) 9 ((NPAIR:num->num->num) (x:num) (n:num))) =
(?(p:form).
     (r:form) =
     (!! :num->form->form) ((denumber:num->num) (x:num)) (p:form) /\
     (gform:form->num) (p:form) = (n:num)) /\
((gform:form->num) (r:form) =
 (NPAIR:num->num->num) 10 ((NPAIR:num->num->num) (x:num) (n:num))) =
(?(p:form).
     (r:form) =
     (?? :num->form->form) ((denumber:num->num) (x:num)) (p:form) /\
     (gform:form->num) (p:form) = (n:num)) [1] by REWRITE_TAC [GSYM GFORM_CASES; NUMBER_DENUMBER];
|miz}));;

let AXIOM_FORMULA = Miz3_inline.prove
 (`!a. AXIOM a ==> ?p. a = gform p`,
  ("@binding:Arithmetic/arithprov.ml:360:4:AXIOM_FORMULA:0", {miz|!(a:num).
    (AXIOM:num->bool) (a:num)
    ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [1]
proof
  !(q:num) (p:num) (a:num) (p'':form) (p':form).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num) (p:num)
      ((NPAIR:num->num->num) 7 ((NPAIR:num->num->num) (q:num) (p:num))))
      ==> (q:num) = (gform:form->num) (p'':form)
      ==> (p:num) = (gform:form->num) (p':form)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [2]
  proof
    let q p a be num;
    let p'' p' be form;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (p:num)
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (q:num) (p:num)))) [3];
    assume (q:num) = (gform:form->num) (p'':form) [4];
    assume (p:num) = (gform:form->num) (p':form) [5];
    (((?) :(form->bool)->bool)
    (\(p :form).
    (((?) :(form->bool)->bool)
     (\(p''' :form).
      (((?) :(form->bool)->bool)
       (\(q :form).
        ((((/\) :bool->bool->bool)
          ((((=) :form->form->bool) (p :form))
           ((((-->) :form->form->form) (p''' :form)) (q :form))))
         ((((/\) :bool->bool->bool)
           ((((=) :num->num->bool) ((gform :form->num) (p''' :form)))
            ((gform :form->num) (p' :form))))
          (((?) :(form->bool)->bool)
           (\(p :form).
            (((?) :(form->bool)->bool)
             (\(q' :form).
              ((((/\) :bool->bool->bool)
                ((((=) :form->form->bool) (q :form))
                 ((((-->) :form->form->form) (p :form)) (q' :form))))
               ((((/\) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form)))
                  ((gform :form->num) (p'' :form))))
                ((((=) :num->num->bool)
                  ((gform :form->num) (q' :form)))
                 ((gform :form->num) (p' :form))))))))))))))))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),5,4,3;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p':form))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p'':form))
        ((gform:form->num) (p':form))))) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),5,4,3,6;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p':form))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p'':form))
        ((gform:form->num) (p':form))))) =
        (gform:form->num) (p:form) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),5,4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,8;
  !(r:num) (q:num) (p:num) (a:num) (p''':form) (p'':form) 
      (p':form).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 7
       ((NPAIR:num->num->num) (p:num)
       ((NPAIR:num->num->num) 7
       ((NPAIR:num->num->num) (q:num) (r:num)))))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 7
       ((NPAIR:num->num->num) (p:num) (q:num)))
      ((NPAIR:num->num->num) 7 ((NPAIR:num->num->num) (p:num) (r:num))))))
      ==> (r:num) = (gform:form->num) (p''':form)
      ==> (q:num) = (gform:form->num) (p'':form)
      ==> (p:num) = (gform:form->num) (p':form)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [9]
  proof
    let r q p a be num;
    let p''' p'' p' be form;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (p:num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (q:num) (r:num)))))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (p:num) (q:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (p:num) (r:num)))))) [10];
    assume (r:num) = (gform:form->num) (p''':form) [11];
    assume (q:num) = (gform:form->num) (p'':form) [12];
    assume (p:num) = (gform:form->num) (p':form) [13];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p'''' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p'''' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p :form).
               (((?) :(form->bool)->bool)
                (\(q :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p'''' :form))
                    ((((-->) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p :form)))
                     ((gform :form->num) (p' :form))))
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     (((?) :(form->bool)->bool)
                      (\(q' :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool) (q :form))
                          ((((-->) :form->form->form) (p :form))
                           (q' :form))))
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num) (p :form)))
                           ((gform :form->num) (p'' :form))))
                         ((((=) :num->num->bool)
                           ((gform :form->num) (q' :form)))
                          ((gform :form->num) (p''' :form))))))))))))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   (((?) :(form->bool)->bool)
                    (\(p''' :form).
                     (((?) :(form->bool)->bool)
                      (\(q :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool) (p :form))
                          ((((-->) :form->form->form) (p''' :form))
                           (q :form))))
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num) (p''' :form)))
                           ((gform :form->num) (p' :form))))
                         ((((=) :num->num->bool)
                           ((gform :form->num) (q :form)))
                          ((gform :form->num) (p'' :form))))))))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool) (q' :form))
                         ((((-->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p :form)))
                          ((gform :form->num) (p' :form))))
                        ((((=) :num->num->bool)
                          ((gform :form->num) (q :form)))
                         ((gform :form->num) (p''' :form))))))))))))))))))))))) [14]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),13,12,11,10;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p'':form))
         ((gform:form->num) (p''':form))))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p':form))
        ((gform:form->num) (p''':form))))))) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),13,12,11,10,14;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p'':form))
         ((gform:form->num) (p''':form))))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p':form))
        ((gform:form->num) (p''':form))))))) =
        (gform:form->num) (p:form) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),13,12,11,10,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),13,12,11,10,16;
  !(p:num) (a:num) (p':form).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 7
       ((NPAIR:num->num->num)
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) (p:num) ((NPAIR:num->num->num) 0 0)))
       ((NPAIR:num->num->num) 0 0)))
      (p:num))
      ==> (p:num) = (gform:form->num) (p':form)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [17]
  proof
    let p a be num;
    let p' be form;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num)
             ((NPAIR:num->num->num) 7
             ((NPAIR:num->num->num) (p:num)
             ((NPAIR:num->num->num) 0 0)))
            ((NPAIR:num->num->num) 0 0)))
           (p:num)) [18];
    assume (p:num) = (gform:form->num) (p':form) [19];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p'' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p'' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p :form).
               (((?) :(form->bool)->bool)
                (\(q :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p'' :form))
                    ((((-->) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    (((?) :(form->bool)->bool)
                     (\(p'' :form).
                      (((?) :(form->bool)->bool)
                       (\(q :form).
                        ((((/\) :bool->bool->bool)
                          ((((=) :form->form->bool) (p :form))
                           ((((-->) :form->form->form) (p'' :form))
                            (q :form))))
                         ((((/\) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num) (p'' :form)))
                            ((gform :form->num) (p' :form))))
                          ((((=) :form->form->bool) (q :form))
                           (False :form)))))))))
                   ((((=) :form->form->bool) (q :form)) (False :form)))))))))
            ((((=) :num->num->bool) ((gform :form->num) (q :form)))
             ((gform :form->num) (p' :form))))))))))) [20]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [NUMBER_DENUMBER]),19,18;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num)
          ((NPAIR:num->num->num) 7
          ((NPAIR:num->num->num) ((gform:form->num) (p':form))
          ((NPAIR:num->num->num) 0 0)))
         ((NPAIR:num->num->num) 0 0)))
        ((gform:form->num) (p':form))) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),19,18,20;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num)
          ((NPAIR:num->num->num) 7
          ((NPAIR:num->num->num) ((gform:form->num) (p':form))
          ((NPAIR:num->num->num) 0 0)))
         ((NPAIR:num->num->num) 0 0)))
        ((gform:form->num) (p':form))) =
        (gform:form->num) (p:form) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),19,18,21;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),19,18,22;
  !(x:num) (q:num) (p:num) (a:num) (p'':form) (p':form).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 9
       ((NPAIR:num->num->num) (x:num)
       ((NPAIR:num->num->num) 7
       ((NPAIR:num->num->num) (p:num) (q:num)))))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 9
       ((NPAIR:num->num->num) (x:num) (p:num)))
      ((NPAIR:num->num->num) 9 ((NPAIR:num->num->num) (x:num) (q:num))))))
      ==> (q:num) = (gform:form->num) (p'':form)
      ==> (p:num) = (gform:form->num) (p':form)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [23]
  proof
    let x q p a be num;
    let p'' p' be form;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 9
            ((NPAIR:num->num->num) (x:num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (p:num) (q:num)))))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 9
            ((NPAIR:num->num->num) (x:num) (p:num)))
           ((NPAIR:num->num->num) 9
           ((NPAIR:num->num->num) (x:num) (q:num)))))) [24];
    assume (q:num) = (gform:form->num) (p'':form) [25];
    assume (p:num) = (gform:form->num) (p':form) [26];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p''' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p''' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool) (p''' :form))
                  (((!! :num->form->form)
                    ((denumber :num->num) (x :num))) (p :form))))
                (((?) :(form->bool)->bool)
                 (\(p''' :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool) (p :form))
                       ((((-->) :form->form->form) (p''' :form))
                        (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p''' :form)))
                        ((gform :form->num) (p' :form))))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (q :form)))
                       ((gform :form->num) (p'' :form)))))))))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   (((?) :(form->bool)->bool)
                    (\(p'' :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool) (p :form))
                        (((!! :num->form->form)
                          ((denumber :num->num) (x :num))) (p'' :form))))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p'' :form)))
                       ((gform :form->num) (p' :form)))))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool) (q' :form))
                       (((!! :num->form->form)
                         ((denumber :num->num) (x :num))) (p :form))))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form)))
                      ((gform :form->num) (p'' :form)))))))))))))))))))) [27]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),26,25,24;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 9
         ((NPAIR:num->num->num) (x:num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 9
         ((NPAIR:num->num->num) (x:num) ((gform:form->num) (p':form))))
        ((NPAIR:num->num->num) 9
        ((NPAIR:num->num->num) (x:num) ((gform:form->num) (p'':form))))))) [28]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),26,25,24,27;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 9
         ((NPAIR:num->num->num) (x:num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 9
         ((NPAIR:num->num->num) (x:num) ((gform:form->num) (p':form))))
        ((NPAIR:num->num->num) 9
        ((NPAIR:num->num->num) (x:num) ((gform:form->num) (p'':form))))))) =
        (gform:form->num) (p:form) [29]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),26,25,24,28;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),26,25,24,29;
  !(p:num) (x:num) (a:num) (p':form).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num) (p:num)
      ((NPAIR:num->num->num) 9 ((NPAIR:num->num->num) (x:num) (p:num))))
      ==> (p:num) = (gform:form->num) (p':form)
      ==> ~((x:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FV:form->num->bool) (p':form)))
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [30]
  proof
    let p x a be num;
    let p' be form;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (p:num)
           ((NPAIR:num->num->num) 9
           ((NPAIR:num->num->num) (x:num) (p:num)))) [31];
    assume (p:num) = (gform:form->num) (p':form) [32];
    assume ~((x:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FV:form->num->bool) (p':form))) [33];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p'' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p'' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (p'' :form)))
              ((gform :form->num) (p' :form))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((=) :form->form->bool) (q :form))
                 (((!! :num->form->form)
                   ((denumber :num->num) (x :num))) (p :form))))
               ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                ((gform :form->num) (p' :form)))))))))))))) [34]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),33,32,31;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p':form))
        ((NPAIR:num->num->num) 9
        ((NPAIR:num->num->num) (x:num) ((gform:form->num) (p':form))))) [35]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),33,32,31,34;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p':form))
        ((NPAIR:num->num->num) 9
        ((NPAIR:num->num->num) (x:num) ((gform:form->num) (p':form))))) =
        (gform:form->num) (p:form) [36]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),33,32,31,35;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),33,32,31,36;
  !(t:num) (x:num) (a:num) (t':term).
      (a:num) =
      (NPAIR:num->num->num) 10
      ((NPAIR:num->num->num) (x:num)
      ((NPAIR:num->num->num) 1
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 (x:num)) (t:num))))
      ==> (t:num) = (gterm:term->num) (t':term)
      ==> ~((x:num) IN
            (IMAGE:(num->num)->(num->bool)->num->bool)
            (number:num->num)
            ((FVT:term->num->bool) (t':term)))
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [37]
  proof
    let t x a be num;
    let t' be term;
    assume (a:num) =
           (NPAIR:num->num->num) 10
           ((NPAIR:num->num->num) (x:num)
           ((NPAIR:num->num->num) 1
           ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 (x:num))
           (t:num)))) [38];
    assume (t:num) = (gterm:term->num) (t':term) [39];
    assume ~((x:num) IN
             (IMAGE:(num->num)->(num->bool)->num->bool)
             (number:num->num)
             ((FVT:term->num->bool) (t':term))) [40];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p' :form).
        ((((/\) :bool->bool->bool)
          ((((=) :form->form->bool) (p :form))
           (((?? :num->form->form) ((denumber :num->num) (x :num)))
            (p' :form))))
         (((?) :(term->bool)->bool)
          (\(s :term).
           (((?) :(term->bool)->bool)
            (\(t :term).
             ((((/\) :bool->bool->bool)
               ((((=) :form->form->bool) (p' :form))
                ((((===) :term->term->form) (s :term)) (t :term))))
              ((((/\) :bool->bool->bool)
                ((((=) :term->term->bool) (s :term))
                 ((V :num->term) ((denumber :num->num) (x :num)))))
               ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
                ((gterm :term->num) (t' :term)))))))))))))) [41]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),40,39,38;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 10
        ((NPAIR:num->num->num) (x:num)
        ((NPAIR:num->num->num) 1
        ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 (x:num))
        ((gterm:term->num) (t':term))))) [42]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),40,39,38,41;
    ?(p:form).
        (NPAIR:num->num->num) 10
        ((NPAIR:num->num->num) (x:num)
        ((NPAIR:num->num->num) 1
        ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 (x:num))
        ((gterm:term->num) (t':term))))) =
        (gform:form->num) (p:form) [43]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),40,39,38,42;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),40,39,38,43;
  !(t:num) (a:num) (t':term).
      (a:num) =
      (NPAIR:num->num->num) 1 ((NPAIR:num->num->num) (t:num) (t:num))
      ==> (t:num) = (gterm:term->num) (t':term)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [44]
  proof
    let t a be num;
    let t' be term;
    assume (a:num) =
           (NPAIR:num->num->num) 1
           ((NPAIR:num->num->num) (t:num) (t:num)) [45];
    assume (t:num) = (gterm:term->num) (t':term) [46];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(term->bool)->bool)
       (\(s :term).
        (((?) :(term->bool)->bool)
         (\(t :term).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((===) :term->term->form) (s :term)) (t :term))))
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((gterm :term->num) (s :term)))
              ((gterm :term->num) (t' :term))))
            ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
             ((gterm :term->num) (t' :term))))))))))) [47]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [NUMBER_DENUMBER]),46,45;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 1
        ((NPAIR:num->num->num) ((gterm:term->num) (t':term))
        ((gterm:term->num) (t':term))) [48]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),46,45,47;
    ?(p:form).
        (NPAIR:num->num->num) 1
        ((NPAIR:num->num->num) ((gterm:term->num) (t':term))
        ((gterm:term->num) (t':term))) =
        (gform:form->num) (p:form) [49]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),46,45,48;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),46,45,49;
  !(t:num) (s:num) (a:num) (t':term) (t'':term).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) (s:num) (t:num)))
      ((NPAIR:num->num->num) 1
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 2 (s:num))
      ((NPAIR:num->num->num) 2 (t:num)))))
      ==> (t:num) = (gterm:term->num) (t':term)
      ==> (s:num) = (gterm:term->num) (t'':term)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [50]
  proof
    let t s a be num;
    let t' t be term;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)))
           ((NPAIR:num->num->num) 1
           ((NPAIR:num->num->num) ((NPAIR:num->num->num) 2 (s:num))
           ((NPAIR:num->num->num) 2 (t:num))))) [51];
    assume (t:num) = (gterm:term->num) (t':term) [52];
    assume (s:num) = (gterm:term->num) (t:term) [53];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t'' :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p' :form))
                    ((((===) :term->term->form) (s :term)) (t'' :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term)))
                     ((gterm :term->num) (t :term))))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t'' :term)))
                    ((gterm :term->num) (t' :term))))))))))
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t'' :term).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((===) :term->term->form) (s :term)) (t'' :term))))
                 ((((/\) :bool->bool->bool)
                   (((?) :(term->bool)->bool)
                    (\(t' :term).
                     ((((/\) :bool->bool->bool)
                       ((((=) :term->term->bool) (s :term))
                        ((Suc :term->term) (t' :term))))
                      ((((=) :num->num->bool)
                        ((gterm :term->num) (t' :term)))
                       ((gterm :term->num) (t :term)))))))
                  (((?) :(term->bool)->bool)
                   (\(t :term).
                    ((((/\) :bool->bool->bool)
                      ((((=) :term->term->bool) (t'' :term))
                       ((Suc :term->term) (t :term))))
                     ((((=) :num->num->bool)
                       ((gterm :term->num) (t :term)))
                      ((gterm :term->num) (t' :term)))))))))))))))))))) [54]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),53,52,51;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t':term))))
        ((NPAIR:num->num->num) 1
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 2 ((gterm:term->num) (t:term)))
        ((NPAIR:num->num->num) 2 ((gterm:term->num) (t':term)))))) [55]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),53,52,51,54;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t':term))))
        ((NPAIR:num->num->num) 1
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 2 ((gterm:term->num) (t:term)))
        ((NPAIR:num->num->num) 2 ((gterm:term->num) (t':term)))))) =
        (gform:form->num) (p:form) [56]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),53,52,51,55;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),53,52,51,56;
  !(v:num) (u:num) (t:num) (s:num) (a:num) (t''':term) (t'':term) 
      (t':term) (t'''':term).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) (s:num) (t:num)))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) (u:num) (v:num)))
      ((NPAIR:num->num->num) 1
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 3
       ((NPAIR:num->num->num) (s:num) (u:num)))
      ((NPAIR:num->num->num) 3 ((NPAIR:num->num->num) (t:num) (v:num))))))))
      ==> (v:num) = (gterm:term->num) (t''':term)
      ==> (u:num) = (gterm:term->num) (t'':term)
      ==> (t:num) = (gterm:term->num) (t':term)
      ==> (s:num) = (gterm:term->num) (t'''':term)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [57]
  proof
    let v u t s a be num;
    let t''' t'' t' t be term;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (u:num) (v:num)))
           ((NPAIR:num->num->num) 1
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 3
            ((NPAIR:num->num->num) (s:num) (u:num)))
           ((NPAIR:num->num->num) 3
           ((NPAIR:num->num->num) (t:num) (v:num)))))))) [58];
    assume (v:num) = (gterm:term->num) (t''':term) [59];
    assume (u:num) = (gterm:term->num) (t'':term) [60];
    assume (t:num) = (gterm:term->num) (t':term) [61];
    assume (s:num) = (gterm:term->num) (t:term) [62];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t'' :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p' :form))
                    ((((===) :term->term->form) (s :term)) (t'' :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term)))
                     ((gterm :term->num) (t :term))))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t'' :term)))
                    ((gterm :term->num) (t' :term))))))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   (((?) :(term->bool)->bool)
                    (\(s :term).
                     (((?) :(term->bool)->bool)
                      (\(t :term).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool) (p :form))
                          ((((===) :term->term->form) (s :term))
                           (t :term))))
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gterm :term->num) (s :term)))
                           ((gterm :term->num) (t'' :term))))
                         ((((=) :num->num->bool)
                           ((gterm :term->num) (t :term)))
                          ((gterm :term->num) (t''' :term))))))))))
                  (((?) :(term->bool)->bool)
                   (\(s :term).
                    (((?) :(term->bool)->bool)
                     (\(t'''' :term).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool) (q' :form))
                         ((((===) :term->term->form) (s :term))
                          (t'''' :term))))
                       ((((/\) :bool->bool->bool)
                         (((?) :(term->bool)->bool)
                          (\(s' :term).
                           (((?) :(term->bool)->bool)
                            (\(t' :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :term->term->bool) (s :term))
                                ((((++) :term->term->term) (s' :term))
                                 (t' :term))))
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool)
                                  ((gterm :term->num) (s' :term)))
                                 ((gterm :term->num) (t :term))))
                               ((((=) :num->num->bool)
                                 ((gterm :term->num) (t' :term)))
                                ((gterm :term->num) (t'' :term))))))))))
                        (((?) :(term->bool)->bool)
                         (\(s :term).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :term->term->bool) (t'''' :term))
                               ((((++) :term->term->term) (s :term))
                                (t :term))))
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gterm :term->num) (s :term)))
                                ((gterm :term->num) (t' :term))))
                              ((((=) :num->num->bool)
                                ((gterm :term->num) (t :term)))
                               ((gterm :term->num) (t''' :term))))))))))))))))))))))))))))) [63]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),62,61,60,59,58;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t'':term))
         ((gterm:term->num) (t''':term))))
        ((NPAIR:num->num->num) 1
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 3
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t'':term))))
        ((NPAIR:num->num->num) 3
        ((NPAIR:num->num->num) ((gterm:term->num) (t':term))
        ((gterm:term->num) (t''':term))))))))) [64]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),62,61,60,59,58,63;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t'':term))
         ((gterm:term->num) (t''':term))))
        ((NPAIR:num->num->num) 1
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 3
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t'':term))))
        ((NPAIR:num->num->num) 3
        ((NPAIR:num->num->num) ((gterm:term->num) (t':term))
        ((gterm:term->num) (t''':term))))))))) =
        (gform:form->num) (p:form) [65]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),62,61,60,59,58,64;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),62,61,60,59,58,65;
  !(v:num) (u:num) (t:num) (s:num) (a:num) (t''':term) (t'':term) 
      (t':term) (t'''':term).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) (s:num) (t:num)))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) (u:num) (v:num)))
      ((NPAIR:num->num->num) 1
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 4
       ((NPAIR:num->num->num) (s:num) (u:num)))
      ((NPAIR:num->num->num) 4 ((NPAIR:num->num->num) (t:num) (v:num))))))))
      ==> (v:num) = (gterm:term->num) (t''':term)
      ==> (u:num) = (gterm:term->num) (t'':term)
      ==> (t:num) = (gterm:term->num) (t':term)
      ==> (s:num) = (gterm:term->num) (t'''':term)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [66]
  proof
    let v u t s a be num;
    let t''' t'' t' t be term;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (u:num) (v:num)))
           ((NPAIR:num->num->num) 1
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 4
            ((NPAIR:num->num->num) (s:num) (u:num)))
           ((NPAIR:num->num->num) 4
           ((NPAIR:num->num->num) (t:num) (v:num)))))))) [67];
    assume (v:num) = (gterm:term->num) (t''':term) [68];
    assume (u:num) = (gterm:term->num) (t'':term) [69];
    assume (t:num) = (gterm:term->num) (t':term) [70];
    assume (s:num) = (gterm:term->num) (t:term) [71];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t'' :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p' :form))
                    ((((===) :term->term->form) (s :term)) (t'' :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term)))
                     ((gterm :term->num) (t :term))))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t'' :term)))
                    ((gterm :term->num) (t' :term))))))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   (((?) :(term->bool)->bool)
                    (\(s :term).
                     (((?) :(term->bool)->bool)
                      (\(t :term).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool) (p :form))
                          ((((===) :term->term->form) (s :term))
                           (t :term))))
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gterm :term->num) (s :term)))
                           ((gterm :term->num) (t'' :term))))
                         ((((=) :num->num->bool)
                           ((gterm :term->num) (t :term)))
                          ((gterm :term->num) (t''' :term))))))))))
                  (((?) :(term->bool)->bool)
                   (\(s :term).
                    (((?) :(term->bool)->bool)
                     (\(t'''' :term).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool) (q' :form))
                         ((((===) :term->term->form) (s :term))
                          (t'''' :term))))
                       ((((/\) :bool->bool->bool)
                         (((?) :(term->bool)->bool)
                          (\(s' :term).
                           (((?) :(term->bool)->bool)
                            (\(t' :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :term->term->bool) (s :term))
                                ((((**) :term->term->term) (s' :term))
                                 (t' :term))))
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool)
                                  ((gterm :term->num) (s' :term)))
                                 ((gterm :term->num) (t :term))))
                               ((((=) :num->num->bool)
                                 ((gterm :term->num) (t' :term)))
                                ((gterm :term->num) (t'' :term))))))))))
                        (((?) :(term->bool)->bool)
                         (\(s :term).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :term->term->bool) (t'''' :term))
                               ((((**) :term->term->term) (s :term))
                                (t :term))))
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gterm :term->num) (s :term)))
                                ((gterm :term->num) (t' :term))))
                              ((((=) :num->num->bool)
                                ((gterm :term->num) (t :term)))
                               ((gterm :term->num) (t''' :term))))))))))))))))))))))))))))) [72]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),71,70,69,68,67;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t'':term))
         ((gterm:term->num) (t''':term))))
        ((NPAIR:num->num->num) 1
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 4
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t'':term))))
        ((NPAIR:num->num->num) 4
        ((NPAIR:num->num->num) ((gterm:term->num) (t':term))
        ((gterm:term->num) (t''':term))))))))) [73]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),71,70,69,68,67,72;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t'':term))
         ((gterm:term->num) (t''':term))))
        ((NPAIR:num->num->num) 1
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 4
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t'':term))))
        ((NPAIR:num->num->num) 4
        ((NPAIR:num->num->num) ((gterm:term->num) (t':term))
        ((gterm:term->num) (t''':term))))))))) =
        (gform:form->num) (p:form) [74]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),71,70,69,68,67,73;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),71,70,69,68,67,74;
  !(v:num) (u:num) (t:num) (s:num) (a:num) (t''':term) (t'':term) 
      (t':term) (t'''':term).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) (s:num) (t:num)))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) (u:num) (v:num)))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) (s:num) (u:num)))
      ((NPAIR:num->num->num) 1 ((NPAIR:num->num->num) (t:num) (v:num))))))))
      ==> (v:num) = (gterm:term->num) (t''':term)
      ==> (u:num) = (gterm:term->num) (t'':term)
      ==> (t:num) = (gterm:term->num) (t':term)
      ==> (s:num) = (gterm:term->num) (t'''':term)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [75]
  proof
    let v u t s a be num;
    let t''' t'' t' t be term;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (u:num) (v:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (u:num)))
           ((NPAIR:num->num->num) 1
           ((NPAIR:num->num->num) (t:num) (v:num)))))))) [76];
    assume (v:num) = (gterm:term->num) (t''':term) [77];
    assume (u:num) = (gterm:term->num) (t'':term) [78];
    assume (t:num) = (gterm:term->num) (t':term) [79];
    assume (s:num) = (gterm:term->num) (t:term) [80];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t'' :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p' :form))
                    ((((===) :term->term->form) (s :term)) (t'' :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term)))
                     ((gterm :term->num) (t :term))))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t'' :term)))
                    ((gterm :term->num) (t' :term))))))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   (((?) :(term->bool)->bool)
                    (\(s :term).
                     (((?) :(term->bool)->bool)
                      (\(t :term).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool) (p :form))
                          ((((===) :term->term->form) (s :term))
                           (t :term))))
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gterm :term->num) (s :term)))
                           ((gterm :term->num) (t'' :term))))
                         ((((=) :num->num->bool)
                           ((gterm :term->num) (t :term)))
                          ((gterm :term->num) (t''' :term))))))))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool) (q' :form))
                         ((((-->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         (((?) :(term->bool)->bool)
                          (\(s :term).
                           (((?) :(term->bool)->bool)
                            (\(t' :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool) (p :form))
                                ((((===) :term->term->form) (s :term))
                                 (t' :term))))
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool)
                                  ((gterm :term->num) (s :term)))
                                 ((gterm :term->num) (t :term))))
                               ((((=) :num->num->bool)
                                 ((gterm :term->num) (t' :term)))
                                ((gterm :term->num) (t'' :term))))))))))
                        (((?) :(term->bool)->bool)
                         (\(s :term).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool) (q :form))
                               ((((===) :term->term->form) (s :term))
                                (t :term))))
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gterm :term->num) (s :term)))
                                ((gterm :term->num) (t' :term))))
                              ((((=) :num->num->bool)
                                ((gterm :term->num) (t :term)))
                               ((gterm :term->num) (t''' :term))))))))))))))))))))))))))))) [81]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),80,79,78,77,76;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t'':term))
         ((gterm:term->num) (t''':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t'':term))))
        ((NPAIR:num->num->num) 1
        ((NPAIR:num->num->num) ((gterm:term->num) (t':term))
        ((gterm:term->num) (t''':term))))))))) [82]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),80,79,78,77,76,81;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t'':term))
         ((gterm:term->num) (t''':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t'':term))))
        ((NPAIR:num->num->num) 1
        ((NPAIR:num->num->num) ((gterm:term->num) (t':term))
        ((gterm:term->num) (t''':term))))))))) =
        (gform:form->num) (p:form) [83]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),80,79,78,77,76,82;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),80,79,78,77,76,83;
  !(v:num) (u:num) (t:num) (s:num) (a:num) (t''':term) (t'':term) 
      (t':term) (t'''':term).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) (s:num) (t:num)))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) (u:num) (v:num)))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 2
       ((NPAIR:num->num->num) (s:num) (u:num)))
      ((NPAIR:num->num->num) 2 ((NPAIR:num->num->num) (t:num) (v:num))))))))
      ==> (v:num) = (gterm:term->num) (t''':term)
      ==> (u:num) = (gterm:term->num) (t'':term)
      ==> (t:num) = (gterm:term->num) (t':term)
      ==> (s:num) = (gterm:term->num) (t'''':term)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [84]
  proof
    let v u t s a be num;
    let t''' t'' t' t be term;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (u:num) (v:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 2
            ((NPAIR:num->num->num) (s:num) (u:num)))
           ((NPAIR:num->num->num) 2
           ((NPAIR:num->num->num) (t:num) (v:num)))))))) [85];
    assume (v:num) = (gterm:term->num) (t''':term) [86];
    assume (u:num) = (gterm:term->num) (t'':term) [87];
    assume (t:num) = (gterm:term->num) (t':term) [88];
    assume (s:num) = (gterm:term->num) (t:term) [89];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t'' :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p' :form))
                    ((((===) :term->term->form) (s :term)) (t'' :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term)))
                     ((gterm :term->num) (t :term))))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t'' :term)))
                    ((gterm :term->num) (t' :term))))))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   (((?) :(term->bool)->bool)
                    (\(s :term).
                     (((?) :(term->bool)->bool)
                      (\(t :term).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool) (p :form))
                          ((((===) :term->term->form) (s :term))
                           (t :term))))
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gterm :term->num) (s :term)))
                           ((gterm :term->num) (t'' :term))))
                         ((((=) :num->num->bool)
                           ((gterm :term->num) (t :term)))
                          ((gterm :term->num) (t''' :term))))))))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool) (q' :form))
                         ((((-->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         (((?) :(term->bool)->bool)
                          (\(s :term).
                           (((?) :(term->bool)->bool)
                            (\(t' :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool) (p :form))
                                ((((<<) :term->term->form) (s :term))
                                 (t' :term))))
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool)
                                  ((gterm :term->num) (s :term)))
                                 ((gterm :term->num) (t :term))))
                               ((((=) :num->num->bool)
                                 ((gterm :term->num) (t' :term)))
                                ((gterm :term->num) (t'' :term))))))))))
                        (((?) :(term->bool)->bool)
                         (\(s :term).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool) (q :form))
                               ((((<<) :term->term->form) (s :term))
                                (t :term))))
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gterm :term->num) (s :term)))
                                ((gterm :term->num) (t' :term))))
                              ((((=) :num->num->bool)
                                ((gterm :term->num) (t :term)))
                               ((gterm :term->num) (t''' :term))))))))))))))))))))))))))))) [90]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),89,88,87,86,85;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t'':term))
         ((gterm:term->num) (t''':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 2
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t'':term))))
        ((NPAIR:num->num->num) 2
        ((NPAIR:num->num->num) ((gterm:term->num) (t':term))
        ((gterm:term->num) (t''':term))))))))) [91]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),89,88,87,86,85,90;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t'':term))
         ((gterm:term->num) (t''':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 2
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t'':term))))
        ((NPAIR:num->num->num) 2
        ((NPAIR:num->num->num) ((gterm:term->num) (t':term))
        ((gterm:term->num) (t''':term))))))))) =
        (gform:form->num) (p:form) [92]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),89,88,87,86,85,91;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),89,88,87,86,85,92;
  !(v:num) (u:num) (t:num) (s:num) (a:num) (t''':term) (t'':term) 
      (t':term) (t'''':term).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) (s:num) (t:num)))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 1
       ((NPAIR:num->num->num) (u:num) (v:num)))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 3
       ((NPAIR:num->num->num) (s:num) (u:num)))
      ((NPAIR:num->num->num) 3 ((NPAIR:num->num->num) (t:num) (v:num))))))))
      ==> (v:num) = (gterm:term->num) (t''':term)
      ==> (u:num) = (gterm:term->num) (t'':term)
      ==> (t:num) = (gterm:term->num) (t':term)
      ==> (s:num) = (gterm:term->num) (t'''':term)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [93]
  proof
    let v u t s a be num;
    let t''' t'' t' t be term;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (u:num) (v:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 3
            ((NPAIR:num->num->num) (s:num) (u:num)))
           ((NPAIR:num->num->num) 3
           ((NPAIR:num->num->num) (t:num) (v:num)))))))) [94];
    assume (v:num) = (gterm:term->num) (t''':term) [95];
    assume (u:num) = (gterm:term->num) (t'':term) [96];
    assume (t:num) = (gterm:term->num) (t':term) [97];
    assume (s:num) = (gterm:term->num) (t:term) [98];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t'' :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p' :form))
                    ((((===) :term->term->form) (s :term)) (t'' :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term)))
                     ((gterm :term->num) (t :term))))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t'' :term)))
                    ((gterm :term->num) (t' :term))))))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   (((?) :(term->bool)->bool)
                    (\(s :term).
                     (((?) :(term->bool)->bool)
                      (\(t :term).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool) (p :form))
                          ((((===) :term->term->form) (s :term))
                           (t :term))))
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gterm :term->num) (s :term)))
                           ((gterm :term->num) (t'' :term))))
                         ((((=) :num->num->bool)
                           ((gterm :term->num) (t :term)))
                          ((gterm :term->num) (t''' :term))))))))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool) (q' :form))
                         ((((-->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         (((?) :(term->bool)->bool)
                          (\(s :term).
                           (((?) :(term->bool)->bool)
                            (\(t' :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool) (p :form))
                                ((((<<=) :term->term->form) (s :term))
                                 (t' :term))))
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool)
                                  ((gterm :term->num) (s :term)))
                                 ((gterm :term->num) (t :term))))
                               ((((=) :num->num->bool)
                                 ((gterm :term->num) (t' :term)))
                                ((gterm :term->num) (t'' :term))))))))))
                        (((?) :(term->bool)->bool)
                         (\(s :term).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool) (q :form))
                               ((((<<=) :term->term->form) (s :term))
                                (t :term))))
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gterm :term->num) (s :term)))
                                ((gterm :term->num) (t' :term))))
                              ((((=) :num->num->bool)
                                ((gterm :term->num) (t :term)))
                               ((gterm :term->num) (t''' :term))))))))))))))))))))))))))))) [99]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),98,97,96,95,94;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t'':term))
         ((gterm:term->num) (t''':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 3
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t'':term))))
        ((NPAIR:num->num->num) 3
        ((NPAIR:num->num->num) ((gterm:term->num) (t':term))
        ((gterm:term->num) (t''':term))))))))) [100]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),98,97,96,95,94,99;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 1
         ((NPAIR:num->num->num) ((gterm:term->num) (t'':term))
         ((gterm:term->num) (t''':term))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 3
         ((NPAIR:num->num->num) ((gterm:term->num) (t:term))
         ((gterm:term->num) (t'':term))))
        ((NPAIR:num->num->num) 3
        ((NPAIR:num->num->num) ((gterm:term->num) (t':term))
        ((gterm:term->num) (t''':term))))))))) =
        (gform:form->num) (p:form) [101]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),98,97,96,95,94,100;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),98,97,96,95,94,101;
  !(q:num) (p:num) (a:num) (p'':form) (p':form).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 8
       ((NPAIR:num->num->num) (p:num) (q:num)))
      ((NPAIR:num->num->num) 7 ((NPAIR:num->num->num) (p:num) (q:num))))
      ==> (q:num) = (gform:form->num) (p'':form)
      ==> (p:num) = (gform:form->num) (p':form)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [102]
  proof
    let q p a be num;
    let p'' p' be form;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 8
            ((NPAIR:num->num->num) (p:num) (q:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (p:num) (q:num)))) [103];
    assume (q:num) = (gform:form->num) (p'':form) [104];
    assume (p:num) = (gform:form->num) (p':form) [105];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p''' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p''' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p :form).
               (((?) :(form->bool)->bool)
                (\(q :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p''' :form))
                    ((((<->) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p :form)))
                     ((gform :form->num) (p' :form))))
                   ((((=) :num->num->bool)
                     ((gform :form->num) (q :form)))
                    ((gform :form->num) (p'' :form))))))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p :form)))
                    ((gform :form->num) (p' :form))))
                  ((((=) :num->num->bool)
                    ((gform :form->num) (q' :form)))
                   ((gform :form->num) (p'' :form))))))))))))))))) [106]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),105,104,103;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 8
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p':form))
        ((gform:form->num) (p'':form))))) [107]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),105,104,103,106;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 8
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p':form))
        ((gform:form->num) (p'':form))))) =
        (gform:form->num) (p:form) [108]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),105,104,103,107;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),105,104,103,108;
  !(q:num) (p:num) (a:num) (p'':form) (p':form).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 8
       ((NPAIR:num->num->num) (p:num) (q:num)))
      ((NPAIR:num->num->num) 7 ((NPAIR:num->num->num) (q:num) (p:num))))
      ==> (q:num) = (gform:form->num) (p'':form)
      ==> (p:num) = (gform:form->num) (p':form)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [109]
  proof
    let q p a be num;
    let p'' p' be form;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 8
            ((NPAIR:num->num->num) (p:num) (q:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (q:num) (p:num)))) [110];
    assume (q:num) = (gform:form->num) (p'':form) [111];
    assume (p:num) = (gform:form->num) (p':form) [112];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p''' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p''' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p :form).
               (((?) :(form->bool)->bool)
                (\(q :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p''' :form))
                    ((((<->) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p :form)))
                     ((gform :form->num) (p' :form))))
                   ((((=) :num->num->bool)
                     ((gform :form->num) (q :form)))
                    ((gform :form->num) (p'' :form))))))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p :form)))
                    ((gform :form->num) (p'' :form))))
                  ((((=) :num->num->bool)
                    ((gform :form->num) (q' :form)))
                   ((gform :form->num) (p' :form))))))))))))))))) [113]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),112,111,110;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 8
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p'':form))
        ((gform:form->num) (p':form))))) [114]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),112,111,110,113;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 8
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p'':form))
        ((gform:form->num) (p':form))))) =
        (gform:form->num) (p:form) [115]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),112,111,110,114;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),112,111,110,115;
  !(q:num) (p:num) (a:num) (p'':form) (p':form).
      (a:num) =
      (NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 7
       ((NPAIR:num->num->num) (p:num) (q:num)))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 7
       ((NPAIR:num->num->num) (q:num) (p:num)))
      ((NPAIR:num->num->num) 8 ((NPAIR:num->num->num) (p:num) (q:num))))))
      ==> (q:num) = (gform:form->num) (p'':form)
      ==> (p:num) = (gform:form->num) (p':form)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [116]
  proof
    let q p a be num;
    let p'' p' be form;
    assume (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (p:num) (q:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (q:num) (p:num)))
           ((NPAIR:num->num->num) 8
           ((NPAIR:num->num->num) (p:num) (q:num)))))) [117];
    assume (q:num) = (gform:form->num) (p'':form) [118];
    assume (p:num) = (gform:form->num) (p':form) [119];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p''' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((-->) :form->form->form) (p''' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p :form).
               (((?) :(form->bool)->bool)
                (\(q :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p''' :form))
                    ((((-->) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p :form)))
                     ((gform :form->num) (p' :form))))
                   ((((=) :num->num->bool)
                     ((gform :form->num) (q :form)))
                    ((gform :form->num) (p'' :form))))))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   (((?) :(form->bool)->bool)
                    (\(p''' :form).
                     (((?) :(form->bool)->bool)
                      (\(q :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool) (p :form))
                          ((((-->) :form->form->form) (p''' :form))
                           (q :form))))
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num) (p''' :form)))
                           ((gform :form->num) (p'' :form))))
                         ((((=) :num->num->bool)
                           ((gform :form->num) (q :form)))
                          ((gform :form->num) (p' :form))))))))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool) (q' :form))
                         ((((<->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p :form)))
                          ((gform :form->num) (p' :form))))
                        ((((=) :num->num->bool)
                          ((gform :form->num) (q :form)))
                         ((gform :form->num) (p'' :form))))))))))))))))))))))) [120]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),119,118,117;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p'':form))
         ((gform:form->num) (p':form))))
        ((NPAIR:num->num->num) 8
        ((NPAIR:num->num->num) ((gform:form->num) (p':form))
        ((gform:form->num) (p'':form))))))) [121]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),119,118,117,120;
    ?(p:form).
        (NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p'':form))
         ((gform:form->num) (p':form))))
        ((NPAIR:num->num->num) 8
        ((NPAIR:num->num->num) ((gform:form->num) (p':form))
        ((gform:form->num) (p'':form))))))) =
        (gform:form->num) (p:form) [122]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),119,118,117,121;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),119,118,117,122;
  !(a:num).
      (a:num) =
      (NPAIR:num->num->num) 8
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1)
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0)
      ((NPAIR:num->num->num) 0 0))))
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [123]
  proof
    let a be num;
    assume (a:num) =
           (NPAIR:num->num->num) 8
           ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1)
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0)
           ((NPAIR:num->num->num) 0 0)))) [124];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((<->) :form->form->form) (p' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((=) :form->form->bool) (p' :form)) (True :form)))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form)) (False :form)))
                  ((((=) :form->form->bool) (q' :form)) (False :form)))))))))))))))) [125]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [NUMBER_DENUMBER]),124;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 8
        ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1)
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0)
        ((NPAIR:num->num->num) 0 0)))) [126]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),124,125;
    ?(p:form).
        (NPAIR:num->num->num) 8
        ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1)
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0)
        ((NPAIR:num->num->num) 0 0)))) =
        (gform:form->num) (p:form) [127]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),124,126;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),124,127;
  !(p:num) (a:num) (p':form).
      (a:num) =
      (NPAIR:num->num->num) 8
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num) (p:num) ((NPAIR:num->num->num) 0 0))))
      ==> (p:num) = (gform:form->num) (p':form)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [128]
  proof
    let p a be num;
    let p' be form;
    assume (a:num) =
           (NPAIR:num->num->num) 8
           ((NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (p:num) ((NPAIR:num->num->num) 0 0)))) [129];
    assume (p:num) = (gform:form->num) (p':form) [130];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p'' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((<->) :form->form->form) (p'' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool) (p'' :form))
                  ((Not :form->form) (p :form))))
                ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                 ((gform :form->num) (p' :form)))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p :form)))
                    ((gform :form->num) (p' :form))))
                  ((((=) :form->form->bool) (q' :form)) (False :form)))))))))))))))) [131]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [NUMBER_DENUMBER]),130,129;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 8
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 4 ((gform:form->num) (p':form)))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p':form))
        ((NPAIR:num->num->num) 0 0)))) [132]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),130,129,131;
    ?(p:form).
        (NPAIR:num->num->num) 8
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 4 ((gform:form->num) (p':form)))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num) ((gform:form->num) (p':form))
        ((NPAIR:num->num->num) 0 0)))) =
        (gform:form->num) (p:form) [133]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),130,129,132;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),130,129,133;
  !(q:num) (p:num) (a:num) (p'':form) (p':form).
      (a:num) =
      (NPAIR:num->num->num) 8
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 5
       ((NPAIR:num->num->num) (p:num) (q:num)))
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 7
       ((NPAIR:num->num->num) (p:num)
       ((NPAIR:num->num->num) 7
       ((NPAIR:num->num->num) (q:num) ((NPAIR:num->num->num) 0 0)))))
      ((NPAIR:num->num->num) 0 0))))
      ==> (q:num) = (gform:form->num) (p'':form)
      ==> (p:num) = (gform:form->num) (p':form)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [134]
  proof
    let q p a be num;
    let p'' p' be form;
    assume (a:num) =
           (NPAIR:num->num->num) 8
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 5
            ((NPAIR:num->num->num) (p:num) (q:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (p:num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (q:num) ((NPAIR:num->num->num) 0 0)))))
           ((NPAIR:num->num->num) 0 0)))) [135];
    assume (q:num) = (gform:form->num) (p'':form) [136];
    assume (p:num) = (gform:form->num) (p':form) [137];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p''' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((<->) :form->form->form) (p''' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p :form).
               (((?) :(form->bool)->bool)
                (\(q :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p''' :form))
                    ((((&&) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p :form)))
                     ((gform :form->num) (p' :form))))
                   ((((=) :num->num->bool)
                     ((gform :form->num) (q :form)))
                    ((gform :form->num) (p'' :form))))))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (q :form))
                   ((((-->) :form->form->form) (p :form)) (q' :form))))
                 ((((/\) :bool->bool->bool)
                   (((?) :(form->bool)->bool)
                    (\(p''' :form).
                     (((?) :(form->bool)->bool)
                      (\(q :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool) (p :form))
                          ((((-->) :form->form->form) (p''' :form))
                           (q :form))))
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num) (p''' :form)))
                           ((gform :form->num) (p' :form))))
                         (((?) :(form->bool)->bool)
                          (\(p :form).
                           (((?) :(form->bool)->bool)
                            (\(q' :form).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool) (q :form))
                                ((((-->) :form->form->form) (p :form))
                                 (q' :form))))
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool)
                                  ((gform :form->num) (p :form)))
                                 ((gform :form->num) (p'' :form))))
                               ((((=) :form->form->bool) (q' :form))
                                (False :form)))))))))))))))
                  ((((=) :form->form->bool) (q' :form)) (False :form)))))))))))))))) [138]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),137,136,135;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 8
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 5
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p'':form))
         ((NPAIR:num->num->num) 0 0)))))
        ((NPAIR:num->num->num) 0 0)))) [139]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),137,136,135,138;
    ?(p:form).
        (NPAIR:num->num->num) 8
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 5
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))
        ((NPAIR:num->num->num) 7
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) ((gform:form->num) (p'':form))
         ((NPAIR:num->num->num) 0 0)))))
        ((NPAIR:num->num->num) 0 0)))) =
        (gform:form->num) (p:form) [140]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),137,136,135,139;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),137,136,135,140;
  !(q:num) (p:num) (a:num) (p'':form) (p':form).
      (a:num) =
      (NPAIR:num->num->num) 8
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 6
       ((NPAIR:num->num->num) (p:num) (q:num)))
      ((NPAIR:num->num->num) 4
      ((NPAIR:num->num->num) 5
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num))
      ((NPAIR:num->num->num) 4 (q:num))))))
      ==> (q:num) = (gform:form->num) (p'':form)
      ==> (p:num) = (gform:form->num) (p':form)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [141]
  proof
    let q p a be num;
    let p'' p' be form;
    assume (a:num) =
           (NPAIR:num->num->num) 8
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 6
            ((NPAIR:num->num->num) (p:num) (q:num)))
           ((NPAIR:num->num->num) 4
           ((NPAIR:num->num->num) 5
           ((NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num))
           ((NPAIR:num->num->num) 4 (q:num)))))) [142];
    assume (q:num) = (gform:form->num) (p'':form) [143];
    assume (p:num) = (gform:form->num) (p':form) [144];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p''' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((<->) :form->form->form) (p''' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p :form).
               (((?) :(form->bool)->bool)
                (\(q :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p''' :form))
                    ((((||) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p :form)))
                     ((gform :form->num) (p' :form))))
                   ((((=) :num->num->bool)
                     ((gform :form->num) (q :form)))
                    ((gform :form->num) (p'' :form))))))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((=) :form->form->bool) (q :form))
                 ((Not :form->form) (p :form))))
               (((?) :(form->bool)->bool)
                (\(p''' :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool) (p :form))
                      ((((&&) :form->form->form) (p''' :form))
                       (q :form))))
                    ((((/\) :bool->bool->bool)
                      (((?) :(form->bool)->bool)
                       (\(p :form).
                        ((((/\) :bool->bool->bool)
                          ((((=) :form->form->bool) (p''' :form))
                           ((Not :form->form) (p :form))))
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p :form)))
                          ((gform :form->num) (p' :form)))))))
                     (((?) :(form->bool)->bool)
                      (\(p :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool) (q :form))
                          ((Not :form->form) (p :form))))
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p :form)))
                         ((gform :form->num) (p'' :form))))))))))))))))))))))) [145]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NUMBER_DENUMBER]),144,143,142;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 8
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 6
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))
        ((NPAIR:num->num->num) 4
        ((NPAIR:num->num->num) 5
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 4 ((gform:form->num) (p':form)))
        ((NPAIR:num->num->num) 4 ((gform:form->num) (p'':form))))))) [146]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),144,143,142,145;
    ?(p:form).
        (NPAIR:num->num->num) 8
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 6
         ((NPAIR:num->num->num) ((gform:form->num) (p':form))
         ((gform:form->num) (p'':form))))
        ((NPAIR:num->num->num) 4
        ((NPAIR:num->num->num) 5
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 4 ((gform:form->num) (p':form)))
        ((NPAIR:num->num->num) 4 ((gform:form->num) (p'':form))))))) =
        (gform:form->num) (p:form) [147]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),144,143,142,146;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),144,143,142,147;
  !(x:num) (p:num) (a:num) (p':form).
      (a:num) =
      (NPAIR:num->num->num) 8
      ((NPAIR:num->num->num)
       ((NPAIR:num->num->num) 10
       ((NPAIR:num->num->num) (x:num) (p:num)))
      ((NPAIR:num->num->num) 4
      ((NPAIR:num->num->num) 9
      ((NPAIR:num->num->num) (x:num) ((NPAIR:num->num->num) 4 (p:num))))))
      ==> (p:num) = (gform:form->num) (p':form)
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [148]
  proof
    let x p a be num;
    let p' be form;
    assume (a:num) =
           (NPAIR:num->num->num) 8
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 10
            ((NPAIR:num->num->num) (x:num) (p:num)))
           ((NPAIR:num->num->num) 4
           ((NPAIR:num->num->num) 9
           ((NPAIR:num->num->num) (x:num)
           ((NPAIR:num->num->num) 4 (p:num)))))) [149];
    assume (p:num) = (gform:form->num) (p':form) [150];
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(form->bool)->bool)
       (\(p'' :form).
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (p :form))
             ((((<->) :form->form->form) (p'' :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool) (p'' :form))
                  (((?? :num->form->form)
                    ((denumber :num->num) (x :num))) (p :form))))
                ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                 ((gform :form->num) (p' :form)))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((=) :form->form->bool) (q :form))
                 ((Not :form->form) (p :form))))
               (((?) :(form->bool)->bool)
                (\(p'' :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    (((!! :num->form->form)
                      ((denumber :num->num) (x :num))) (p'' :form))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool) (p'' :form))
                       ((Not :form->form) (p :form))))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form)))
                      ((gform :form->num) (p' :form)))))))))))))))))))) [151]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [NUMBER_DENUMBER]),150,149;
    ?(p:form).
        (gform:form->num) (p:form) =
        (NPAIR:num->num->num) 8
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 10
         ((NPAIR:num->num->num) (x:num) ((gform:form->num) (p':form))))
        ((NPAIR:num->num->num) 4
        ((NPAIR:num->num->num) 9
        ((NPAIR:num->num->num) (x:num)
        ((NPAIR:num->num->num) 4 ((gform:form->num) (p':form))))))) [152]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GFORM_CASES; GTERM_CASES; GTERM_CASES_ALT; GFORM_CASES_ALT]),150,149,151;
    ?(p:form).
        (NPAIR:num->num->num) 8
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 10
         ((NPAIR:num->num->num) (x:num) ((gform:form->num) (p':form))))
        ((NPAIR:num->num->num) 4
        ((NPAIR:num->num->num) 9
        ((NPAIR:num->num->num) (x:num)
        ((NPAIR:num->num->num) 4 ((gform:form->num) (p':form))))))) =
        (gform:form->num) (p:form) [153]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (BINDER_CONV SYM_CONV)),150,149,152;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),150,149,153;
  !(a:num).
      (?(p:num) (q:num).
           (?(p':form). (p:num) = (gform:form->num) (p':form)) /\
           (?(p:form). (q:num) = (gform:form->num) (p:form)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (p:num)
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (q:num) (p:num))))) \/
      (?(p:num) (q:num) (r:num).
           (?(p':form). (p:num) = (gform:form->num) (p':form)) /\
           (?(p:form). (q:num) = (gform:form->num) (p:form)) /\
           (?(p:form). (r:num) = (gform:form->num) (p:form)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (p:num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (q:num) (r:num)))))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (p:num) (q:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (p:num) (r:num))))))) \/
      (?(p:num).
           (?(p':form). (p:num) = (gform:form->num) (p':form)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num)
             ((NPAIR:num->num->num) 7
             ((NPAIR:num->num->num) (p:num)
             ((NPAIR:num->num->num) 0 0)))
            ((NPAIR:num->num->num) 0 0)))
           (p:num))) \/
      (?(x:num) (p:num) (q:num).
           (?(p':form). (p:num) = (gform:form->num) (p':form)) /\
           (?(p:form). (q:num) = (gform:form->num) (p:form)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 9
            ((NPAIR:num->num->num) (x:num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (p:num) (q:num)))))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 9
            ((NPAIR:num->num->num) (x:num) (p:num)))
           ((NPAIR:num->num->num) 9
           ((NPAIR:num->num->num) (x:num) (q:num))))))) \/
      (?(x:num) (p:num).
           (?(p':form).
                ~((x:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FV:form->num->bool) (p':form))) /\
                (p:num) = (gform:form->num) (p':form)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (p:num)
           ((NPAIR:num->num->num) 9
           ((NPAIR:num->num->num) (x:num) (p:num))))) \/
      (?(x:num) (t:num).
           (?(t':term).
                ~((x:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (number:num->num)
                  ((FVT:term->num->bool) (t':term))) /\
                (t:num) = (gterm:term->num) (t':term)) /\
           (a:num) =
           (NPAIR:num->num->num) 10
           ((NPAIR:num->num->num) (x:num)
           ((NPAIR:num->num->num) 1
           ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 (x:num))
           (t:num))))) \/
      (?(t:num).
           (?(t':term). (t:num) = (gterm:term->num) (t':term)) /\
           (a:num) =
           (NPAIR:num->num->num) 1
           ((NPAIR:num->num->num) (t:num) (t:num))) \/
      (?(s:num) (t:num).
           (?(t:term). (s:num) = (gterm:term->num) (t:term)) /\
           (?(t':term). (t:num) = (gterm:term->num) (t':term)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)))
           ((NPAIR:num->num->num) 1
           ((NPAIR:num->num->num) ((NPAIR:num->num->num) 2 (s:num))
           ((NPAIR:num->num->num) 2 (t:num)))))) \/
      (?(s:num) (t:num) (u:num) (v:num).
           (?(t:term). (s:num) = (gterm:term->num) (t:term)) /\
           (?(t':term). (t:num) = (gterm:term->num) (t':term)) /\
           (?(t:term). (u:num) = (gterm:term->num) (t:term)) /\
           (?(t:term). (v:num) = (gterm:term->num) (t:term)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (u:num) (v:num)))
           ((NPAIR:num->num->num) 1
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 3
            ((NPAIR:num->num->num) (s:num) (u:num)))
           ((NPAIR:num->num->num) 3
           ((NPAIR:num->num->num) (t:num) (v:num))))))))) \/
      (?(s:num) (t:num) (u:num) (v:num).
           (?(t:term). (s:num) = (gterm:term->num) (t:term)) /\
           (?(t':term). (t:num) = (gterm:term->num) (t':term)) /\
           (?(t:term). (u:num) = (gterm:term->num) (t:term)) /\
           (?(t:term). (v:num) = (gterm:term->num) (t:term)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (u:num) (v:num)))
           ((NPAIR:num->num->num) 1
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 4
            ((NPAIR:num->num->num) (s:num) (u:num)))
           ((NPAIR:num->num->num) 4
           ((NPAIR:num->num->num) (t:num) (v:num))))))))) \/
      (?(s:num) (t:num) (u:num) (v:num).
           (?(t:term). (s:num) = (gterm:term->num) (t:term)) /\
           (?(t':term). (t:num) = (gterm:term->num) (t':term)) /\
           (?(t:term). (u:num) = (gterm:term->num) (t:term)) /\
           (?(t:term). (v:num) = (gterm:term->num) (t:term)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (u:num) (v:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (u:num)))
           ((NPAIR:num->num->num) 1
           ((NPAIR:num->num->num) (t:num) (v:num))))))))) \/
      (?(s:num) (t:num) (u:num) (v:num).
           (?(t:term). (s:num) = (gterm:term->num) (t:term)) /\
           (?(t':term). (t:num) = (gterm:term->num) (t':term)) /\
           (?(t:term). (u:num) = (gterm:term->num) (t:term)) /\
           (?(t:term). (v:num) = (gterm:term->num) (t:term)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (u:num) (v:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 2
            ((NPAIR:num->num->num) (s:num) (u:num)))
           ((NPAIR:num->num->num) 2
           ((NPAIR:num->num->num) (t:num) (v:num))))))))) \/
      (?(s:num) (t:num) (u:num) (v:num).
           (?(t:term). (s:num) = (gterm:term->num) (t:term)) /\
           (?(t':term). (t:num) = (gterm:term->num) (t':term)) /\
           (?(t:term). (u:num) = (gterm:term->num) (t:term)) /\
           (?(t:term). (v:num) = (gterm:term->num) (t:term)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (s:num) (t:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 1
            ((NPAIR:num->num->num) (u:num) (v:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 3
            ((NPAIR:num->num->num) (s:num) (u:num)))
           ((NPAIR:num->num->num) 3
           ((NPAIR:num->num->num) (t:num) (v:num))))))))) \/
      (?(p:num) (q:num).
           (?(p':form). (p:num) = (gform:form->num) (p':form)) /\
           (?(p:form). (q:num) = (gform:form->num) (p:form)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 8
            ((NPAIR:num->num->num) (p:num) (q:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (p:num) (q:num))))) \/
      (?(p:num) (q:num).
           (?(p':form). (p:num) = (gform:form->num) (p':form)) /\
           (?(p:form). (q:num) = (gform:form->num) (p:form)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 8
            ((NPAIR:num->num->num) (p:num) (q:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (q:num) (p:num))))) \/
      (?(p:num) (q:num).
           (?(p':form). (p:num) = (gform:form->num) (p':form)) /\
           (?(p:form). (q:num) = (gform:form->num) (p:form)) /\
           (a:num) =
           (NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (p:num) (q:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (q:num) (p:num)))
           ((NPAIR:num->num->num) 8
           ((NPAIR:num->num->num) (p:num) (q:num))))))) \/
      (a:num) =
      (NPAIR:num->num->num) 8
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 1)
      ((NPAIR:num->num->num) 7
      ((NPAIR:num->num->num) ((NPAIR:num->num->num) 0 0)
      ((NPAIR:num->num->num) 0 0)))) \/
      (?(p:num).
           (?(p':form). (p:num) = (gform:form->num) (p':form)) /\
           (a:num) =
           (NPAIR:num->num->num) 8
           ((NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num) (p:num) ((NPAIR:num->num->num) 0 0))))) \/
      (?(p:num) (q:num).
           (?(p':form). (p:num) = (gform:form->num) (p':form)) /\
           (?(p:form). (q:num) = (gform:form->num) (p:form)) /\
           (a:num) =
           (NPAIR:num->num->num) 8
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 5
            ((NPAIR:num->num->num) (p:num) (q:num)))
           ((NPAIR:num->num->num) 7
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (p:num)
            ((NPAIR:num->num->num) 7
            ((NPAIR:num->num->num) (q:num) ((NPAIR:num->num->num) 0 0)))))
           ((NPAIR:num->num->num) 0 0))))) \/
      (?(p:num) (q:num).
           (?(p':form). (p:num) = (gform:form->num) (p':form)) /\
           (?(p:form). (q:num) = (gform:form->num) (p:form)) /\
           (a:num) =
           (NPAIR:num->num->num) 8
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 6
            ((NPAIR:num->num->num) (p:num) (q:num)))
           ((NPAIR:num->num->num) 4
           ((NPAIR:num->num->num) 5
           ((NPAIR:num->num->num) ((NPAIR:num->num->num) 4 (p:num))
           ((NPAIR:num->num->num) 4 (q:num))))))) \/
      (?(x:num) (p:num).
           (?(p':form). (p:num) = (gform:form->num) (p':form)) /\
           (a:num) =
           (NPAIR:num->num->num) 8
           ((NPAIR:num->num->num)
            ((NPAIR:num->num->num) 10
            ((NPAIR:num->num->num) (x:num) (p:num)))
           ((NPAIR:num->num->num) 4
           ((NPAIR:num->num->num) 9
           ((NPAIR:num->num->num) (x:num)
           ((NPAIR:num->num->num) 4 (p:num)))))))
      ==> (?(p:form). (a:num) = (gform:form->num) (p:form)) [154]
    by MIZ3_HOL_BRANCHES [] 21 (REPEAT STRIP_TAC),2,9,17,23,30,37,44,50,57,66,75,84,93,102,109,116,123,128,134,141,148;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AXIOM; FREEFORM_THM; FREETERM_THM; FORM_THM; TERM_THM]),154;
|miz}));;

let AXIOM_THM_STRONG = Miz3_inline.prove
 (`!a. AXIOM a <=> ?p. axiom p /\ (a = gform p)`,
  ("@binding:Arithmetic/arithprov.ml:369:4:AXIOM_THM_STRONG:0", {miz|!(a:num).
    (AXIOM:num->bool) (a:num) =
    (?(p:form).
         (axiom:form->bool) (p:form) /\
         (a:num) = (gform:form->num) (p:form)) [1] by MESON_TAC [AXIOM_THM; AXIOM_FORMULA];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Arithmetization of the full logical inference rules.                      *)
(* ------------------------------------------------------------------------- *)

let PROV1 = new_definition
  `PROV1 A x y <=>
        (?a. (AXIOM a \/ a IN A) /\ (y = NPAIR a x)) \/
        (?p q l. (x = NPAIR (NPAIR 7 (NPAIR p q)) (NPAIR p l)) /\
                 (y = NPAIR q l)) \/
        (?p u l. (x = NPAIR p l) /\ (y = NPAIR (NPAIR 9 (NPAIR u p)) l))`;;

let PROV = new_definition
  `PROV A n <=> RTC (PROV1 A) 0 (NPAIR n 0)`;;

let isaprove = new_definition
  `isaprove A n <=> ?p. (gform p = n) /\ A |-- p`;;

let PROV_LEMMA1 = Miz3_inline.prove
 (`!A p q. PROV1 (IMAGE gform A) x y
           ==> ALLN (isaprove A) x ==> ALLN (isaprove A) y`,
  ("@binding:Arithmetic/arithprov.ml:390:4:PROV_LEMMA1:0", {miz|parameter x y be num;
!(A:form->bool) (p:?171702) (q:?171706).
    (PROV1:(num->bool)->num->num->bool)
    ((IMAGE:(form->num)->(form->bool)->num->bool) (gform:form->num)
    (A:form->bool))
    (x:num)
    (y:num)
    ==> (ALLN:(num->bool)->num->bool)
        ((isaprove:(form->bool)->num->bool) (A:form->bool))
        (x:num)
    ==> (ALLN:(num->bool)->num->bool)
        ((isaprove:(form->bool)->num->bool) (A:form->bool))
        (y:num) [1]
proof
  !(A:form->bool).
      (PROV1:(num->bool)->num->num->bool)
      ((IMAGE:(form->num)->(form->bool)->num->bool) (gform:form->num)
      (A:form->bool))
      (x:num)
      (y:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isaprove:(form->bool)->num->bool) (A:form->bool))
          (x:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isaprove:(form->bool)->num->bool) (A:form->bool))
          (y:num) [2]
  proof
    let A be form->bool;
    (((!) :(num->bool)->bool)
     (\(a :num).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((\/) :bool->bool->bool) ((AXIOM :num->bool) (a :num)))
           ((((IN) :num->(num->bool)->bool) (a :num))
            (((IMAGE :(form->num)->(form->bool)->num->bool)
              (gform :form->num)) (A :form->bool)))))
         ((((=) :num->num->bool) (y :num))
          (((NPAIR :num->num->num) (a :num)) (x :num)))))
       ((((==>) :bool->bool->bool)
         (((ALLN :(num->bool)->num->bool)
           ((isaprove :(form->bool)->num->bool) (A :form->bool)))
          (x :num)))
        (((?) :(form->bool)->bool)
         (\(p :form).
          ((((/\) :bool->bool->bool)
            ((((=) :num->num->bool) ((gform :form->num) (p :form)))
             (a :num)))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (p :form))))))))) [3]
    proof
      let a be num;
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool) (y :num))
         (((NPAIR :num->num->num) (a :num)) (x :num))))
       ((((==>) :bool->bool->bool) ((AXIOM :num->bool) (a :num)))
        ((((==>) :bool->bool->bool)
          (((ALLN :(num->bool)->num->bool)
            ((isaprove :(form->bool)->num->bool) (A :form->bool)))
           (x :num)))
         (((?) :(form->bool)->bool)
          (\(p :form).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (p :form)))
              (a :num)))
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (p :form)))))))) [4]
      proof
        assume (y:num) = (NPAIR:num->num->num) (a:num) (x:num) [5];
        assume (AXIOM:num->bool) (a:num) [6];
        ((((==>) :bool->bool->bool)
          (((ALLN :(num->bool)->num->bool)
            ((isaprove :(form->bool)->num->bool) (A :form->bool)))
           (x :num)))
         (((?) :(form->bool)->bool)
          (\(p :form).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (p :form)))
              (a :num)))
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (p :form)))))) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [AXIOM_THM_STRONG; proves_RULES]),6,5;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,5,7;
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool) (y :num))
         (((NPAIR :num->num->num) (a :num)) (x :num))))
       ((((==>) :bool->bool->bool)
         ((((IN) :num->(num->bool)->bool) (a :num))
          (((IMAGE :(form->num)->(form->bool)->num->bool)
            (gform :form->num)) (A :form->bool))))
        ((((==>) :bool->bool->bool)
          (((ALLN :(num->bool)->num->bool)
            ((isaprove :(form->bool)->num->bool) (A :form->bool)))
           (x :num)))
         (((?) :(form->bool)->bool)
          (\(p :form).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (p :form)))
              (a :num)))
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (p :form)))))))) [8]
      proof
        assume (y:num) = (NPAIR:num->num->num) (a:num) (x:num) [9];
        assume (a:num) IN
               (IMAGE:(form->num)->(form->bool)->num->bool)
               (gform:form->num)
               (A:form->bool) [10];
        ((((==>) :bool->bool->bool)
          (((ALLN :(num->bool)->num->bool)
            ((isaprove :(form->bool)->num->bool) (A :form->bool)))
           (x :num)))
         (((?) :(form->bool)->bool)
          (\(p :form).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (p :form)))
              (a :num)))
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (p :form)))))) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [IN_IMAGE; GFORM_INJ; proves_RULES; gform]),10,9;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),10,9,11;
    qed by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),4,8;
    (((!) :(num->bool)->bool)
     (\(p :num).
      (((!) :(num->bool)->bool)
       (\(l :num).
        (((!) :(num->bool)->bool)
         (\(q :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((=) :num->num->bool) (x :num))
               (((NPAIR :num->num->num)
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (p :num)) (q :num))))
                (((NPAIR :num->num->num) (p :num)) (l :num)))))
             ((((=) :num->num->bool) (y :num))
              (((NPAIR :num->num->num) (q :num)) (l :num)))))
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p' :form)))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((NPAIR :num->num->num) (p :num)) (q :num)))))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p' :form))))))
              ((((/\) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p' :form))) (p :num)))
                   ((((|--) :(form->bool)->form->bool) (A :form->bool))
                    (p' :form))))))
               (((ALLN :(num->bool)->num->bool)
                 ((isaprove :(form->bool)->num->bool) (A :form->bool)))
                (l :num)))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                 (q :num)))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p :form))))))))))))) [12]
    proof
      let p l q be num;
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool) (y :num))
         (((NPAIR :num->num->num) (q :num)) (l :num))))
       ((((==>) :bool->bool->bool)
         ((((=) :num->num->bool) (x :num))
          (((NPAIR :num->num->num)
            (((NPAIR :num->num->num)
              ((NUMERAL :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (((NPAIR :num->num->num) (p :num)) (q :num))))
           (((NPAIR :num->num->num) (p :num)) (l :num)))))
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((?) :(form->bool)->bool)
             (\(p' :form).
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) (p' :form)))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (p :num)) (q :num)))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p' :form))))))
           ((((/\) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p' :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p' :form))) (p :num)))
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (p' :form))))))
            (((ALLN :(num->bool)->num->bool)
              ((isaprove :(form->bool)->num->bool) (A :form->bool)))
             (l :num)))))
         (((?) :(form->bool)->bool)
          (\(p :form).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (p :form)))
              (q :num)))
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (p :form)))))))) [13]
      proof
        assume (y:num) = (NPAIR:num->num->num) (q:num) (l:num) [14];
        assume (x:num) =
               (NPAIR:num->num->num)
               ((NPAIR:num->num->num) 7
               ((NPAIR:num->num->num) (p:num) (q:num)))
               ((NPAIR:num->num->num) (p:num) (l:num)) [15];
        (((!) :(form->bool)->bool)
         (\(P :form).
          (((!) :(form->bool)->bool)
           (\(Q :form).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (P :form)))
                       (((NPAIR :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((NPAIR :num->num->num) (p :num)) (q :num)))))
                     ((((|--) :(form->bool)->form->bool)
                       (A :form->bool)) (P :form))))
                   (((?) :(form->bool)->bool)
                    (\(p' :form).
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p' :form))) (p :num)))
                        ((((|--) :(form->bool)->form->bool)
                          (A :form->bool)) (p' :form))))
                      (((ALLN :(num->bool)->num->bool)
                        ((isaprove :(form->bool)->num->bool)
                         (A :form->bool))) (l :num)))))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (q :num)))
                    ((((|--) :(form->bool)->form->bool)
                      (A :form->bool)) (p :form)))))))
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (Q :form)))
                      (((NPAIR :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       (((NPAIR :num->num->num) (p :num)) (q :num)))))
                    ((((|--) :(form->bool)->form->bool)
                      (A :form->bool)) (Q :form))))
                  (((?) :(form->bool)->bool)
                   (\(p' :form).
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p' :form))) (p :num)))
                       ((((|--) :(form->bool)->form->bool)
                         (A :form->bool)) (p' :form))))
                     (((ALLN :(num->bool)->num->bool)
                       ((isaprove :(form->bool)->num->bool)
                        (A :form->bool))) (l :num)))))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p :form))) (q :num)))
                   ((((|--) :(form->bool)->form->bool) (A :form->bool))
                    (p :form))))))))
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (P :form))) (p :num)))
                    ((((=) :num->num->bool)
                      ((gform :form->num) (Q :form))) (q :num))))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   ((((-->) :form->form->form) (P :form)) (Q :form)))))
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p' :form))) (p :num)))
                     ((((|--) :(form->bool)->form->bool)
                       (A :form->bool)) (p' :form))))
                   (((ALLN :(num->bool)->num->bool)
                     ((isaprove :(form->bool)->num->bool)
                      (A :form->bool))) (l :num)))))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) (p :form))) (q :num)))
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  (p :form))))))))))) [16]
        proof
          let P Q be form;
          ((((==>) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form) (P :form)) (Q :form))))
           ((((==>) :bool->bool->bool)
             ((((=) :num->num->bool) (q :num))
              ((gform :form->num) (Q :form))))
            ((((==>) :bool->bool->bool)
              ((((=) :num->num->bool) (p :num))
               ((gform :form->num) (P :form))))
             ((((==>) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p' :form))) (p :num)))
                    ((((|--) :(form->bool)->form->bool)
                      (A :form->bool)) (p' :form))))
                  (((ALLN :(num->bool)->num->bool)
                    ((isaprove :(form->bool)->num->bool)
                     (A :form->bool))) (l :num))))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) (p :form))) (q :num)))
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  (p :form))))))))) [17]
          proof
            assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
                    ((((-->) :form->form->form) (P :form)) (Q :form))) [18];
            assume (q:num) = (gform:form->num) (Q:form) [19];
            assume (p:num) = (gform:form->num) (P:form) [20];
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (P :form)))
               (((ALLN :(num->bool)->num->bool)
                 ((isaprove :(form->bool)->num->bool) (A :form->bool)))
                (l :num))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              (Q :form))) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [proves_RULES]),15,14,20,19,18;
            ((((==>) :bool->bool->bool)
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool) (p :form)) (P :form)))
                   ((((|--) :(form->bool)->form->bool) (A :form->bool))
                    (p :form))))
                 (((ALLN :(num->bool)->num->bool)
                   ((isaprove :(form->bool)->num->bool)
                    (A :form->bool))) (l :num))))))
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool) (p :form)) (Q :form)))
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (p :form)))))) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; UNWIND_THM2]),15,14,20,19,18,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GFORM_INJ]),15,14,20,19,18,22;
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) (P :form))) (p :num)))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (Q :form))) (q :num))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((((-->) :form->form->form) (P :form)) (Q :form)))))
             (((?) :(form->bool)->bool)
              (\(p' :form).
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p' :form))) (p :num)))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p' :form))))
                (((ALLN :(num->bool)->num->bool)
                  ((isaprove :(form->bool)->num->bool) (A :form->bool)))
                 (l :num)))))))
           (((?) :(form->bool)->bool)
            (\(p :form).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                (q :num)))
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               (p :form)))))) [23]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) STRIP_ASSUME_TAC GSYM) MP_TAC)),15,14,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (K ALL_TAC)),15,14,23;
        (((!) :(form->bool)->bool)
         (\(a0 :form).
          (((!) :(form->bool)->bool)
           (\(a1 :form).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (a0 :form)))
                       (((NPAIR :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((NPAIR :num->num->num) (p :num)) (q :num)))))
                     ((((|--) :(form->bool)->form->bool)
                       (A :form->bool)) (a0 :form))))
                   (((?) :(form->bool)->bool)
                    (\(p' :form).
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p' :form))) (p :num)))
                        ((((|--) :(form->bool)->form->bool)
                          (A :form->bool)) (p' :form))))
                      (((ALLN :(num->bool)->num->bool)
                        ((isaprove :(form->bool)->num->bool)
                         (A :form->bool))) (l :num)))))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (q :num)))
                    ((((|--) :(form->bool)->form->bool)
                      (A :form->bool)) (p :form)))))))
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (a1 :form)))
                      (((NPAIR :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       (((NPAIR :num->num->num) (p :num)) (q :num)))))
                    ((((|--) :(form->bool)->form->bool)
                      (A :form->bool)) (a1 :form))))
                  (((?) :(form->bool)->bool)
                   (\(p' :form).
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p' :form))) (p :num)))
                       ((((|--) :(form->bool)->form->bool)
                         (A :form->bool)) (p' :form))))
                     (((ALLN :(num->bool)->num->bool)
                       ((isaprove :(form->bool)->num->bool)
                        (A :form->bool))) (l :num)))))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p :form))) (q :num)))
                   ((((|--) :(form->bool)->form->bool) (A :form->bool))
                    (p :form))))))))
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (a0 :form))) (p :num)))
                    ((((=) :num->num->bool)
                      ((gform :form->num) (a1 :form))) (q :num))))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   ((((-->) :form->form->form) (a0 :form)) (a1 :form)))))
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p' :form))) (p :num)))
                     ((((|--) :(form->bool)->form->bool)
                       (A :form->bool)) (p' :form))))
                   (((ALLN :(num->bool)->num->bool)
                     ((isaprove :(form->bool)->num->bool)
                      (A :form->bool))) (l :num)))))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) (p :form))) (q :num)))
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  (p :form))))))))))) [24]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "P:form"; parse_term "Q:form"]),15,14,16;
        ((((/\) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) (False :form)))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (p :num)) (q :num)))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (False :form))))
             (((?) :(form->bool)->bool)
              (\(p' :form).
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p' :form))) (p :num)))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p' :form))))
                (((ALLN :(num->bool)->num->bool)
                  ((isaprove :(form->bool)->num->bool) (A :form->bool)))
                 (l :num)))))))
           (((?) :(form->bool)->bool)
            (\(p :form).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                (q :num)))
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               (p :form)))))))
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num) (True :form)))
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((NPAIR :num->num->num) (p :num)) (q :num)))))
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (True :form))))
              (((?) :(form->bool)->bool)
               (\(p' :form).
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p' :form))) (p :num)))
                   ((((|--) :(form->bool)->form->bool) (A :form->bool))
                    (p' :form))))
                 (((ALLN :(num->bool)->num->bool)
                   ((isaprove :(form->bool)->num->bool)
                    (A :form->bool))) (l :num)))))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                 (q :num)))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p :form)))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0 :term).
              (((!) :(term->bool)->bool)
               (\(a1 :term).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         ((((===) :term->term->form) (a0 :term))
                          (a1 :term))))
                       (((NPAIR :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((NPAIR :num->num->num) (p :num)) (q :num)))))
                     ((((|--) :(form->bool)->form->bool)
                       (A :form->bool))
                      ((((===) :term->term->form) (a0 :term))
                       (a1 :term)))))
                   (((?) :(form->bool)->bool)
                    (\(p' :form).
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p' :form))) (p :num)))
                        ((((|--) :(form->bool)->form->bool)
                          (A :form->bool)) (p' :form))))
                      (((ALLN :(num->bool)->num->bool)
                        ((isaprove :(form->bool)->num->bool)
                         (A :form->bool))) (l :num)))))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (q :num)))
                    ((((|--) :(form->bool)->form->bool)
                      (A :form->bool)) (p :form)))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(term->bool)->bool)
              (\(a0 :term).
               (((!) :(term->bool)->bool)
                (\(a1 :term).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((<<) :term->term->form) (a0 :term))
                           (a1 :term))))
                        (((NPAIR :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         (((NPAIR :num->num->num) (p :num)) (q :num)))))
                      ((((|--) :(form->bool)->form->bool)
                        (A :form->bool))
                       ((((<<) :term->term->form) (a0 :term))
                        (a1 :term)))))
                    (((?) :(form->bool)->bool)
                     (\(p' :form).
                      ((((/\) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num) (p' :form))) (p :num)))
                         ((((|--) :(form->bool)->form->bool)
                           (A :form->bool)) (p' :form))))
                       (((ALLN :(num->bool)->num->bool)
                         ((isaprove :(form->bool)->num->bool)
                          (A :form->bool))) (l :num)))))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (q :num)))
                     ((((|--) :(form->bool)->form->bool)
                       (A :form->bool)) (p :form)))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(term->bool)->bool)
               (\(a0 :term).
                (((!) :(term->bool)->bool)
                 (\(a1 :term).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<<=) :term->term->form) (a0 :term))
                            (a1 :term))))
                         (((NPAIR :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (((NPAIR :num->num->num) (p :num)) (q :num)))))
                       ((((|--) :(form->bool)->form->bool)
                         (A :form->bool))
                        ((((<<=) :term->term->form) (a0 :term))
                         (a1 :term)))))
                     (((?) :(form->bool)->bool)
                      (\(p' :form).
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num) (p' :form))) (p :num)))
                          ((((|--) :(form->bool)->form->bool)
                            (A :form->bool)) (p' :form))))
                        (((ALLN :(num->bool)->num->bool)
                          ((isaprove :(form->bool)->num->bool)
                           (A :form->bool))) (l :num)))))))
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p :form))) (q :num)))
                      ((((|--) :(form->bool)->form->bool)
                        (A :form->bool)) (p :form)))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a :form).
                 ((((==>) :bool->bool->bool)
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (a :form)))
                          (((NPAIR :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (((NPAIR :num->num->num) (p :num)) (q :num)))))
                        ((((|--) :(form->bool)->form->bool)
                          (A :form->bool)) (a :form))))
                      (((?) :(form->bool)->bool)
                       (\(p' :form).
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((=) :num->num->bool)
                              ((gform :form->num) (p' :form)))
                             (p :num)))
                           ((((|--) :(form->bool)->form->bool)
                             (A :form->bool)) (p' :form))))
                         (((ALLN :(num->bool)->num->bool)
                           ((isaprove :(form->bool)->num->bool)
                            (A :form->bool))) (l :num)))))))
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p :form))) (q :num)))
                       ((((|--) :(form->bool)->form->bool)
                         (A :form->bool)) (p :form)))))))
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((Not :form->form) (a :form))))
                         (((NPAIR :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (((NPAIR :num->num->num) (p :num)) (q :num)))))
                       ((((|--) :(form->bool)->form->bool)
                         (A :form->bool))
                        ((Not :form->form) (a :form)))))
                     (((?) :(form->bool)->bool)
                      (\(p' :form).
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num) (p' :form))) (p :num)))
                          ((((|--) :(form->bool)->form->bool)
                            (A :form->bool)) (p' :form))))
                        (((ALLN :(num->bool)->num->bool)
                          ((isaprove :(form->bool)->num->bool)
                           (A :form->bool))) (l :num)))))))
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p :form))) (q :num)))
                      ((((|--) :(form->bool)->form->bool)
                        (A :form->bool)) (p :form))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0 :form).
                  (((!) :(form->bool)->bool)
                   (\(a1 :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((gform :form->num) (a0 :form)))
                               (((NPAIR :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (((NPAIR :num->num->num) (p :num))
                                 (q :num)))))
                             ((((|--) :(form->bool)->form->bool)
                               (A :form->bool)) (a0 :form))))
                           (((?) :(form->bool)->bool)
                            (\(p' :form).
                             ((((/\) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((=) :num->num->bool)
                                   ((gform :form->num) (p' :form)))
                                  (p :num)))
                                ((((|--) :(form->bool)->form->bool)
                                  (A :form->bool)) (p' :form))))
                              (((ALLN :(num->bool)->num->bool)
                                ((isaprove :(form->bool)->num->bool)
                                 (A :form->bool))) (l :num)))))))
                         (((?) :(form->bool)->bool)
                          (\(p :form).
                           ((((/\) :bool->bool->bool)
                             ((((=) :num->num->bool)
                               ((gform :form->num) (p :form)))
                              (q :num)))
                            ((((|--) :(form->bool)->form->bool)
                              (A :form->bool)) (p :form)))))))
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((=) :num->num->bool)
                               ((gform :form->num) (a1 :form)))
                              (((NPAIR :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               (((NPAIR :num->num->num) (p :num))
                                (q :num)))))
                            ((((|--) :(form->bool)->form->bool)
                              (A :form->bool)) (a1 :form))))
                          (((?) :(form->bool)->bool)
                           (\(p' :form).
                            ((((/\) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool)
                                  ((gform :form->num) (p' :form)))
                                 (p :num)))
                               ((((|--) :(form->bool)->form->bool)
                                 (A :form->bool)) (p' :form))))
                             (((ALLN :(num->bool)->num->bool)
                               ((isaprove :(form->bool)->num->bool)
                                (A :form->bool))) (l :num)))))))
                        (((?) :(form->bool)->bool)
                         (\(p :form).
                          ((((/\) :bool->bool->bool)
                            ((((=) :num->num->bool)
                              ((gform :form->num) (p :form))) (q :num)))
                           ((((|--) :(form->bool)->form->bool)
                             (A :form->bool)) (p :form))))))))
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num)
                              ((((&&) :form->form->form) (a0 :form))
                               (a1 :form))))
                            (((NPAIR :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             (((NPAIR :num->num->num) (p :num))
                              (q :num)))))
                          ((((|--) :(form->bool)->form->bool)
                            (A :form->bool))
                           ((((&&) :form->form->form) (a0 :form))
                            (a1 :form)))))
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          ((((/\) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((gform :form->num) (p' :form)))
                               (p :num)))
                             ((((|--) :(form->bool)->form->bool)
                               (A :form->bool)) (p' :form))))
                           (((ALLN :(num->bool)->num->bool)
                             ((isaprove :(form->bool)->num->bool)
                              (A :form->bool))) (l :num)))))))
                      (((?) :(form->bool)->bool)
                       (\(p :form).
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num) (p :form))) (q :num)))
                         ((((|--) :(form->bool)->form->bool)
                           (A :form->bool)) (p :form))))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0 :form).
                   (((!) :(form->bool)->bool)
                    (\(a1 :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gform :form->num) (a0 :form)))
                                (((NPAIR :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (((NPAIR :num->num->num) (p :num))
                                  (q :num)))))
                              ((((|--) :(form->bool)->form->bool)
                                (A :form->bool)) (a0 :form))))
                            (((?) :(form->bool)->bool)
                             (\(p' :form).
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((((=) :num->num->bool)
                                    ((gform :form->num) (p' :form)))
                                   (p :num)))
                                 ((((|--) :(form->bool)->form->bool)
                                   (A :form->bool)) (p' :form))))
                               (((ALLN :(num->bool)->num->bool)
                                 ((isaprove :(form->bool)->num->bool)
                                  (A :form->bool))) (l :num)))))))
                          (((?) :(form->bool)->bool)
                           (\(p :form).
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((gform :form->num) (p :form)))
                               (q :num)))
                             ((((|--) :(form->bool)->form->bool)
                               (A :form->bool)) (p :form)))))))
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((gform :form->num) (a1 :form)))
                               (((NPAIR :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (((NPAIR :num->num->num) (p :num))
                                 (q :num)))))
                             ((((|--) :(form->bool)->form->bool)
                               (A :form->bool)) (a1 :form))))
                           (((?) :(form->bool)->bool)
                            (\(p' :form).
                             ((((/\) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((=) :num->num->bool)
                                   ((gform :form->num) (p' :form)))
                                  (p :num)))
                                ((((|--) :(form->bool)->form->bool)
                                  (A :form->bool)) (p' :form))))
                              (((ALLN :(num->bool)->num->bool)
                                ((isaprove :(form->bool)->num->bool)
                                 (A :form->bool))) (l :num)))))))
                         (((?) :(form->bool)->bool)
                          (\(p :form).
                           ((((/\) :bool->bool->bool)
                             ((((=) :num->num->bool)
                               ((gform :form->num) (p :form)))
                              (q :num)))
                            ((((|--) :(form->bool)->form->bool)
                              (A :form->bool)) (p :form))))))))
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((=) :num->num->bool)
                              ((gform :form->num)
                               ((((||) :form->form->form) (a0 :form))
                                (a1 :form))))
                             (((NPAIR :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              (((NPAIR :num->num->num) (p :num))
                               (q :num)))))
                           ((((|--) :(form->bool)->form->bool)
                             (A :form->bool))
                            ((((||) :form->form->form) (a0 :form))
                             (a1 :form)))))
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           ((((/\) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gform :form->num) (p' :form)))
                                (p :num)))
                              ((((|--) :(form->bool)->form->bool)
                                (A :form->bool)) (p' :form))))
                            (((ALLN :(num->bool)->num->bool)
                              ((isaprove :(form->bool)->num->bool)
                               (A :form->bool))) (l :num)))))))
                       (((?) :(form->bool)->bool)
                        (\(p :form).
                         ((((/\) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num) (p :form))) (q :num)))
                          ((((|--) :(form->bool)->form->bool)
                            (A :form->bool)) (p :form))))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(form->bool)->bool)
                   (\(a0 :form).
                    (((!) :(form->bool)->bool)
                     (\(a1 :form).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool)
                                  ((gform :form->num) (a0 :form)))
                                 (((NPAIR :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (((NPAIR :num->num->num) (p :num))
                                   (q :num)))))
                               ((((|--) :(form->bool)->form->bool)
                                 (A :form->bool)) (a0 :form))))
                             (((?) :(form->bool)->bool)
                              (\(p' :form).
                               ((((/\) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((((=) :num->num->bool)
                                     ((gform :form->num) (p' :form)))
                                    (p :num)))
                                  ((((|--) :(form->bool)->form->bool)
                                    (A :form->bool)) (p' :form))))
                                (((ALLN :(num->bool)->num->bool)
                                  ((isaprove :(form->bool)->num->bool)
                                   (A :form->bool))) (l :num)))))))
                           (((?) :(form->bool)->bool)
                            (\(p :form).
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gform :form->num) (p :form)))
                                (q :num)))
                              ((((|--) :(form->bool)->form->bool)
                                (A :form->bool)) (p :form)))))))
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gform :form->num) (a1 :form)))
                                (((NPAIR :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (((NPAIR :num->num->num) (p :num))
                                  (q :num)))))
                              ((((|--) :(form->bool)->form->bool)
                                (A :form->bool)) (a1 :form))))
                            (((?) :(form->bool)->bool)
                             (\(p' :form).
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((((=) :num->num->bool)
                                    ((gform :form->num) (p' :form)))
                                   (p :num)))
                                 ((((|--) :(form->bool)->form->bool)
                                   (A :form->bool)) (p' :form))))
                               (((ALLN :(num->bool)->num->bool)
                                 ((isaprove :(form->bool)->num->bool)
                                  (A :form->bool))) (l :num)))))))
                          (((?) :(form->bool)->bool)
                           (\(p :form).
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((gform :form->num) (p :form)))
                               (q :num)))
                             ((((|--) :(form->bool)->form->bool)
                               (A :form->bool)) (p :form))))))))
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((=) :num->num->bool)
                               ((gform :form->num)
                                ((((-->) :form->form->form) (a0 :form))
                                 (a1 :form))))
                              (((NPAIR :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               (((NPAIR :num->num->num) (p :num))
                                (q :num)))))
                            ((((|--) :(form->bool)->form->bool)
                              (A :form->bool))
                             ((((-->) :form->form->form) (a0 :form))
                              (a1 :form)))))
                          (((?) :(form->bool)->bool)
                           (\(p' :form).
                            ((((/\) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool)
                                  ((gform :form->num) (p' :form)))
                                 (p :num)))
                               ((((|--) :(form->bool)->form->bool)
                                 (A :form->bool)) (p' :form))))
                             (((ALLN :(num->bool)->num->bool)
                               ((isaprove :(form->bool)->num->bool)
                                (A :form->bool))) (l :num)))))))
                        (((?) :(form->bool)->bool)
                         (\(p :form).
                          ((((/\) :bool->bool->bool)
                            ((((=) :num->num->bool)
                              ((gform :form->num) (p :form))) (q :num)))
                           ((((|--) :(form->bool)->form->bool)
                             (A :form->bool)) (p :form))))))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :(form->bool)->bool)
                    (\(a0 :form).
                     (((!) :(form->bool)->bool)
                      (\(a1 :form).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((==>) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((=) :num->num->bool)
                                   ((gform :form->num) (a0 :form)))
                                  (((NPAIR :num->num->num)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT1 :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (((NPAIR :num->num->num) (p :num))
                                    (q :num)))))
                                ((((|--) :(form->bool)->form->bool)
                                  (A :form->bool)) (a0 :form))))
                              (((?) :(form->bool)->bool)
                               (\(p' :form).
                                ((((/\) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((((=) :num->num->bool)
                                      ((gform :form->num) (p' :form)))
                                     (p :num)))
                                   ((((|--) :(form->bool)->form->bool)
                                     (A :form->bool)) (p' :form))))
                                 (((ALLN :(num->bool)->num->bool)
                                   ((isaprove :(form->bool)->num->bool)
                                    (A :form->bool))) (l :num)))))))
                            (((?) :(form->bool)->bool)
                             (\(p :form).
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool)
                                  ((gform :form->num) (p :form)))
                                 (q :num)))
                               ((((|--) :(form->bool)->form->bool)
                                 (A :form->bool)) (p :form)))))))
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool)
                                  ((gform :form->num) (a1 :form)))
                                 (((NPAIR :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (((NPAIR :num->num->num) (p :num))
                                   (q :num)))))
                               ((((|--) :(form->bool)->form->bool)
                                 (A :form->bool)) (a1 :form))))
                             (((?) :(form->bool)->bool)
                              (\(p' :form).
                               ((((/\) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((((=) :num->num->bool)
                                     ((gform :form->num) (p' :form)))
                                    (p :num)))
                                  ((((|--) :(form->bool)->form->bool)
                                    (A :form->bool)) (p' :form))))
                                (((ALLN :(num->bool)->num->bool)
                                  ((isaprove :(form->bool)->num->bool)
                                   (A :form->bool))) (l :num)))))))
                           (((?) :(form->bool)->bool)
                            (\(p :form).
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gform :form->num) (p :form)))
                                (q :num)))
                              ((((|--) :(form->bool)->form->bool)
                                (A :form->bool)) (p :form))))))))
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((gform :form->num)
                                 ((((<->) :form->form->form)
                                   (a0 :form)) (a1 :form))))
                               (((NPAIR :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (((NPAIR :num->num->num) (p :num))
                                 (q :num)))))
                             ((((|--) :(form->bool)->form->bool)
                               (A :form->bool))
                              ((((<->) :form->form->form) (a0 :form))
                               (a1 :form)))))
                           (((?) :(form->bool)->bool)
                            (\(p' :form).
                             ((((/\) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((=) :num->num->bool)
                                   ((gform :form->num) (p' :form)))
                                  (p :num)))
                                ((((|--) :(form->bool)->form->bool)
                                  (A :form->bool)) (p' :form))))
                              (((ALLN :(num->bool)->num->bool)
                                ((isaprove :(form->bool)->num->bool)
                                 (A :form->bool))) (l :num)))))))
                         (((?) :(form->bool)->bool)
                          (\(p :form).
                           ((((/\) :bool->bool->bool)
                             ((((=) :num->num->bool)
                               ((gform :form->num) (p :form)))
                              (q :num)))
                            ((((|--) :(form->bool)->form->bool)
                              (A :form->bool)) (p :form))))))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(a0 :num).
                      (((!) :(form->bool)->bool)
                       (\(a1 :form).
                        ((((==>) :bool->bool->bool)
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool)
                                  ((gform :form->num) (a1 :form)))
                                 (((NPAIR :num->num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (((NPAIR :num->num->num) (p :num))
                                   (q :num)))))
                               ((((|--) :(form->bool)->form->bool)
                                 (A :form->bool)) (a1 :form))))
                             (((?) :(form->bool)->bool)
                              (\(p' :form).
                               ((((/\) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((((=) :num->num->bool)
                                     ((gform :form->num) (p' :form)))
                                    (p :num)))
                                  ((((|--) :(form->bool)->form->bool)
                                    (A :form->bool)) (p' :form))))
                                (((ALLN :(num->bool)->num->bool)
                                  ((isaprove :(form->bool)->num->bool)
                                   (A :form->bool))) (l :num)))))))
                           (((?) :(form->bool)->bool)
                            (\(p :form).
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gform :form->num) (p :form)))
                                (q :num)))
                              ((((|--) :(form->bool)->form->bool)
                                (A :form->bool)) (p :form)))))))
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gform :form->num)
                                  (((!! :num->form->form) (a0 :num))
                                   (a1 :form))))
                                (((NPAIR :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (((NPAIR :num->num->num) (p :num))
                                  (q :num)))))
                              ((((|--) :(form->bool)->form->bool)
                                (A :form->bool))
                               (((!! :num->form->form) (a0 :num))
                                (a1 :form)))))
                            (((?) :(form->bool)->bool)
                             (\(p' :form).
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((((=) :num->num->bool)
                                    ((gform :form->num) (p' :form)))
                                   (p :num)))
                                 ((((|--) :(form->bool)->form->bool)
                                   (A :form->bool)) (p' :form))))
                               (((ALLN :(num->bool)->num->bool)
                                 ((isaprove :(form->bool)->num->bool)
                                  (A :form->bool))) (l :num)))))))
                          (((?) :(form->bool)->bool)
                           (\(p :form).
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((gform :form->num) (p :form)))
                               (q :num)))
                             ((((|--) :(form->bool)->form->bool)
                               (A :form->bool)) (p :form))))))))))))
                   (((!) :(num->bool)->bool)
                    (\(a0 :num).
                     (((!) :(form->bool)->bool)
                      (\(a1 :form).
                       ((((==>) :bool->bool->bool)
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((((=) :num->num->bool)
                                 ((gform :form->num) (a1 :form)))
                                (((NPAIR :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (((NPAIR :num->num->num) (p :num))
                                  (q :num)))))
                              ((((|--) :(form->bool)->form->bool)
                                (A :form->bool)) (a1 :form))))
                            (((?) :(form->bool)->bool)
                             (\(p' :form).
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((((=) :num->num->bool)
                                    ((gform :form->num) (p' :form)))
                                   (p :num)))
                                 ((((|--) :(form->bool)->form->bool)
                                   (A :form->bool)) (p' :form))))
                               (((ALLN :(num->bool)->num->bool)
                                 ((isaprove :(form->bool)->num->bool)
                                  (A :form->bool))) (l :num)))))))
                          (((?) :(form->bool)->bool)
                           (\(p :form).
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((gform :form->num) (p :form)))
                               (q :num)))
                             ((((|--) :(form->bool)->form->bool)
                               (A :form->bool)) (p :form)))))))
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((gform :form->num)
                                 (((?? :num->form->form) (a0 :num))
                                  (a1 :form))))
                               (((NPAIR :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (((NPAIR :num->num->num) (p :num))
                                 (q :num)))))
                             ((((|--) :(form->bool)->form->bool)
                               (A :form->bool))
                              (((?? :num->form->form) (a0 :num))
                               (a1 :form)))))
                           (((?) :(form->bool)->bool)
                            (\(p' :form).
                             ((((/\) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((=) :num->num->bool)
                                   ((gform :form->num) (p' :form)))
                                  (p :num)))
                                ((((|--) :(form->bool)->form->bool)
                                  (A :form->bool)) (p' :form))))
                              (((ALLN :(num->bool)->num->bool)
                                ((isaprove :(form->bool)->num->bool)
                                 (A :form->bool))) (l :num)))))))
                         (((?) :(form->bool)->bool)
                          (\(p :form).
                           ((((/\) :bool->bool->bool)
                             ((((=) :num->num->bool)
                               ((gform :form->num) (p :form)))
                              (q :num)))
                            ((((|--) :(form->bool)->form->bool)
                              (A :form->bool)) (p :form)))))))))))))))))))))) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [gform; NPAIR_INJ; ARITH_EQ]),15,14,24;
        (((!) :(form->bool)->bool)
         (\(p' :form).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) (p' :form)))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (p :num)) (q :num)))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p' :form))))
             (((?) :(form->bool)->bool)
              (\(p' :form).
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p' :form))) (p :num)))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p' :form))))
                (((ALLN :(num->bool)->num->bool)
                  ((isaprove :(form->bool)->num->bool) (A :form->bool)))
                 (l :num)))))))
           (((?) :(form->bool)->bool)
            (\(p :form).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                (q :num)))
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               (p :form)))))))) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC form_INDUCT),15,14,25;
        ((((==>) :bool->bool->bool)
          (((?) :(form->bool)->bool)
           (\(p' :form).
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) (p' :form)))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (p :num)) (q :num)))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p' :form))))
             (((?) :(form->bool)->bool)
              (\(p' :form).
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p' :form))) (p :num)))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p' :form))))
                (((ALLN :(num->bool)->num->bool)
                  ((isaprove :(form->bool)->num->bool) (A :form->bool)))
                 (l :num)))))))))
         (((?) :(form->bool)->bool)
          (\(p :form).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (p :form)))
              (q :num)))
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (p :form)))))) [27]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),15,14,26;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((?) :(form->bool)->bool)
             (\(p' :form).
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) (p' :form)))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (p :num)) (q :num)))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p' :form))))))
           ((((/\) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p' :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p' :form))) (p :num)))
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (p' :form))))))
            (((ALLN :(num->bool)->num->bool)
              ((isaprove :(form->bool)->num->bool) (A :form->bool)))
             (l :num)))))
         (((?) :(form->bool)->bool)
          (\(p :form).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (p :form)))
              (q :num)))
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (p :form)))))) [28]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),15,14,27;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),15,14,28;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),13;
    (((!) :(num->bool)->bool)
     (\(p :num).
      (((!) :(num->bool)->bool)
       (\(q :num).
        (((!) :(num->bool)->bool)
         (\(l :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((=) :num->num->bool) (x :num))
               (((NPAIR :num->num->num)
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (p :num)) (q :num))))
                (((NPAIR :num->num->num) (p :num)) (l :num)))))
             ((((=) :num->num->bool) (y :num))
              (((NPAIR :num->num->num) (q :num)) (l :num)))))
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p' :form)))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((NPAIR :num->num->num) (p :num)) (q :num)))))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p' :form))))))
              ((((/\) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p' :form))) (p :num)))
                   ((((|--) :(form->bool)->form->bool) (A :form->bool))
                    (p' :form))))))
               (((ALLN :(num->bool)->num->bool)
                 ((isaprove :(form->bool)->num->bool) (A :form->bool)))
                (l :num)))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                 (q :num)))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p :form))))))))))))) [29]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),12;
    (((!) :(num->bool)->bool)
     (\(l :num).
      (((!) :(num->bool)->bool)
       (\(u :num).
        (((!) :(num->bool)->bool)
         (\(p :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((=) :num->num->bool) (x :num))
               (((NPAIR :num->num->num) (p :num)) (l :num))))
             ((((=) :num->num->bool) (y :num))
              (((NPAIR :num->num->num)
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((NPAIR :num->num->num) (u :num)) (p :num))))
               (l :num)))))
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p' :form))) (p :num)))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p' :form))))))
              (((ALLN :(num->bool)->num->bool)
                ((isaprove :(form->bool)->num->bool) (A :form->bool)))
               (l :num))))
            (((?) :(form->bool)->bool)
             (\(p' :form).
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) (p' :form)))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((NPAIR :num->num->num) (u :num)) (p :num)))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p' :form))))))))))))) [30]
    proof
      let l u p be num;
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool) (y :num))
         (((NPAIR :num->num->num)
           (((NPAIR :num->num->num)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
            (((NPAIR :num->num->num) (u :num)) (p :num)))) (l :num))))
       ((((==>) :bool->bool->bool)
         ((((=) :num->num->bool) (x :num))
          (((NPAIR :num->num->num) (p :num)) (l :num))))
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((?) :(form->bool)->bool)
             (\(p' :form).
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) (p' :form))) (p :num)))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p' :form))))))
           (((ALLN :(num->bool)->num->bool)
             ((isaprove :(form->bool)->num->bool) (A :form->bool)))
            (l :num))))
         (((?) :(form->bool)->bool)
          (\(p' :form).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (p' :form)))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((NPAIR :num->num->num) (u :num)) (p :num)))))
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (p' :form)))))))) [31]
      proof
        assume (y:num) =
               (NPAIR:num->num->num)
               ((NPAIR:num->num->num) 9
               ((NPAIR:num->num->num) (u:num) (p:num)))
               (l:num) [32];
        assume (x:num) = (NPAIR:num->num->num) (p:num) (l:num) [33];
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((?) :(form->bool)->bool)
             (\(p' :form).
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) (p' :form))) (p :num)))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p' :form))))))
           (((ALLN :(num->bool)->num->bool)
             ((isaprove :(form->bool)->num->bool) (A :form->bool)))
            (l :num))))
         (((?) :(form->bool)->bool)
          (\(p' :form).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (p' :form)))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((NPAIR :num->num->num) (u :num)) (p :num)))))
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (p' :form)))))) [34]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [NUMBER_DENUMBER; IN_IMAGE; GFORM_INJ; proves_RULES; gform]),33,32;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),33,32,34;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),31;
    (((!) :(num->bool)->bool)
     (\(p :num).
      (((!) :(num->bool)->bool)
       (\(u :num).
        (((!) :(num->bool)->bool)
         (\(l :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((=) :num->num->bool) (x :num))
               (((NPAIR :num->num->num) (p :num)) (l :num))))
             ((((=) :num->num->bool) (y :num))
              (((NPAIR :num->num->num)
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((NPAIR :num->num->num) (u :num)) (p :num))))
               (l :num)))))
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p' :form))) (p :num)))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p' :form))))))
              (((ALLN :(num->bool)->num->bool)
                ((isaprove :(form->bool)->num->bool) (A :form->bool)))
               (l :num))))
            (((?) :(form->bool)->bool)
             (\(p' :form).
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) (p' :form)))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((NPAIR :num->num->num) (u :num)) (p :num)))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p' :form))))))))))))) [35]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),30;
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(a :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((\/) :bool->bool->bool) ((AXIOM :num->bool) (a :num)))
             ((((IN) :num->(num->bool)->bool) (a :num))
              (((IMAGE :(form->num)->(form->bool)->num->bool)
                (gform :form->num)) (A :form->bool)))))
           ((((=) :num->num->bool) (y :num))
            (((NPAIR :num->num->num) (a :num)) (x :num)))))
         ((((==>) :bool->bool->bool)
           (((ALLN :(num->bool)->num->bool)
             ((isaprove :(form->bool)->num->bool) (A :form->bool)))
            (x :num)))
          (((?) :(form->bool)->bool)
           (\(p :form).
            ((((/\) :bool->bool->bool)
              ((((=) :num->num->bool) ((gform :form->num) (p :form)))
               (a :num)))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              (p :form))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(p :num).
         (((!) :(num->bool)->bool)
          (\(q :num).
           (((!) :(num->bool)->bool)
            (\(l :num).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((=) :num->num->bool) (x :num))
                  (((NPAIR :num->num->num)
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((NPAIR :num->num->num) (p :num)) (q :num))))
                   (((NPAIR :num->num->num) (p :num)) (l :num)))))
                ((((=) :num->num->bool) (y :num))
                 (((NPAIR :num->num->num) (q :num)) (l :num)))))
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((?) :(form->bool)->bool)
                   (\(p' :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p' :form)))
                       (((NPAIR :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((NPAIR :num->num->num) (p :num)) (q :num)))))
                     ((((|--) :(form->bool)->form->bool)
                       (A :form->bool)) (p' :form))))))
                 ((((/\) :bool->bool->bool)
                   (((?) :(form->bool)->bool)
                    (\(p' :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p' :form))) (p :num)))
                      ((((|--) :(form->bool)->form->bool)
                        (A :form->bool)) (p' :form))))))
                  (((ALLN :(num->bool)->num->bool)
                    ((isaprove :(form->bool)->num->bool)
                     (A :form->bool))) (l :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p :form))) (q :num)))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p :form))))))))))))))
      (((!) :(num->bool)->bool)
       (\(p :num).
        (((!) :(num->bool)->bool)
         (\(u :num).
          (((!) :(num->bool)->bool)
           (\(l :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool) (x :num))
                 (((NPAIR :num->num->num) (p :num)) (l :num))))
               ((((=) :num->num->bool) (y :num))
                (((NPAIR :num->num->num)
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((NPAIR :num->num->num) (u :num)) (p :num))))
                 (l :num)))))
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p' :form))) (p :num)))
                    ((((|--) :(form->bool)->form->bool)
                      (A :form->bool)) (p' :form))))))
                (((ALLN :(num->bool)->num->bool)
                  ((isaprove :(form->bool)->num->bool) (A :form->bool)))
                 (l :num))))
              (((?) :(form->bool)->bool)
               (\(p' :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) (p' :form)))
                   (((NPAIR :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((NPAIR :num->num->num) (u :num)) (p :num)))))
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  (p' :form))))))))))))))) [36]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),3,29,35;
    (!(a:num).
         ((AXIOM:num->bool) (a:num) \/
          (a:num) IN
          (IMAGE:(form->num)->(form->bool)->num->bool)
          (gform:form->num)
          (A:form->bool)) /\
         (y:num) = (NPAIR:num->num->num) (a:num) (x:num)
         ==> (ALLN:(num->bool)->num->bool)
             ((isaprove:(form->bool)->num->bool) (A:form->bool))
             (x:num)
         ==> (isaprove:(form->bool)->num->bool) (A:form->bool) (a:num)) /\
    (!(p:num) (q:num) (l:num).
         (x:num) =
         (NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) (p:num) (q:num)))
         ((NPAIR:num->num->num) (p:num) (l:num)) /\
         (y:num) = (NPAIR:num->num->num) (q:num) (l:num)
         ==> (isaprove:(form->bool)->num->bool) (A:form->bool)
             ((NPAIR:num->num->num) 7
             ((NPAIR:num->num->num) (p:num) (q:num))) /\
             (isaprove:(form->bool)->num->bool) (A:form->bool) (p:num) /\
             (ALLN:(num->bool)->num->bool)
             ((isaprove:(form->bool)->num->bool) (A:form->bool))
             (l:num)
         ==> (isaprove:(form->bool)->num->bool) (A:form->bool) (q:num)) /\
    (!(p:num) (u:num) (l:num).
         (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
         (y:num) =
         (NPAIR:num->num->num)
         ((NPAIR:num->num->num) 9
         ((NPAIR:num->num->num) (u:num) (p:num)))
         (l:num)
         ==> (isaprove:(form->bool)->num->bool) (A:form->bool) (p:num) /\
             (ALLN:(num->bool)->num->bool)
             ((isaprove:(form->bool)->num->bool) (A:form->bool))
             (l:num)
         ==> (isaprove:(form->bool)->num->bool) (A:form->bool)
             ((NPAIR:num->num->num) 9
             ((NPAIR:num->num->num) (u:num) (p:num)))) [37]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [isaprove]),36;
    ((?(a:num).
          ((AXIOM:num->bool) (a:num) \/
           (a:num) IN
           (IMAGE:(form->num)->(form->bool)->num->bool)
           (gform:form->num)
           (A:form->bool)) /\
          (y:num) = (NPAIR:num->num->num) (a:num) (x:num))
     ==> (ALLN:(num->bool)->num->bool)
         ((isaprove:(form->bool)->num->bool) (A:form->bool))
         (x:num)
     ==> (ALLN:(num->bool)->num->bool)
         ((isaprove:(form->bool)->num->bool) (A:form->bool))
         (y:num)) /\
    ((?(p:num) (q:num) (l:num).
          (x:num) =
          (NPAIR:num->num->num)
          ((NPAIR:num->num->num) 7
          ((NPAIR:num->num->num) (p:num) (q:num)))
          ((NPAIR:num->num->num) (p:num) (l:num)) /\
          (y:num) = (NPAIR:num->num->num) (q:num) (l:num))
     ==> (ALLN:(num->bool)->num->bool)
         ((isaprove:(form->bool)->num->bool) (A:form->bool))
         (x:num)
     ==> (ALLN:(num->bool)->num->bool)
         ((isaprove:(form->bool)->num->bool) (A:form->bool))
         (y:num)) /\
    ((?(p:num) (u:num) (l:num).
          (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
          (y:num) =
          (NPAIR:num->num->num)
          ((NPAIR:num->num->num) 9
          ((NPAIR:num->num->num) (u:num) (p:num)))
          (l:num))
     ==> (ALLN:(num->bool)->num->bool)
         ((isaprove:(form->bool)->num->bool) (A:form->bool))
         (x:num)
     ==> (ALLN:(num->bool)->num->bool)
         ((isaprove:(form->bool)->num->bool) (A:form->bool))
         (y:num)) [38]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM; ALLN]),37;
    (?(a:num).
         ((AXIOM:num->bool) (a:num) \/
          (a:num) IN
          (IMAGE:(form->num)->(form->bool)->num->bool)
          (gform:form->num)
          (A:form->bool)) /\
         (y:num) = (NPAIR:num->num->num) (a:num) (x:num)) \/
    (?(p:num) (q:num) (l:num).
         (x:num) =
         (NPAIR:num->num->num)
         ((NPAIR:num->num->num) 7
         ((NPAIR:num->num->num) (p:num) (q:num)))
         ((NPAIR:num->num->num) (p:num) (l:num)) /\
         (y:num) = (NPAIR:num->num->num) (q:num) (l:num)) \/
    (?(p:num) (u:num) (l:num).
         (x:num) = (NPAIR:num->num->num) (p:num) (l:num) /\
         (y:num) =
         (NPAIR:num->num->num)
         ((NPAIR:num->num->num) 9
         ((NPAIR:num->num->num) (u:num) (p:num)))
         (l:num))
    ==> (ALLN:(num->bool)->num->bool)
        ((isaprove:(form->bool)->num->bool) (A:form->bool))
        (x:num)
    ==> (ALLN:(num->bool)->num->bool)
        ((isaprove:(form->bool)->num->bool) (A:form->bool))
        (y:num) [39]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),38;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PROV1]),39;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let PROV_LEMMA2 = Miz3_inline.prove
 (`!A p. A |-- p ==> !a. RTC (PROV1 (IMAGE gform A)) a (NPAIR (gform p) a)`,
  ("@binding:Arithmetic/arithprov.ml:414:4:PROV_LEMMA2:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((==>) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))
     (((!) :(num->bool)->bool)
      (\(a :num).
       ((((RTC :(num->num->bool)->num->num->bool)
          ((PROV1 :(num->bool)->num->num->bool)
           (((IMAGE :(form->num)->(form->bool)->num->bool)
             (gform :form->num)) (A :form->bool)))) (a :num))
        (((NPAIR :num->num->num) ((gform :form->num) (p :form)))
         (a :num)))))))))) [1]
proof
  let A be form->bool;
  (!(p:form).
       (axiom:form->bool) (p:form) \/ (p:form) IN (A:form->bool)
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                ((PROV1:(num->bool)->num->num->bool)
                ((IMAGE:(form->num)->(form->bool)->num->bool)
                 (gform:form->num)
                (A:form->bool)))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (p:form))
                (a:num)))) /\
  (!(p:form) (q:form).
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            ((PROV1:(num->bool)->num->num->bool)
            ((IMAGE:(form->num)->(form->bool)->num->bool)
             (gform:form->num)
            (A:form->bool)))
            (a:num)
            ((NPAIR:num->num->num)
             ((NPAIR:num->num->num) 7
             ((NPAIR:num->num->num) ((gform:form->num) (p:form))
             ((gform:form->num) (q:form))))
            (a:num))) /\
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            ((PROV1:(num->bool)->num->num->bool)
            ((IMAGE:(form->num)->(form->bool)->num->bool)
             (gform:form->num)
            (A:form->bool)))
            (a:num)
            ((NPAIR:num->num->num) ((gform:form->num) (p:form))
            (a:num)))
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                ((PROV1:(num->bool)->num->num->bool)
                ((IMAGE:(form->num)->(form->bool)->num->bool)
                 (gform:form->num)
                (A:form->bool)))
                (a:num)
                ((NPAIR:num->num->num) ((gform:form->num) (q:form))
                (a:num)))) /\
  (!(p:form) (x:num).
       (!(a:num).
            (RTC:(num->num->bool)->num->num->bool)
            ((PROV1:(num->bool)->num->num->bool)
            ((IMAGE:(form->num)->(form->bool)->num->bool)
             (gform:form->num)
            (A:form->bool)))
            (a:num)
            ((NPAIR:num->num->num) ((gform:form->num) (p:form))
            (a:num)))
       ==> (!(a:num).
                (RTC:(num->num->bool)->num->num->bool)
                ((PROV1:(num->bool)->num->num->bool)
                ((IMAGE:(form->num)->(form->bool)->num->bool)
                 (gform:form->num)
                (A:form->bool)))
                (a:num)
                ((NPAIR:num->num->num)
                 ((NPAIR:num->num->num) 9
                 ((NPAIR:num->num->num) ((number:num->num) (x:num))
                 ((gform:form->num) (p:form))))
                (a:num)))) [2]
    by MESON_TAC [RTC_INC; RTC_TRANS; PROV1; IN_IMAGE; AXIOM_THM];
  ((((/\) :bool->bool->bool)
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        ((((\/) :bool->bool->bool) ((axiom :form->bool) (p :form)))
         ((((IN) :form->(form->bool)->bool) (p :form)) (A :form->bool))))
       (((!) :(num->bool)->bool)
        (\(a :num).
         ((((RTC :(num->num->bool)->num->num->bool)
            ((PROV1 :(num->bool)->num->num->bool)
             (((IMAGE :(form->num)->(form->bool)->num->bool)
               (gform :form->num)) (A :form->bool)))) (a :num))
          (((NPAIR :num->num->num) ((gform :form->num) (p :form)))
           (a :num)))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(form->bool)->bool)
      (\(p :form).
       (((!) :(form->bool)->bool)
        (\(q :form).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(a :num).
               ((((RTC :(num->num->bool)->num->num->bool)
                  ((PROV1 :(num->bool)->num->num->bool)
                   (((IMAGE :(form->num)->(form->bool)->num->bool)
                     (gform :form->num)) (A :form->bool)))) (a :num))
                (((NPAIR :num->num->num)
                  ((gform :form->num)
                   ((((-->) :form->form->form) (p :form)) (q :form))))
                 (a :num))))))
            (((!) :(num->bool)->bool)
             (\(a :num).
              ((((RTC :(num->num->bool)->num->num->bool)
                 ((PROV1 :(num->bool)->num->num->bool)
                  (((IMAGE :(form->num)->(form->bool)->num->bool)
                    (gform :form->num)) (A :form->bool)))) (a :num))
               (((NPAIR :num->num->num) ((gform :form->num) (p :form)))
                (a :num)))))))
          (((!) :(num->bool)->bool)
           (\(a :num).
            ((((RTC :(num->num->bool)->num->num->bool)
               ((PROV1 :(num->bool)->num->num->bool)
                (((IMAGE :(form->num)->(form->bool)->num->bool)
                  (gform :form->num)) (A :form->bool)))) (a :num))
             (((NPAIR :num->num->num) ((gform :form->num) (q :form)))
              (a :num)))))))))))
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(num->bool)->bool)
       (\(x :num).
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(a :num).
            ((((RTC :(num->num->bool)->num->num->bool)
               ((PROV1 :(num->bool)->num->num->bool)
                (((IMAGE :(form->num)->(form->bool)->num->bool)
                  (gform :form->num)) (A :form->bool)))) (a :num))
             (((NPAIR :num->num->num) ((gform :form->num) (p :form)))
              (a :num))))))
         (((!) :(num->bool)->bool)
          (\(a :num).
           ((((RTC :(num->num->bool)->num->num->bool)
              ((PROV1 :(num->bool)->num->num->bool)
               (((IMAGE :(form->num)->(form->bool)->num->bool)
                 (gform :form->num)) (A :form->bool)))) (a :num))
            (((NPAIR :num->num->num)
              ((gform :form->num)
               (((!! :num->form->form) (x :num)) (p :form)))) (a :num)))))))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [gform]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC proves_INDUCT),3;
|miz}));;

let PROV_THM_STRONG = Miz3_inline.prove
 (`!A n. PROV (IMAGE gform A) n <=> ?p. A |-- p /\ (gform p = n)`,
  ("@binding:Arithmetic/arithprov.ml:419:4:PROV_THM_STRONG:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((=) :bool->bool->bool)
      (((PROV :(num->bool)->num->bool)
        (((IMAGE :(form->num)->(form->bool)->num->bool)
          (gform :form->num)) (A :form->bool))) (n :num)))
     (((?) :(form->bool)->bool)
      (\(p :form).
       ((((/\) :bool->bool->bool)
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form)))
        ((((=) :num->num->bool) ((gform :form->num) (p :form)))
         (n :num)))))))))) [1]
proof
  let A be form->bool;
  let n be num;
  !(x:num) (y:num) (z:num).
      ((ALLN:(num->bool)->num->bool)
       ((isaprove:(form->bool)->num->bool) (A:form->bool))
       (x:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isaprove:(form->bool)->num->bool) (A:form->bool))
           (y:num)) /\
      ((ALLN:(num->bool)->num->bool)
       ((isaprove:(form->bool)->num->bool) (A:form->bool))
       (y:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isaprove:(form->bool)->num->bool) (A:form->bool))
           (z:num))
      ==> (ALLN:(num->bool)->num->bool)
          ((isaprove:(form->bool)->num->bool) (A:form->bool))
          (x:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isaprove:(form->bool)->num->bool) (A:form->bool))
          (z:num) [2] by MESON_TAC [];
  (!(x:num) (y:num).
       (PROV1:(num->bool)->num->num->bool)
       ((IMAGE:(form->num)->(form->bool)->num->bool) (gform:form->num)
       (A:form->bool))
       (x:num)
       (y:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isaprove:(form->bool)->num->bool) (A:form->bool))
           (x:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isaprove:(form->bool)->num->bool) (A:form->bool))
           (y:num)) /\
  (!(x:num).
       (ALLN:(num->bool)->num->bool)
       ((isaprove:(form->bool)->num->bool) (A:form->bool))
       (x:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isaprove:(form->bool)->num->bool) (A:form->bool))
           (x:num)) /\
  (!(x:num) (y:num) (z:num).
       ((ALLN:(num->bool)->num->bool)
        ((isaprove:(form->bool)->num->bool) (A:form->bool))
        (x:num)
        ==> (ALLN:(num->bool)->num->bool)
            ((isaprove:(form->bool)->num->bool) (A:form->bool))
            (y:num)) /\
       ((ALLN:(num->bool)->num->bool)
        ((isaprove:(form->bool)->num->bool) (A:form->bool))
        (y:num)
        ==> (ALLN:(num->bool)->num->bool)
            ((isaprove:(form->bool)->num->bool) (A:form->bool))
            (z:num))
       ==> (ALLN:(num->bool)->num->bool)
           ((isaprove:(form->bool)->num->bool) (A:form->bool))
           (x:num)
       ==> (ALLN:(num->bool)->num->bool)
           ((isaprove:(form->bool)->num->bool) (A:form->bool))
           (z:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PROV_LEMMA1]),2;
  !(x:num) (y:num).
      (RTC:(num->num->bool)->num->num->bool)
      ((PROV1:(num->bool)->num->num->bool)
      ((IMAGE:(form->num)->(form->bool)->num->bool) (gform:form->num)
      (A:form->bool)))
      (x:num)
      (y:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isaprove:(form->bool)->num->bool) (A:form->bool))
          (x:num)
      ==> (ALLN:(num->bool)->num->bool)
          ((isaprove:(form->bool)->num->bool) (A:form->bool))
          (y:num) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC RTC_INDUCT),3;
  ((((==>) :bool->bool->bool)
    ((((RTC :(num->num->bool)->num->num->bool)
       ((PROV1 :(num->bool)->num->num->bool)
        (((IMAGE :(form->num)->(form->bool)->num->bool)
          (gform :form->num)) (A :form->bool))))
      ((NUMERAL :num->num) (_0 :num)))
     (((NPAIR :num->num->num) (n :num))
      ((NUMERAL :num->num) (_0 :num)))))
   (((?) :(form->bool)->bool)
    (\(p :form).
     ((((/\) :bool->bool->bool)
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))
      ((((=) :num->num->bool) ((gform :form->num) (p :form))) (n :num)))))) [5] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!x y. RTC (PROV1 (IMAGE gform A)) x y\n           ==> ALLN (isaprove A) x ==> ALLN (isaprove A) y")
  (fun th -> MESON_TAC [ALLN; isaprove; GFORM_INJ; th])),4;
  ((((==>) :bool->bool->bool)
    (((?) :(form->bool)->bool)
     (\(p :form).
      ((((/\) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))
       ((((=) :num->num->bool) ((gform :form->num) (p :form)))
        (n :num))))))
   ((((RTC :(num->num->bool)->num->num->bool)
      ((PROV1 :(num->bool)->num->num->bool)
       (((IMAGE :(form->num)->(form->bool)->num->bool)
         (gform :form->num)) (A :form->bool))))
     ((NUMERAL :num->num) (_0 :num)))
    (((NPAIR :num->num->num) (n :num)) ((NUMERAL :num->num) (_0 :num))))) [6]
    from MESON_TAC [PROV_LEMMA2];
  ((((=) :bool->bool->bool)
    ((((RTC :(num->num->bool)->num->num->bool)
       ((PROV1 :(num->bool)->num->num->bool)
        (((IMAGE :(form->num)->(form->bool)->num->bool)
          (gform :form->num)) (A :form->bool))))
      ((NUMERAL :num->num) (_0 :num)))
     (((NPAIR :num->num->num) (n :num))
      ((NUMERAL :num->num) (_0 :num)))))
   (((?) :(form->bool)->bool)
    (\(p :form).
     ((((/\) :bool->bool->bool)
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))
      ((((=) :num->num->bool) ((gform :form->num) (p :form))) (n :num)))))) [7]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PROV]),7;
|miz}));;

let PROV_THM = Miz3_inline.prove
 (`!A p. PROV (IMAGE gform A) (gform p) <=> A |-- p`,
  ("@binding:Arithmetic/arithprov.ml:429:4:PROV_THM:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((=) :bool->bool->bool)
      (((PROV :(num->bool)->num->bool)
        (((IMAGE :(form->num)->(form->bool)->num->bool)
          (gform :form->num)) (A :form->bool)))
       ((gform :form->num) (p :form))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))))) [1] by MESON_TAC [PROV_THM_STRONG; GFORM_INJ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now really objectify all that.                                            *)
(* ------------------------------------------------------------------------- *)

let arith_term1,ARITH_TERM1 = (let miz3_definition,_ = OBJECTIFY [] "arith_term1" TERM1 in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/arithprov.ml:437:16:ARITH_TERM1:0" {miz|forall v x y.
    holds v (arith_term1 x y) <=> TERM1 (termval v x) (termval v y)
proof
  let v be num->num;
  let x y be term;
qed by (CONV_TAC (LAND_CONV (REWRITE_CONV ([Miz3_import_facts.definition "arith_term1"; holds; HOLDS_FORMSUBST; TERMVAL_NUMERAL; ARITH_PAIR] @ ([])) THENC REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC GEN_REWRITE_CONV I [GSYM (TERM1)])) THEN REFL_TAC);
|miz})));;

let FV_TERM1 = Miz3_inline.prove
 (`!s t. FV(arith_term1 s t) = (FVT s) UNION (FVT t)`,
  ("@binding:Arithmetic/arithprov.ml:439:4:FV_TERM1:0", {miz|!(s:term) (t:term).
    (FV:form->num->bool)
    ((arith_term1:term->term->form) (s:term) (t:term)) =
    (FVT:term->num->bool) (s:term) UNION (FVT:term->num->bool) (t:term) [1] by FV_TAC [arith_term1; FVT_PAIR; FVT_NUMERAL];
|miz}));;

let arith_term,ARITH_TERM = (let miz3_definition,_ = OBJECTIFY_RTC ARITH_TERM1 "arith_term" TERM in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/arithprov.ml:443:15:ARITH_TERM:0" {miz|forall v n. holds v (arith_term n) <=> TERM (termval v n) by REWRITE_TAC [Miz3_import_facts.definition "arith_term"; HOLDS_FORMSUBST; MATCH_MP ARITH_RTC (ARITH_TERM1); termval; o_DEF; ARITH_EQ; valmod; ARITH_PAIR; TERMVAL_NUMERAL; (TERM)];
|miz})));;

let FV_TERM = Miz3_inline.prove
 (`!t. FV(arith_term t) = FVT t`,
  ("@binding:Arithmetic/arithprov.ml:445:4:FV_TERM:0", {miz|!(t:term).
    (FV:form->num->bool) ((arith_term:term->form) (t:term)) =
    (FVT:term->num->bool) (t:term) [1] by FV_TAC [arith_term; FV_RTC; FV_TERM1; FVT_PAIR; FVT_NUMERAL];
|miz}));;

let arith_form1,ARITH_FORM1 =
 (let miz3_definition,_ = OBJECTIFY [ARITH_TERM] "arith_form1" FORM1 in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/arithprov.ml:449:16:ARITH_FORM1:0" {miz|forall v x y.
    holds v (arith_form1 x y) <=> FORM1 (termval v x) (termval v y)
proof
  let v be num->num;
  let x y be term;
qed by (CONV_TAC (LAND_CONV (REWRITE_CONV ([Miz3_import_facts.definition "arith_form1"; holds; HOLDS_FORMSUBST; TERMVAL_NUMERAL; ARITH_PAIR] @ ([ARITH_TERM])) THENC REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC GEN_REWRITE_CONV I [GSYM (FORM1)])) THEN REFL_TAC);
|miz})));;

let FV_FORM1 = Miz3_inline.prove
 (`!s t. FV(arith_form1 s t) = (FVT s) UNION (FVT t)`,
  ("@binding:Arithmetic/arithprov.ml:452:4:FV_FORM1:0", {miz|!(s:term) (t:term).
    (FV:form->num->bool)
    ((arith_form1:term->term->form) (s:term) (t:term)) =
    (FVT:term->num->bool) (s:term) UNION (FVT:term->num->bool) (t:term) [1] by FV_TAC [arith_form1; FV_TERM; FVT_PAIR; FVT_NUMERAL];
|miz}));;

let arith_form,ARITH_FORM = (let miz3_definition,_ = OBJECTIFY_RTC ARITH_FORM1 "arith_form" FORM in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/arithprov.ml:456:15:ARITH_FORM:0" {miz|forall v n. holds v (arith_form n) <=> FORM (termval v n) by REWRITE_TAC [Miz3_import_facts.definition "arith_form"; HOLDS_FORMSUBST; MATCH_MP ARITH_RTC (ARITH_FORM1); termval; o_DEF; ARITH_EQ; valmod; ARITH_PAIR; TERMVAL_NUMERAL; (FORM)];
|miz})));;

let FV_FORM = Miz3_inline.prove
 (`!t. FV(arith_form t) = FVT t`,
  ("@binding:Arithmetic/arithprov.ml:458:4:FV_FORM:0", {miz|!(t:term).
    (FV:form->num->bool) ((arith_form:term->form) (t:term)) =
    (FVT:term->num->bool) (t:term) [1] by FV_TAC [arith_form; FV_RTC; FV_FORM1; FVT_PAIR; FVT_NUMERAL];
|miz}));;

let arith_freeterm1,ARITH_FREETERM1 =
 (let miz3_definition,_ = OBJECTIFY [] "arith_freeterm1" FREETERM1 in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/arithprov.ml:462:20:ARITH_FREETERM1:0" {miz|forall v m x y.
    holds v (arith_freeterm1 m x y) <=>
    FREETERM1 (termval v m) (termval v x) (termval v y)
proof
  let v be num->num;
  let m x y be term;
qed by (CONV_TAC (LAND_CONV (REWRITE_CONV ([Miz3_import_facts.definition "arith_freeterm1"; holds; HOLDS_FORMSUBST; TERMVAL_NUMERAL; ARITH_PAIR] @ ([])) THENC REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC GEN_REWRITE_CONV I [GSYM (FREETERM1)])) THEN REFL_TAC);
|miz})));;

let FV_FREETERM1 = Miz3_inline.prove
 (`!s t u. FV(arith_freeterm1 s t u) = (FVT s) UNION (FVT t) UNION (FVT u)`,
  ("@binding:Arithmetic/arithprov.ml:465:4:FV_FREETERM1:0", {miz|!(s:term) (t:term) (u:term).
    (FV:form->num->bool)
    ((arith_freeterm1:term->term->term->form) (s:term) (t:term)
    (u:term)) =
    (FVT:term->num->bool) (s:term) UNION
    (FVT:term->num->bool) (t:term) UNION
    (FVT:term->num->bool) (u:term) [1] by FV_TAC [arith_freeterm1; FVT_PAIR; FVT_NUMERAL];
|miz}));;

let arith_freeterm,ARITH_FREETERM =
  (let miz3_definition,_ = OBJECTIFY_RTCP ARITH_FREETERM1 "arith_freeterm" FREETERM in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/arithprov.ml:469:19:ARITH_FREETERM:0" {miz|forall v m n.
    holds v (arith_freeterm m n) <=>
    FREETERM (termval v m) (termval v n) by REWRITE_TAC [Miz3_import_facts.definition "arith_freeterm"; HOLDS_FORMSUBST; MATCH_MP ARITH_RTC_PARAMETRIZED (ARITH_FREETERM1); termval; o_DEF; ARITH_EQ; valmod; ARITH_PAIR; TERMVAL_NUMERAL; (FREETERM)];
|miz})));;

let FV_FREETERM = Miz3_inline.prove
 (`!s t. FV(arith_freeterm s t) = (FVT s) UNION (FVT t)`,
  ("@binding:Arithmetic/arithprov.ml:472:4:FV_FREETERM:0", {miz|!(s:term) (t:term).
    (FV:form->num->bool)
    ((arith_freeterm:term->term->form) (s:term) (t:term)) =
    (FVT:term->num->bool) (s:term) UNION (FVT:term->num->bool) (t:term) [1] by FV_TAC [arith_freeterm; FV_RTCP; FV_FREETERM1; FVT_PAIR; FVT_NUMERAL];
|miz}));;

let arith_freeform1,ARITH_FREEFORM1 =
 (let miz3_definition,_ = OBJECTIFY [ARITH_FREETERM; ARITH_FORM] "arith_freeform1" FREEFORM1 in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/arithprov.ml:476:20:ARITH_FREEFORM1:0" {miz|forall v m x y.
    holds v (arith_freeform1 m x y) <=>
    FREEFORM1 (termval v m) (termval v x) (termval v y)
proof
  let v be num->num;
  let m x y be term;
qed by (CONV_TAC (LAND_CONV (REWRITE_CONV ([Miz3_import_facts.definition "arith_freeform1"; holds; HOLDS_FORMSUBST; TERMVAL_NUMERAL; ARITH_PAIR] @ ([ARITH_FREETERM; ARITH_FORM])) THENC REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC GEN_REWRITE_CONV I [GSYM (FREEFORM1)])) THEN REFL_TAC);
|miz})));;

let FV_FREEFORM1 = Miz3_inline.prove
 (`!s t u. FV(arith_freeform1 s t u) = (FVT s) UNION (FVT t) UNION (FVT u)`,
  ("@binding:Arithmetic/arithprov.ml:479:4:FV_FREEFORM1:0", {miz|!(s:term) (t:term) (u:term).
    (FV:form->num->bool)
    ((arith_freeform1:term->term->term->form) (s:term) (t:term)
    (u:term)) =
    (FVT:term->num->bool) (s:term) UNION
    (FVT:term->num->bool) (t:term) UNION
    (FVT:term->num->bool) (u:term) [1] by FV_TAC [arith_freeform1; FV_FREETERM; FV_FORM; FVT_PAIR; FVT_NUMERAL];
|miz}));;

let arith_freeform,ARITH_FREEFORM =
 (let miz3_definition,_ = OBJECTIFY_RTCP ARITH_FREEFORM1 "arith_freeform" FREEFORM in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/arithprov.ml:483:19:ARITH_FREEFORM:0" {miz|forall v m n.
    holds v (arith_freeform m n) <=>
    FREEFORM (termval v m) (termval v n) by REWRITE_TAC [Miz3_import_facts.definition "arith_freeform"; HOLDS_FORMSUBST; MATCH_MP ARITH_RTC_PARAMETRIZED (ARITH_FREEFORM1); termval; o_DEF; ARITH_EQ; valmod; ARITH_PAIR; TERMVAL_NUMERAL; (FREEFORM)];
|miz})));;

let FV_FREEFORM = Miz3_inline.prove
 (`!s t. FV(arith_freeform s t) = (FVT s) UNION (FVT t)`,
  ("@binding:Arithmetic/arithprov.ml:486:4:FV_FREEFORM:0", {miz|!(s:term) (t:term).
    (FV:form->num->bool)
    ((arith_freeform:term->term->form) (s:term) (t:term)) =
    (FVT:term->num->bool) (s:term) UNION (FVT:term->num->bool) (t:term) [1] by FV_TAC [arith_freeform; FV_RTCP; FV_FREEFORM1; FVT_PAIR; FVT_NUMERAL];
|miz}));;

let arith_axiom,ARITH_AXIOM =
 (let miz3_definition,_ = OBJECTIFY [ARITH_FORM; ARITH_FREEFORM; ARITH_FREETERM; ARITH_TERM]
           "arith_axiom" AXIOM in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/arithprov.ml:490:16:ARITH_AXIOM:0" {miz|forall v a. holds v (arith_axiom a) <=> AXIOM (termval v a)
proof
  let v be num->num;
  let a be term;
qed by (CONV_TAC (LAND_CONV (REWRITE_CONV ([Miz3_import_facts.definition "arith_axiom"; holds; HOLDS_FORMSUBST; TERMVAL_NUMERAL; ARITH_PAIR] @ ([ARITH_FORM; ARITH_FREEFORM; ARITH_FREETERM; ARITH_TERM])) THENC REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC GEN_REWRITE_CONV I [GSYM (AXIOM)])) THEN REFL_TAC);
|miz})));;

let FV_AXIOM = Miz3_inline.prove
 (`!t. FV(arith_axiom t) = FVT t`,
  ("@binding:Arithmetic/arithprov.ml:494:4:FV_AXIOM:0", {miz|!(t:term).
    (FV:form->num->bool) ((arith_axiom:term->form) (t:term)) =
    (FVT:term->num->bool) (t:term) [1] by FV_TAC
  [arith_axiom;
  FV_FREETERM;
  FV_FREEFORM;
  FV_TERM;
  FV_FORM;
  FVT_PAIR;
  FVT_NUMERAL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Parametrization by A means it's easier to do these cases manually.        *)
(* ------------------------------------------------------------------------- *)

let arith_prov1,ARITH_PROV1 =
  (let miz3_definition,_ = let PROV1' = REWRITE_RULE[IN] PROV1 in
 OBJECTIFY [ASSUME `!v n. holds v (A n) <=> Ax (termval v n)`; ARITH_AXIOM]
   "arith_prov1" PROV1' in (miz3_definition,(Miz3_inline.theorem "@binding:Arithmetic/arithprov.ml:503:16:ARITH_PROV1:0" {miz|parameter A be term->form;
parameter Ax be num->bool;
(forall v n. holds v (A n) <=> Ax (termval v n))
==> (forall v x y.
         holds v (arith_prov1 A x y) <=>
         PROV1 Ax (termval v x) (termval v y))
proof
  assume forall v n. holds v (A n) <=> Ax (termval v n) [hyp];
  let v be num->num;
  let x y be term;
qed by (CONV_TAC (LAND_CONV (REWRITE_CONV ([Miz3_import_facts.definition "arith_prov1"; holds; HOLDS_FORMSUBST; TERMVAL_NUMERAL; ARITH_PAIR] @ ([ASSUME `!v n. holds v (A n) <=> Ax (termval v n)`; ARITH_AXIOM])) THENC REWRITE_CONV [termval; ARITH_EQ; o_THM; valmod] THENC GEN_REWRITE_CONV I [GSYM (let PROV1' = REWRITE_RULE [IN] PROV1 in PROV1')])) THEN REFL_TAC), hyp;
|miz})));;

let ARITH_PROV1 = Miz3_inline.prove
 (`(!v t. holds v (A t) <=> Ax(termval v t))
   ==> (!v s t.
             holds v (arith_prov1 A s t) <=>
             PROV1 Ax (termval v s) (termval v t))`,
  ("@binding:Arithmetic/arithprov.ml:508:4:ARITH_PROV1:0", {miz|parameter A be term->form;
parameter Ax be num->bool;
(!(v:num->num) (t:term).
     (holds:(num->num)->form->bool) (v:num->num)
     ((A:term->form) (t:term)) =
     (Ax:num->bool)
     ((termval:(num->num)->term->num) (v:num->num) (t:term)))
==> (!(v:num->num) (s:term) (t:term).
         (holds:(num->num)->form->bool) (v:num->num)
         ((arith_prov1:(term->form)->term->term->form) (A:term->form)
          (s:term)
         (t:term)) =
         (PROV1:(num->bool)->num->num->bool) (Ax:num->bool)
         ((termval:(num->num)->term->num) (v:num->num) (s:term))
         ((termval:(num->num)->term->num) (v:num->num) (t:term))) [1]
proof
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        ((((==>) :bool->bool->bool)
          (((!) :((num->num)->bool)->bool)
           (\(v :num->num).
            (((!) :(term->bool)->bool)
             (\(t :term).
              ((((=) :bool->bool->bool)
                (((holds :(num->num)->form->bool) (v :num->num))
                 ((A :term->form) (t :term))))
               ((Ax :num->bool)
                (((termval :(num->num)->term->num) (v :num->num))
                 (t :term)))))))))
         ((((=) :bool->bool->bool)
           ((((\/) :bool->bool->bool)
             (((?) :(num->bool)->bool)
              (\(a :num).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   (((holds :(num->num)->form->bool)
                     (((((|->) :num->num->(num->num)->num->num)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (a :num))
                      ((((o) :(term->num)->(num->term)->num->num)
                        ((termval :(num->num)->term->num)
                         (v :num->num)))
                       (((((|->) :num->term->(num->term)->num->term)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (s :term))
                        (((((|->) :num->term->(num->term)->num->term)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))) (t :term))
                         (V :num->term))))))
                    ((arith_axiom :term->form)
                     ((V :num->term)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                  (((holds :(num->num)->form->bool)
                    (((((|->) :num->num->(num->num)->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (a :num))
                     ((((o) :(term->num)->(num->term)->num->num)
                       ((termval :(num->num)->term->num) (v :num->num)))
                      (((((|->) :num->term->(num->term)->num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (s :term))
                       (((((|->) :num->term->(num->term)->num->term)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (t :term))
                        (V :num->term))))))
                   ((A :term->form)
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                ((((=) :num->num->bool)
                  (((termval :(num->num)->term->num)
                    (((((|->) :num->num->(num->num)->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (a :num))
                     ((((o) :(term->num)->(num->term)->num->num)
                       ((termval :(num->num)->term->num) (v :num->num)))
                      (((((|->) :num->term->(num->term)->num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (s :term))
                       (((((|->) :num->term->(num->term)->num->term)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (t :term))
                        (V :num->term))))))
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((termval :(num->num)->term->num)
                   (((((|->) :num->num->(num->num)->num->num)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (a :num))
                    ((((o) :(term->num)->(num->term)->num->num)
                      ((termval :(num->num)->term->num) (v :num->num)))
                     (((((|->) :num->term->(num->term)->num->term)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (s :term))
                      (((((|->) :num->term->(num->term)->num->term)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (t :term))
                       (V :num->term))))))
                  (((arith_pair :term->term->term)
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((V :num->term)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
            ((((\/) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(a :num).
                (((?) :(num->bool)->bool)
                 (\(a' :num).
                  (((?) :(num->bool)->bool)
                   (\(a'' :num).
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        (((termval :(num->num)->term->num)
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (a'' :num))
                           (((((|->) :num->num->(num->num)->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             (a' :num))
                            (((((|->) :num->num->(num->num)->num->num)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (a :num))
                             ((((o) :(term->num)->(num->term)->num->num)
                               ((termval :(num->num)->term->num)
                                (v :num->num)))
                              (((((|->) :num->term->(num->term)->num->term)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (s :term))
                               (((((|->) :num->term->(num->term)->num->term)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (t :term)) (V :num->term))))))))
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       (((termval :(num->num)->term->num)
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (a'' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (a' :num))
                           (((((|->) :num->num->(num->num)->num->num)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (a :num))
                            ((((o) :(term->num)->(num->term)->num->num)
                              ((termval :(num->num)->term->num)
                               (v :num->num)))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (s :term))
                              (((((|->) :num->term->(num->term)->num->term)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (t :term)) (V :num->term))))))))
                        (((arith_pair :term->term->term)
                          (((arith_pair :term->term->term)
                            ((numeral :num->term)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           (((arith_pair :term->term->term)
                             ((V :num->term)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((V :num->term)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))))
                         (((arith_pair :term->term->term)
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))))))
                     ((((=) :num->num->bool)
                       (((termval :(num->num)->term->num)
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (a'' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (a' :num))
                           (((((|->) :num->num->(num->num)->num->num)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (a :num))
                            ((((o) :(term->num)->(num->term)->num->num)
                              ((termval :(num->num)->term->num)
                               (v :num->num)))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (s :term))
                              (((((|->) :num->term->(num->term)->num->term)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (t :term)) (V :num->term))))))))
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((termval :(num->num)->term->num)
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (a'' :num))
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (a' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (a :num))
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num)))
                            (((((|->) :num->term->(num->term)->num->term)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (s :term))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (t :term)) (V :num->term))))))))
                       (((arith_pair :term->term->term)
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))))))))))))
             (((?) :(num->bool)->bool)
              (\(a :num).
               (((?) :(num->bool)->bool)
                (\(a' :num).
                 (((?) :(num->bool)->bool)
                  (\(a'' :num).
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       (((termval :(num->num)->term->num)
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (a'' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (a' :num))
                           (((((|->) :num->num->(num->num)->num->num)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (a :num))
                            ((((o) :(term->num)->(num->term)->num->num)
                              ((termval :(num->num)->term->num)
                               (v :num->num)))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (s :term))
                              (((((|->) :num->term->(num->term)->num->term)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (t :term)) (V :num->term))))))))
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      (((termval :(num->num)->term->num)
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (a'' :num))
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (a' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (a :num))
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num)))
                            (((((|->) :num->term->(num->term)->num->term)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (s :term))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (t :term)) (V :num->term))))))))
                       (((arith_pair :term->term->term)
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))))))
                    ((((=) :num->num->bool)
                      (((termval :(num->num)->term->num)
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (a'' :num))
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (a' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (a :num))
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num)))
                            (((((|->) :num->term->(num->term)->num->term)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (s :term))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (t :term)) (V :num->term))))))))
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((termval :(num->num)->term->num)
                       (((((|->) :num->num->(num->num)->num->num)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         (a'' :num))
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (a' :num))
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (a :num))
                          ((((o) :(term->num)->(num->term)->num->num)
                            ((termval :(num->num)->term->num)
                             (v :num->num)))
                           (((((|->) :num->term->(num->term)->num->term)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))
                             (s :term))
                            (((((|->) :num->term->(num->term)->num->term)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (t :term)) (V :num->term))))))))
                      (((arith_pair :term->term->term)
                        (((arith_pair :term->term->term)
                          ((numeral :num->term)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))
                         (((arith_pair :term->term->term)
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))))))))))))))
          ((((PROV1 :(num->bool)->num->num->bool) (Ax :num->bool))
            (((termval :(num->num)->term->num) (v :num->num))
             (s :term)))
           (((termval :(num->num)->term->num) (v :num->num)) (t :term))))))))))) [2]
  proof
    let s t be term;
    let v be num->num;
    assume !(v:num->num) (t:term).
               (holds:(num->num)->form->bool) (v:num->num)
               ((A:term->form) (t:term)) =
               (Ax:num->bool)
               ((termval:(num->num)->term->num) (v:num->num) (t:term)) [3];
    ((?(a:num).
          ((AXIOM:num->bool) (a:num) \/ (Ax:num->bool) (a:num)) /\
          (termval:(num->num)->term->num) (v:num->num) (t:term) =
          (NPAIR:num->num->num) (a:num)
          ((termval:(num->num)->term->num) (v:num->num) (s:term))) \/
     (?(a:num) (a':num) (a'':num).
          (termval:(num->num)->term->num) (v:num->num) (s:term) =
          (NPAIR:num->num->num)
          ((NPAIR:num->num->num) 7
          ((NPAIR:num->num->num) (a:num) (a':num)))
          ((NPAIR:num->num->num) (a:num) (a'':num)) /\
          (termval:(num->num)->term->num) (v:num->num) (t:term) =
          (NPAIR:num->num->num) (a':num) (a'':num)) \/
     (?(a:num) (a':num) (a'':num).
          (termval:(num->num)->term->num) (v:num->num) (s:term) =
          (NPAIR:num->num->num) (a:num) (a'':num) /\
          (termval:(num->num)->term->num) (v:num->num) (t:term) =
          (NPAIR:num->num->num)
          ((NPAIR:num->num->num) 9
          ((NPAIR:num->num->num) (a':num) (a:num)))
          (a'':num))) =
    (PROV1:(num->bool)->num->num->bool) (Ax:num->bool)
    ((termval:(num->num)->term->num) (v:num->num) (s:term))
    ((termval:(num->num)->term->num) (v:num->num) (t:term)) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [PROV1; IN]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [termval;
  valmod;
  o_THM;
  ARITH_EQ;
  ARITH_PAIR;
  TERMVAL_NUMERAL;
  ARITH_AXIOM]),3,4;
  ((((==>) :bool->bool->bool)
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((=) :bool->bool->bool)
          (((holds :(num->num)->form->bool) (v :num->num))
           ((A :term->form) (t :term))))
         ((Ax :num->bool)
          (((termval :(num->num)->term->num) (v :num->num)) (t :term)))))))))
   (((!) :((num->num)->bool)->bool)
    (\(v :num->num).
     (((!) :(term->bool)->bool)
      (\(s :term).
       (((!) :(term->bool)->bool)
        (\(t :term).
         ((((=) :bool->bool->bool)
           ((((\/) :bool->bool->bool)
             (((?) :(num->bool)->bool)
              (\(a :num).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   (((holds :(num->num)->form->bool)
                     (((((|->) :num->num->(num->num)->num->num)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (a :num))
                      ((((o) :(term->num)->(num->term)->num->num)
                        ((termval :(num->num)->term->num)
                         (v :num->num)))
                       (((((|->) :num->term->(num->term)->num->term)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (s :term))
                        (((((|->) :num->term->(num->term)->num->term)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))) (t :term))
                         (V :num->term))))))
                    ((arith_axiom :term->form)
                     ((V :num->term)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                  (((holds :(num->num)->form->bool)
                    (((((|->) :num->num->(num->num)->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (a :num))
                     ((((o) :(term->num)->(num->term)->num->num)
                       ((termval :(num->num)->term->num) (v :num->num)))
                      (((((|->) :num->term->(num->term)->num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (s :term))
                       (((((|->) :num->term->(num->term)->num->term)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (t :term))
                        (V :num->term))))))
                   ((A :term->form)
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                ((((=) :num->num->bool)
                  (((termval :(num->num)->term->num)
                    (((((|->) :num->num->(num->num)->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (a :num))
                     ((((o) :(term->num)->(num->term)->num->num)
                       ((termval :(num->num)->term->num) (v :num->num)))
                      (((((|->) :num->term->(num->term)->num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (s :term))
                       (((((|->) :num->term->(num->term)->num->term)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (t :term))
                        (V :num->term))))))
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((termval :(num->num)->term->num)
                   (((((|->) :num->num->(num->num)->num->num)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (a :num))
                    ((((o) :(term->num)->(num->term)->num->num)
                      ((termval :(num->num)->term->num) (v :num->num)))
                     (((((|->) :num->term->(num->term)->num->term)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (s :term))
                      (((((|->) :num->term->(num->term)->num->term)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (t :term))
                       (V :num->term))))))
                  (((arith_pair :term->term->term)
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((V :num->term)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
            ((((\/) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(a :num).
                (((?) :(num->bool)->bool)
                 (\(a' :num).
                  (((?) :(num->bool)->bool)
                   (\(a'' :num).
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        (((termval :(num->num)->term->num)
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (a'' :num))
                           (((((|->) :num->num->(num->num)->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             (a' :num))
                            (((((|->) :num->num->(num->num)->num->num)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (a :num))
                             ((((o) :(term->num)->(num->term)->num->num)
                               ((termval :(num->num)->term->num)
                                (v :num->num)))
                              (((((|->) :num->term->(num->term)->num->term)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (s :term))
                               (((((|->) :num->term->(num->term)->num->term)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (t :term)) (V :num->term))))))))
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       (((termval :(num->num)->term->num)
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (a'' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (a' :num))
                           (((((|->) :num->num->(num->num)->num->num)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (a :num))
                            ((((o) :(term->num)->(num->term)->num->num)
                              ((termval :(num->num)->term->num)
                               (v :num->num)))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (s :term))
                              (((((|->) :num->term->(num->term)->num->term)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (t :term)) (V :num->term))))))))
                        (((arith_pair :term->term->term)
                          (((arith_pair :term->term->term)
                            ((numeral :num->term)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           (((arith_pair :term->term->term)
                             ((V :num->term)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((V :num->term)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))))
                         (((arith_pair :term->term->term)
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))))))
                     ((((=) :num->num->bool)
                       (((termval :(num->num)->term->num)
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (a'' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (a' :num))
                           (((((|->) :num->num->(num->num)->num->num)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (a :num))
                            ((((o) :(term->num)->(num->term)->num->num)
                              ((termval :(num->num)->term->num)
                               (v :num->num)))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (s :term))
                              (((((|->) :num->term->(num->term)->num->term)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (t :term)) (V :num->term))))))))
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((termval :(num->num)->term->num)
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (a'' :num))
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (a' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (a :num))
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num)))
                            (((((|->) :num->term->(num->term)->num->term)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (s :term))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (t :term)) (V :num->term))))))))
                       (((arith_pair :term->term->term)
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))))))))))))
             (((?) :(num->bool)->bool)
              (\(a :num).
               (((?) :(num->bool)->bool)
                (\(a' :num).
                 (((?) :(num->bool)->bool)
                  (\(a'' :num).
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       (((termval :(num->num)->term->num)
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (a'' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (a' :num))
                           (((((|->) :num->num->(num->num)->num->num)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (a :num))
                            ((((o) :(term->num)->(num->term)->num->num)
                              ((termval :(num->num)->term->num)
                               (v :num->num)))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (s :term))
                              (((((|->) :num->term->(num->term)->num->term)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (t :term)) (V :num->term))))))))
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      (((termval :(num->num)->term->num)
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (a'' :num))
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (a' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (a :num))
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num)))
                            (((((|->) :num->term->(num->term)->num->term)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (s :term))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (t :term)) (V :num->term))))))))
                       (((arith_pair :term->term->term)
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))))))
                    ((((=) :num->num->bool)
                      (((termval :(num->num)->term->num)
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (a'' :num))
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (a' :num))
                          (((((|->) :num->num->(num->num)->num->num)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            (a :num))
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num)))
                            (((((|->) :num->term->(num->term)->num->term)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (s :term))
                             (((((|->) :num->term->(num->term)->num->term)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (t :term)) (V :num->term))))))))
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((termval :(num->num)->term->num)
                       (((((|->) :num->num->(num->num)->num->num)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         (a'' :num))
                        (((((|->) :num->num->(num->num)->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (a' :num))
                         (((((|->) :num->num->(num->num)->num->num)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num))))) (a :num))
                          ((((o) :(term->num)->(num->term)->num->num)
                            ((termval :(num->num)->term->num)
                             (v :num->num)))
                           (((((|->) :num->term->(num->term)->num->term)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))
                             (s :term))
                            (((((|->) :num->term->(num->term)->num->term)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (t :term)) (V :num->term))))))))
                      (((arith_pair :term->term->term)
                        (((arith_pair :term->term->term)
                          ((numeral :num->term)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))
                         (((arith_pair :term->term->term)
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))))))))))))))
          ((((PROV1 :(num->bool)->num->num->bool) (Ax :num->bool))
            (((termval :(num->num)->term->num) (v :num->num))
             (s :term)))
           (((termval :(num->num)->term->num) (v :num->num)) (t :term))))))))))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [arith_prov1; holds; HOLDS_FORMSUBST]),5;
|miz}));;

let FV_PROV1 = Miz3_inline.prove
 (`(!t. FV(A t) = FVT t) ==> !s t. FV(arith_prov1 A s t) = FVT(s) UNION FVT(t)`,
  ("@binding:Arithmetic/arithprov.ml:519:4:FV_PROV1:0", {miz|parameter A be term->form;
(!(t:term).
     (FV:form->num->bool) ((A:term->form) (t:term)) =
     (FVT:term->num->bool) (t:term))
==> (!(s:term) (t:term).
         (FV:form->num->bool)
         ((arith_prov1:(term->form)->term->term->form) (A:term->form)
          (s:term)
         (t:term)) =
         (FVT:term->num->bool) (s:term) UNION
         (FVT:term->num->bool) (t:term)) [1] by FV_TAC [arith_prov1; FV_AXIOM; FVT_NUMERAL; FVT_PAIR];
|miz}));;

let arith_prov = new_definition
 `arith_prov A n =
    formsubst ((0 |-> n) V)
        (arith_rtc (arith_prov1 A) (numeral 0)
                   (arith_pair (V 0) (numeral 0)))`;;

let ARITH_PROV = Miz3_inline.prove
 (`!Ax A. (!v t. holds v (A t) <=> Ax(termval v t))
          ==> !v n. holds v (arith_prov A n) <=> PROV Ax (termval v n)`,
  ("@binding:Arithmetic/arithprov.ml:529:4:ARITH_PROV:0", {miz|!(Ax:num->bool) (A:term->form).
    (!(v:num->num) (t:term).
         (holds:(num->num)->form->bool) (v:num->num)
         ((A:term->form) (t:term)) =
         (Ax:num->bool)
         ((termval:(num->num)->term->num) (v:num->num) (t:term)))
    ==> (!(v:num->num) (n:term).
             (holds:(num->num)->form->bool) (v:num->num)
             ((arith_prov:(term->form)->term->form) (A:term->form)
             (n:term)) =
             (PROV:(num->bool)->num->bool) (Ax:num->bool)
             ((termval:(num->num)->term->num) (v:num->num) (n:term))) [1]
proof
  !(A:term->form) (Ax:num->bool).
      (!(v:num->num) (t:term).
           (holds:(num->num)->form->bool) (v:num->num)
           ((A:term->form) (t:term)) =
           (Ax:num->bool)
           ((termval:(num->num)->term->num) (v:num->num) (t:term)))
      ==> (!(v:num->num) (n:term).
               (holds:(num->num)->form->bool) (v:num->num)
               ((arith_prov:(term->form)->term->form) (A:term->form)
               (n:term)) =
               (PROV:(num->bool)->num->bool) (Ax:num->bool)
               ((termval:(num->num)->term->num) (v:num->num) (n:term))) [2]
  proof
    let A be term->form;
    let Ax be num->bool;
    (!(v:num->num) (x:term) (y:term).
         (holds:(num->num)->form->bool) (v:num->num)
         ((arith_rtc:(term->term->form)->term->term->form)
          ((arith_prov1:(term->form)->term->term->form) (A:term->form))
          (x:term)
         (y:term)) =
         (RTC:(num->num->bool)->num->num->bool)
         ((PROV1:(num->bool)->num->num->bool) (Ax:num->bool))
         ((termval:(num->num)->term->num) (v:num->num) (x:term))
         ((termval:(num->num)->term->num) (v:num->num) (y:term)))
    ==> (!(v:num->num) (n:term).
             (holds:(num->num)->form->bool) (v:num->num)
             ((arith_prov:(term->form)->term->form) (A:term->form)
             (n:term)) =
             (PROV:(num->bool)->num->bool) (Ax:num->bool)
             ((termval:(num->num)->term->num) (v:num->num) (n:term))) [3]
    proof
      assume !(v:num->num) (x:term) (y:term).
                 (holds:(num->num)->form->bool) (v:num->num)
                 ((arith_rtc:(term->term->form)->term->term->form)
                  ((arith_prov1:(term->form)->term->term->form)
                  (A:term->form))
                  (x:term)
                 (y:term)) =
                 (RTC:(num->num->bool)->num->num->bool)
                 ((PROV1:(num->bool)->num->num->bool) (Ax:num->bool))
                 ((termval:(num->num)->term->num) (v:num->num)
                 (x:term))
                 ((termval:(num->num)->term->num) (v:num->num)
                 (y:term)) [4];
      !(v:num->num) (n:term).
          (RTC:(num->num->bool)->num->num->bool)
          ((PROV1:(num->bool)->num->num->bool) (Ax:num->bool))
          0
          ((NPAIR:num->num->num)
           ((termval:(num->num)->term->num) (v:num->num) (n:term))
          0) =
          (PROV:(num->bool)->num->bool) (Ax:num->bool)
          ((termval:(num->num)->term->num) (v:num->num) (n:term)) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [PROV]),4;
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(n :term).
          ((((=) :bool->bool->bool)
            ((((RTC :(num->num->bool)->num->num->bool)
               ((PROV1 :(num->bool)->num->num->bool) (Ax :num->bool)))
              (((termval :(num->num)->term->num)
                ((((o) :(term->num)->(num->term)->num->num)
                  ((termval :(num->num)->term->num) (v :num->num)))
                 (((((|->) :num->term->(num->term)->num->term)
                    ((NUMERAL :num->num) (_0 :num))) (n :term))
                  (V :num->term))))
               ((numeral :num->term) ((NUMERAL :num->num) (_0 :num)))))
             (((termval :(num->num)->term->num)
               ((((o) :(term->num)->(num->term)->num->num)
                 ((termval :(num->num)->term->num) (v :num->num)))
                (((((|->) :num->term->(num->term)->num->term)
                   ((NUMERAL :num->num) (_0 :num))) (n :term))
                 (V :num->term))))
              (((arith_pair :term->term->term)
                ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
               ((numeral :num->term) ((NUMERAL :num->num) (_0 :num)))))))
           (((PROV :(num->bool)->num->bool) (Ax :num->bool))
            (((termval :(num->num)->term->num) (v :num->num))
             (n :term)))))))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [termval; valmod; o_DEF; TERMVAL_NUMERAL; ARITH_PAIR]),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [arith_prov; HOLDS_FORMSUBST]),4,6;
    (!(v:num->num) (x:term) (y:term).
         (holds:(num->num)->form->bool) (v:num->num)
         ((arith_rtc:(term->term->form)->term->term->form)
          (\(s:term) (t:term).
               (arith_prov1:(term->form)->term->term->form)
               (A:term->form)
               (s:term)
               (t:term))
          (x:term)
         (y:term)) =
         (RTC:(num->num->bool)->num->num->bool)
         (\(_206133:num) (_206134:num).
              (PROV1:(num->bool)->num->num->bool) (Ax:num->bool)
              (_206133:num)
              (_206134:num))
         ((termval:(num->num)->term->num) (v:num->num) (x:term))
         ((termval:(num->num)->term->num) (v:num->num) (y:term)))
    ==> (!(v:num->num) (n:term).
             (holds:(num->num)->form->bool) (v:num->num)
             ((arith_prov:(term->form)->term->form) (A:term->form)
             (n:term)) =
             (PROV:(num->bool)->num->bool) (Ax:num->bool)
             ((termval:(num->num)->term->num) (v:num->num) (n:term))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (TOP_DEPTH_CONV ETA_CONV)),3;
    (!(v:num->num) (s:term) (t:term).
         (holds:(num->num)->form->bool) (v:num->num)
         ((arith_prov1:(term->form)->term->term->form) (A:term->form)
          (s:term)
         (t:term)) =
         (PROV1:(num->bool)->num->num->bool) (Ax:num->bool)
         ((termval:(num->num)->term->num) (v:num->num) (s:term))
         ((termval:(num->num)->term->num) (v:num->num) (t:term)))
    ==> (!(v:num->num) (n:term).
             (holds:(num->num)->form->bool) (v:num->num)
             ((arith_prov:(term->form)->term->form) (A:term->form)
             (n:term)) =
             (PROV:(num->bool)->num->bool) (Ax:num->bool)
             ((termval:(num->num)->term->num) (v:num->num) (n:term))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP ARITH_RTC))),7;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP ARITH_PROV1))),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FV_PROV = Miz3_inline.prove
 (`(!t. FV(A t) = FVT t) ==> !t. FV(arith_prov A t) = FVT t`,
  ("@binding:Arithmetic/arithprov.ml:539:4:FV_PROV:0", {miz|parameter A be term->form;
(!(t:term).
     (FV:form->num->bool) ((A:term->form) (t:term)) =
     (FVT:term->num->bool) (t:term))
==> (!(t:term).
         (FV:form->num->bool)
         ((arith_prov:(term->form)->term->form) (A:term->form)
         (t:term)) =
         (FVT:term->num->bool) (t:term)) [1] by FV_TAC [arith_prov; FV_PROV1; FV_RTC; FVT_NUMERAL; FVT_PAIR];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Our final conclusion.                                                     *)
(* ------------------------------------------------------------------------- *)

let PROV_DEFINABLE = Miz3_inline.prove
 (`!Ax. definable {gform p | p IN Ax} ==> definable {gform p | Ax |-- p}`,
  ("@binding:Arithmetic/arithprov.ml:547:4:PROV_DEFINABLE:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(Ax :form->bool).
  ((((==>) :bool->bool->bool)
    ((definable :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(form->bool)->bool)
        (\(p :form).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((IN) :form->(form->bool)->bool) (p :form))
            (Ax :form->bool))) ((gform :form->num) (p :form)))))))))
   ((definable :(num->bool)->bool)
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(form->bool)->bool)
       (\(p :form).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
           (p :form))) ((gform :form->num) (p :form))))))))))) [1]
proof
  let Ax be form->bool;
  (((!) :(form->bool)->bool)
   (\(A :form).
    (((!) :(num->bool)->bool)
     (\(x :num).
      ((((==>) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num)) (A :form)))
           (((?) :(form->bool)->bool)
            (\(p :form).
             ((((/\) :bool->bool->bool)
               ((((IN) :form->(form->bool)->bool) (p :form))
                (Ax :form->bool)))
              ((((=) :num->num->bool) ((v :num->num) (x :num)))
               ((gform :form->num) (p :form))))))))))
       (((?) :(form->bool)->bool)
        (\(p :form).
         (((?) :(num->bool)->bool)
          (\(x :num).
           (((!) :((num->num)->bool)->bool)
            (\(v :num->num).
             ((((=) :bool->bool->bool)
               (((holds :(num->num)->form->bool) (v :num->num))
                (p :form)))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
                   (p :form)))
                 ((((=) :num->num->bool) ((v :num->num) (x :num)))
                  ((gform :form->num) (p :form)))))))))))))))))) [2]
  proof
    let A be form;
    let x be num;
    assume !(v:num->num).
               (holds:(num->num)->form->bool) (v:num->num) (A:form) =
               (?(p:form).
                    (p:form) IN (Ax:form->bool) /\
                    (v:num->num) (x:num) = (gform:form->num) (p:form)) [3];
    (((!) :((num->num)->bool)->bool)
    (\(v :num->num).
    (((!) :(term->bool)->bool)
    (\(t :term).
    ((((=) :bool->bool->bool)
    (((?) :(form->bool)->bool)
    (\(p :form).
    ((((/\) :bool->bool->bool)
    ((((IN) :form->(form->bool)->bool) (p :form)) (Ax :form->bool)))
    ((((=) :num->num->bool)
     (((((o) :(term->num)->(num->term)->num->num)
        ((termval :(num->num)->term->num) (v :num->num)))
       (((((|->) :num->term->(num->term)->num->term) (x :num))
         (t :term)) (V :num->term))) (x :num)))
    ((gform :form->num) (p :form)))))))
    ((((IMAGE :(form->num)->(form->bool)->num->bool) (gform :form->num))
    (Ax :form->bool))
    (((termval :(num->num)->term->num) (v :num->num)) (t :term)))))))) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [o_THM; VALMOD_BASIC; IMAGE; IN_ELIM_THM]),3;
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((=) :bool->bool->bool)
          (((holds :(num->num)->form->bool) (v :num->num))
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (x :num))
               (t :term)) (V :num->term))) (A :form))))
         ((((IMAGE :(form->num)->(form->bool)->num->bool)
            (gform :form->num)) (Ax :form->bool))
          (((termval :(num->num)->term->num) (v :num->num)) (t :term)))))))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [HOLDS_FORMSUBST]),3,4;
    ((((==>) :bool->bool->bool)
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(n :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             (((arith_prov :(term->form)->term->form)
               (\(t :term).
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (x :num)) (t :term)) (V :num->term))) (A :form))))
              (n :term))))
           (((?) :(form->bool)->bool)
            (\(p :form).
             ((((/\) :bool->bool->bool)
               ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
                (p :form)))
              ((((=) :num->num->bool) ((gform :form->num) (p :form)))
               (((termval :(num->num)->term->num) (v :num->num))
                (n :term))))))))))))
     (((?) :(form->bool)->bool)
      (\(p :form).
       (((?) :(num->bool)->bool)
        (\(x :num).
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           ((((=) :bool->bool->bool)
             (((holds :(num->num)->form->bool) (v :num->num))
              (p :form)))
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
                 (p :form)))
               ((((=) :num->num->bool) ((v :num->num) (x :num)))
                ((gform :form->num) (p :form)))))))))))))) [6]
    proof
      assume (((!) :((num->num)->bool)->bool)
              (\(v :num->num).
               (((!) :(term->bool)->bool)
                (\(n :term).
                 ((((=) :bool->bool->bool)
                   (((holds :(num->num)->form->bool) (v :num->num))
                    (((arith_prov :(term->form)->term->form)
                      (\(t :term).
                       (((formsubst :(num->term)->form->form)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) (t :term)) (V :num->term)))
                        (A :form)))) (n :term))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((|--) :(form->bool)->form->bool)
                        (Ax :form->bool)) (p :form)))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form)))
                      (((termval :(num->num)->term->num) (v :num->num))
                       (n :term))))))))))) [7];
      (((?) :(num->bool)->bool)
       (\(x' :num).
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          ((((=) :bool->bool->bool)
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
                 (p :form)))
               ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                ((v :num->num) (x :num)))))))
           (((?) :(form->bool)->bool)
            (\(p :form).
             ((((/\) :bool->bool->bool)
               ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
                (p :form)))
              ((((=) :num->num->bool) ((v :num->num) (x' :num)))
               ((gform :form->num) (p :form))))))))))) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),3,7;
      (((?) :(num->bool)->bool)
       (\(x' :num).
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             (((arith_prov :(term->form)->term->form)
               (\(t :term).
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (x :num)) (t :term)) (V :num->term))) (A :form))))
              ((V :num->term) (x :num)))))
           (((?) :(form->bool)->bool)
            (\(p :form).
             ((((/\) :bool->bool->bool)
               ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
                (p :form)))
              ((((=) :num->num->bool) ((v :num->num) (x' :num)))
               ((gform :form->num) (p :form))))))))))) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [termval]),3,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "arith_prov (\\t. formsubst ((x |-> t) V) A) (V x)")),3,7,9;
    ((((==>) :bool->bool->bool)
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(n :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             (((arith_prov :(term->form)->term->form)
               (\(t :term).
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (x :num)) (t :term)) (V :num->term))) (A :form))))
              (n :term))))
           (((PROV :(num->bool)->num->bool)
             (((IMAGE :(form->num)->(form->bool)->num->bool)
               (gform :form->num)) (Ax :form->bool)))
            (((termval :(num->num)->term->num) (v :num->num))
             (n :term)))))))))
     (((?) :(form->bool)->bool)
      (\(p :form).
       (((?) :(num->bool)->bool)
        (\(x :num).
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           ((((=) :bool->bool->bool)
             (((holds :(num->num)->form->bool) (v :num->num))
              (p :form)))
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
                 (p :form)))
               ((((=) :num->num->bool) ((v :num->num) (x :num)))
                ((gform :form->num) (p :form)))))))))))))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PROV_THM_STRONG]),3,6;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((!) :(term->bool)->bool)
           (\(t :term).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (x :num)) (t :term)) (V :num->term))) (A :form))))
             ((((IMAGE :(form->num)->(form->bool)->num->bool)
                (gform :form->num)) (Ax :form->bool))
              (((termval :(num->num)->term->num) (v :num->num))
               (t :term)))))))))
       (((!) :((num->num)->bool)->bool)
        (\(v :num->num).
         (((!) :(term->bool)->bool)
          (\(n :term).
           ((((=) :bool->bool->bool)
             (((holds :(num->num)->form->bool) (v :num->num))
              (((arith_prov :(term->form)->term->form)
                (\(t :term).
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (x :num)) (t :term)) (V :num->term))) (A :form))))
               (n :term))))
            (((PROV :(num->bool)->num->bool)
              (((IMAGE :(form->num)->(form->bool)->num->bool)
                (gform :form->num)) (Ax :form->bool)))
             (((termval :(num->num)->term->num) (v :num->num))
              (n :term))))))))))
     (((?) :(form->bool)->bool)
      (\(p :form).
       (((?) :(num->bool)->bool)
        (\(x :num).
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           ((((=) :bool->bool->bool)
             (((holds :(num->num)->form->bool) (v :num->num))
              (p :form)))
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
                 (p :form)))
               ((((=) :num->num->bool) ((v :num->num) (x :num)))
                ((gform :form->num) (p :form)))))))))))))) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),3,5,10;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((!) :(term->bool)->bool)
           (\(t :term).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               ((\(t :term).
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (x :num)) (t :term)) (V :num->term))) (A :form)))
                (t :term))))
             ((((IMAGE :(form->num)->(form->bool)->num->bool)
                (gform :form->num)) (Ax :form->bool))
              (((termval :(num->num)->term->num) (v :num->num))
               (t :term)))))))))
       (((!) :((num->num)->bool)->bool)
        (\(v :num->num).
         (((!) :(term->bool)->bool)
          (\(n :term).
           ((((=) :bool->bool->bool)
             (((holds :(num->num)->form->bool) (v :num->num))
              (((arith_prov :(term->form)->term->form)
                (\(t :term).
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (x :num)) (t :term)) (V :num->term))) (A :form))))
               (n :term))))
            (((PROV :(num->bool)->num->bool)
              (((IMAGE :(form->num)->(form->bool)->num->bool)
                (gform :form->num)) (Ax :form->bool)))
             (((termval :(num->num)->term->num) (v :num->num))
              (n :term))))))))))
     (((?) :(form->bool)->bool)
      (\(p :form).
       (((?) :(num->bool)->bool)
        (\(x :num).
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           ((((=) :bool->bool->bool)
             (((holds :(num->num)->form->bool) (v :num->num))
              (p :form)))
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
                 (p :form)))
               ((((=) :num->num->bool) ((v :num->num) (x :num)))
                ((gform :form->num) (p :form)))))))))))))) [12]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),3,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL
     [parse_term "IMAGE gform Ax";
     parse_term "\\t. formsubst ((x |-> t) V) A"] ARITH_PROV)),3,12;
  ((((==>) :bool->bool->bool)
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(num->bool)->bool)
       (\(x :num).
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num)) (p :form)))
           (((?) :(form->bool)->bool)
            (\(p :form).
             ((((/\) :bool->bool->bool)
               ((((IN) :form->(form->bool)->bool) (p :form))
                (Ax :form->bool)))
              ((((=) :num->num->bool) ((v :num->num) (x :num)))
               ((gform :form->num) (p :form))))))))))))))
   (((?) :(form->bool)->bool)
    (\(p :form).
     (((?) :(num->bool)->bool)
      (\(x :num).
       (((!) :((num->num)->bool)->bool)
        (\(v :num->num).
         ((((=) :bool->bool->bool)
           (((holds :(num->num)->form->bool) (v :num->num)) (p :form)))
          (((?) :(form->bool)->bool)
           (\(p :form).
            ((((/\) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
               (p :form)))
             ((((=) :num->num->bool) ((v :num->num) (x :num)))
              ((gform :form->num) (p :form)))))))))))))) [13]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "A:form") (X_CHOOSE_TAC (parse_term "x:num")))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [definable; IN_ELIM_THM]),13;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The crudest conclusion: truth undefinable, provability not, so:           *)
(* ------------------------------------------------------------------------- *)

let GODEL_CRUDE = Miz3_inline.prove
 (`!Ax. definable {gform p | p IN Ax} ==> ?p. ~(arithtrue p <=> Ax |-- p)`,
  ("@binding:Arithmetic/arithprov.ml:565:4:GODEL_CRUDE:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(Ax :form->bool).
  ((((==>) :bool->bool->bool)
    ((definable :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(form->bool)->bool)
        (\(p :form).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((IN) :form->(form->bool)->bool) (p :form))
            (Ax :form->bool))) ((gform :form->num) (p :form)))))))))
   (((?) :(form->bool)->bool)
    (\(p :form).
     (((~) :bool->bool)
      ((((=) :bool->bool->bool) ((arithtrue :form->bool) (p :form)))
       ((((|--) :(form->bool)->form->bool) (Ax :form->bool)) (p :form))))))))) [1]
proof
  let Ax be form->bool;
  assume (definable:(num->bool)->bool)
         {(gform:form->num) (p:form) | (p:form) IN (Ax:form->bool)} [2];
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     (((?) :(form->bool)->bool)
      (\(p :form).
       (((~) :bool->bool)
        ((((=) :bool->bool->bool) ((arithtrue :form->bool) (p :form)))
         ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
          (p :form))))))))
   ((((=) :bool->bool->bool)
     ((definable :(num->bool)->bool)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(form->bool)->bool)
         (\(p :form).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
             (p :form))) ((gform :form->num) (p :form)))))))))
    ((definable :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(form->bool)->bool)
        (\(p :form).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((arithtrue :form->bool) (p :form)))
          ((gform :form->num) (p :form)))))))))) [3]
    from SIMP_TAC [NOT_EXISTS_THM];
  ((((==>) :bool->bool->bool)
    ((definable :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(form->bool)->bool)
        (\(p :form).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
            (p :form))) ((gform :form->num) (p :form)))))))))
   ((((==>) :bool->bool->bool)
     (((~) :bool->bool)
      ((definable :(num->bool)->bool)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(form->bool)->bool)
          (\(p :form).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((arithtrue :form->bool) (p :form)))
            ((gform :form->num) (p :form))))))))))
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((~) :bool->bool)
       ((((=) :bool->bool->bool) ((arithtrue :form->bool) (p :form)))
        ((((|--) :(form->bool)->form->bool) (Ax :form->bool))
         (p :form)))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(~c ==> (a <=> b)) ==> a ==> ~b ==> c"))),3;
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((definable :(num->bool)->bool)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(form->bool)->bool)
         (\(p :form).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((arithtrue :form->bool) (p :form)))
           ((gform :form->num) (p :form))))))))))
   (((?) :(form->bool)->bool)
    (\(p :form).
     (((~) :bool->bool)
      ((((=) :bool->bool->bool) ((arithtrue :form->bool) (p :form)))
       ((((|--) :(form->bool)->form->bool) (Ax :form->bool)) (p :form))))))) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PROV_DEFINABLE))),2,4;
qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC TARSKI_THEOREM),2,5;
|miz}));;

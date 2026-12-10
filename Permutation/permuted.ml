(* ========================================================================= *)
(*  Permuted lists.                                                          *)
(*                                                                           *)
(*  Author: Marco Maggesi                                                    *)
(*          University of Florence, Italy                                    *)
(*          http://www.math.unifi.it/~maggesi/                               *)
(*                                                                           *)
(*          (c) Copyright, Marco Maggesi, 2005-2007                          *)
(* ========================================================================= *)

needs "Permutation/morelist.ml";;

parse_as_infix("PERMUTED",(12,"right"));;

(* ------------------------------------------------------------------------- *)
(*  Permuted lists.                                                          *)
(* ------------------------------------------------------------------------- *)

let PERMUTED_RULES, PERMUTED_INDUCT, PERMUTED_CASES =
  new_inductive_definition
  `[] PERMUTED [] /\
   (!h t1 t2. t1 PERMUTED t2 ==> h :: t1 PERMUTED h :: t2) /\
   (!l1 l2 l3. l1 PERMUTED l2 /\ l2 PERMUTED l3 ==> l1 PERMUTED l3) /\
   (!x y t. x :: y :: t PERMUTED y :: x :: t)`;;

let PERMUTED_INDUCT_STRONG =
  (Miz3_inline.theorem "@binding:Permutation/permuted.ml:26:4:PERMUTED_INDUCT_STRONG:0" {miz|!(PERMUTED':(?143993)list->(?143993)list->bool).
    (PERMUTED':(?143993)list->(?143993)list->bool) [] [] /\
    (!(h:?143993) (t1:(?143993)list) (t2:(?143993)list).
         (t1:(?143993)list) PERMUTED (t2:(?143993)list) /\
         (PERMUTED':(?143993)list->(?143993)list->bool)
         (t1:(?143993)list)
         (t2:(?143993)list)
         ==> (PERMUTED':(?143993)list->(?143993)list->bool)
             ((CONS:?143993->(?143993)list->(?143993)list) (h:?143993)
             (t1:(?143993)list))
             ((CONS:?143993->(?143993)list->(?143993)list) (h:?143993)
             (t2:(?143993)list))) /\
    (!(l1:(?143993)list) (l2:(?143993)list) (l3:(?143993)list).
         ((l1:(?143993)list) PERMUTED (l2:(?143993)list) /\
          (PERMUTED':(?143993)list->(?143993)list->bool)
          (l1:(?143993)list)
          (l2:(?143993)list)) /\
         (l2:(?143993)list) PERMUTED (l3:(?143993)list) /\
         (PERMUTED':(?143993)list->(?143993)list->bool)
         (l2:(?143993)list)
         (l3:(?143993)list)
         ==> (PERMUTED':(?143993)list->(?143993)list->bool)
             (l1:(?143993)list)
             (l3:(?143993)list)) /\
    (!(x:?143993) (y:?143993) (t:(?143993)list).
         (PERMUTED':(?143993)list->(?143993)list->bool)
         ((CONS:?143993->(?143993)list->(?143993)list) (x:?143993)
         ((CONS:?143993->(?143993)list->(?143993)list) (y:?143993)
         (t:(?143993)list)))
         ((CONS:?143993->(?143993)list->(?143993)list) (y:?143993)
         ((CONS:?143993->(?143993)list->(?143993)list) (x:?143993)
         (t:(?143993)list))))
    ==> (!(a0:(?143993)list) (a1:(?143993)list).
             (a0:(?143993)list) PERMUTED (a1:(?143993)list)
             ==> (PERMUTED':(?143993)list->(?143993)list->bool)
                 (a0:(?143993)list)
                 (a1:(?143993)list)) [1] by MIZ3_HOL_RULE (derive_strong_induction (PERMUTED_RULES, PERMUTED_INDUCT));
|miz});;

let PERMUTED_RFL = Miz3_inline.prove
  (`!l. l PERMUTED l`,
   ("@binding:Permutation/permuted.ml:29:4:PERMUTED_RFL:0", {miz|!(l:(?144014)list). (l:(?144014)list) PERMUTED (l:(?144014)list) [1]
proof
  ((((PERMUTED) :(?144014)list->(?144014)list->bool)
    (NIL :(?144014)list)) (NIL :(?144014)list)) [2]
    by ASM_SIMP_TAC [PERMUTED_RULES];
  !(h:?144014) (t:(?144014)list).
      (t:(?144014)list) PERMUTED (t:(?144014)list)
      ==> (CONS:?144014->(?144014)list->(?144014)list) (h:?144014)
          (t:(?144014)list) PERMUTED
          (CONS:?144014->(?144014)list->(?144014)list) (h:?144014)
          (t:(?144014)list) [3]
  proof
    let h be ?144014;
    let t be (?144014)list;
    assume (t:(?144014)list) PERMUTED (t:(?144014)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [PERMUTED_RULES]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let PERMUTED_SYM = Miz3_inline.prove
  (`!(xs:A list) l2. xs PERMUTED l2 <=> l2 PERMUTED xs`,
   ("@binding:Permutation/permuted.ml:33:4:PERMUTED_SYM:0", {miz|!(xs:(A)list) (l2:(A)list).
    ((xs:(A)list) PERMUTED (l2:(A)list)) =
    ((l2:(A)list) PERMUTED (xs:(A)list)) [1]
proof
  ((((/\) :bool->bool->bool)
    ((((PERMUTED) :(A)list->(A)list->bool) (NIL :(A)list))
     (NIL :(A)list)))
   ((((/\) :bool->bool->bool)
     (((!) :(A->bool)->bool)
      (\(h :A).
       (((!) :((A)list->bool)->bool)
        (\(t1 :(A)list).
         (((!) :((A)list->bool)->bool)
          (\(t2 :(A)list).
           ((((==>) :bool->bool->bool)
             ((((PERMUTED) :(A)list->(A)list->bool) (t2 :(A)list))
              (t1 :(A)list)))
            ((((PERMUTED) :(A)list->(A)list->bool)
              (((CONS :A->(A)list->(A)list) (h :A)) (t2 :(A)list)))
             (((CONS :A->(A)list->(A)list) (h :A)) (t1 :(A)list)))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :((A)list->bool)->bool)
       (\(l1 :(A)list).
        (((!) :((A)list->bool)->bool)
         (\(l2 :(A)list).
          (((!) :((A)list->bool)->bool)
           (\(l3 :(A)list).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((PERMUTED) :(A)list->(A)list->bool) (l2 :(A)list))
                 (l1 :(A)list)))
               ((((PERMUTED) :(A)list->(A)list->bool) (l3 :(A)list))
                (l2 :(A)list))))
             ((((PERMUTED) :(A)list->(A)list->bool) (l3 :(A)list))
              (l1 :(A)list))))))))))
     (((!) :(A->bool)->bool)
      (\(x :A).
       (((!) :(A->bool)->bool)
        (\(y :A).
         (((!) :((A)list->bool)->bool)
          (\(t :(A)list).
           ((((PERMUTED) :(A)list->(A)list->bool)
             (((CONS :A->(A)list->(A)list) (y :A))
              (((CONS :A->(A)list->(A)list) (x :A)) (t :(A)list))))
            (((CONS :A->(A)list->(A)list) (x :A))
             (((CONS :A->(A)list->(A)list) (y :A)) (t :(A)list))))))))))))) [2]
    by ASM_MESON_TAC [PERMUTED_RULES];
  !(xs:(A)list) (l2:(A)list).
      (xs:(A)list) PERMUTED (l2:(A)list)
      ==> (l2:(A)list) PERMUTED (xs:(A)list) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC PERMUTED_INDUCT),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SUFFICE_TAC []
  (parse_term "!(xs:A list) l2. xs PERMUTED l2 ==> l2 PERMUTED xs")),3;
|miz}));;

let PERMUTED_TRS = Miz3_inline.prove
  (`!xs l2 l3. xs PERMUTED l2 /\ l2 PERMUTED l3 ==> xs PERMUTED l3`,
   ("@binding:Permutation/permuted.ml:39:4:PERMUTED_TRS:0", {miz|!(xs:(?144068)list) (l2:(?144068)list) (l3:(?144068)list).
    (xs:(?144068)list) PERMUTED (l2:(?144068)list) /\
    (l2:(?144068)list) PERMUTED (l3:(?144068)list)
    ==> (xs:(?144068)list) PERMUTED (l3:(?144068)list) [1] by MESON_TAC [PERMUTED_RULES];
|miz}));;

let PERMUTED_TRS_TAC tm : tactic =
  MATCH_MP_TAC PERMUTED_TRS THEN EXISTS_TAC tm THEN CONJ_TAC ;;

let PERMUTED_TAIL_IMP = Miz3_inline.prove
  (`!h t1 t2. t1 PERMUTED t2 ==> h :: t1 PERMUTED h :: t2`,
   ("@binding:Permutation/permuted.ml:46:4:PERMUTED_TAIL_IMP:0", {miz|!(h:?144100) (t1:(?144100)list) (t2:(?144100)list).
    (t1:(?144100)list) PERMUTED (t2:(?144100)list)
    ==> (CONS:?144100->(?144100)list->(?144100)list) (h:?144100)
        (t1:(?144100)list) PERMUTED
        (CONS:?144100->(?144100)list->(?144100)list) (h:?144100)
        (t2:(?144100)list) [1] by SIMP_TAC [PERMUTED_RULES];
|miz}));;

let PERMUTED_MAP = Miz3_inline.prove
  (`!f l1 l2. l1 PERMUTED l2 ==>  MAP f l1 PERMUTED MAP f l2`,
   ("@binding:Permutation/permuted.ml:50:4:PERMUTED_MAP:0", {miz|!(f:?144123->?144134) (l1:(?144123)list) (l2:(?144123)list).
    (l1:(?144123)list) PERMUTED (l2:(?144123)list)
    ==> (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
        (f:?144123->?144134)
        (l1:(?144123)list) PERMUTED
        (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
        (f:?144123->?144134)
        (l2:(?144123)list) [1]
proof
  let f be ?144123->?144134;
  (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
  (f:?144123->?144134)
  [] PERMUTED
  (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
  (f:?144123->?144134)
  [] /\
  (!(h:?144123) (t1:(?144123)list) (t2:(?144123)list).
       (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
       (f:?144123->?144134)
       (t1:(?144123)list) PERMUTED
       (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
       (f:?144123->?144134)
       (t2:(?144123)list)
       ==> (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
           (f:?144123->?144134)
           ((CONS:?144123->(?144123)list->(?144123)list) (h:?144123)
           (t1:(?144123)list)) PERMUTED
           (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
           (f:?144123->?144134)
           ((CONS:?144123->(?144123)list->(?144123)list) (h:?144123)
           (t2:(?144123)list))) /\
  (!(l1:(?144123)list) (l2:(?144123)list) (l3:(?144123)list).
       (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
       (f:?144123->?144134)
       (l1:(?144123)list) PERMUTED
       (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
       (f:?144123->?144134)
       (l2:(?144123)list) /\
       (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
       (f:?144123->?144134)
       (l2:(?144123)list) PERMUTED
       (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
       (f:?144123->?144134)
       (l3:(?144123)list)
       ==> (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
           (f:?144123->?144134)
           (l1:(?144123)list) PERMUTED
           (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
           (f:?144123->?144134)
           (l3:(?144123)list)) /\
  (!(x:?144123) (y:?144123) (t:(?144123)list).
       (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
       (f:?144123->?144134)
       ((CONS:?144123->(?144123)list->(?144123)list) (x:?144123)
       ((CONS:?144123->(?144123)list->(?144123)list) (y:?144123)
       (t:(?144123)list))) PERMUTED
       (MAP:(?144123->?144134)->(?144123)list->(?144134)list)
       (f:?144123->?144134)
       ((CONS:?144123->(?144123)list->(?144123)list) (y:?144123)
       ((CONS:?144123->(?144123)list->(?144123)list) (x:?144123)
       (t:(?144123)list)))) [2] by REWRITE_TAC [MAP; PERMUTED_RULES];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC PERMUTED_INDUCT),2;
|miz}));;

let PERMUTED_LENGTH = Miz3_inline.prove
  (`!l1 l2. l1 PERMUTED l2 ==> LENGTH l1 = LENGTH l2`,
   ("@binding:Permutation/permuted.ml:55:4:PERMUTED_LENGTH:0", {miz|!(l1:(?144148)list) (l2:(?144148)list).
    (l1:(?144148)list) PERMUTED (l2:(?144148)list)
    ==> (LENGTH:(?144148)list->num) (l1:(?144148)list) =
        (LENGTH:(?144148)list->num) (l2:(?144148)list) [1]
proof
  (LENGTH:(?144148)list->num) [] = (LENGTH:(?144148)list->num) [] [2]
    by ASM_REWRITE_TAC [LENGTH];
  !(t1:(?144148)list) (t2:(?144148)list) (h:?144148).
      (LENGTH:(?144148)list->num) (t1:(?144148)list) =
      (LENGTH:(?144148)list->num) (t2:(?144148)list)
      ==> (LENGTH:(?144148)list->num)
          ((CONS:?144148->(?144148)list->(?144148)list) (h:?144148)
          (t1:(?144148)list)) =
          (LENGTH:(?144148)list->num)
          ((CONS:?144148->(?144148)list->(?144148)list) (h:?144148)
          (t2:(?144148)list)) [3]
  proof
    let t1 t2 be (?144148)list;
    let h be ?144148;
    assume (LENGTH:(?144148)list->num) (t1:(?144148)list) =
           (LENGTH:(?144148)list->num) (t2:(?144148)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LENGTH]),4;
  !(l2:(?144148)list) (l1:(?144148)list) (l3:(?144148)list).
      (LENGTH:(?144148)list->num) (l2:(?144148)list) =
      (LENGTH:(?144148)list->num) (l3:(?144148)list)
      ==> (LENGTH:(?144148)list->num) (l1:(?144148)list) =
          (LENGTH:(?144148)list->num) (l2:(?144148)list)
      ==> (LENGTH:(?144148)list->num) (l1:(?144148)list) =
          (LENGTH:(?144148)list->num) (l3:(?144148)list) [5]
  proof
    let l2 l1 l3 be (?144148)list;
    assume (LENGTH:(?144148)list->num) (l2:(?144148)list) =
           (LENGTH:(?144148)list->num) (l3:(?144148)list) [6];
    assume (LENGTH:(?144148)list->num) (l1:(?144148)list) =
           (LENGTH:(?144148)list->num) (l2:(?144148)list) [7];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LENGTH]),7,6;
  !(y:?144148) (x:?144148) (t:(?144148)list).
      (LENGTH:(?144148)list->num)
      ((CONS:?144148->(?144148)list->(?144148)list) (x:?144148)
      ((CONS:?144148->(?144148)list->(?144148)list) (y:?144148)
      (t:(?144148)list))) =
      (LENGTH:(?144148)list->num)
      ((CONS:?144148->(?144148)list->(?144148)list) (y:?144148)
      ((CONS:?144148->(?144148)list->(?144148)list) (x:?144148)
      (t:(?144148)list))) [8]
  proof
    let y x be ?144148;
    let t be (?144148)list;
  qed by ASM_REWRITE_TAC [LENGTH];
  (LENGTH:(?144148)list->num) [] = (LENGTH:(?144148)list->num) [] /\
  (!(h:?144148) (t1:(?144148)list) (t2:(?144148)list).
       (LENGTH:(?144148)list->num) (t1:(?144148)list) =
       (LENGTH:(?144148)list->num) (t2:(?144148)list)
       ==> (LENGTH:(?144148)list->num)
           ((CONS:?144148->(?144148)list->(?144148)list) (h:?144148)
           (t1:(?144148)list)) =
           (LENGTH:(?144148)list->num)
           ((CONS:?144148->(?144148)list->(?144148)list) (h:?144148)
           (t2:(?144148)list))) /\
  (!(l1:(?144148)list) (l2:(?144148)list) (l3:(?144148)list).
       (LENGTH:(?144148)list->num) (l1:(?144148)list) =
       (LENGTH:(?144148)list->num) (l2:(?144148)list) /\
       (LENGTH:(?144148)list->num) (l2:(?144148)list) =
       (LENGTH:(?144148)list->num) (l3:(?144148)list)
       ==> (LENGTH:(?144148)list->num) (l1:(?144148)list) =
           (LENGTH:(?144148)list->num) (l3:(?144148)list)) /\
  (!(x:?144148) (y:?144148) (t:(?144148)list).
       (LENGTH:(?144148)list->num)
       ((CONS:?144148->(?144148)list->(?144148)list) (x:?144148)
       ((CONS:?144148->(?144148)list->(?144148)list) (y:?144148)
       (t:(?144148)list))) =
       (LENGTH:(?144148)list->num)
       ((CONS:?144148->(?144148)list->(?144148)list) (y:?144148)
       ((CONS:?144148->(?144148)list->(?144148)list) (x:?144148)
       (t:(?144148)list)))) [9]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,3,5,8;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC PERMUTED_INDUCT),9;
|miz}));;

let PERMUTED_SWAP_HEAD = Miz3_inline.prove
  (`!a b l. a :: b :: l PERMUTED b :: a :: l`,
   ("@binding:Permutation/permuted.ml:60:4:PERMUTED_SWAP_HEAD:0", {miz|!(a:?144182) (b:?144182) (l:(?144182)list).
    (CONS:?144182->(?144182)list->(?144182)list) (a:?144182)
    ((CONS:?144182->(?144182)list->(?144182)list) (b:?144182)
    (l:(?144182)list)) PERMUTED
    (CONS:?144182->(?144182)list->(?144182)list) (b:?144182)
    ((CONS:?144182->(?144182)list->(?144182)list) (a:?144182)
    (l:(?144182)list)) [1] by REWRITE_TAC [PERMUTED_RULES];
|miz}));;

let PERMUTED_MEM = Miz3_inline.prove
  (`!(a:A) l1 l2. l1 PERMUTED l2 ==> (MEM a l1 <=> MEM a l2)`,
   ("@binding:Permutation/permuted.ml:64:4:PERMUTED_MEM:0", {miz|!(a:A) (l1:(A)list) (l2:(A)list).
    (l1:(A)list) PERMUTED (l2:(A)list)
    ==> (MEM:A->(A)list->bool) (a:A) (l1:(A)list) =
        (MEM:A->(A)list->bool) (a:A) (l2:(A)list) [1]
proof
  let a be A;
  !(t1:(A)list) (t2:(A)list) (h:A).
      (MEM:A->(A)list->bool) (a:A) (t1:(A)list) =
      (MEM:A->(A)list->bool) (a:A) (t2:(A)list)
      ==> ((a:A) = (h:A) \/ (MEM:A->(A)list->bool) (a:A) (t1:(A)list)) =
          ((a:A) = (h:A) \/ (MEM:A->(A)list->bool) (a:A) (t2:(A)list)) [2]
  proof
    let t1 t2 be (A)list;
    let h be A;
    assume (MEM:A->(A)list->bool) (a:A) (t1:(A)list) =
           (MEM:A->(A)list->bool) (a:A) (t2:(A)list) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(l2:(A)list) (l1:(A)list) (l3:(A)list).
      (MEM:A->(A)list->bool) (a:A) (l2:(A)list) =
      (MEM:A->(A)list->bool) (a:A) (l3:(A)list)
      ==> (MEM:A->(A)list->bool) (a:A) (l1:(A)list) =
          (MEM:A->(A)list->bool) (a:A) (l2:(A)list)
      ==> (MEM:A->(A)list->bool) (a:A) (l1:(A)list) =
          (MEM:A->(A)list->bool) (a:A) (l3:(A)list) [4]
  proof
    let l2 l1 l3 be (A)list;
    assume (MEM:A->(A)list->bool) (a:A) (l2:(A)list) =
           (MEM:A->(A)list->bool) (a:A) (l3:(A)list) [5];
    assume (MEM:A->(A)list->bool) (a:A) (l1:(A)list) =
           (MEM:A->(A)list->bool) (a:A) (l2:(A)list) [6];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,5;
  !(y:A) (x:A) (t:(A)list).
      ((a:A) = (x:A) \/
       (a:A) = (y:A) \/
       (MEM:A->(A)list->bool) (a:A) (t:(A)list)) =
      ((a:A) = (y:A) \/
       (a:A) = (x:A) \/
       (MEM:A->(A)list->bool) (a:A) (t:(A)list)) [7]
  proof
    let y x be A;
    let t be (A)list;
    ((a:A) = (x:A) \/
     (a:A) = (y:A) \/
     (MEM:A->(A)list->bool) (a:A) (t:(A)list)) =
    ((a:A) = (y:A) \/
     (a:A) = (x:A) \/
     (MEM:A->(A)list->bool) (a:A) (t:(A)list)) [8] by MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC []),8;
  (!(h:A) (t1:(A)list) (t2:(A)list).
       (MEM:A->(A)list->bool) (a:A) (t1:(A)list) =
       (MEM:A->(A)list->bool) (a:A) (t2:(A)list)
       ==> ((a:A) = (h:A) \/ (MEM:A->(A)list->bool) (a:A) (t1:(A)list)) =
           ((a:A) = (h:A) \/ (MEM:A->(A)list->bool) (a:A) (t2:(A)list))) /\
  (!(l1:(A)list) (l2:(A)list) (l3:(A)list).
       (MEM:A->(A)list->bool) (a:A) (l1:(A)list) =
       (MEM:A->(A)list->bool) (a:A) (l2:(A)list) /\
       (MEM:A->(A)list->bool) (a:A) (l2:(A)list) =
       (MEM:A->(A)list->bool) (a:A) (l3:(A)list)
       ==> (MEM:A->(A)list->bool) (a:A) (l1:(A)list) =
           (MEM:A->(A)list->bool) (a:A) (l3:(A)list)) /\
  (!(x:A) (y:A) (t:(A)list).
       ((a:A) = (x:A) \/
        (a:A) = (y:A) \/
        (MEM:A->(A)list->bool) (a:A) (t:(A)list)) =
       ((a:A) = (y:A) \/
        (a:A) = (x:A) \/
        (MEM:A->(A)list->bool) (a:A) (t:(A)list))) [9]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,4,7;
  (MEM:A->(A)list->bool) (a:A) [] = (MEM:A->(A)list->bool) (a:A) [] /\
  (!(h:A) (t1:(A)list) (t2:(A)list).
       (MEM:A->(A)list->bool) (a:A) (t1:(A)list) =
       (MEM:A->(A)list->bool) (a:A) (t2:(A)list)
       ==> (MEM:A->(A)list->bool) (a:A)
           ((CONS:A->(A)list->(A)list) (h:A) (t1:(A)list)) =
           (MEM:A->(A)list->bool) (a:A)
           ((CONS:A->(A)list->(A)list) (h:A) (t2:(A)list))) /\
  (!(l1:(A)list) (l2:(A)list) (l3:(A)list).
       (MEM:A->(A)list->bool) (a:A) (l1:(A)list) =
       (MEM:A->(A)list->bool) (a:A) (l2:(A)list) /\
       (MEM:A->(A)list->bool) (a:A) (l2:(A)list) =
       (MEM:A->(A)list->bool) (a:A) (l3:(A)list)
       ==> (MEM:A->(A)list->bool) (a:A) (l1:(A)list) =
           (MEM:A->(A)list->bool) (a:A) (l3:(A)list)) /\
  (!(x:A) (y:A) (t:(A)list).
       (MEM:A->(A)list->bool) (a:A)
       ((CONS:A->(A)list->(A)list) (x:A)
       ((CONS:A->(A)list->(A)list) (y:A) (t:(A)list))) =
       (MEM:A->(A)list->bool) (a:A)
       ((CONS:A->(A)list->(A)list) (y:A)
       ((CONS:A->(A)list->(A)list) (x:A) (t:(A)list)))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC PERMUTED_INDUCT),10;
|miz}));;

let PERMUTED_ALL = Miz3_inline.prove
  (`!P xs ys. xs PERMUTED ys ==> (ALL P xs <=> ALL P ys)`,
   ("@binding:Permutation/permuted.ml:70:4:PERMUTED_ALL:0", {miz|!(P:?144235->bool) (xs:(?144235)list) (ys:(?144235)list).
    (xs:(?144235)list) PERMUTED (ys:(?144235)list)
    ==> (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
        (xs:(?144235)list) =
        (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
        (ys:(?144235)list) [1]
proof
  let P be ?144235->bool;
  !(t1:(?144235)list) (t2:(?144235)list) (h:?144235).
      (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
      (t1:(?144235)list) =
      (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
      (t2:(?144235)list)
      ==> ((P:?144235->bool) (h:?144235) /\
           (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           (t1:(?144235)list)) =
          ((P:?144235->bool) (h:?144235) /\
           (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           (t2:(?144235)list)) [2]
  proof
    let t1 t2 be (?144235)list;
    let h be ?144235;
    assume (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           (t1:(?144235)list) =
           (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           (t2:(?144235)list) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC []),3;
  !(l2:(?144235)list) (l1:(?144235)list) (l3:(?144235)list).
      (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
      (l2:(?144235)list) =
      (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
      (l3:(?144235)list)
      ==> (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
          (l1:(?144235)list) =
          (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
          (l2:(?144235)list)
      ==> (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
          (l1:(?144235)list) =
          (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
          (l3:(?144235)list) [4]
  proof
    let l2 l1 l3 be (?144235)list;
    assume (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           (l2:(?144235)list) =
           (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           (l3:(?144235)list) [5];
    assume (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           (l1:(?144235)list) =
           (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           (l2:(?144235)list) [6];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC []),6,5;
  !(y:?144235) (x:?144235) (t:(?144235)list).
      ((P:?144235->bool) (x:?144235) /\
       (P:?144235->bool) (y:?144235) /\
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (t:(?144235)list)) =
      ((P:?144235->bool) (y:?144235) /\
       (P:?144235->bool) (x:?144235) /\
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (t:(?144235)list)) [7]
  proof
    let y x be ?144235;
    let t be (?144235)list;
    ((P:?144235->bool) (x:?144235) /\
     (P:?144235->bool) (y:?144235) /\
     (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
     (t:(?144235)list)) =
    ((P:?144235->bool) (y:?144235) /\
     (P:?144235->bool) (x:?144235) /\
     (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
     (t:(?144235)list)) [8] by MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_SIMP_TAC []),8;
  (!(h:?144235) (t1:(?144235)list) (t2:(?144235)list).
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (t1:(?144235)list) =
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (t2:(?144235)list)
       ==> ((P:?144235->bool) (h:?144235) /\
            (ALL:(?144235->bool)->(?144235)list->bool)
            (P:?144235->bool)
            (t1:(?144235)list)) =
           ((P:?144235->bool) (h:?144235) /\
            (ALL:(?144235->bool)->(?144235)list->bool)
            (P:?144235->bool)
            (t2:(?144235)list))) /\
  (!(l1:(?144235)list) (l2:(?144235)list) (l3:(?144235)list).
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (l1:(?144235)list) =
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (l2:(?144235)list) /\
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (l2:(?144235)list) =
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (l3:(?144235)list)
       ==> (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           (l1:(?144235)list) =
           (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           (l3:(?144235)list)) /\
  (!(x:?144235) (y:?144235) (t:(?144235)list).
       ((P:?144235->bool) (x:?144235) /\
        (P:?144235->bool) (y:?144235) /\
        (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
        (t:(?144235)list)) =
       ((P:?144235->bool) (y:?144235) /\
        (P:?144235->bool) (x:?144235) /\
        (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
        (t:(?144235)list))) [9]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,4,7;
  (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool) [] =
  (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool) [] /\
  (!(h:?144235) (t1:(?144235)list) (t2:(?144235)list).
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (t1:(?144235)list) =
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (t2:(?144235)list)
       ==> (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           ((CONS:?144235->(?144235)list->(?144235)list) (h:?144235)
           (t1:(?144235)list)) =
           (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           ((CONS:?144235->(?144235)list->(?144235)list) (h:?144235)
           (t2:(?144235)list))) /\
  (!(l1:(?144235)list) (l2:(?144235)list) (l3:(?144235)list).
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (l1:(?144235)list) =
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (l2:(?144235)list) /\
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (l2:(?144235)list) =
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       (l3:(?144235)list)
       ==> (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           (l1:(?144235)list) =
           (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
           (l3:(?144235)list)) /\
  (!(x:?144235) (y:?144235) (t:(?144235)list).
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       ((CONS:?144235->(?144235)list->(?144235)list) (x:?144235)
       ((CONS:?144235->(?144235)list->(?144235)list) (y:?144235)
       (t:(?144235)list))) =
       (ALL:(?144235->bool)->(?144235)list->bool) (P:?144235->bool)
       ((CONS:?144235->(?144235)list->(?144235)list) (y:?144235)
       ((CONS:?144235->(?144235)list->(?144235)list) (x:?144235)
       (t:(?144235)list)))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALL]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC PERMUTED_INDUCT),10;
|miz}));;

let PERMUTED_NIL_EQ_NIL = Miz3_inline.prove
  (`(!l:A list. [] PERMUTED l <=> l = []) /\
    (!l:A list. l PERMUTED [] <=> l = [])`,
   ("@binding:Permutation/permuted.ml:76:4:PERMUTED_NIL_EQ_NIL:0", {miz|(!(l:(A)list). ([] PERMUTED (l:(A)list)) = (l:(A)list) = []) /\
(!(l:(A)list). ((l:(A)list) PERMUTED []) = (l:(A)list) = []) [1]
proof
  ((((=) :bool->bool->bool)
    ((((PERMUTED) :(A)list->(A)list->bool) (NIL :(A)list))
     (NIL :(A)list)))
   ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list))) [2]
    by ASM_REWRITE_TAC [NOT_CONS_NIL; PERMUTED_RFL];
  !(h:A) (t:(A)list).
      ([] PERMUTED (CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
      (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
      [] [3]
  proof
    let h be A;
    let t be (A)list;
    ~([] PERMUTED (CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [4]
      by MESON_TAC [PERMUTED_LENGTH; LENGTH; NOT_SUC];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [NOT_CONS_NIL; PERMUTED_RFL]),4;
  !(l:(A)list). ([] PERMUTED (l:(A)list)) = (l:(A)list) = [] [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_CASES_TAC),2,3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUFFICE_TAC [PERMUTED_SYM] (parse_term "!l:A list. [] PERMUTED l <=> l = []")),5;
|miz}));;

let PERMUTED_SINGLETON = Miz3_inline.prove
  (`(!(x:A) l. [x] PERMUTED l <=> l = [x]) /\
    (!(x:A) l. l PERMUTED [x] <=> l = [x])`,
   ("@binding:Permutation/permuted.ml:83:4:PERMUTED_SINGLETON:0", {miz|(!(x:A) (l:(A)list).
     ([(x:A)] PERMUTED (l:(A)list)) = (l:(A)list) = [(x:A)]) /\
(!(x:A) (l:(A)list).
     ((l:(A)list) PERMUTED [(x:A)]) = (l:(A)list) = [(x:A)]) [1]
proof
  ((LENGTH:(A)list->num) [] = (LENGTH:(A)list->num) [] /\
   (!(x:A). ([] = [(x:A)]) = [] = [(x:A)])) /\
  (!(h:A) (t1:(A)list) (t2:(A)list).
       (LENGTH:(A)list->num) (t1:(A)list) =
       (LENGTH:(A)list->num) (t2:(A)list) /\
       (!(x:A). ((t1:(A)list) = [(x:A)]) = (t2:(A)list) = [(x:A)])
       ==> (LENGTH:(A)list->num)
           ((CONS:A->(A)list->(A)list) (h:A) (t1:(A)list)) =
           (LENGTH:(A)list->num)
           ((CONS:A->(A)list->(A)list) (h:A) (t2:(A)list)) /\
           (!(x:A).
                ((CONS:A->(A)list->(A)list) (h:A) (t1:(A)list) =
                 [(x:A)]) =
                (CONS:A->(A)list->(A)list) (h:A) (t2:(A)list) =
                [(x:A)])) /\
  (!(l1:(A)list) (l2:(A)list) (l3:(A)list).
       ((LENGTH:(A)list->num) (l1:(A)list) =
        (LENGTH:(A)list->num) (l2:(A)list) /\
        (!(x:A). ((l1:(A)list) = [(x:A)]) = (l2:(A)list) = [(x:A)])) /\
       (LENGTH:(A)list->num) (l2:(A)list) =
       (LENGTH:(A)list->num) (l3:(A)list) /\
       (!(x:A). ((l2:(A)list) = [(x:A)]) = (l3:(A)list) = [(x:A)])
       ==> (LENGTH:(A)list->num) (l1:(A)list) =
           (LENGTH:(A)list->num) (l3:(A)list) /\
           (!(x:A). ((l1:(A)list) = [(x:A)]) = (l3:(A)list) = [(x:A)])) /\
  (!(x:A) (y:A) (t:(A)list).
       (LENGTH:(A)list->num)
       ((CONS:A->(A)list->(A)list) (x:A)
       ((CONS:A->(A)list->(A)list) (y:A) (t:(A)list))) =
       (LENGTH:(A)list->num)
       ((CONS:A->(A)list->(A)list) (y:A)
       ((CONS:A->(A)list->(A)list) (x:A) (t:(A)list))) /\
       (!(x':A).
            ((CONS:A->(A)list->(A)list) (x:A)
             ((CONS:A->(A)list->(A)list) (y:A) (t:(A)list)) =
             [(x':A)]) =
            (CONS:A->(A)list->(A)list) (y:A)
            ((CONS:A->(A)list->(A)list) (x:A) (t:(A)list)) =
            [(x':A)])) [2] by SIMP_TAC
  [PERMUTED_NIL_EQ_NIL;
  LENGTH;
  NOT_CONS_NIL;
  CONS_11;
  SUC_INJ;
  GSYM LENGTH_EQ_NIL];
  !(l1:(A)list) (l2:(A)list).
      (l1:(A)list) PERMUTED (l2:(A)list)
      ==> (LENGTH:(A)list->num) (l1:(A)list) =
          (LENGTH:(A)list->num) (l2:(A)list) /\
          (!(x:A). ((l1:(A)list) = [(x:A)]) = (l2:(A)list) = [(x:A)]) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC PERMUTED_INDUCT),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUFFICE_TAC [PERMUTED_LENGTH; PERMUTED_RFL]
  (parse_term
     "!l1 l2. l1 PERMUTED l2 ==> LENGTH l1 = LENGTH l2 /\\\n                                 (!x. l1 = [x:A] <=> l2 = [x])")),3;
|miz}));;

let PERMUTED_CONS_DELETE1 = Miz3_inline.prove
  (`!(a:A) l. MEM a l ==> l PERMUTED a :: DELETE1 a l`,
   ("@binding:Permutation/permuted.ml:93:4:PERMUTED_CONS_DELETE1:0", {miz|!(a:A) (l:(A)list).
    (MEM:A->(A)list->bool) (a:A) (l:(A)list)
    ==> (l:(A)list) PERMUTED
        (CONS:A->(A)list->(A)list) (a:A)
        ((DELETE1:A->(A)list->(A)list) (a:A) (l:(A)list)) [1]
proof
  let a be A;
  (MEM:A->(A)list->bool) (a:A) []
  ==> [] PERMUTED
      (CONS:A->(A)list->(A)list) (a:A)
      ((DELETE1:A->(A)list->(A)list) (a:A) []) [2]
    by REWRITE_TAC [MEM; DELETE1];
  !(h:A) (t:(A)list).
      ((MEM:A->(A)list->bool) (a:A) (t:(A)list)
       ==> (t:(A)list) PERMUTED
           (CONS:A->(A)list->(A)list) (a:A)
           ((DELETE1:A->(A)list->(A)list) (a:A) (t:(A)list)))
      ==> (MEM:A->(A)list->bool) (a:A)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
      ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED
          (CONS:A->(A)list->(A)list) (a:A)
          ((DELETE1:A->(A)list->(A)list) (a:A)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (MEM:A->(A)list->bool) (a:A) (t:(A)list)
           ==> (t:(A)list) PERMUTED
               (CONS:A->(A)list->(A)list) (a:A)
               ((DELETE1:A->(A)list->(A)list) (a:A) (t:(A)list)) [4];
    (a:A) = (h:A)
    ==> (T:bool) \/ (MEM:A->(A)list->bool) (a:A) (t:(A)list)
    ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED
        (CONS:A->(A)list->(A)list) (a:A) (t:(A)list) [5]
    proof
      assume (a:A) = (h:A) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [PERMUTED_RFL; PERMUTED_TAIL_IMP; PERMUTED_SWAP_HEAD; PERMUTED_TRS]),4,6;
    ~((a:A) = (h:A))
    ==> (F:bool) \/ (MEM:A->(A)list->bool) (a:A) (t:(A)list)
    ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED
        (CONS:A->(A)list->(A)list) (a:A)
        ((CONS:A->(A)list->(A)list) (h:A)
        ((DELETE1:A->(A)list->(A)list) (a:A) (t:(A)list))) [7]
    proof
      assume ~((a:A) = (h:A)) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [PERMUTED_RFL; PERMUTED_TAIL_IMP; PERMUTED_SWAP_HEAD; PERMUTED_TRS]),4,8;
    (a:A) = (h:A) \/ (MEM:A->(A)list->bool) (a:A) (t:(A)list)
    ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED
        (CONS:A->(A)list->(A)list) (a:A)
        (if (a:A) = (h:A)
         then (t:(A)list)
         else (CONS:A->(A)list->(A)list) (h:A)
              ((DELETE1:A->(A)list->(A)list) (a:A) (t:(A)list))) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; DELETE1]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let PERMUTED_COUNT = Miz3_inline.prove
  (`!l1 l2. l1 PERMUTED l2 <=> (!x:A. COUNT x l1 = COUNT x l2)`,
   ("@binding:Permutation/permuted.ml:100:4:PERMUTED_COUNT:0", {miz|!(l1:(A)list) (l2:(A)list).
    ((l1:(A)list) PERMUTED (l2:(A)list)) =
    (!(x:A).
         (COUNT:A->(A)list->num) (x:A) (l1:(A)list) =
         (COUNT:A->(A)list->num) (x:A) (l2:(A)list)) [1]
proof
  (!(h:A) (t1:(A)list) (t2:(A)list).
       (!(x:A).
            (COUNT:A->(A)list->num) (x:A) (t1:(A)list) =
            (COUNT:A->(A)list->num) (x:A) (t2:(A)list))
       ==> (!(x:A).
                (if (x:A) = (h:A)
                 then (SUC:num->num)
                      ((COUNT:A->(A)list->num) (x:A) (t1:(A)list))
                 else (COUNT:A->(A)list->num) (x:A) (t1:(A)list)) =
                (if (x:A) = (h:A)
                 then (SUC:num->num)
                      ((COUNT:A->(A)list->num) (x:A) (t2:(A)list))
                 else (COUNT:A->(A)list->num) (x:A) (t2:(A)list)))) /\
  (!(l1:(A)list) (l2:(A)list) (l3:(A)list).
       (!(x:A).
            (COUNT:A->(A)list->num) (x:A) (l1:(A)list) =
            (COUNT:A->(A)list->num) (x:A) (l2:(A)list)) /\
       (!(x:A).
            (COUNT:A->(A)list->num) (x:A) (l2:(A)list) =
            (COUNT:A->(A)list->num) (x:A) (l3:(A)list))
       ==> (!(x:A).
                (COUNT:A->(A)list->num) (x:A) (l1:(A)list) =
                (COUNT:A->(A)list->num) (x:A) (l3:(A)list))) /\
  (!(x:A) (y:A) (t:(A)list) (x':A).
       (if (x':A) = (x:A)
        then (SUC:num->num)
             (if (x':A) = (y:A)
              then (SUC:num->num)
                   ((COUNT:A->(A)list->num) (x':A) (t:(A)list))
              else (COUNT:A->(A)list->num) (x':A) (t:(A)list))
        else if (x':A) = (y:A)
             then (SUC:num->num)
                  ((COUNT:A->(A)list->num) (x':A) (t:(A)list))
             else (COUNT:A->(A)list->num) (x':A) (t:(A)list)) =
       (if (x':A) = (y:A)
        then (SUC:num->num)
             (if (x':A) = (x:A)
              then (SUC:num->num)
                   ((COUNT:A->(A)list->num) (x':A) (t:(A)list))
              else (COUNT:A->(A)list->num) (x':A) (t:(A)list))
        else if (x':A) = (x:A)
             then (SUC:num->num)
                  ((COUNT:A->(A)list->num) (x':A) (t:(A)list))
             else (COUNT:A->(A)list->num) (x':A) (t:(A)list))) [2]
    by ASM_MESON_TAC [];
  (!(x:A).
       (COUNT:A->(A)list->num) (x:A) [] =
       (COUNT:A->(A)list->num) (x:A) []) /\
  (!(h:A) (t1:(A)list) (t2:(A)list).
       (!(x:A).
            (COUNT:A->(A)list->num) (x:A) (t1:(A)list) =
            (COUNT:A->(A)list->num) (x:A) (t2:(A)list))
       ==> (!(x:A).
                (COUNT:A->(A)list->num) (x:A)
                ((CONS:A->(A)list->(A)list) (h:A) (t1:(A)list)) =
                (COUNT:A->(A)list->num) (x:A)
                ((CONS:A->(A)list->(A)list) (h:A) (t2:(A)list)))) /\
  (!(l1:(A)list) (l2:(A)list) (l3:(A)list).
       (!(x:A).
            (COUNT:A->(A)list->num) (x:A) (l1:(A)list) =
            (COUNT:A->(A)list->num) (x:A) (l2:(A)list)) /\
       (!(x:A).
            (COUNT:A->(A)list->num) (x:A) (l2:(A)list) =
            (COUNT:A->(A)list->num) (x:A) (l3:(A)list))
       ==> (!(x:A).
                (COUNT:A->(A)list->num) (x:A) (l1:(A)list) =
                (COUNT:A->(A)list->num) (x:A) (l3:(A)list))) /\
  (!(x:A) (y:A) (t:(A)list) (x':A).
       (COUNT:A->(A)list->num) (x':A)
       ((CONS:A->(A)list->(A)list) (x:A)
       ((CONS:A->(A)list->(A)list) (y:A) (t:(A)list))) =
       (COUNT:A->(A)list->num) (x':A)
       ((CONS:A->(A)list->(A)list) (y:A)
       ((CONS:A->(A)list->(A)list) (x:A) (t:(A)list)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COUNT]),2;
  !(l1:(A)list) (l2:(A)list).
      (l1:(A)list) PERMUTED (l2:(A)list)
      ==> (!(x:A).
               (COUNT:A->(A)list->num) (x:A) (l1:(A)list) =
               (COUNT:A->(A)list->num) (x:A) (l2:(A)list)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC PERMUTED_INDUCT),3;
  ((((==>) :bool->bool->bool)
    (((!) :(A->bool)->bool)
     (\(x :A).
      ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
       (((COUNT :A->(A)list->num) (x :A)) (NIL :(A)list))))))
   ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list))) [5]
    by REWRITE_TAC [COUNT; NOT_CONS_NIL];
  !(h:A) (t:(A)list).
      (!(x:A).
           0 =
           (COUNT:A->(A)list->num) (x:A)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
      ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = [] [6]
  proof
    let h be A;
    let t be (A)list;
    ~(!(x:A).
          0 =
          (if (x:A) = (h:A)
           then (SUC:num->num)
                ((COUNT:A->(A)list->num) (x:A) (t:(A)list))
           else (COUNT:A->(A)list->num) (x:A) (t:(A)list))) [7]
      by MESON_TAC [NOT_SUC];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COUNT; NOT_CONS_NIL]),7;
  !(l2:(A)list).
      (!(x:A). 0 = (COUNT:A->(A)list->num) (x:A) (l2:(A)list))
      ==> (l2:(A)list) = [] [8]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_CASES_TAC),5,6;
  !(l2:(A)list).
      (!(x:A).
           (COUNT:A->(A)list->num) (x:A) [] =
           (COUNT:A->(A)list->num) (x:A) (l2:(A)list))
      ==> [] PERMUTED (l2:(A)list) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COUNT; PERMUTED_NIL_EQ_NIL]),8;
  !(h:A) (t:(A)list).
      (!(l2:(A)list).
           (!(x:A).
                (COUNT:A->(A)list->num) (x:A) (t:(A)list) =
                (COUNT:A->(A)list->num) (x:A) (l2:(A)list))
           ==> (t:(A)list) PERMUTED (l2:(A)list))
      ==> (!(l2:(A)list).
               (!(x:A).
                    (COUNT:A->(A)list->num) (x:A)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
                    (COUNT:A->(A)list->num) (x:A) (l2:(A)list))
               ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED
                   (l2:(A)list)) [10]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(A)list).
               (!(x:A).
                    (COUNT:A->(A)list->num) (x:A) (t:(A)list) =
                    (COUNT:A->(A)list->num) (x:A) (l2:(A)list))
               ==> (t:(A)list) PERMUTED (l2:(A)list) [11];
    !(l2:(A)list).
        (!(x:A).
             (if (x:A) = (h:A)
              then (SUC:num->num)
                   ((COUNT:A->(A)list->num) (x:A) (t:(A)list))
              else (COUNT:A->(A)list->num) (x:A) (t:(A)list)) =
             (COUNT:A->(A)list->num) (x:A) (l2:(A)list))
        ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED
            (l2:(A)list) [12]
    proof
      let l2 be (A)list;
      assume !(x:A).
                 (if (x:A) = (h:A)
                  then (SUC:num->num)
                       ((COUNT:A->(A)list->num) (x:A) (t:(A)list))
                  else (COUNT:A->(A)list->num) (x:A) (t:(A)list)) =
                 (COUNT:A->(A)list->num) (x:A) (l2:(A)list) [13];
      (SUC:num->num) ((COUNT:A->(A)list->num) (h:A) (t:(A)list)) =
      (COUNT:A->(A)list->num) (h:A) (l2:(A)list)
      ==> ~((COUNT:A->(A)list->num) (h:A) (l2:(A)list) = 0) [14]
        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),11;
      (if (h:A) = (h:A)
       then (SUC:num->num) ((COUNT:A->(A)list->num) (h:A) (t:(A)list))
       else (COUNT:A->(A)list->num) (h:A) (t:(A)list)) =
      (COUNT:A->(A)list->num) (h:A) (l2:(A)list)
      ==> (MEM:A->(A)list->bool) (h:A) (l2:(A)list) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM_COUNT]),11,14;
      (MEM:A->(A)list->bool) (h:A) (l2:(A)list) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "h:A")))),11,13,15;
      (MEM:A->(A)list->bool) (h:A) (l2:(A)list)
      ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED
          (l2:(A)list) [17]
      proof
        assume (MEM:A->(A)list->bool) (h:A) (l2:(A)list) [18];
        !(x:A).
            (COUNT:A->(A)list->num) (x:A) (t:(A)list) =
            (if (x:A) = (h:A)
             then (PRE:num->num)
                  ((COUNT:A->(A)list->num) (x:A) (l2:(A)list))
             else (COUNT:A->(A)list->num) (x:A) (l2:(A)list)) [19]
        proof
          let x be A;
          (if (x:A) = (h:A)
           then (SUC:num->num)
                ((COUNT:A->(A)list->num) (x:A) (t:(A)list))
           else (COUNT:A->(A)list->num) (x:A) (t:(A)list)) =
          (COUNT:A->(A)list->num) (x:A) (l2:(A)list)
          ==> (COUNT:A->(A)list->num) (x:A) (t:(A)list) =
              (if (x:A) = (h:A)
               then (PRE:num->num)
                    ((COUNT:A->(A)list->num) (x:A) (l2:(A)list))
               else (COUNT:A->(A)list->num) (x:A) (l2:(A)list)) [20]
            by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:A")))),13,18,20;
        !(x:A).
            (COUNT:A->(A)list->num) (x:A) (t:(A)list) =
            (COUNT:A->(A)list->num) (x:A)
            ((DELETE1:A->(A)list->(A)list) (h:A) (l2:(A)list)) [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [COUNT_DELETE1]),13,18,19;
        (t:(A)list) PERMUTED
        (DELETE1:A->(A)list->(A)list) (h:A) (l2:(A)list) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),11,13,18,21;
        (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED
        (CONS:A->(A)list->(A)list) (h:A)
        ((DELETE1:A->(A)list->(A)list) (h:A) (l2:(A)list)) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC PERMUTED_TAIL_IMP),11,13,18,22;
        (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED
        (CONS:A->(A)list->(A)list) (h:A)
        ((DELETE1:A->(A)list->(A)list) (h:A) (l2:(A)list))
        ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED
            (l2:(A)list) [24]
        proof
          assume (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED
                 (CONS:A->(A)list->(A)list) (h:A)
                 ((DELETE1:A->(A)list->(A)list) (h:A) (l2:(A)list)) [25];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [PERMUTED_CONS_DELETE1; PERMUTED_SYM; PERMUTED_TRS]),11,13,18,25;
        (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED
        (l2:(A)list) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASSERT_TAC (parse_term "(h:A) :: t PERMUTED h :: DELETE1 h l2")),11,13,18,23,24;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),11,13,18,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASSERT_TAC (parse_term "MEM (h:A) l2")),11,13,16,17;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [COUNT; PERMUTED_NIL_EQ_NIL]),11,12;
  !(l1:(A)list) (l2:(A)list).
      (!(x:A).
           (COUNT:A->(A)list->num) (x:A) (l1:(A)list) =
           (COUNT:A->(A)list->num) (x:A) (l2:(A)list))
      ==> (l1:(A)list) PERMUTED (l2:(A)list) [27]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),9,10;
  (!(l1:(A)list) (l2:(A)list).
       (l1:(A)list) PERMUTED (l2:(A)list)
       ==> (!(x:A).
                (COUNT:A->(A)list->num) (x:A) (l1:(A)list) =
                (COUNT:A->(A)list->num) (x:A) (l2:(A)list))) /\
  (!(l1:(A)list) (l2:(A)list).
       (!(x:A).
            (COUNT:A->(A)list->num) (x:A) (l1:(A)list) =
            (COUNT:A->(A)list->num) (x:A) (l2:(A)list))
       ==> (l1:(A)list) PERMUTED (l2:(A)list)) [28]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,27;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let IFF_EXPAND =\n  MESON [] (parse_term \"(p <=> q) <=> (p ==> q) /\\\\ (q ==> p)\") in\nREWRITE_TAC [IFF_EXPAND; FORALL_AND_THM]"),28;
|miz}));;

let PERMUTED_TAIL = Miz3_inline.prove
  (`!x t1 t2. x :: t1 PERMUTED x :: t2 <=> t1 PERMUTED t2`,
   ("@binding:Permutation/permuted.ml:118:4:PERMUTED_TAIL:0", {miz|!(x:?144492) (t1:(?144492)list) (t2:(?144492)list).
    ((CONS:?144492->(?144492)list->(?144492)list) (x:?144492)
     (t1:(?144492)list) PERMUTED
     (CONS:?144492->(?144492)list->(?144492)list) (x:?144492)
     (t2:(?144492)list)) =
    ((t1:(?144492)list) PERMUTED (t2:(?144492)list)) [1]
proof
  let x be ?144492;
  let t1 t2 be (?144492)list;
  (!(x':?144492).
       (if (x':?144492) = (x:?144492)
        then (SUC:num->num)
             ((COUNT:?144492->(?144492)list->num) (x':?144492)
             (t1:(?144492)list))
        else (COUNT:?144492->(?144492)list->num) (x':?144492)
             (t1:(?144492)list)) =
       (if (x':?144492) = (x:?144492)
        then (SUC:num->num)
             ((COUNT:?144492->(?144492)list->num) (x':?144492)
             (t2:(?144492)list))
        else (COUNT:?144492->(?144492)list->num) (x':?144492)
             (t2:(?144492)list))) =
  (!(x:?144492).
       (COUNT:?144492->(?144492)list->num) (x:?144492)
       (t1:(?144492)list) =
       (COUNT:?144492->(?144492)list->num) (x:?144492)
       (t2:(?144492)list)) [2] by MESON_TAC [SUC_INJ];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PERMUTED_COUNT; COUNT]),2;
|miz}));;

let PERMUTED_DELETE1_L = Miz3_inline.prove
  (`!(h:A) t l. h :: t PERMUTED l <=> MEM h l /\ t PERMUTED DELETE1 h l`,
   ("@binding:Permutation/permuted.ml:123:4:PERMUTED_DELETE1_L:0", {miz|!(h:A) (t:(A)list) (l:(A)list).
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) PERMUTED (l:(A)list)) =
    ((MEM:A->(A)list->bool) (h:A) (l:(A)list) /\
     (t:(A)list) PERMUTED
     (DELETE1:A->(A)list->(A)list) (h:A) (l:(A)list)) [1] by MESON_TAC
  [PERMUTED_MEM;
  MEM;
  PERMUTED_TAIL;
  PERMUTED_CONS_DELETE1;
  PERMUTED_SYM;
  PERMUTED_TRS];
|miz}));;

let PERMUTED_DELETE1_R = Miz3_inline.prove
  (`!(h:A) t l. l PERMUTED h :: t <=> MEM h l /\ DELETE1 h l PERMUTED t`,
   ("@binding:Permutation/permuted.ml:128:4:PERMUTED_DELETE1_R:0", {miz|!(h:A) (t:(A)list) (l:(A)list).
    ((l:(A)list) PERMUTED (CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
    ((MEM:A->(A)list->bool) (h:A) (l:(A)list) /\
     (DELETE1:A->(A)list->(A)list) (h:A) (l:(A)list) PERMUTED
     (t:(A)list)) [1] by MESON_TAC [PERMUTED_SYM; PERMUTED_DELETE1_L];
|miz}));;

let PERMUTED_LIST_UNIQ = Miz3_inline.prove
  (`!xs ys. xs PERMUTED ys ==> (LIST_UNIQ xs <=> LIST_UNIQ ys)`,
   ("@binding:Permutation/permuted.ml:132:4:PERMUTED_LIST_UNIQ:0", {miz|!(xs:(?144582)list) (ys:(?144582)list).
    (xs:(?144582)list) PERMUTED (ys:(?144582)list)
    ==> (LIST_UNIQ:(?144582)list->bool) (xs:(?144582)list) =
        (LIST_UNIQ:(?144582)list->bool) (ys:(?144582)list) [1] by SIMP_TAC [PERMUTED_COUNT; LIST_UNIQ_COUNT; MEM_COUNT];
|miz}));;

let PERMUTED_IMP_PAIRWISE = Miz3_inline.prove
 (`!(P:A->A->bool) l l'.
        (!x y. P x y ==> P y x) /\ l PERMUTED l' /\ PAIRWISE P l
        ==> PAIRWISE P l'`,
  ("@binding:Permutation/permuted.ml:136:4:PERMUTED_IMP_PAIRWISE:0", {miz|!(P:A->A->bool) (l:(A)list) (l':(A)list).
    (!(x:A) (y:A).
         (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A)) /\
    (l:(A)list) PERMUTED (l':(A)list) /\
    (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool) (l:(A)list)
    ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
        (l':(A)list) [1]
proof
  !(P:A->A->bool).
      (!(x:A) (y:A).
           (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A))
      ==> (!(l:(A)list) (l':(A)list).
               (l:(A)list) PERMUTED (l':(A)list)
               ==> (PAIRWISE:(A->A->bool)->(A)list->bool)
                   (P:A->A->bool)
                   (l:(A)list)
               ==> (PAIRWISE:(A->A->bool)->(A)list->bool)
                   (P:A->A->bool)
                   (l':(A)list)) [2]
  proof
    let P be A->A->bool;
    (!(x:A) (y:A).
         (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A))
    ==> (!(l:(A)list) (l':(A)list).
             (l:(A)list) PERMUTED (l':(A)list)
             ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
                 (l:(A)list)
             ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
                 (l':(A)list)) [3]
    proof
      assume !(x:A) (y:A).
                 (P:A->A->bool) (x:A) (y:A)
                 ==> (P:A->A->bool) (y:A) (x:A) [4];
      !(h:A) (t1:(A)list) (t2:(A)list).
          (t1:(A)list) PERMUTED (t2:(A)list) /\
          ((PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
           (t1:(A)list)
           ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
               (t2:(A)list))
          ==> (ALL:(A->bool)->(A)list->bool) ((P:A->A->bool) (h:A))
              (t1:(A)list) /\
              (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
              (t1:(A)list)
          ==> (ALL:(A->bool)->(A)list->bool) ((P:A->A->bool) (h:A))
              (t2:(A)list) [5]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [PERMUTED_ALL]),4;
      ((PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool) []
       ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool) []) /\
      (!(h:A) (t1:(A)list) (t2:(A)list).
           (t1:(A)list) PERMUTED (t2:(A)list) /\
           ((PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
            (t1:(A)list)
            ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
                (t2:(A)list))
           ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
               ((CONS:A->(A)list->(A)list) (h:A) (t1:(A)list))
           ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
               ((CONS:A->(A)list->(A)list) (h:A) (t2:(A)list))) /\
      (!(l1:(A)list) (l2:(A)list) (l3:(A)list).
           ((l1:(A)list) PERMUTED (l2:(A)list) /\
            ((PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
             (l1:(A)list)
             ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
                 (l2:(A)list))) /\
           (l2:(A)list) PERMUTED (l3:(A)list) /\
           ((PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
            (l2:(A)list)
            ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
                (l3:(A)list))
           ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
               (l1:(A)list)
           ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
               (l3:(A)list)) /\
      (!(x:A) (y:A) (t:(A)list).
           (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
           ((CONS:A->(A)list->(A)list) (x:A)
           ((CONS:A->(A)list->(A)list) (y:A) (t:(A)list)))
           ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
               ((CONS:A->(A)list->(A)list) (y:A)
               ((CONS:A->(A)list->(A)list) (x:A) (t:(A)list)))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [PAIRWISE; ALL]),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC PERMUTED_INDUCT_STRONG),4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let PERMUTED_PAIRWISE = Miz3_inline.prove
 (`!(P:A->A->bool) l l.
        (!x y. P x y ==> P y x) /\ l PERMUTED l'
        ==> (PAIRWISE P l <=> PAIRWISE P l')`,
  ("@binding:Permutation/permuted.ml:144:4:PERMUTED_PAIRWISE:0", {miz|parameter l' be (A)list;
!(P:A->A->bool) (l:?144639) (l:(A)list).
    (!(x:A) (y:A).
         (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A)) /\
    (l:(A)list) PERMUTED (l':(A)list)
    ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
        (l:(A)list) =
        (PAIRWISE:(A->A->bool)->(A)list->bool) (P:A->A->bool)
        (l':(A)list) [1] by MESON_TAC [PERMUTED_IMP_PAIRWISE; PERMUTED_SYM];
|miz}));;

let PERMUTED_APPEND_SWAP = Miz3_inline.prove
 (`!l1 l2. (APPEND l1 l2) PERMUTED (APPEND l2 l1)`,
  ("@binding:Permutation/permuted.ml:150:4:PERMUTED_APPEND_SWAP:0", {miz|!(l1:(?144690)list) (l2:(?144690)list).
    (APPEND:(?144690)list->(?144690)list->(?144690)list)
    (l1:(?144690)list)
    (l2:(?144690)list) PERMUTED
    (APPEND:(?144690)list->(?144690)list->(?144690)list)
    (l2:(?144690)list)
    (l1:(?144690)list) [1]
proof
  !(l1:(?144690)list) (l2:(?144690)list) (x:?144690).
      (COUNT:?144690->(?144690)list->num) (x:?144690)
      (l1:(?144690)list) +
      (COUNT:?144690->(?144690)list->num) (x:?144690)
      (l2:(?144690)list) =
      (COUNT:?144690->(?144690)list->num) (x:?144690)
      (l2:(?144690)list) +
      (COUNT:?144690->(?144690)list->num) (x:?144690)
      (l1:(?144690)list) [2] by ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PERMUTED_COUNT; COUNT_APPEND]),2;
|miz}));;

let PERMUTED_APPEND_LCANCEL = Miz3_inline.prove
 (`!l1 l2 l3:A list.
        (APPEND l1 l2) PERMUTED (APPEND l1 l3) <=> l2 PERMUTED l3`,
  ("@binding:Permutation/permuted.ml:154:4:PERMUTED_APPEND_LCANCEL:0", {miz|!(l1:(A)list) (l2:(A)list) (l3:(A)list).
    ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l2:(A)list) PERMUTED
     (APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l3:(A)list)) =
    ((l2:(A)list) PERMUTED (l3:(A)list)) [1]
proof
  !(l2:(A)list) (l3:(A)list).
      ((APPEND:(A)list->(A)list->(A)list) [] (l2:(A)list) PERMUTED
       (APPEND:(A)list->(A)list->(A)list) [] (l3:(A)list)) =
      ((l2:(A)list) PERMUTED (l3:(A)list)) [2]
    by ASM_REWRITE_TAC [APPEND; PERMUTED_TAIL];
  !(h:A) (t:(A)list).
      (!(l2:(A)list) (l3:(A)list).
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list) (l2:(A)list) PERMUTED
            (APPEND:(A)list->(A)list->(A)list) (t:(A)list) (l3:(A)list)) =
           ((l2:(A)list) PERMUTED (l3:(A)list)))
      ==> (!(l2:(A)list) (l3:(A)list).
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                (l2:(A)list) PERMUTED
                (APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                (l3:(A)list)) =
               ((l2:(A)list) PERMUTED (l3:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(A)list) (l3:(A)list).
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
                (l2:(A)list) PERMUTED
                (APPEND:(A)list->(A)list->(A)list) (t:(A)list)
                (l3:(A)list)) =
               ((l2:(A)list) PERMUTED (l3:(A)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [APPEND; PERMUTED_TAIL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let PERMUTED_APPEND_RCANCEL = Miz3_inline.prove
 (`!l1 l2 l3:A list.
        (APPEND l1 l3) PERMUTED (APPEND l2 l3) <=> l1 PERMUTED l2`,
  ("@binding:Permutation/permuted.ml:159:4:PERMUTED_APPEND_RCANCEL:0", {miz|!(l1:(A)list) (l2:(A)list) (l3:(A)list).
    ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l3:(A)list) PERMUTED
     (APPEND:(A)list->(A)list->(A)list) (l2:(A)list) (l3:(A)list)) =
    ((l1:(A)list) PERMUTED (l2:(A)list)) [1] by MESON_TAC
  [PERMUTED_APPEND_SWAP; PERMUTED_APPEND_LCANCEL; PERMUTED_TRS; PERMUTED_SYM];
|miz}));;

let PERMUTED_APPEND_CONG = Miz3_inline.prove
 (`!l1 l1' l2 l2'.
        l1 PERMUTED l1' /\ l2 PERMUTED l2'
        ==> (APPEND l1 l2) PERMUTED (APPEND l1' l2')`,
  ("@binding:Permutation/permuted.ml:165:4:PERMUTED_APPEND_CONG:0", {miz|!(l1:(?144780)list) (l1':(?144780)list) (l2:(?144780)list) (l2':(?144780)list).
    (l1:(?144780)list) PERMUTED (l1':(?144780)list) /\
    (l2:(?144780)list) PERMUTED (l2':(?144780)list)
    ==> (APPEND:(?144780)list->(?144780)list->(?144780)list)
        (l1:(?144780)list)
        (l2:(?144780)list) PERMUTED
        (APPEND:(?144780)list->(?144780)list->(?144780)list)
        (l1':(?144780)list)
        (l2':(?144780)list) [1] by MESON_TAC [PERMUTED_APPEND_LCANCEL; PERMUTED_APPEND_RCANCEL; PERMUTED_TRS];
|miz}));;

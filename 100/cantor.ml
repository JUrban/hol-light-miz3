(* ========================================================================= *)
(* Cantor's theorem.                                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Ad hoc version for whole type.                                            *)
(* ------------------------------------------------------------------------- *)

let CANTOR_THM_INJ = Miz3_inline.prove
 (`~(?f:(A->bool)->A. (!x y. f(x) = f(y) ==> x = y))`,
  ("@binding:100/cantor.ml:9:4:CANTOR_THM_INJ:0", {miz|~(?(f:(A->bool)->A).
      !(x:A->bool) (y:A->bool).
          (f:(A->bool)->A) (x:A->bool) = (f:(A->bool)->A) (y:A->bool)
          ==> (x:A->bool) = (y:A->bool)) [1]
proof
  !(g:A->A->bool) (f:(A->bool)->A).
      ~(!(x:A->bool).
            (g:A->A->bool) ((f:(A->bool)->A) (x:A->bool)) = (x:A->bool)) [2]
  proof
    let g be A->A->bool;
    let f be (A->bool)->A;
    (g:A->A->bool) ((f:(A->bool)->A) (\(x:A). ~(g:A->A->bool) (x:A) (x:A))) =
    (\(x:A). ~(g:A->A->bool) (x:A) (x:A))
    ==> (F:bool) [3] by MESON_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\x:A. ~(g x x)")))),3;
  !(f:(A->bool)->A) (g:A->A->bool).
      ~(!(x:A->bool).
            (g:A->A->bool) ((f:(A->bool)->A) (x:A->bool)) = (x:A->bool)) [4] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "f:(A->bool)->A"; parse_term "g:A->(A->bool)"]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INJECTIVE_LEFT_INVERSE; NOT_EXISTS_THM]),4;
|miz}));;

let CANTOR_THM_SURJ = Miz3_inline.prove
 (`~(?f:A->(A->bool). !s. ?x. f x = s)`,
  ("@binding:100/cantor.ml:15:4:CANTOR_THM_SURJ:0", {miz|~(?(f:A->A->bool).
      !(s:A->bool). ?(x:A). (f:A->A->bool) (x:A) = (s:A->bool)) [1]
proof
  !(g:A->A->bool) (f:(A->bool)->A).
      ~(!(s:A->bool).
            (g:A->A->bool) ((f:(A->bool)->A) (s:A->bool)) = (s:A->bool)) [2]
  proof
    let g be A->A->bool;
    let f be (A->bool)->A;
    (g:A->A->bool) ((f:(A->bool)->A) (\(x:A). ~(g:A->A->bool) (x:A) (x:A))) =
    (\(x:A). ~(g:A->A->bool) (x:A) (x:A))
    ==> (F:bool) [3] by MESON_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\x:A. ~(g x x)")))),3;
  !(f:A->A->bool) (g:(A->bool)->A).
      ~(!(s:A->bool).
            (f:A->A->bool) ((g:(A->bool)->A) (s:A->bool)) = (s:A->bool)) [4] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "g:A->(A->bool)"; parse_term "f:(A->bool)->A"]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SURJECTIVE_RIGHT_INVERSE; NOT_EXISTS_THM]),4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proper version for any set, in terms of cardinality operators.            *)
(* ------------------------------------------------------------------------- *)

let CANTOR = Miz3_inline.prove
 (`!s:A->bool. s <_c {t | t SUBSET s}`,
  ("@binding:100/cantor.ml:25:4:CANTOR:0", {miz|!(s:A->bool).
    (s:A->bool) <_c {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)} [1]
proof
  let s be A->bool;
  (!(x:A).
       (s:A->bool) (x:A)
       ==> (!(x':A). (x:A) = (x':A) ==> (s:A->bool) (x':A))) /\
  (!(x:A) (y:A).
       (s:A->bool) (x:A) /\
       (s:A->bool) (y:A) /\
       (!(x':A). ((x:A) = (x':A)) = (y:A) = (x':A))
       ==> (x:A) = (y:A)) [2] by MESON_TAC [];
  (!(x:A).
       (x:A) IN (s:A->bool)
       ==> ((=):A->A->bool) (x:A) IN
           {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)}) /\
  (!(x:A) (y:A).
       (x:A) IN (s:A->bool) /\
       (y:A) IN (s:A->bool) /\
       ((=):A->A->bool) (x:A) = ((=):A->A->bool) (y:A)
       ==> (x:A) = (y:A)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM; IN_ELIM_THM; SUBSET; IN]),2;
  ?(f:A->A->bool).
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (f:A->A->bool) (x:A) IN
               {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)}) /\
      (!(x:A) (y:A).
           (x:A) IN (s:A->bool) /\
           (y:A) IN (s:A->bool) /\
           (f:A->A->bool) (x:A) = (f:A->A->bool) (y:A)
           ==> (x:A) = (y:A)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(=):A->A->bool")),3;
  (s:A->bool) <=_c {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)} [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [le_c]),4;
  !(g:A->A->bool).
      ~(!(x:A->bool).
            (x:A->bool) SUBSET (s:A->bool)
            ==> (?(y:A).
                     (y:A) IN (s:A->bool) /\
                     (g:A->A->bool) (y:A) = (x:A->bool))) [6]
  proof
    let g be A->A->bool;
    ~((!(x:A).
         (s:A->bool) (x:A) /\ ~(g:A->A->bool) (x:A) (x:A)
         ==> (s:A->bool) (x:A))
    ==> (?(y:A).
             (s:A->bool) (y:A) /\
             (!(x:A).
                  (g:A->A->bool) (y:A) (x:A) =
                  ((s:A->bool) (x:A) /\ ~(g:A->A->bool) (x:A) (x:A))))) [7]
      by MESON_TAC [];
    ((\(x:A). (s:A->bool) (x:A) /\ ~(g:A->A->bool) (x:A) (x:A)) SUBSET
     (s:A->bool)
     ==> (?(y:A).
              (y:A) IN (s:A->bool) /\
              (g:A->A->bool) (y:A) =
              (\(x:A).
                   (s:A->bool) (x:A) /\ ~(g:A->A->bool) (x:A) (x:A))))
    ==> (F:bool) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; IN; FUN_EQ_THM]),7;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\x:A. s(x) /\\ ~(g x x)")))),8;
  ~(?(g:A->A->bool).
        !(x:A->bool).
            (x:A->bool) SUBSET (s:A->bool)
            ==> (?(y:A).
                     (y:A) IN (s:A->bool) /\
                     (g:A->A->bool) (y:A) = (x:A->bool))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_EXISTS_THM]),6;
  ~({(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)} <=_c (s:A->bool)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_C; IN_ELIM_THM; SURJECTIVE_RIGHT_INVERSE]),9;
  ((((/\) :bool->bool->bool)
    ((((<=_c) :(A->bool)->((A->bool)->bool)->bool) (s :A->bool))
     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
      (\(v :A->bool).
       (((?) :((A->bool)->bool)->bool)
        (\(t :A->bool).
         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
           ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
            (s :A->bool))) (t :A->bool))))))))
   (((~) :bool->bool)
    ((((<=_c) :((A->bool)->bool)->(A->bool)->bool)
      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
       (\(v :A->bool).
        (((?) :((A->bool)->bool)->bool)
         (\(t :A->bool).
          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
            ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
             (s :A->bool))) (t :A->bool))))))) (s :A->bool)))) [11]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [lt_c]),11;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More explicit "injective" version as in Paul Taylor's book.               *)
(* ------------------------------------------------------------------------- *)

let CANTOR_THM_INJ' = Miz3_inline.prove
 (`~(?f:(A->bool)->A. (!x y. f(x) = f(y) ==> x = y))`,
  ("@binding:100/cantor.ml:39:4:CANTOR_THM_INJ':0", {miz|~(?(f:(A->bool)->A).
      !(x:A->bool) (y:A->bool).
          (f:(A->bool)->A) (x:A->bool) = (f:(A->bool)->A) (y:A->bool)
          ==> (x:A->bool) = (y:A->bool)) [1]
proof
  !(f:(A->bool)->A).
      (!(x:A->bool) (y:A->bool).
           (f:(A->bool)->A) (x:A->bool) = (f:(A->bool)->A) (y:A->bool)
           ==> (x:A->bool) = (y:A->bool))
      ==> (F:bool) [2]
  proof
    let f be (A->bool)->A;
    assume !(x:A->bool) (y:A->bool).
               (f:(A->bool)->A) (x:A->bool) =
               (f:(A->bool)->A) (y:A->bool)
               ==> (x:A->bool) = (y:A->bool) [3];
    !(g:A->A->bool).
        (\(a:A).
             {(b:A) | !(s:A->bool).
                          (f:(A->bool)->A) (s:A->bool) = (a:A)
                          ==> (b:A) IN (s:A->bool)}) =
        (g:A->A->bool)
        ==> (F:bool) [4]
    proof
      let g be A->A->bool;
      assume (\(a:A).
                  {(b:A) | !(s:A->bool).
                               (f:(A->bool)->A) (s:A->bool) = (a:A)
                               ==> (b:A) IN (s:A->bool)}) =
             (g:A->A->bool) [5];
      !(s:A->bool).
          ?(x:A).
              !(x':A).
                  (!(s':A->bool).
                       (f:(A->bool)->A) (s':A->bool) = (x:A)
                       ==> (x':A) IN (s':A->bool)) =
                  ((x':A) IN (s:A->bool)) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),3;
      ~(!(s:A->bool).
            ?(x:A).
                (\(a:A).
                     {(b:A) | !(s':A->bool).
                                  (f:(A->bool)->A) (s':A->bool) = (a:A)
                                  ==> (b:A) IN (s':A->bool)})
                (x:A) =
                (s:A->bool))
      ==> (F:bool) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXTENSION; IN_ELIM_THM]),3,6;
      ~(!(s:A->bool). ?(x:A). (g:A->A->bool) (x:A) = (s:A->bool))
      ==> (F:bool) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),3,5,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPEC (parse_term "g:A->A->bool")
     (REWRITE_RULE [NOT_EXISTS_THM] CANTOR_THM_SURJ))),3,5,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC
  (parse_term "(g:A->A->bool) = \\a. { b | !s. f(s) = a ==> b IN s}")),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Another sequence of versions (Lawvere, Cantor, Taylor) taken from         *)
(* http://ncatlab.org/nlab/show/Cantor%27s+theorem.                          *)
(* ------------------------------------------------------------------------- *)

let CANTOR_LAWVERE = Miz3_inline.prove
 (`!h:A->(A->B).
        (!f:A->B. ?x:A. h(x) = f) ==> !n:B->B. ?x. n(x) = x`,
  ("@binding:100/cantor.ml:54:4:CANTOR_LAWVERE:0", {miz|!(h:A->A->B).
    (!(f:A->B). ?(x:A). (h:A->A->B) (x:A) = (f:A->B))
    ==> (!(n:B->B). ?(x:B). (n:B->B) (x:B) = (x:B)) [1]
proof
  !(h:A->A->B) (n:B->B).
      (!(f:A->B). ?(x:A). (h:A->A->B) (x:A) = (f:A->B))
      ==> (?(x:B). (n:B->B) (x:B) = (x:B)) [2]
  proof
    let h be A->A->B;
    let n be B->B;
    assume !(f:A->B). ?(x:A). (h:A->A->B) (x:A) = (f:A->B) [3];
    !(g:A->B).
        (\(a:A). (n:B->B) ((h:A->A->B) (a:A) (a:A))) = (g:A->B)
        ==> (?(x:B). (n:B->B) (x:B) = (x:B)) [4]
    proof
      let g be A->B;
      assume (\(a:A). (n:B->B) ((h:A->A->B) (a:A) (a:A))) = (g:A->B) [5];
      (!(x:A). (n:B->B) ((h:A->A->B) (x:A) (x:A)) = (g:A->B) (x:A))
      ==> (!(f:A->B).
               ?(x:A).
                   !(x':A). (h:A->A->B) (x:A) (x':A) = (f:A->B) (x':A))
      ==> (?(x:B). (n:B->B) (x:B) = (x:B)) [6]
      proof
        assume !(x:A).
                   (n:B->B) ((h:A->A->B) (x:A) (x:A)) = (g:A->B) (x:A) [7];
        assume !(f:A->B).
                   ?(x:A).
                       !(x':A).
                           (h:A->A->B) (x:A) (x':A) = (f:A->B) (x':A) [8];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),8,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [FUN_EQ_THM])),3,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "g:A->B = \\a. (n:B->B) (h a a)")),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CANTOR = Miz3_inline.prove
 (`!f:A->(A->bool). ~(!s. ?x. f x = s)`,
  ("@binding:100/cantor.ml:62:4:CANTOR:0", {miz|!(f:A->A->bool).
    ~(!(s:A->bool). ?(x:A). (f:A->A->bool) (x:A) = (s:A->bool)) [1]
proof
  let f be A->A->bool;
  (?(x:bool). ~(x:bool) = (x:bool)) ==> (F:bool) [2] by MESON_TAC [];
  (!(n:bool->bool). ?(x:bool). (n:bool->bool) (x:bool) = (x:bool))
  ==> (F:bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(~)")))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CANTOR_LAWVERE))),3;
|miz}));;

let CANTOR_TAYLOR = Miz3_inline.prove
 (`!f:(A->bool)->A. ~(!x y. f(x) = f(y) ==> x = y)`,
  ("@binding:100/cantor.ml:67:4:CANTOR_TAYLOR:0", {miz|!(f:(A->bool)->A).
    ~(!(x:A->bool) (y:A->bool).
          (f:(A->bool)->A) (x:A->bool) = (f:(A->bool)->A) (y:A->bool)
          ==> (x:A->bool) = (y:A->bool)) [1]
proof
  !(f:(A->bool)->A).
      (!(x:A->bool) (y:A->bool).
           (f:(A->bool)->A) (x:A->bool) = (f:(A->bool)->A) (y:A->bool)
           ==> (x:A->bool) = (y:A->bool))
      ==> (F:bool) [2]
  proof
    let f be (A->bool)->A;
    assume !(x:A->bool) (y:A->bool).
               (f:(A->bool)->A) (x:A->bool) =
               (f:(A->bool)->A) (y:A->bool)
               ==> (x:A->bool) = (y:A->bool) [3];
    !(s:A->bool).
        ?(x:A).
            !(x':A).
                (!(s':A->bool).
                     (f:(A->bool)->A) (s':A->bool) = (x:A)
                     ==> (x':A) IN (s':A->bool)) =
                ((x':A) IN (s:A->bool)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),3;
    ~(!(s:A->bool).
          ?(x:A).
              (\(a:A).
                   {(b:A) | !(s':A->bool).
                                (f:(A->bool)->A) (s':A->bool) = (a:A)
                                ==> (b:A) IN (s':A->bool)})
              (x:A) =
              (s:A->bool))
    ==> (F:bool) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPEC (parse_term "\\a:A.  { b:A | !s. f(s) = a ==> b IN s}")
     (REWRITE_RULE [NOT_EXISTS_THM] CANTOR))),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SURJECTIVE_COMPOSE = Miz3_inline.prove
 (`(!y. ?x. f(x) = y) /\ (!z. ?y. g(y) = z)
   ==> (!z. ?x. (g o f) x = z)`,
  ("@binding:100/cantor.ml:75:4:SURJECTIVE_COMPOSE:0", {miz|parameter g be ?143206->?143218;
parameter f be ?143209->?143206;
(!(y:?143206).
     ?(x:?143209). (f:?143209->?143206) (x:?143209) = (y:?143206)) /\
(!(z:?143218).
     ?(y:?143206). (g:?143206->?143218) (y:?143206) = (z:?143218))
==> (!(z:?143218).
         ?(x:?143209).
             ((g:?143206->?143218) o (f:?143209->?143206)) (x:?143209) =
             (z:?143218)) [1] by MESON_TAC [o_THM];
|miz}));;

let INJECTIVE_SURJECTIVE_PREIMAGE = Miz3_inline.prove
 (`!f:A->B. (!x y. f(x) = f(y) ==> x = y) ==> !t. ?s. {x | f(x) IN s} = t`,
  ("@binding:100/cantor.ml:80:4:INJECTIVE_SURJECTIVE_PREIMAGE:0", {miz|!(f:A->B).
    (!(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A) ==> (x:A) = (y:A))
    ==> (!(t:A->bool).
             ?(s:B->bool).
                 {(x:A) | (f:A->B) (x:A) IN (s:B->bool)} = (t:A->bool)) [1]
proof
  !(f:A->B) (t:A->bool).
      (!(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A) ==> (x:A) = (y:A))
      ==> (?(s:B->bool).
               {(x:A) | (f:A->B) (x:A) IN (s:B->bool)} = (t:A->bool)) [2]
  proof
    let f be A->B;
    let t be A->bool;
    assume !(x:A) (y:A).
               (f:A->B) (x:A) = (f:A->B) (y:A) ==> (x:A) = (y:A) [3];
    !(x:A).
        (?(x':A).
             (f:A->B) (x:A) = (f:A->B) (x':A) /\ (x':A) IN (t:A->bool)) =
        ((x:A) IN (t:A->bool)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),3;
    {(x:A) | (f:A->B) (x:A) IN
             (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (t:A->bool)} =
    (t:A->bool) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_IMAGE]),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "IMAGE (f:A->B) t")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CANTOR_JOHNSTONE = Miz3_inline.prove
 (`!i:B->S f:B->S->bool.
        ~((!x y. i(x) = i(y) ==> x = y) /\ (!s. ?z. f(z) = s))`,
  ("@binding:100/cantor.ml:87:4:CANTOR_JOHNSTONE:0", {miz|!(i:B->S) (f:B->S->bool).
    ~((!(x:B) (y:B). (i:B->S) (x:B) = (i:B->S) (y:B) ==> (x:B) = (y:B)) /\
      (!(s:S->bool). ?(z:B). (f:B->S->bool) (z:B) = (s:S->bool))) [1]
proof
  !(f:B->S->bool) (i:B->S).
      (!(s:S->bool). ?(z:B). (f:B->S->bool) (z:B) = (s:S->bool))
      ==> (!(x:B) (y:B).
               (i:B->S) (x:B) = (i:B->S) (y:B) ==> (x:B) = (y:B))
      ==> (F:bool) [2]
  proof
    let f be B->S->bool;
    let i be B->S;
    assume !(s:S->bool). ?(z:B). (f:B->S->bool) (z:B) = (s:S->bool) [3];
    assume !(x:B) (y:B).
               (i:B->S) (x:B) = (i:B->S) (y:B) ==> (x:B) = (y:B) [4];
    !(y:B->bool).
        ?(x:S->bool).
            {(x':B) | (i:B->S) (x':B) IN (x:S->bool)} = (y:B->bool) [5]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INJECTIVE_SURJECTIVE_PREIMAGE),4,3,4;
    (!(y:B->bool).
         ?(x:S->bool).
             (\(s:S->bool). {(x':B) | (i:B->S) (x':B) IN (s:S->bool)})
             (x:S->bool) =
             (y:B->bool)) /\
    (!(s:(S->bool)->bool).
         ?(y:B->bool).
             (IMAGE:(B->S->bool)->(B->bool)->(S->bool)->bool)
             (f:B->S->bool)
             (y:B->bool) =
             (s:(S->bool)->bool)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [SURJECTIVE_IMAGE]),4,3,5;
    !(s:(S->bool)->bool).
        ?(x:S->bool).
            ((IMAGE:(B->S->bool)->(B->bool)->(S->bool)->bool)
             (f:B->S->bool) o
             (\(s':S->bool).
                  {(x':B) | (i:B->S) (x':B) IN (s':S->bool)}))
            (x:S->bool) =
            (s:(S->bool)->bool) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SURJECTIVE_COMPOSE),4,3,6;
    ~(!(s:(S->bool)->bool).
          ?(x:S->bool).
              ((IMAGE:(B->S->bool)->(B->bool)->(S->bool)->bool)
               (f:B->S->bool) o
               (\(s':S->bool).
                    {(x':B) | (i:B->S) (x':B) IN (s':S->bool)}))
              (x:S->bool) =
              (s:(S->bool)->bool))
    ==> (F:bool) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPEC
     (parse_term "(IMAGE (f:B->S->bool)) o (\\s:S->bool. {x | i(x) IN s})")
     (REWRITE_RULE [NOT_EXISTS_THM] CANTOR))),4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ========================================================================= *)
(* Theorem 3: countability of rational numbers.                              *)
(* ========================================================================= *)

needs "Library/card.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Definition of rational and countable.                                     *)
(* ------------------------------------------------------------------------- *)

let rational = new_definition
  `rational(r) <=> ?p q. ~(q = 0) /\ (abs(r) = &p / &q)`;;

let countable = new_definition
  `countable s <=> s <=_c (UNIV:num->bool)`;;

(* ------------------------------------------------------------------------- *)
(* Proof of the main result.                                                 *)
(* ------------------------------------------------------------------------- *)

let COUNTABLE_RATIONALS = Miz3_inline.prove
 (`countable { x:real | rational(x)}`,
  ("@binding:100/ratcountable.ml:23:4:COUNTABLE_RATIONALS:0", {miz|(countable:(real->bool)->bool)
{(x:real) | (rational:real->bool) (x:real)} [1]
proof
  !(x:real).
      (?(p:num) (q:num).
           ~((q:num) = 0) /\
           (real_abs:real->real) (x:real) =
           (real_div:real->real->real) ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)(q:num)))
      ==> (?(p1:real) (p2:num).
               (?(x:real) (y:num).
                    (?(p:num) (q:num).
                         (x:real) =
                         (real_div:real->real->real)
                         ((real_of_num:num->real)(p:num))
                         ((real_of_num:num->real)(q:num))) /\
                    (p1:real) = (x:real) /\
                    (p2:num) = (y:num)) /\
               (if (p2:num) = 0
                then (p1:real)
                else (real_neg:real->real) (p1:real)) =
               (x:real)) [2]
    by MESON_TAC [REAL_ARITH (parse_term "(abs(x) = a) ==> (x = a) \\/ x = --a")];
  !(x:real).
      (x:real) IN {(x:real) | (rational:real->bool) (x:real)}
      ==> (?(p1:real) (p2:num).
               (p1:real),(p2:num) IN
               {(x:real),(y:num) | (x:real) IN
                                   {(x:real) | ?(p:num) (q:num).
                                                   (x:real) =
                                                   (real_div:real->real->real)
                                                   ((real_of_num:num->real)
                                                   (p:num))
                                                   ((real_of_num:num->real)
                                                   (q:num))} /\
                                   (y:num) IN (:num)} /\
               (if (p2:num) = 0
                then (p1:real)
                else (real_neg:real->real) (p1:real)) =
               (x:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; rational; IN_UNIV; PAIR_EQ]),2;
  !(x:real).
      (x:real) IN {(x:real) | (rational:real->bool) (x:real)}
      ==> (?(p1:real) (p2:num).
               (p1:real),(p2:num) IN
               {(x:real),(y:num) | (x:real) IN
                                   {(x:real) | ?(p:num) (q:num).
                                                   (x:real) =
                                                   (real_div:real->real->real)
                                                   ((real_of_num:num->real)
                                                   (p:num))
                                                   ((real_of_num:num->real)
                                                   (q:num))} /\
                                   (y:num) IN (:num)} /\
               (\((x:real),(b:num)).
                    if (b:num) = 0
                    then (x:real)
                    else (real_neg:real->real) (x:real))
               ((p1:real),(p2:num)) =
               (x:real)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV)),3;
  ?(g:real#num->real).
      !(x:real).
          (x:real) IN {(x:real) | (rational:real->bool) (x:real)}
          ==> (?(p1:real) (p2:num).
                   (p1:real),(p2:num) IN
                   {(x:real),(y:num) | (x:real) IN
                                       {(x:real) | ?(p:num) (q:num).
                                                       (x:real) =
                                                       (real_div:real->real->real)
                                                       ((real_of_num:num->real)
                                                       (p:num))
                                                       ((real_of_num:num->real)
                                                       (q:num))} /\
                                       (y:num) IN (:num)} /\
                   (g:real#num->real) ((p1:real),(p2:num)) = (x:real)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\(x,b). if b = 0 then x else --x")),4;
  {(x:real) | (rational:real->bool) (x:real)} <=_c
  {(x:real) | ?(p:num) (q:num).
                  (x:real) =
                  (real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num))} *_c
  (:num) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_C; EXISTS_PAIR_THM; mul_c]),5;
  !(x:real).
      (?(p:num) (q:num).
           (x:real) =
           (real_div:real->real->real) ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)(q:num)))
      ==> (?(p1:num) (p2:num).
               (?(x:num) (y:num). (p1:num),(p2:num) = (x:num),(y:num)) /\
               (real_div:real->real->real)
               ((real_of_num:num->real)(p1:num))
               ((real_of_num:num->real)(p2:num)) =
               (x:real)) [7] from MESON_TAC [];
  !(x:real).
      (x:real) IN
      {(x:real) | ?(p:num) (q:num).
                      (x:real) =
                      (real_div:real->real->real)
                      ((real_of_num:num->real)(p:num))
                      ((real_of_num:num->real)(q:num))}
      ==> (?(p1:num) (p2:num).
               (p1:num),(p2:num) IN {(x:num),(y:num) | (T:bool)} /\
               (real_div:real->real->real)
               ((real_of_num:num->real)(p1:num))
               ((real_of_num:num->real)(p2:num)) =
               (x:real)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; rational]),7;
  !(x:real).
      (x:real) IN
      {(x:real) | ?(p:num) (q:num).
                      (x:real) =
                      (real_div:real->real->real)
                      ((real_of_num:num->real)(p:num))
                      ((real_of_num:num->real)(q:num))}
      ==> (?(p1:num) (p2:num).
               (p1:num),(p2:num) IN {(x:num),(y:num) | (T:bool)} /\
               (\((p:num),(q:num)).
                    (real_div:real->real->real)
                    ((real_of_num:num->real)(p:num))
                    ((real_of_num:num->real)(q:num)))
               ((p1:num),(p2:num)) =
               (x:real)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV)),8;
  ?(g:num#num->real).
      !(x:real).
          (x:real) IN
          {(x:real) | ?(p:num) (q:num).
                          (x:real) =
                          (real_div:real->real->real)
                          ((real_of_num:num->real)(p:num))
                          ((real_of_num:num->real)(q:num))}
          ==> (?(p1:num) (p2:num).
                   (p1:num),(p2:num) IN {(x:num),(y:num) | (T:bool)} /\
                   (g:num#num->real) ((p1:num),(p2:num)) = (x:real)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\(p,q). &p / &q")),9;
  {(x:real) | ?(p:num) (q:num).
                  (x:real) =
                  (real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num))} <=_c
  (:num) *_c (:num) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_C; EXISTS_PAIR_THM; mul_c; IN_UNIV]),10;
  (:num) *_c (:num) <=_c (:num) [12]
    from MESON_TAC [CARD_MUL_ABSORB_LE; CARD_LE_REFL; num_INFINITE];
  {(x:real) | ?(p:num) (q:num).
                  (x:real) =
                  (real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num))} <=_c
  (:num) *_c (:num) /\
  (:num) *_c (:num) <=_c (:num) [13]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),11,12;
  {(x:real) | ?(p:num) (q:num).
                  (x:real) =
                  (real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num))} <=_c
  (:num) [14]
    by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(UNIV *_c UNIV):num#num->bool")),13;
  (INFINITE:(num->bool)->bool) (:num) /\
  {(x:real) | ?(p:num) (q:num).
                  (x:real) =
                  (real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num))} <=_c
  (:num) [15] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [num_INFINITE]),14;
  {(x:real) | ?(p:num) (q:num).
                  (x:real) =
                  (real_div:real->real->real)
                  ((real_of_num:num->real)(p:num))
                  ((real_of_num:num->real)(q:num))} *_c
  (:num) <=_c
  (:num) [16]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CARD_MUL_ABSORB_LE),15;
  ((((/\) :bool->bool->bool)
    ((((<=_c) :(real->bool)->(real#num->bool)->bool)
      ((GSPEC :(real->bool)->real->bool)
       (\(v :real).
        (((?) :(real->bool)->bool)
         (\(x :real).
          ((((SETSPEC :real->bool->real->bool) (v :real))
            ((rational :real->bool) (x :real))) (x :real)))))))
     ((((*_c) :(real->bool)->(num->bool)->real#num->bool)
       ((GSPEC :(real->bool)->real->bool)
        (\(v :real).
         (((?) :(real->bool)->bool)
          (\(x :real).
           ((((SETSPEC :real->bool->real->bool) (v :real))
             (((?) :(num->bool)->bool)
              (\(p :num).
               (((?) :(num->bool)->bool)
                (\(q :num).
                 ((((=) :real->real->bool) (x :real))
                  (((real_div :real->real->real)
                    ((real_of_num :num->real) (p :num)))
                   ((real_of_num :num->real) (q :num)))))))))
            (x :real))))))) (UNIV :num->bool))))
   ((((<=_c) :(real#num->bool)->(num->bool)->bool)
     ((((*_c) :(real->bool)->(num->bool)->real#num->bool)
       ((GSPEC :(real->bool)->real->bool)
        (\(v :real).
         (((?) :(real->bool)->bool)
          (\(x :real).
           ((((SETSPEC :real->bool->real->bool) (v :real))
             (((?) :(num->bool)->bool)
              (\(p :num).
               (((?) :(num->bool)->bool)
                (\(q :num).
                 ((((=) :real->real->bool) (x :real))
                  (((real_div :real->real->real)
                    ((real_of_num :num->real) (p :num)))
                   ((real_of_num :num->real) (q :num)))))))))
            (x :real))))))) (UNIV :num->bool))) (UNIV :num->bool))) [17]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),6,16;
  {(x:real) | (rational:real->bool) (x:real)} <=_c (:num) [18] by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC CARD_LE_TRANS
  (parse_term "{ x:real | ?p q. x = &p / &q } *_c (UNIV:num->bool)")),17;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [countable]),18;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Maybe I should actually prove equality?                                   *)
(* ------------------------------------------------------------------------- *)

let denumerable = new_definition
  `denumerable s <=> s =_c (UNIV:num->bool)`;;

let DENUMERABLE_RATIONALS = Miz3_inline.prove
 (`denumerable { x:real | rational(x)}`,
  ("@binding:100/ratcountable.ml:49:4:DENUMERABLE_RATIONALS:0", {miz|(denumerable:(real->bool)->bool)
{(x:real) | (rational:real->bool) (x:real)} [1]
proof
  !(p:num).
      ?(p':num) (q:num).
          ~((q:num) = 0) /\
          (real_abs:real->real) ((real_of_num:num->real)(p:num)) =
          (real_div:real->real->real) ((real_of_num:num->real)(p':num))
          ((real_of_num:num->real)(q:num)) [2]
  proof
    let p be num;
    ~(1 = 0) /\
    (real_abs:real->real) ((real_of_num:num->real)(p:num)) =
    (real_div:real->real->real) ((real_of_num:num->real)(p:num))
    ((real_of_num:num->real)1) [3]
      by REWRITE_TAC [REAL_DIV_1; REAL_ABS_NUM; ARITH_EQ];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY EXISTS_TAC [parse_term "p:num"; parse_term "1"]),3;
  !(x:num).
      ?(p:num) (q:num).
          ~((q:num) = 0) /\
          (real_abs:real->real) ((real_of_num:num->real)(x:num)) =
          (real_div:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)(q:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "p:num")),2;
  (!(x:num).
       (x:num) IN (:num)
       ==> (real_of_num:num->real)(x:num) IN
           {(x:real) | (rational:real->bool) (x:real)}) /\
  (!(x:num) (y:num).
       (x:num) IN (:num) /\
       (y:num) IN (:num) /\
       (real_of_num:num->real)(x:num) = (real_of_num:num->real)(y:num)
       ==> (x:num) = (y:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [IN_ELIM_THM; IN_UNIV; REAL_OF_NUM_EQ; rational]),4;
  ?(f:num->real).
      (!(x:num).
           (x:num) IN (:num)
           ==> (f:num->real) (x:num) IN
               {(x:real) | (rational:real->bool) (x:real)}) /\
      (!(x:num) (y:num).
           (x:num) IN (:num) /\
           (y:num) IN (:num) /\
           (f:num->real) (x:num) = (f:num->real) (y:num)
           ==> (x:num) = (y:num)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "&")),5;
  (:num) <=_c {(x:real) | (rational:real->bool) (x:real)} [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [le_c]),6;
  ((((/\) :bool->bool->bool)
    ((((<=_c) :(real->bool)->(num->bool)->bool)
      ((GSPEC :(real->bool)->real->bool)
       (\(v :real).
        (((?) :(real->bool)->bool)
         (\(x :real).
          ((((SETSPEC :real->bool->real->bool) (v :real))
            ((rational :real->bool) (x :real))) (x :real)))))))
     (UNIV :num->bool)))
   ((((<=_c) :(num->bool)->(real->bool)->bool) (UNIV :num->bool))
    ((GSPEC :(real->bool)->real->bool)
     (\(v :real).
      (((?) :(real->bool)->bool)
       (\(x :real).
        ((((SETSPEC :real->bool->real->bool) (v :real))
          ((rational :real->bool) (x :real))) (x :real)))))))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM countable; COUNTABLE_RATIONALS]),7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [denumerable; GSYM CARD_LE_ANTISYM]),8;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Expand out the cardinal comparison definitions for explicitness.          *)
(* ------------------------------------------------------------------------- *)

let DENUMERABLE_RATIONALS_EXPAND = Miz3_inline.prove
 (`?rat:num->real. (!n. rational(rat n)) /\
                   (!x. rational x ==> ?!n. x = rat n)`,
  ("@binding:100/ratcountable.ml:62:4:DENUMERABLE_RATIONALS_EXPAND:0", {miz|?(rat:num->real).
    (!(n:num). (rational:real->bool) ((rat:num->real) (n:num))) /\
    (!(x:real).
         (rational:real->bool) (x:real)
         ==> (?!(n:num). (x:real) = (rat:num->real) (n:num))) [1]
proof
  !(f:num->real).
      (!(x:num). (rational:real->bool) ((f:num->real) (x:num))) /\
      (!(y:real).
           (rational:real->bool) (y:real)
           ==> (?!(x:num). (f:num->real) (x:num) = (y:real)))
      ==> (!(n:num). (rational:real->bool) ((f:num->real) (n:num))) /\
          (!(x:real).
               (rational:real->bool) (x:real)
               ==> (?!(n:num). (x:real) = (f:num->real) (n:num))) [2]
    by MESON_TAC [];
  (?(f:num->real).
       (!(x:num). (rational:real->bool) ((f:num->real) (x:num))) /\
       (!(y:real).
            (rational:real->bool) (y:real)
            ==> (?!(x:num). (f:num->real) (x:num) = (y:real))))
  ==> (?(rat:num->real).
           (!(n:num). (rational:real->bool) ((rat:num->real) (n:num))) /\
           (!(x:real).
                (rational:real->bool) (x:real)
                ==> (?!(n:num). (x:real) = (rat:num->real) (n:num)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),2;
  ((((==>) :bool->bool->bool)
    (((?) :((num->real)->bool)->bool)
     (\(f :num->real).
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(x :num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (x :num))
             (UNIV :num->bool)))
           ((((IN) :real->(real->bool)->bool)
             ((f :num->real) (x :num)))
            ((GSPEC :(real->bool)->real->bool)
             (\(v :real).
              (((?) :(real->bool)->bool)
               (\(x :real).
                ((((SETSPEC :real->bool->real->bool) (v :real))
                  ((rational :real->bool) (x :real))) (x :real)))))))))))
       (((!) :(real->bool)->bool)
        (\(y :real).
         ((((==>) :bool->bool->bool)
           ((((IN) :real->(real->bool)->bool) (y :real))
            ((GSPEC :(real->bool)->real->bool)
             (\(v :real).
              (((?) :(real->bool)->bool)
               (\(x :real).
                ((((SETSPEC :real->bool->real->bool) (v :real))
                  ((rational :real->bool) (x :real))) (x :real))))))))
          (((?!) :(num->bool)->bool)
           (\(x :num).
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               (UNIV :num->bool)))
             ((((=) :real->real->bool) ((f :num->real) (x :num)))
              (y :real))))))))))))
   (((?) :((num->real)->bool)->bool)
    (\(rat :num->real).
     ((((/\) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(n :num).
         ((rational :real->bool) ((rat :num->real) (n :num))))))
      (((!) :(real->bool)->bool)
       (\(x :real).
        ((((==>) :bool->bool->bool) ((rational :real->bool) (x :real)))
         (((?!) :(num->bool)->bool)
          (\(n :num).
           ((((=) :real->real->bool) (x :real))
            ((rat :num->real) (n :num)))))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNIV; IN_ELIM_THM]),3;
  (:num) =_c {(x:real) | (rational:real->bool) (x:real)}
  ==> (?(rat:num->real).
           (!(n:num). (rational:real->bool) ((rat:num->real) (n:num))) /\
           (!(x:real).
                (rational:real->bool) (x:real)
                ==> (?!(n:num). (x:real) = (rat:num->real) (n:num)))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [eq_c]),4;
  {(x:real) | (rational:real->bool) (x:real)} =_c (:num)
  ==> (?(rat:num->real).
           (!(n:num). (rational:real->bool) ((rat:num->real) (n:num))) /\
           (!(x:real).
                (rational:real->bool) (x:real)
                ==> (?!(n:num). (x:real) = (rat:num->real) (n:num)))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [CARD_EQ_SYM]),5;
  (denumerable:(real->bool)->bool)
  {(x:real) | (rational:real->bool) (x:real)}
  ==> (?(rat:num->real).
           (!(n:num). (rational:real->bool) ((rat:num->real) (n:num))) /\
           (!(x:real).
                (rational:real->bool) (x:real)
                ==> (?!(n:num). (x:real) = (rat:num->real) (n:num)))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [denumerable]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC DENUMERABLE_RATIONALS),7;
|miz}));;

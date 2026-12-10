(* ========================================================================= *)
(* Schnirelmann density and its basic properties (not Mann's theorem yet).   *)
(* ========================================================================= *)

needs "Multivariate/misc.ml";;
needs "Library/products.ml";;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The basic definition.                                                     *)
(* ------------------------------------------------------------------------- *)

let count = new_definition
 `count s n = CARD (s INTER (1..n))`;;

let schnirelmann = new_definition
 `schnirelmann s = inf { &(count s n) / &n | 1 <= n}`;;

(* ------------------------------------------------------------------------- *)
(* Basic properties of the "count" function.                                 *)
(* ------------------------------------------------------------------------- *)

let COUNT_BOUND = Miz3_inline.prove
 (`!s. count s n <= n`,
  ("@binding:Examples/schnirelmann.ml:23:4:COUNT_BOUND:0", {miz|parameter n be num;
forall s. count s n <= n
proof
  let s be num->bool;
  CARD (s INTER (1..n)) <= n [sufficient]
  proof
    CARD (s INTER (1..n)) <= CARD (1..n) [sufficient2]
    proof
      s INTER (1..n) SUBSET 1..n /\ FINITE (1..n) [sufficient3] by (REWRITE_TAC [FINITE_NUMSEG] THEN SET_TAC []);
    qed by MATCH_MP_TAC CARD_SUBSET, sufficient3;
  qed by GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_1], sufficient2;
qed by REWRITE_TAC [count], sufficient;
|miz}));;

let COUNT_UNIV = Miz3_inline.prove
 (`!n. count (:num) n = n`,
  ("@binding:Examples/schnirelmann.ml:29:4:COUNT_UNIV:0", {miz|forall n. count (:num) n = n by REWRITE_TAC [count; INTER_UNIV; CARD_NUMSEG_1];
|miz}));;

let COUNT_MONO = Miz3_inline.prove
 (`!s t n. s SUBSET t ==> count s n <= count t n`,
  ("@binding:Examples/schnirelmann.ml:33:4:COUNT_MONO:0", {miz|forall s t n. s SUBSET t ==> count s n <= count t n
proof
  let s t be num->bool;
  let n be num;
  assume s SUBSET t [hyp];
  CARD (s INTER (1..n)) <= CARD (t INTER (1..n)) [sufficient]
  proof
    s INTER (1..n) SUBSET t INTER (1..n) /\ FINITE (t INTER (1..n)) [sufficient2] by (ASM_SIMP_TAC [FINITE_INTER; FINITE_NUMSEG] THEN ASM SET_TAC []), hyp;
  qed by MATCH_MP_TAC CARD_SUBSET, sufficient2;
qed by REWRITE_TAC [count], sufficient;
|miz}));;

let COUNT_INSENSITIVE = Miz3_inline.prove
 (`!s t n. (!m. 1 <= m ==> (m IN s <=> m IN t))
         ==> count s n = count t n`,
  ("@binding:Examples/schnirelmann.ml:39:4:COUNT_INSENSITIVE:0", {miz|forall s t n.
    (forall m. 1 <= m ==> (m IN s <=> m IN t))
    ==> count s n = count t n
proof
  let s t be num->bool;
  let n be num;
  assume forall m. 1 <= m ==> (m IN s <=> m IN t) [hyp];
  CARD (s INTER (1..n)) = CARD (t INTER (1..n)) [sufficient]
  proof
    s INTER (1..n) = t INTER (1..n) [sufficient2] by (REWRITE_TAC [EXTENSION; IN_INTER; IN_NUMSEG] THEN ASM_MESON_TAC []), hyp;
  qed by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [count], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The straightforward properties of Schnirelmann density.                   *)
(* ------------------------------------------------------------------------- *)

let SCHNIRELMANN_UBOUND,SCHNIRELMANN_LBOUND = ((Miz3_inline.theorem "@binding:Examples/schnirelmann.ml:50:4:SCHNIRELMANN_UBOUND:0" {miz|parameter s be num->bool;
!(n:num).
    1 <= (n:num)
    ==> (real_le:real->real->bool)
        ((schnirelmann:(num->bool)->real) (s:num->bool))
        ((real_div:real->real->real)
         ((real_of_num:num->real)((count:(num->bool)->num->num)
                                  (s:num->bool)
                                 (n:num)))
        ((real_of_num:num->real)(n:num))) [1]
proof
  ~({(real_div:real->real->real)
     ((real_of_num:num->real)((count:(num->bool)->num->num)
                              (s:num->bool)
                             (n:num)))
     ((real_of_num:num->real)(n:num)) | 1 <= (n:num)} =
    {}) [2] by SET_TAC [LE_REFL];
  !(n:num).
      1 <= (n:num)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((count:(num->bool)->num->num)
                                    (s:num->bool)
                                   (n:num)))
          ((real_of_num:num->real)(n:num))) [3]
    from SIMP_TAC [REAL_LE_DIV; REAL_POS];
  ?(b:real).
      !(n:num).
          1 <= (n:num)
          ==> (real_le:real->real->bool) (b:real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)((count:(num->bool)->num->num)
                                        (s:num->bool)
                                       (n:num)))
              ((real_of_num:num->real)(n:num))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "&0")),3;
  ~({(real_div:real->real->real)
     ((real_of_num:num->real)((count:(num->bool)->num->num)
                              (s:num->bool)
                             (n:num)))
     ((real_of_num:num->real)(n:num)) | 1 <= (n:num)} =
    {}) /\
  (?(b:real).
       !(n:num).
           1 <= (n:num)
           ==> (real_le:real->real->bool) (b:real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)((count:(num->bool)->num->num)
                                         (s:num->bool)
                                        (n:num)))
               ((real_of_num:num->real)(n:num)))) [5]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,4;
  (!(n:num).
       1 <= (n:num)
       ==> (real_le:real->real->bool)
           ((schnirelmann:(num->bool)->real) (s:num->bool))
           ((real_div:real->real->real)
            ((real_of_num:num->real)((count:(num->bool)->num->num)
                                     (s:num->bool)
                                    (n:num)))
           ((real_of_num:num->real)(n:num)))) /\
  (!(b:real).
       (!(n:num).
            1 <= (n:num)
            ==> (real_le:real->real->bool) (b:real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)((count:(num->bool)->num->num)
                                          (s:num->bool)
                                         (n:num)))
                ((real_of_num:num->real)(n:num))))
       ==> (real_le:real->real->bool) (b:real)
           ((schnirelmann:(num->bool)->real) (s:num->bool)))
  ==> (!(n:num).
           1 <= (n:num)
           ==> (real_le:real->real->bool)
               ((schnirelmann:(num->bool)->real) (s:num->bool))
               ((real_div:real->real->real)
                ((real_of_num:num->real)((count:(num->bool)->num->num)
                                         (s:num->bool)
                                        (n:num)))
               ((real_of_num:num->real)(n:num)))) /\
      (!(b:real).
           (!(n:num).
                1 <= (n:num)
                ==> (real_le:real->real->bool) (b:real)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)((count:(num->bool)->num->num)
                                              (s:num->bool)
                                             (n:num)))
                    ((real_of_num:num->real)(n:num))))
           ==> (real_le:real->real->bool) (b:real)
               ((schnirelmann:(num->bool)->real) (s:num->bool))) [6]
    from MESON_TAC [];
  (~({(real_div:real->real->real)
      ((real_of_num:num->real)((count:(num->bool)->num->num)
                               (s:num->bool)
                              (n:num)))
      ((real_of_num:num->real)(n:num)) | 1 <= (n:num)} =
     {}) /\
   (?(b:real).
        !(n:num).
            1 <= (n:num)
            ==> (real_le:real->real->bool) (b:real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)((count:(num->bool)->num->num)
                                          (s:num->bool)
                                         (n:num)))
                ((real_of_num:num->real)(n:num))))
   ==> (!(n:num).
            1 <= (n:num)
            ==> (real_le:real->real->bool)
                ((schnirelmann:(num->bool)->real) (s:num->bool))
                ((real_div:real->real->real)
                 ((real_of_num:num->real)((count:(num->bool)->num->num)
                                          (s:num->bool)
                                         (n:num)))
                ((real_of_num:num->real)(n:num)))) /\
       (!(b:real).
            (!(n:num).
                 1 <= (n:num)
                 ==> (real_le:real->real->bool) (b:real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)((count:(num->bool)->num->num)
                                               (s:num->bool)
                                              (n:num)))
                     ((real_of_num:num->real)(n:num))))
            ==> (real_le:real->real->bool) (b:real)
                ((schnirelmann:(num->bool)->real) (s:num->bool))))
  ==> (!(n:num).
           1 <= (n:num)
           ==> (real_le:real->real->bool)
               ((schnirelmann:(num->bool)->real) (s:num->bool))
               ((real_div:real->real->real)
                ((real_of_num:num->real)((count:(num->bool)->num->num)
                                         (s:num->bool)
                                        (n:num)))
               ((real_of_num:num->real)(n:num)))) /\
      (!(b:real).
           (!(n:num).
                1 <= (n:num)
                ==> (real_le:real->real->bool) (b:real)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)((count:(num->bool)->num->num)
                                              (s:num->bool)
                                             (n:num)))
                    ((real_of_num:num->real)(n:num))))
           ==> (real_le:real->real->bool) (b:real)
               ((schnirelmann:(num->bool)->real) (s:num->bool))) [7]
    by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),5,6;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(real->bool)->(real->bool)->bool)
           ((GSPEC :(real->bool)->real->bool)
            (\(v :real).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :real->bool->real->bool) (v :real))
                 ((((<=) :num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))
                (((real_div :real->real->real)
                  ((real_of_num :num->real)
                   (((count :(num->bool)->num->num) (s :num->bool))
                    (n :num)))) ((real_of_num :num->real) (n :num)))))))))
          (EMPTY :real->bool))))
       (((?) :(real->bool)->bool)
        (\(b :real).
         (((!) :(real->bool)->bool)
          (\(x :real).
           ((((==>) :bool->bool->bool)
             ((((IN) :real->(real->bool)->bool) (x :real))
              ((GSPEC :(real->bool)->real->bool)
               (\(v :real).
                (((?) :(num->bool)->bool)
                 (\(n :num).
                  ((((SETSPEC :real->bool->real->bool) (v :real))
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   (((real_div :real->real->real)
                     ((real_of_num :num->real)
                      (((count :(num->bool)->num->num) (s :num->bool))
                       (n :num)))) ((real_of_num :num->real) (n :num))))))))))
            (((real_le :real->real->bool) (b :real)) (x :real)))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(real->bool)->bool)
        (\(x :real).
         ((((==>) :bool->bool->bool)
           ((((IN) :real->(real->bool)->bool) (x :real))
            ((GSPEC :(real->bool)->real->bool)
             (\(v :real).
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((SETSPEC :real->bool->real->bool) (v :real))
                  ((((<=) :num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num)))
                 (((real_div :real->real->real)
                   ((real_of_num :num->real)
                    (((count :(num->bool)->num->num) (s :num->bool))
                     (n :num)))) ((real_of_num :num->real) (n :num))))))))))
          (((real_le :real->real->bool)
            ((inf :(real->bool)->real)
             ((GSPEC :(real->bool)->real->bool)
              (\(v :real).
               (((?) :(num->bool)->bool)
                (\(n :num).
                 ((((SETSPEC :real->bool->real->bool) (v :real))
                   ((((<=) :num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (n :num)))
                  (((real_div :real->real->real)
                    ((real_of_num :num->real)
                     (((count :(num->bool)->num->num) (s :num->bool))
                      (n :num)))) ((real_of_num :num->real) (n :num))))))))))
           (x :real))))))
      (((!) :(real->bool)->bool)
       (\(b :real).
        ((((==>) :bool->bool->bool)
          (((!) :(real->bool)->bool)
           (\(x :real).
            ((((==>) :bool->bool->bool)
              ((((IN) :real->(real->bool)->bool) (x :real))
               ((GSPEC :(real->bool)->real->bool)
                (\(v :real).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :real->bool->real->bool) (v :real))
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    (((real_div :real->real->real)
                      ((real_of_num :num->real)
                       (((count :(num->bool)->num->num) (s :num->bool))
                        (n :num))))
                     ((real_of_num :num->real) (n :num))))))))))
             (((real_le :real->real->bool) (b :real)) (x :real))))))
         (((real_le :real->real->bool) (b :real))
          ((inf :(real->bool)->real)
           ((GSPEC :(real->bool)->real->bool)
            (\(v :real).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :real->bool->real->bool) (v :real))
                 ((((<=) :num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))
                (((real_div :real->real->real)
                  ((real_of_num :num->real)
                   (((count :(num->bool)->num->num) (s :num->bool))
                    (n :num)))) ((real_of_num :num->real) (n :num))))))))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(n :num).
       ((((==>) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (n :num)))
        (((real_le :real->real->bool)
          ((schnirelmann :(num->bool)->real) (s :num->bool)))
         (((real_div :real->real->real)
           ((real_of_num :num->real)
            (((count :(num->bool)->num->num) (s :num->bool)) (n :num))))
          ((real_of_num :num->real) (n :num))))))))
    (((!) :(real->bool)->bool)
     (\(b :real).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((==>) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (n :num)))
           (((real_le :real->real->bool) (b :real))
            (((real_div :real->real->real)
              ((real_of_num :num->real)
               (((count :(num->bool)->num->num) (s :num->bool))
                (n :num)))) ((real_of_num :num->real) (n :num))))))))
       (((real_le :real->real->bool) (b :real))
        ((schnirelmann :(num->bool)->real) (s :num->bool)))))))) [8] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [SET_RULE
     (parse_term "(!x. x IN {f x | P x} ==> Q x) <=> !x. P x ==> Q(f x)");
  GSYM schnirelmann]),7;
  (!(n:num).
       1 <= (n:num)
       ==> (real_le:real->real->bool)
           ((schnirelmann:(num->bool)->real) (s:num->bool))
           ((real_div:real->real->real)
            ((real_of_num:num->real)((count:(num->bool)->num->num)
                                     (s:num->bool)
                                    (n:num)))
           ((real_of_num:num->real)(n:num)))) /\
  (!(b:real).
       (!(n:num).
            1 <= (n:num)
            ==> (real_le:real->real->bool) (b:real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)((count:(num->bool)->num->num)
                                          (s:num->bool)
                                         (n:num)))
                ((real_of_num:num->real)(n:num))))
       ==> (real_le:real->real->bool) (b:real)
           ((schnirelmann:(num->bool)->real) (s:num->bool))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPEC (parse_term "{ &(count s n) / &n | 1 <= n}") INF)),8;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. 1 <= n ==> schnirelmann s <= &(count s n) / &n) /\\\n   (!b. (!n. 1 <= n ==> b <= &(count s n) / &n) ==> b <= schnirelmann s)") (ACCEPT_TAC o CONJUNCT1)),9;
|miz}),(Miz3_inline.theorem "@binding:Examples/schnirelmann.ml:50:24:SCHNIRELMANN_LBOUND:0" {miz|parameter s be num->bool;
!(b:real).
    (!(n:num).
         1 <= (n:num)
         ==> (real_le:real->real->bool) (b:real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)((count:(num->bool)->num->num)
                                       (s:num->bool)
                                      (n:num)))
             ((real_of_num:num->real)(n:num))))
    ==> (real_le:real->real->bool) (b:real)
        ((schnirelmann:(num->bool)->real) (s:num->bool)) [1]
proof
  ~({(real_div:real->real->real)
     ((real_of_num:num->real)((count:(num->bool)->num->num)
                              (s:num->bool)
                             (n:num)))
     ((real_of_num:num->real)(n:num)) | 1 <= (n:num)} =
    {}) [2] by SET_TAC [LE_REFL];
  !(n:num).
      1 <= (n:num)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((count:(num->bool)->num->num)
                                    (s:num->bool)
                                   (n:num)))
          ((real_of_num:num->real)(n:num))) [3]
    from SIMP_TAC [REAL_LE_DIV; REAL_POS];
  ?(b:real).
      !(n:num).
          1 <= (n:num)
          ==> (real_le:real->real->bool) (b:real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)((count:(num->bool)->num->num)
                                        (s:num->bool)
                                       (n:num)))
              ((real_of_num:num->real)(n:num))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "&0")),3;
  ~({(real_div:real->real->real)
     ((real_of_num:num->real)((count:(num->bool)->num->num)
                              (s:num->bool)
                             (n:num)))
     ((real_of_num:num->real)(n:num)) | 1 <= (n:num)} =
    {}) /\
  (?(b:real).
       !(n:num).
           1 <= (n:num)
           ==> (real_le:real->real->bool) (b:real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)((count:(num->bool)->num->num)
                                         (s:num->bool)
                                        (n:num)))
               ((real_of_num:num->real)(n:num)))) [5]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,4;
  (!(n:num).
       1 <= (n:num)
       ==> (real_le:real->real->bool)
           ((schnirelmann:(num->bool)->real) (s:num->bool))
           ((real_div:real->real->real)
            ((real_of_num:num->real)((count:(num->bool)->num->num)
                                     (s:num->bool)
                                    (n:num)))
           ((real_of_num:num->real)(n:num)))) /\
  (!(b:real).
       (!(n:num).
            1 <= (n:num)
            ==> (real_le:real->real->bool) (b:real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)((count:(num->bool)->num->num)
                                          (s:num->bool)
                                         (n:num)))
                ((real_of_num:num->real)(n:num))))
       ==> (real_le:real->real->bool) (b:real)
           ((schnirelmann:(num->bool)->real) (s:num->bool)))
  ==> (!(n:num).
           1 <= (n:num)
           ==> (real_le:real->real->bool)
               ((schnirelmann:(num->bool)->real) (s:num->bool))
               ((real_div:real->real->real)
                ((real_of_num:num->real)((count:(num->bool)->num->num)
                                         (s:num->bool)
                                        (n:num)))
               ((real_of_num:num->real)(n:num)))) /\
      (!(b:real).
           (!(n:num).
                1 <= (n:num)
                ==> (real_le:real->real->bool) (b:real)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)((count:(num->bool)->num->num)
                                              (s:num->bool)
                                             (n:num)))
                    ((real_of_num:num->real)(n:num))))
           ==> (real_le:real->real->bool) (b:real)
               ((schnirelmann:(num->bool)->real) (s:num->bool))) [6]
    from MESON_TAC [];
  (~({(real_div:real->real->real)
      ((real_of_num:num->real)((count:(num->bool)->num->num)
                               (s:num->bool)
                              (n:num)))
      ((real_of_num:num->real)(n:num)) | 1 <= (n:num)} =
     {}) /\
   (?(b:real).
        !(n:num).
            1 <= (n:num)
            ==> (real_le:real->real->bool) (b:real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)((count:(num->bool)->num->num)
                                          (s:num->bool)
                                         (n:num)))
                ((real_of_num:num->real)(n:num))))
   ==> (!(n:num).
            1 <= (n:num)
            ==> (real_le:real->real->bool)
                ((schnirelmann:(num->bool)->real) (s:num->bool))
                ((real_div:real->real->real)
                 ((real_of_num:num->real)((count:(num->bool)->num->num)
                                          (s:num->bool)
                                         (n:num)))
                ((real_of_num:num->real)(n:num)))) /\
       (!(b:real).
            (!(n:num).
                 1 <= (n:num)
                 ==> (real_le:real->real->bool) (b:real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)((count:(num->bool)->num->num)
                                               (s:num->bool)
                                              (n:num)))
                     ((real_of_num:num->real)(n:num))))
            ==> (real_le:real->real->bool) (b:real)
                ((schnirelmann:(num->bool)->real) (s:num->bool))))
  ==> (!(n:num).
           1 <= (n:num)
           ==> (real_le:real->real->bool)
               ((schnirelmann:(num->bool)->real) (s:num->bool))
               ((real_div:real->real->real)
                ((real_of_num:num->real)((count:(num->bool)->num->num)
                                         (s:num->bool)
                                        (n:num)))
               ((real_of_num:num->real)(n:num)))) /\
      (!(b:real).
           (!(n:num).
                1 <= (n:num)
                ==> (real_le:real->real->bool) (b:real)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)((count:(num->bool)->num->num)
                                              (s:num->bool)
                                             (n:num)))
                    ((real_of_num:num->real)(n:num))))
           ==> (real_le:real->real->bool) (b:real)
               ((schnirelmann:(num->bool)->real) (s:num->bool))) [7]
    by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),5,6;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(real->bool)->(real->bool)->bool)
           ((GSPEC :(real->bool)->real->bool)
            (\(v :real).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :real->bool->real->bool) (v :real))
                 ((((<=) :num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))
                (((real_div :real->real->real)
                  ((real_of_num :num->real)
                   (((count :(num->bool)->num->num) (s :num->bool))
                    (n :num)))) ((real_of_num :num->real) (n :num)))))))))
          (EMPTY :real->bool))))
       (((?) :(real->bool)->bool)
        (\(b :real).
         (((!) :(real->bool)->bool)
          (\(x :real).
           ((((==>) :bool->bool->bool)
             ((((IN) :real->(real->bool)->bool) (x :real))
              ((GSPEC :(real->bool)->real->bool)
               (\(v :real).
                (((?) :(num->bool)->bool)
                 (\(n :num).
                  ((((SETSPEC :real->bool->real->bool) (v :real))
                    ((((<=) :num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   (((real_div :real->real->real)
                     ((real_of_num :num->real)
                      (((count :(num->bool)->num->num) (s :num->bool))
                       (n :num)))) ((real_of_num :num->real) (n :num))))))))))
            (((real_le :real->real->bool) (b :real)) (x :real)))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(real->bool)->bool)
        (\(x :real).
         ((((==>) :bool->bool->bool)
           ((((IN) :real->(real->bool)->bool) (x :real))
            ((GSPEC :(real->bool)->real->bool)
             (\(v :real).
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((SETSPEC :real->bool->real->bool) (v :real))
                  ((((<=) :num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num)))
                 (((real_div :real->real->real)
                   ((real_of_num :num->real)
                    (((count :(num->bool)->num->num) (s :num->bool))
                     (n :num)))) ((real_of_num :num->real) (n :num))))))))))
          (((real_le :real->real->bool)
            ((inf :(real->bool)->real)
             ((GSPEC :(real->bool)->real->bool)
              (\(v :real).
               (((?) :(num->bool)->bool)
                (\(n :num).
                 ((((SETSPEC :real->bool->real->bool) (v :real))
                   ((((<=) :num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (n :num)))
                  (((real_div :real->real->real)
                    ((real_of_num :num->real)
                     (((count :(num->bool)->num->num) (s :num->bool))
                      (n :num)))) ((real_of_num :num->real) (n :num))))))))))
           (x :real))))))
      (((!) :(real->bool)->bool)
       (\(b :real).
        ((((==>) :bool->bool->bool)
          (((!) :(real->bool)->bool)
           (\(x :real).
            ((((==>) :bool->bool->bool)
              ((((IN) :real->(real->bool)->bool) (x :real))
               ((GSPEC :(real->bool)->real->bool)
                (\(v :real).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :real->bool->real->bool) (v :real))
                     ((((<=) :num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    (((real_div :real->real->real)
                      ((real_of_num :num->real)
                       (((count :(num->bool)->num->num) (s :num->bool))
                        (n :num))))
                     ((real_of_num :num->real) (n :num))))))))))
             (((real_le :real->real->bool) (b :real)) (x :real))))))
         (((real_le :real->real->bool) (b :real))
          ((inf :(real->bool)->real)
           ((GSPEC :(real->bool)->real->bool)
            (\(v :real).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :real->bool->real->bool) (v :real))
                 ((((<=) :num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))
                (((real_div :real->real->real)
                  ((real_of_num :num->real)
                   (((count :(num->bool)->num->num) (s :num->bool))
                    (n :num)))) ((real_of_num :num->real) (n :num))))))))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(n :num).
       ((((==>) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (n :num)))
        (((real_le :real->real->bool)
          ((schnirelmann :(num->bool)->real) (s :num->bool)))
         (((real_div :real->real->real)
           ((real_of_num :num->real)
            (((count :(num->bool)->num->num) (s :num->bool)) (n :num))))
          ((real_of_num :num->real) (n :num))))))))
    (((!) :(real->bool)->bool)
     (\(b :real).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((==>) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (n :num)))
           (((real_le :real->real->bool) (b :real))
            (((real_div :real->real->real)
              ((real_of_num :num->real)
               (((count :(num->bool)->num->num) (s :num->bool))
                (n :num)))) ((real_of_num :num->real) (n :num))))))))
       (((real_le :real->real->bool) (b :real))
        ((schnirelmann :(num->bool)->real) (s :num->bool)))))))) [8] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [SET_RULE
     (parse_term "(!x. x IN {f x | P x} ==> Q x) <=> !x. P x ==> Q(f x)");
  GSYM schnirelmann]),7;
  (!(n:num).
       1 <= (n:num)
       ==> (real_le:real->real->bool)
           ((schnirelmann:(num->bool)->real) (s:num->bool))
           ((real_div:real->real->real)
            ((real_of_num:num->real)((count:(num->bool)->num->num)
                                     (s:num->bool)
                                    (n:num)))
           ((real_of_num:num->real)(n:num)))) /\
  (!(b:real).
       (!(n:num).
            1 <= (n:num)
            ==> (real_le:real->real->bool) (b:real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)((count:(num->bool)->num->num)
                                          (s:num->bool)
                                         (n:num)))
                ((real_of_num:num->real)(n:num))))
       ==> (real_le:real->real->bool) (b:real)
           ((schnirelmann:(num->bool)->real) (s:num->bool))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPEC (parse_term "{ &(count s n) / &n | 1 <= n}") INF)),8;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n. 1 <= n ==> schnirelmann s <= &(count s n) / &n) /\\\n   (!b. (!n. 1 <= n ==> b <= &(count s n) / &n) ==> b <= schnirelmann s)") (ACCEPT_TAC o CONJUNCT2)),9;
|miz}));;

let SCHNIRELMANN_UBOUND_MUL = Miz3_inline.prove
 (`!n s. schnirelmann s * &n <= &(count s n)`,
  ("@binding:Examples/schnirelmann.ml:61:4:SCHNIRELMANN_UBOUND_MUL:0", {miz|forall n s. schnirelmann s * &n <= &(count s n)
proof
  let n be num;
  let s be num->bool;
  now [first]
    assume n = 0 [hyp];
    thus schnirelmann s * &n <= &(count s n) by ASM_REWRITE_TAC [REAL_MUL_RZERO; REAL_POS], hyp;
  end;
  now [second]
    assume 1 <= n [hyp2];
    thus schnirelmann s * &n <= &(count s n) by ASM_SIMP_TAC
      [GSYM REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1; SCHNIRELMANN_UBOUND], hyp2;
  end;
qed by DISJ_CASES_TAC (ARITH_RULE (parse_term "n = 0 \\/ 1 <= n")), first, second;
|miz}));;

let SCHNIRELMANN_BOUNDS = Miz3_inline.prove
 (`!s. &0 <= schnirelmann s /\ schnirelmann s <= &1`,
  ("@binding:Examples/schnirelmann.ml:69:4:SCHNIRELMANN_BOUNDS:0", {miz|forall s. &0 <= schnirelmann s /\ schnirelmann s <= &1
proof
  let s be num->bool;
  ((((/\) :bool->bool->bool)
    (((real_le :real->real->bool)
      ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
     ((inf :(real->bool)->real)
      ((GSPEC :(real->bool)->real->bool)
       (\(v :real).
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((SETSPEC :real->bool->real->bool) (v :real))
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (n :num)))
           (((real_div :real->real->real)
             ((real_of_num :num->real)
              (((count :(num->bool)->num->num) (s :num->bool)) (n :num))))
            ((real_of_num :num->real) (n :num)))))))))))
   (((real_le :real->real->bool)
     ((inf :(real->bool)->real)
      ((GSPEC :(real->bool)->real->bool)
       (\(v :real).
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((SETSPEC :real->bool->real->bool) (v :real))
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (n :num)))
           (((real_div :real->real->real)
             ((real_of_num :num->real)
              (((count :(num->bool)->num->num) (s :num->bool)) (n :num))))
            ((real_of_num :num->real) (n :num))))))))))
    ((real_of_num :num->real)
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [sufficient]
  proof
    ((((/\) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :(real->bool)->(real->bool)->bool)
         ((GSPEC :(real->bool)->real->bool)
          (\(v :real).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :real->bool->real->bool) (v :real))
               ((((<=) :num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (n :num)))
              (((real_div :real->real->real)
                ((real_of_num :num->real)
                 (((count :(num->bool)->num->num) (s :num->bool)) (n :num))))
               ((real_of_num :num->real) (n :num)))))))))
        (EMPTY :real->bool))))
     (((!) :(real->bool)->bool)
      (\(x :real).
       ((((==>) :bool->bool->bool)
         ((((IN) :real->(real->bool)->bool) (x :real))
          ((GSPEC :(real->bool)->real->bool)
           (\(v :real).
            (((?) :(num->bool)->bool)
             (\(n :num).
              ((((SETSPEC :real->bool->real->bool) (v :real))
                ((((<=) :num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (n :num)))
               (((real_div :real->real->real)
                 ((real_of_num :num->real)
                  (((count :(num->bool)->num->num) (s :num->bool))
                   (n :num)))) ((real_of_num :num->real) (n :num))))))))))
        ((((/\) :bool->bool->bool)
          (((real_le :real->real->bool)
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
           (x :real)))
         (((real_le :real->real->bool) (x :real))
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [sufficient2]
    proof
      thus ~({&(count s n) / &n | 1 <= n} = {}) by SET_TAC [LE_REFL];
      thus forall x. x IN {&(count s n) / &n | 1 <= n} ==> &0 <= x /\ x <= &1
      proof
        forall n. 1 <= n ==> &(count s n) <= &1 * &n [sufficient3] by REWRITE_TAC [REAL_MUL_LID; REAL_OF_NUM_LE; COUNT_BOUND];
      qed by SIMP_TAC
        [SET_RULE
           (parse_term "(!x. x IN {f x | P x} ==> Q x) <=> !x. P x ==> Q(f x)");
        REAL_LE_DIV;
        REAL_POS;
        REAL_LE_LDIV_EQ;
        REAL_OF_NUM_LT;
        LE_1], sufficient3;
    end;
  qed by MATCH_MP_TAC REAL_INF_BOUNDS, sufficient2;
qed by REWRITE_TAC [schnirelmann], sufficient;
|miz}));;

let SCHNIRELMANN_MONO = Miz3_inline.prove
 (`!s t. s SUBSET t ==> schnirelmann s <= schnirelmann t`,
  ("@binding:Examples/schnirelmann.ml:78:4:SCHNIRELMANN_MONO:0", {miz|forall s t. s SUBSET t ==> schnirelmann s <= schnirelmann t
proof
  let s t be num->bool;
  assume s SUBSET t [hyp];
  forall n. 1 <= n ==> schnirelmann s <= &(count t n) / &n [sufficient]
  proof
    let n be num;
    assume 1 <= n [hyp2];
    exists y. schnirelmann s <= y /\ y <= &(count t n) / &n [sufficient2]
    proof
      take &(count s n) / &n;
      &(count s n) / &n <= &(count t n) / &n [sufficient3] by (ASM_SIMP_TAC [REAL_LE_DIV2_EQ; REAL_OF_NUM_LT; LE_1] THEN ASM_SIMP_TAC [REAL_OF_NUM_LE; COUNT_MONO]), hyp, hyp2;
    qed by ASM_SIMP_TAC [SCHNIRELMANN_UBOUND], hyp, hyp2, sufficient3;
  qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient2;
qed by MATCH_MP_TAC SCHNIRELMANN_LBOUND, sufficient;
|miz}));;

let SCHNIRELMANN_INSENSITIVE = Miz3_inline.prove
 (`!s t. (!n. 1 <= n ==> (n IN s <=> n IN t))
         ==> schnirelmann s = schnirelmann t`,
  ("@binding:Examples/schnirelmann.ml:86:4:SCHNIRELMANN_INSENSITIVE:0", {miz|forall s t.
    (forall n. 1 <= n ==> (n IN s <=> n IN t))
    ==> schnirelmann s = schnirelmann t
proof
  let s t be num->bool;
qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP COUNT_INSENSITIVE)) THEN SIMP_TAC [schnirelmann]);
|miz}));;

let SCHNIRELMANN_SENSITIVE = Miz3_inline.prove
 (`!s k. 1 <= k /\ ~(k IN s) ==> schnirelmann s <= &1 - &1 / &k`,
  ("@binding:Examples/schnirelmann.ml:92:4:SCHNIRELMANN_SENSITIVE:0", {miz|forall s k. 1 <= k /\ ~(k IN s) ==> schnirelmann s <= &1 - &1 / &k
proof
  let s be num->bool;
  let k be num;
  assume 1 <= k /\ ~(k IN s) [hyp];
  exists y. schnirelmann s <= y /\ y <= &1 - &1 / &k [sufficient]
  proof
    take &(count s k) / &k;
    &(count s k) / &k <= &1 - &1 / &k [sufficient2]
    proof
      &(count s k) <= &k - &1 [sufficient3]
      proof
        CARD (s INTER (1..k)) <= k - 1 [sufficient4]
        proof
          CARD (s INTER (1..k)) <= CARD (1..k - 1) [sufficient5]
          proof
            s INTER (1..k) SUBSET 1..k - 1 /\ FINITE (1..k - 1) [sufficient6]
            proof
              s INTER (1..k) SUBSET 1..k - 1 [sufficient7]
              proof
                forall x. x IN s /\ 1 <= x /\ x <= k ==> 1 <= x /\ x <= k - 1 [sufficient8] by ASM_MESON_TAC
                  [ARITH_RULE (parse_term "1 <= k ==> (x <= k - 1 <=> x <= k /\\ ~(x = k))")], hyp;
              qed by REWRITE_TAC [SUBSET; IN_NUMSEG; IN_INTER], sufficient8;
            qed by REWRITE_TAC [FINITE_NUMSEG], sufficient7;
          qed by MATCH_MP_TAC CARD_SUBSET, sufficient6;
        qed by GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_1], hyp, sufficient5;
      qed by ASM_SIMP_TAC [REAL_OF_NUM_SUB; REAL_OF_NUM_LE; count], hyp, sufficient4;
    qed by ASM_SIMP_TAC
      [REAL_FIELD (parse_term "&1 <= x ==> (&1 - &1 / x) = (x - &1) / x");
      REAL_OF_NUM_LE;
      REAL_LE_DIV2_EQ;
      REAL_OF_NUM_LT;
      LE_1], hyp, sufficient3;
  qed by ASM_SIMP_TAC [SCHNIRELMANN_UBOUND], hyp, sufficient2;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

let SCHNIRELMANN_SENSITIVE_1 = Miz3_inline.prove
 (`!s. ~(1 IN s) ==> schnirelmann s = &0`,
  ("@binding:Examples/schnirelmann.ml:105:4:SCHNIRELMANN_SENSITIVE_1:0", {miz|forall s. ~(1 IN s) ==> schnirelmann s = &0
proof
  let s be num->bool;
  assume ~(1 IN s) [hyp];
  (1 <= 1 /\ ~(1 IN s) ==> schnirelmann s <= &1 - &1 / &1)
  ==> schnirelmann s = &0 [sufficient]
  proof
    &0 <= schnirelmann s /\ schnirelmann s <= &1
    ==> (1 <= 1 /\ ~(1 IN s) ==> schnirelmann s <= &1 - &1 / &1)
    ==> schnirelmann s = &0 [sufficient2] by (ASM_REWRITE_TAC [LE_REFL] THEN REAL_ARITH_TAC), hyp;
  qed by MP_TAC (SPEC (parse_term "s:num->bool") SCHNIRELMANN_BOUNDS), hyp, sufficient2;
qed by MP_TAC
  (SPECL [parse_term "s:num->bool"; parse_term "1"] SCHNIRELMANN_SENSITIVE), hyp, sufficient;
|miz}));;

let SCHNIRELMANN_UNIV = Miz3_inline.prove
 (`schnirelmann(:num) = &1`,
  ("@binding:Examples/schnirelmann.ml:112:4:SCHNIRELMANN_UNIV:0", {miz|schnirelmann (:num) = &1
proof
  &1 <= schnirelmann (:num) [sufficient]
  proof
    forall n. 1 <= n ==> &1 <= &(count (:num) n) / &n [sufficient2] by SIMP_TAC [COUNT_UNIV; REAL_DIV_REFL; REAL_OF_NUM_EQ; LE_1; REAL_LE_REFL];
  qed by MATCH_MP_TAC SCHNIRELMANN_LBOUND, sufficient2;
qed by REWRITE_TAC [GSYM REAL_LE_ANTISYM; SCHNIRELMANN_BOUNDS], sufficient;
|miz}));;

let SCHNIRELMANN_EQ_1 = Miz3_inline.prove
 (`!s. schnirelmann s = &1 <=> !n. 1 <= n ==> n IN s`,
  ("@binding:Examples/schnirelmann.ml:118:4:SCHNIRELMANN_EQ_1:0", {miz|forall s. schnirelmann s = &1 <=> (forall n. 1 <= n ==> n IN s)
proof
  let s be num->bool;
  schnirelmann s = &1 ==> (forall n. 1 <= n ==> n IN s) [forward]
  proof
    ~(forall n. 1 <= n ==> n IN s) ==> ~(schnirelmann s = &1) [sufficient]
    proof
      (exists n. 1 <= n /\ ~(n IN s)) ==> ~(schnirelmann s = &1) [sufficient2]
      proof
        assume exists n. 1 <= n /\ ~(n IN s) [given];
        consider n such that 1 <= n /\ ~(n IN s) [given_fact] by MESON_TAC, given;
        schnirelmann s <= &1 - &1 / &n ==> ~(schnirelmann s = &1) [sufficient3]
        proof
          &0 < &1 / &n [sufficient4] by ASM_SIMP_TAC [REAL_LT_DIV; REAL_OF_NUM_LT; LE_1; ARITH], given_fact;
        qed by MATCH_MP_TAC (REAL_ARITH (parse_term "&0 < x ==> s <= &1 - x ==> ~(s = &1)")), sufficient4;
      qed by FIRST_ASSUM ((o) MP_TAC (MATCH_MP SCHNIRELMANN_SENSITIVE)), given_fact, sufficient3;
    qed by REWRITE_TAC [EXTENSION; NOT_FORALL_THM; IN_UNIV; NOT_IMP], sufficient2;
  qed by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient;
  now [backward]
    assume forall n. 1 <= n ==> n IN s [hyp];
    thus schnirelmann s = &1
    proof
      schnirelmann s = schnirelmann (:num) [sufficient5]
      proof
        forall n. 1 <= n ==> (n IN s <=> n IN (:num)) [sufficient6] by ASM_REWRITE_TAC [IN_UNIV], hyp;
      qed by MATCH_MP_TAC SCHNIRELMANN_INSENSITIVE, sufficient6;
    qed by GEN_REWRITE_TAC RAND_CONV [GSYM SCHNIRELMANN_UNIV], hyp, sufficient5;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Sum-sets.                                                                 *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("+++",(16,"right"));;

let sumset = new_definition
 `s +++ t = {x + y:num | x IN s /\ y IN t}`;;

let SUMSET_0 = Miz3_inline.prove
 (`!s t. 0 IN s /\ 0 IN t ==> 0 IN (s +++ t)`,
  ("@binding:Examples/schnirelmann.ml:141:4:SUMSET_0:0", {miz|forall s t. 0 IN s /\ 0 IN t ==> 0 IN s +++ t by (SIMP_TAC [sumset; IN_ELIM_THM] THEN MESON_TAC [ADD_CLAUSES]);
|miz}));;

let SUMSET_SUPERSET_LZERO = Miz3_inline.prove
 (`!s t. 0 IN s ==> t SUBSET (s +++ t)`,
  ("@binding:Examples/schnirelmann.ml:145:4:SUMSET_SUPERSET_LZERO:0", {miz|forall s t. 0 IN s ==> t SUBSET s +++ t
proof
  let s t be num->bool;
  assume 0 IN s [hyp];
  forall x. x IN t ==> (exists x' y. (x' IN s /\ y IN t) /\ x = x' + y) [sufficient]
  proof
    now [sufficient2]
      let n be num;
      thus n IN t ==> (exists x' y. (x' IN s /\ y IN t) /\ n = x' + y)
      proof
        assume n IN t [hyp2];
      qed by (MAP_EVERY EXISTS_TAC [parse_term "0"; parse_term "n:num"] THEN ASM_REWRITE_TAC [ADD_CLAUSES]), hyp, hyp2;
    end;
  qed by X_GEN_TAC (parse_term "n:num"), hyp, sufficient2;
qed by REWRITE_TAC [SUBSET; sumset; IN_ELIM_THM], sufficient;
|miz}));;

let SUMSET_SUPERSET_RZERO = Miz3_inline.prove
 (`!s t. 0 IN t ==> s SUBSET (s +++ t)`,
  ("@binding:Examples/schnirelmann.ml:151:4:SUMSET_SUPERSET_RZERO:0", {miz|forall s t. 0 IN t ==> s SUBSET s +++ t
proof
  let s t be num->bool;
  assume 0 IN t [hyp];
  forall x. x IN s ==> (exists x' y. (x' IN s /\ y IN t) /\ x = x' + y) [sufficient]
  proof
    now [sufficient2]
      let n be num;
      thus n IN s ==> (exists x' y. (x' IN s /\ y IN t) /\ n = x' + y)
      proof
        assume n IN s [hyp2];
      qed by (MAP_EVERY EXISTS_TAC [parse_term "n:num"; parse_term "0"] THEN ASM_REWRITE_TAC [ADD_CLAUSES]), hyp, hyp2;
    end;
  qed by X_GEN_TAC (parse_term "n:num"), hyp, sufficient2;
qed by REWRITE_TAC [SUBSET; sumset; IN_ELIM_THM], sufficient;
|miz}));;

let SUMSET_SYM = Miz3_inline.prove
 (`!s t. s +++ t = t +++ s`,
  ("@binding:Examples/schnirelmann.ml:157:4:SUMSET_SYM:0", {miz|forall s t. s +++ t = t +++ s by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; sumset] THEN MESON_TAC [ADD_SYM]);
|miz}));;

let SUMSET_ASSOC = Miz3_inline.prove
 (`!s t u. s +++ (t +++ u) = (s +++ t) +++ u`,
  ("@binding:Examples/schnirelmann.ml:161:4:SUMSET_ASSOC:0", {miz|forall s t u. s +++ t +++ u = (s +++ t) +++ u by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; sumset] THEN MESON_TAC [ADD_ASSOC]);
|miz}));;

let NEUTRAL_SUMSET = Miz3_inline.prove
 (`neutral(+++) = {0}`,
  ("@binding:Examples/schnirelmann.ml:165:4:NEUTRAL_SUMSET:0", {miz|neutral (+++) = {0}
proof
  (@x. forall y. x +++ y = y /\ y +++ x = y) = {0} [sufficient]
  proof
    forall y. (\x. forall y. x +++ y = y /\ y +++ x = y) y <=> y = {0} [sufficient2]
    proof
      now [sufficient3]
        let s be num->bool;
        thus (\x. forall y. x +++ y = y /\ y +++ x = y) s <=> s = {0}
        proof
          (forall y.
               (forall x.
                    (exists x' y'. (x' IN s /\ y' IN y) /\ x = x' + y') <=>
                    x IN y) /\
               (forall x.
                    (exists x' y'. (x' IN y /\ y' IN s) /\ x = x' + y') <=>
                    x IN y)) <=>
          (forall x. x IN s <=> x = 0) [sufficient4]
          proof
            (forall y.
                 (forall x.
                      (exists x' y'. (x' IN s /\ y' IN y) /\ x = x' + y') <=>
                      x IN y) /\
                 (forall x.
                      (exists x' y'. (x' IN y /\ y' IN s) /\ x = x' + y') <=>
                      x IN y))
            ==> (forall x. x IN s <=> x = 0) [forward]
            proof
              (forall x.
                   (exists x' y. (x' IN s /\ y IN {0}) /\ x = x' + y) <=> x IN {0}) /\
              (forall x.
                   (exists x' y. (x' IN {0} /\ y IN s) /\ x = x' + y) <=> x IN {0})
              ==> (forall x. x IN s <=> x = 0) [sufficient5] by (REWRITE_TAC [IN_SING] THEN MESON_TAC [ADD_CLAUSES]);
            qed by DISCH_THEN ((o) MP_TAC (SPEC (parse_term "{0}"))), sufficient5;
            (forall x. x IN s <=> x = 0)
            ==> (forall y.
                     (forall x.
                          (exists x' y'. (x' IN s /\ y' IN y) /\ x = x' + y') <=>
                          x IN y) /\
                     (forall x.
                          (exists x' y'. (x' IN y /\ y' IN s) /\ x = x' + y') <=>
                          x IN y)) [backward] by MESON_TAC [ADD_CLAUSES];
          qed by EQ_TAC, forward, backward;
        qed by REWRITE_TAC [sumset; IN_ELIM_THM; EXTENSION; IN_SING], sufficient4;
      end;
    qed by X_GEN_TAC (parse_term "s:num->bool"), sufficient3;
  qed by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [neutral], sufficient;
|miz}));;

let MONOIDAL_SUMSET = Miz3_inline.prove
 (`monoidal (+++)`,
  ("@binding:Examples/schnirelmann.ml:173:4:MONOIDAL_SUMSET:0", {miz|monoidal (+++)
proof
  (forall x y. x +++ y = y +++ x) /\ (forall x. {0} +++ x = x) [sufficient]
  proof
    forall x. {0} +++ x = x [sufficient2] by (REWRITE_TAC [EXTENSION; sumset; IN_ELIM_THM; IN_SING] THEN MESON_TAC [ADD_CLAUSES]);
  qed by REWRITE_TAC [EQT_INTRO (SPEC_ALL SUMSET_SYM)], sufficient2;
qed by REWRITE_TAC [monoidal; NEUTRAL_SUMSET; SUMSET_ASSOC], sufficient;
|miz}));;

let SUMSET_0_ITER = Miz3_inline.prove
 (`!a s. FINITE s /\ (!k. k IN s ==> 0 IN a k) ==> 0 IN iterate(+++) s a`,
  ("@binding:Examples/schnirelmann.ml:180:4:SUMSET_0_ITER:0", {miz|!(a:?210901->num->bool) (s:?210901->bool). (FINITE s /\ (forall k. k IN s ==> 0 IN a k) ==> 0 IN iterate (+++) s a)
proof
  let a be ?210901->num->bool;
  forall s.
      FINITE s
      ==> (forall k. k IN s ==> 0 IN a k)
      ==> 0 IN iterate (+++) s a [sufficient]
  proof
    ((forall k. k IN {} ==> 0 IN a k) ==> 0 IN iterate (+++) {} a) /\
    (forall x s.
         ((forall k. k IN s ==> 0 IN a k) ==> 0 IN iterate (+++) s a) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall k. k IN x INSERT s ==> 0 IN a k)
         ==> 0 IN iterate (+++) (x INSERT s) a) [sufficient2] by (SIMP_TAC [ITERATE_CLAUSES; MONOIDAL_SUMSET; NEUTRAL_SUMSET; IN_SING] THEN SIMP_TAC [IN_INSERT; SUMSET_0]);
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic Schnirelmann theorem.                                               *)
(* ------------------------------------------------------------------------- *)

let SCHNIRELMAN_LEMMA = Miz3_inline.prove
 (`!s t n. 0 IN (s INTER t) /\ count s n + count t n >= n ==> n IN (s +++ t)`,
  ("@binding:Examples/schnirelmann.ml:191:4:SCHNIRELMAN_LEMMA:0", {miz|forall s t n.
    0 IN s INTER t /\ count s n + count t n >= n ==> n IN s +++ t
proof
  forall s t n.
      (0 IN s /\ 0 IN t) /\ count s n + count t n >= n ==> n IN s +++ t [sufficient]
  proof
    let s t be num->bool;
    let n be num;
    assume (0 IN s /\ 0 IN t) /\ count s n + count t n >= n [hyp];
    0 IN s [part] by MESON_TAC, hyp;
    0 IN t [part2] by MESON_TAC, hyp;
    count s n + count t n >= n [part3] by MESON_TAC, hyp;
    ~(n IN s +++ t) ==> false [sufficient2]
    proof
      assume ~(n IN s +++ t) [hyp2];
      cases;
      suppose n IN s [case_hyp];
      qed by ASM_MESON_TAC [SUMSET_SUPERSET_RZERO; SUBSET], part, part2, part3, hyp2, case_hyp;
      suppose ~(n IN s) [case_hyp2];
        cases;
        suppose n IN t [case_hyp3];
        qed by ASM_MESON_TAC [SUMSET_SUPERSET_LZERO; SUBSET], part, part2, part3, hyp2, case_hyp2, case_hyp3;
        suppose ~(n IN t) [case_hyp4];
          cases;
          suppose n = 0 [case_hyp5];
          qed by ASM_MESON_TAC [], part, part2, part3, hyp2, case_hyp2, case_hyp4, case_hyp5;
          suppose ~(n = 0) [case_hyp6];
            ~((s INTER (1..n - 1)) INTER IMAGE (\b. n - b) (t INTER (1..n - 1)) =
              {}) [first]
            proof
              FINITE (s INTER (1..n - 1)) /\
              FINITE (IMAGE (\b. n - b) (t INTER (1..n - 1))) /\
              CARD (s INTER (1..n - 1) UNION IMAGE (\b. n - b) (t INTER (1..n - 1))) <
              CARD (s INTER (1..n - 1)) +
              CARD (IMAGE (\b. n - b) (t INTER (1..n - 1))) [sufficient3]
              proof
                CARD (s INTER (1..n - 1) UNION IMAGE (\b. n - b) (t INTER (1..n - 1))) <
                CARD (s INTER (1..n - 1)) +
                CARD (IMAGE (\b. n - b) (t INTER (1..n - 1))) [sufficient4]
                proof
                  exists n'.
                      CARD
                      (s INTER (1..n - 1) UNION IMAGE (\b. n - b) (t INTER (1..n - 1))) <=
                      n' /\
                      n' <
                      CARD (s INTER (1..n - 1)) +
                      CARD (IMAGE (\b. n - b) (t INTER (1..n - 1))) [sufficient5]
                  proof
                    take CARD (1..n - 1);
                    thus CARD (s INTER (1..n - 1) UNION IMAGE (\b. n - b) (t INTER (1..n - 1))) <=
                    CARD (1..n - 1)
                    proof
                      s INTER (1..n - 1) UNION IMAGE (\b. n - b) (t INTER (1..n - 1)) SUBSET
                      1..n - 1 /\
                      FINITE (1..n - 1) [sufficient17]
                      proof
                        ((forall x. x IN s INTER (1..n - 1) ==> x IN 1..n - 1) /\
                         (forall x. x IN t INTER (1..n - 1) ==> n - x IN 1..n - 1)) /\
                        FINITE (1..n - 1) [sufficient18] by (SIMP_TAC [FINITE_NUMSEG; IN_INTER; IN_NUMSEG] THEN ARITH_TAC), part, part2, part3, hyp2, case_hyp2, case_hyp4, case_hyp6;
                      qed by REWRITE_TAC
                        [SUBSET;
                        IN_UNION;
                        FORALL_IN_IMAGE;
                        FORALL_AND_THM;
                        TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")], part, part2, part3, hyp2, case_hyp2, case_hyp4, case_hyp6, sufficient18;
                    qed by MATCH_MP_TAC CARD_SUBSET, sufficient17;
                    thus CARD (1..n - 1) <
                    CARD (s INTER (1..n - 1)) +
                    CARD (IMAGE (\b. n - b) (t INTER (1..n - 1)))
                    proof
                      n - 1 <
                      CARD (s INTER (1..n - 1)) +
                      CARD (IMAGE (\b. n - b) (t INTER (1..n - 1))) [sufficient6]
                      proof
                        ~(n = 0) /\
                        n <=
                        CARD (s INTER (1..n - 1)) +
                        CARD (IMAGE (\b. n - b) (t INTER (1..n - 1))) [sufficient7]
                        proof
                          n <=
                          CARD (s INTER (1..n - 1)) +
                          CARD (IMAGE (\b. n - b) (t INTER (1..n - 1))) [sufficient8]
                          proof
                            CARD (s INTER (1..n - 1)) = count s n /\
                            CARD (IMAGE (\b. n - b) (t INTER (1..n - 1))) = count t n [sufficient9]
                            proof
                              CARD (IMAGE (\b. n - b) (t INTER (1..n - 1))) = count t (n - 1) [first2]
                              proof
                                CARD (IMAGE (\b. n - b) (t INTER (1..n - 1))) =
                                CARD (t INTER (1..n - 1)) [sufficient10]
                                proof
                                  (forall x y.
                                       x IN t INTER (1..n - 1) /\
                                       y IN t INTER (1..n - 1) /\
                                       (\b. n - b) x = (\b. n - b) y
                                       ==> x = y) /\
                                  FINITE (t INTER (1..n - 1)) [sufficient11] by (SIMP_TAC [FINITE_INTER; FINITE_NUMSEG; IN_INTER; IN_NUMSEG] THEN ARITH_TAC), part, part2, hyp2, case_hyp2, case_hyp4, case_hyp6;
                                qed by MATCH_MP_TAC CARD_IMAGE_INJ, sufficient11;
                              qed by REWRITE_TAC [count], sufficient10;
                              CARD (s INTER (1..n - 1)) = count s n /\ count t (n - 1) = count t n [second]
                              proof
                                CARD (s INTER (1..n - 1)) = CARD (s INTER (1..n)) /\
                                CARD (t INTER (1..n - 1)) = CARD (t INTER (1..n)) [sufficient12]
                                proof
                                  thus CARD (s INTER (1..n - 1)) = CARD (s INTER (1..n))
                                  proof
                                    s INTER (1..n - 1) = s INTER (1..n) [sufficient15]
                                    proof
                                      forall x.
                                          x IN s /\ 1 <= x /\ x <= n /\ ~(x = n) <=>
                                          x IN s /\ 1 <= x /\ x <= n [sufficient16] by ASM_MESON_TAC [], part, part2, hyp2, case_hyp2, case_hyp4, case_hyp6;
                                    qed by ASM_SIMP_TAC
                                      [EXTENSION;
                                      IN_INTER;
                                      IN_NUMSEG;
                                      ARITH_RULE (parse_term "~(n = 0) ==> (x <= n - 1 <=> x <= n /\\ ~(x = n))")], part, part2, hyp2, case_hyp2, case_hyp4, case_hyp6, sufficient16;
                                  qed by AP_TERM_TAC, sufficient15;
                                  thus CARD (t INTER (1..n - 1)) = CARD (t INTER (1..n))
                                  proof
                                    t INTER (1..n - 1) = t INTER (1..n) [sufficient13]
                                    proof
                                      forall x.
                                          x IN t /\ 1 <= x /\ x <= n /\ ~(x = n) <=>
                                          x IN t /\ 1 <= x /\ x <= n [sufficient14] by ASM_MESON_TAC [], part, part2, hyp2, case_hyp2, case_hyp4, case_hyp6;
                                    qed by ASM_SIMP_TAC
                                      [EXTENSION;
                                      IN_INTER;
                                      IN_NUMSEG;
                                      ARITH_RULE (parse_term "~(n = 0) ==> (x <= n - 1 <=> x <= n /\\ ~(x = n))")], part, part2, hyp2, case_hyp2, case_hyp4, case_hyp6, sufficient14;
                                  qed by AP_TERM_TAC, sufficient13;
                                end;
                              qed by REWRITE_TAC [count], sufficient12;
                            qed by SUBGOAL_THEN
                              (parse_term "CARD(IMAGE (\\b. n - b) (t INTER (1..n-1))) = count t (n - 1)")
                              SUBST1_TAC, part, part2, hyp2, case_hyp2, case_hyp4, case_hyp6, first2, second;
                          qed by FIRST_X_ASSUM
                            ((o) MATCH_MP_TAC
                               (MATCH_MP
                                  (ARITH_RULE
                                     (parse_term "s + t:num >= n ==> a = s /\\ b = t ==> n <= a + b")))), part, part2, part3, hyp2, case_hyp2, case_hyp4, case_hyp6, sufficient9;
                        qed by ASM_REWRITE_TAC [], part, part2, part3, hyp2, case_hyp2, case_hyp4, case_hyp6, sufficient8;
                      qed by MATCH_MP_TAC (ARITH_RULE (parse_term "~(n = 0) /\\ n <= x ==> n - 1 < x")), sufficient7;
                    qed by REWRITE_TAC [CARD_NUMSEG_1], sufficient6;
                  end;
                qed by MATCH_MP_TAC LET_TRANS, sufficient5;
              qed by SIMP_TAC [FINITE_IMAGE; FINITE_INTER; FINITE_NUMSEG; GT], part, part2, part3, hyp2, case_hyp2, case_hyp4, case_hyp6, sufficient4;
            qed by MATCH_MP_TAC CARD_UNION_OVERLAP, sufficient3;
            ~((s INTER (1..n - 1)) INTER IMAGE (\b. n - b) (t INTER (1..n - 1)) =
              {})
            ==> false [second2]
            proof
              ~(n IN s +++ t)
              ==> ~((s INTER (1..n - 1)) INTER IMAGE (\b. n - b) (t INTER (1..n - 1)) =
                    {})
              ==> false [sufficient19]
              proof
                ~(n IN s +++ t)
                ==> (s INTER (1..n - 1)) INTER IMAGE (\b. n - b) (t INTER (1..n - 1)) =
                    {} [sufficient20]
                proof
                  ~((s INTER (1..n - 1)) INTER IMAGE (\b. n - b) (t INTER (1..n - 1)) =
                    {})
                  ==> ~ ~(n IN s +++ t) [sufficient21]
                  proof
                    forall x.
                        (x IN s /\ 1 <= x /\ x <= n - 1) /\
                        (exists x'. x = n - x' /\ x' IN t /\ 1 <= x' /\ x' <= n - 1)
                        ==> n IN s +++ t [sufficient22]
                    proof
                      now [sufficient23]
                        let a be num;
                        thus (a IN s /\ 1 <= a /\ a <= n - 1) /\
                        (exists x'. a = n - x' /\ x' IN t /\ 1 <= x' /\ x' <= n - 1)
                        ==> n IN s +++ t
                        proof
                          (a IN s /\ 1 <= a /\ a <= n - 1) /\
                          (exists x'. a = n - x' /\ x' IN t /\ 1 <= x' /\ x' <= n - 1)
                          ==> (exists x y. (x IN s /\ y IN t) /\ n = x + y) [sufficient24]
                          proof
                            now [sufficient25]
                              let b be num;
                              assume a IN s /\ 1 <= a /\ a <= n - 1 [hyp3];
                              assume a = n - b /\ b IN t /\ 1 <= b /\ b <= n - 1 [hyp4];
                              thus exists x y. (x IN s /\ y IN t) /\ n = x + y
                              proof
                                (a IN s /\ b IN t) /\ n = a + b [sufficient26] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), part, part2, part3, case_hyp2, case_hyp4, case_hyp6, hyp3, hyp4;
                              qed by MAP_EVERY EXISTS_TAC [parse_term "a:num"; parse_term "b:num"], part, part2, part3, case_hyp2, case_hyp4, case_hyp6, hyp3, hyp4, sufficient26;
                            end;
                          qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC (parse_term "b:num"))), part, part2, part3, case_hyp2, case_hyp4, case_hyp6, sufficient25;
                        qed by REWRITE_TAC [sumset; IN_ELIM_THM], sufficient24;
                      end;
                    qed by X_GEN_TAC (parse_term "a:num"), part, part2, part3, case_hyp2, case_hyp4, case_hyp6, sufficient23;
                  qed by REWRITE_TAC
                    [EXTENSION;
                    NOT_IN_EMPTY;
                    IN_INTER;
                    IN_IMAGE;
                    IN_NUMSEG;
                    NOT_FORALL_THM;
                    LEFT_IMP_EXISTS_THM], part, part2, part3, case_hyp2, case_hyp4, case_hyp6, sufficient22;
                qed by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], part, part2, part3, case_hyp2, case_hyp4, case_hyp6, sufficient21;
              qed by REWRITE_TAC [], sufficient20;
            qed by UNDISCH_TAC (parse_term "~(n IN s +++ t)"), part, part2, part3, hyp2, case_hyp2, case_hyp4, case_hyp6, sufficient19;
          qed by SUBGOAL_THEN
            (parse_term
               "~((s INTER (1..n-1)) INTER (IMAGE (\\b. n - b) (t INTER (1..n-1))) = {})")
            MP_TAC, part, part2, part3, hyp2, case_hyp2, case_hyp4, case_hyp6, first, second2;
        end;
      end;
    end;
  qed by MATCH_MP_TAC (TAUT (parse_term "(~p ==> F) ==> p")), sufficient2;
qed by REWRITE_TAC [IN_INTER], sufficient;
|miz}));;

let SCHNIRELMANN_THEOREM = Miz3_inline.prove
 (`!s t. 0 IN (s INTER t) /\ schnirelmann s + schnirelmann t >= &1
         ==> s +++ t = (:num)`,
  ("@binding:Examples/schnirelmann.ml:234:4:SCHNIRELMANN_THEOREM:0", {miz|forall s t.
    0 IN s INTER t /\ schnirelmann s + schnirelmann t >= &1
    ==> s +++ t = (:num)
proof
  forall s t.
      (0 IN s /\ 0 IN t) /\ schnirelmann s + schnirelmann t >= &1
      ==> s +++ t = (:num) [sufficient]
  proof
    let s t be num->bool;
    assume (0 IN s /\ 0 IN t) /\ schnirelmann s + schnirelmann t >= &1 [hyp];
    0 IN s [part] by MESON_TAC, hyp;
    0 IN t [part2] by MESON_TAC, hyp;
    schnirelmann s + schnirelmann t >= &1 [part3] by MESON_TAC, hyp;
    forall x. x IN s +++ t [sufficient2]
    proof
      now [sufficient3]
        let n be num;
        thus n IN s +++ t
        proof
          cases;
          suppose n = 0 [case_hyp];
          qed by ASM_MESON_TAC [SUMSET_SUPERSET_LZERO; SUBSET; IN_INTER], part, part2, part3, case_hyp;
          suppose ~(n = 0) [case_hyp2];
            0 IN s INTER t /\ count s n + count t n >= n [sufficient4]
            proof
              count s n + count t n >= n [sufficient5]
              proof
                &n <= &(count s n) + &(count t n) [sufficient6]
                proof
                  &1 * &n <= &(count s n) + &(count t n) [sufficient7]
                  proof
                    &1 <= (&(count s n) + &(count t n)) / &n [sufficient8]
                    proof
                      &1 <= &(count s n) * inv (&n) + &(count t n) * inv (&n) [sufficient9]
                      proof
                        &1 <= &(count s n) / &n + &(count t n) / &n [sufficient10]
                        proof
                          schnirelmann s <= &(count s n) / &n /\
                          schnirelmann t <= &(count t n) / &n [sufficient11]
                          proof
                            thus schnirelmann s <= &(count s n) / &n
                            proof
                              1 <= n [sufficient13] by ASM_ARITH_TAC, part, part2, case_hyp2;
                            qed by MATCH_MP_TAC SCHNIRELMANN_UBOUND, sufficient13;
                            thus schnirelmann t <= &(count t n) / &n
                            proof
                              1 <= n [sufficient12] by ASM_ARITH_TAC, part, part2, case_hyp2;
                            qed by MATCH_MP_TAC SCHNIRELMANN_UBOUND, sufficient12;
                          end;
                        qed by FIRST_X_ASSUM
                          ((o) MATCH_MP_TAC
                             (MATCH_MP
                                (REAL_ARITH
                                   (parse_term "a + b >= &1 ==> a <= x /\\ b <= y ==> &1 <= x + y")))), part, part2, part3, case_hyp2, sufficient11;
                      qed by REWRITE_TAC [GSYM real_div], sufficient10;
                    qed by REWRITE_TAC [real_div; REAL_ADD_RDISTRIB], sufficient9;
                  qed by ASM_SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1], part, part2, part3, case_hyp2, sufficient8;
                qed by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID], part, part2, part3, case_hyp2, sufficient7;
              qed by REWRITE_TAC [GE; GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD], sufficient6;
            qed by ASM_REWRITE_TAC [IN_INTER], part, part2, part3, case_hyp2, sufficient5;
          qed by MATCH_MP_TAC SCHNIRELMAN_LEMMA, sufficient4;
        end;
      end;
    qed by X_GEN_TAC (parse_term "n:num"), part, part2, part3, sufficient3;
  qed by REWRITE_TAC [EXTENSION; IN_UNIV], sufficient2;
qed by REWRITE_TAC [IN_INTER], sufficient;
|miz}));;

let SCHNIRELMANN_THEOREM_2 = Miz3_inline.prove
 (`!s. 0 IN s /\ schnirelmann s >= &1 / &2 ==> s +++ s = (:num)`,
  ("@binding:Examples/schnirelmann.ml:250:4:SCHNIRELMANN_THEOREM_2:0", {miz|forall s. 0 IN s /\ schnirelmann s >= &1 / &2 ==> s +++ s = (:num)
proof
  let s be num->bool;
  assume 0 IN s /\ schnirelmann s >= &1 / &2 [hyp];
  0 IN s INTER s /\ schnirelmann s + schnirelmann s >= &1 [sufficient] by (ASM_REWRITE_TAC [IN_INTER] THEN ASM_REAL_ARITH_TAC), hyp;
qed by MATCH_MP_TAC SCHNIRELMANN_THEOREM, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Additional additivity properties and full Schnirelmann theorem.           *)
(* ------------------------------------------------------------------------- *)

let ENUMERATION_LEMMA = Miz3_inline.prove
 (`!n s p. s HAS_SIZE n /\ (!k. k IN s ==> 1 <= k /\ k <= p)
           ==> ?a:num->num.
                 a(0) = 0 /\
                 a(n + 1) = p + 1 /\
                 s = IMAGE a (1..n) /\
                 (!j k. j <= n /\ k <= n + 1 /\ j < k ==> a(j) < a(k)) /\
                 (!j k. j <= n /\ k <= n + 1 /\ j <= k ==> a(j) <= a(k))`,
  ("@binding:Examples/schnirelmann.ml:259:4:ENUMERATION_LEMMA:0", {miz|!(n:num) (s:num->bool) (p:num).
    (s:num->bool) HAS_SIZE (n:num) /\
    (!(k:num).
         (k:num) IN (s:num->bool)
         ==> 1 <= (k:num) /\ (k:num) <= (p:num))
    ==> (?(a:num->num).
             (a:num->num) 0 = 0 /\
             (a:num->num) ((n:num) + 1) = (p:num) + 1 /\
             (s:num->bool) =
             (IMAGE:(num->num)->(num->bool)->num->bool) (a:num->num)
             (1..(n:num)) /\
             (!(j:num) (k:num).
                  (j:num) <= (n:num) /\
                  (k:num) <= (n:num) + 1 /\
                  (j:num) < (k:num)
                  ==> (a:num->num) (j:num) < (a:num->num) (k:num)) /\
             (!(j:num) (k:num).
                  (j:num) <= (n:num) /\
                  (k:num) <= (n:num) + 1 /\
                  (j:num) <= (k:num)
                  ==> (a:num->num) (j:num) <= (a:num->num) (k:num))) [1]
proof
  !(p:num) (n:num) (s:num->bool).
      (!(k:num).
           (k:num) IN (s:num->bool)
           ==> 1 <= (k:num) /\ (k:num) <= (p:num))
      ==> (s:num->bool) HAS_SIZE (n:num)
      ==> (?(a:num->num).
               (a:num->num) 0 = 0 /\
               (a:num->num) ((n:num) + 1) = (p:num) + 1 /\
               (s:num->bool) =
               (IMAGE:(num->num)->(num->bool)->num->bool) (a:num->num)
               (1..(n:num)) /\
               (!(j:num) (k:num).
                    (j:num) <= (n:num) /\
                    (k:num) <= (n:num) + 1 /\
                    (j:num) < (k:num)
                    ==> (a:num->num) (j:num) < (a:num->num) (k:num)) /\
               (!(j:num) (k:num).
                    (j:num) <= (n:num) /\
                    (k:num) <= (n:num) + 1 /\
                    (j:num) <= (k:num)
                    ==> (a:num->num) (j:num) <= (a:num->num) (k:num))) [2]
  proof
    let p n be num;
    let s be num->bool;
    assume !(k:num).
               (k:num) IN (s:num->bool)
               ==> 1 <= (k:num) /\ (k:num) <= (p:num) [3];
    assume (s:num->bool) HAS_SIZE (n:num) [4];
    !(f:num->num).
        (!(j:num) (k:num).
             (1 <= (j:num) /\ (j:num) <= (n:num)) /\
             (1 <= (k:num) /\ (k:num) <= (n:num)) /\
             (j:num) < (k:num)
             ==> (f:num->num) (j:num) < (f:num->num) (k:num))
        ==> (s:num->bool) =
            (IMAGE:(num->num)->(num->bool)->num->bool) (f:num->num)
            (1..(n:num))
        ==> (?(a:num->num).
                 (a:num->num) 0 = 0 /\
                 (a:num->num) ((n:num) + 1) = (p:num) + 1 /\
                 (s:num->bool) =
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (a:num->num)
                 (1..(n:num)) /\
                 (!(j:num) (k:num).
                      (j:num) <= (n:num) /\
                      (k:num) <= (n:num) + 1 /\
                      (j:num) < (k:num)
                      ==> (a:num->num) (j:num) < (a:num->num) (k:num)) /\
                 (!(j:num) (k:num).
                      (j:num) <= (n:num) /\
                      (k:num) <= (n:num) + 1 /\
                      (j:num) <= (k:num)
                      ==> (a:num->num) (j:num) <= (a:num->num) (k:num))) [5]
    proof
      let f be num->num;
      assume !(j:num) (k:num).
                 (1 <= (j:num) /\ (j:num) <= (n:num)) /\
                 (1 <= (k:num) /\ (k:num) <= (n:num)) /\
                 (j:num) < (k:num)
                 ==> (f:num->num) (j:num) < (f:num->num) (k:num) [6];
      assume (s:num->bool) =
             (IMAGE:(num->num)->(num->bool)->num->bool) (f:num->num)
             (1..(n:num)) [7];
      !(x:num).
          (?(x':num).
               (x:num) = (f:num->num) (x':num) /\
               1 <= (x':num) /\
               (x':num) <= (n:num)) =
          (?(x':num).
               (x:num) =
               (if 1 <= (x':num)
                then if (x':num) <= (n:num)
                     then (f:num->num) (x':num)
                     else (p:num) + 1
                else 0) /\
               1 <= (x':num) /\
               (x':num) <= (n:num)) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC []),4,3,7,6;
      (IMAGE:(num->num)->(num->bool)->num->bool) (f:num->num)
      (1..(n:num)) =
      (IMAGE:(num->num)->(num->bool)->num->bool)
      (\(i:num).
           if 1 <= (i:num)
           then if (i:num) <= (n:num)
                then (f:num->num) (i:num)
                else (p:num) + 1
           else 0)
      (1..(n:num)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_NUMSEG]),4,3,7,6,8;
      (!(j:num) (k:num).
           (j:num) <= (n:num) /\
           (k:num) <= (n:num) + 1 /\
           (j:num) < (k:num)
           ==> (if 1 <= (j:num)
                then if (j:num) <= (n:num)
                     then (f:num->num) (j:num)
                     else (p:num) + 1
                else 0) <
               (if 1 <= (k:num)
                then if (k:num) <= (n:num)
                     then (f:num->num) (k:num)
                     else (p:num) + 1
                else 0))
      ==> (!(j:num) (k:num).
               (j:num) <= (n:num) /\
               (k:num) <= (n:num) + 1 /\
               (j:num) <= (k:num)
               ==> (if 1 <= (j:num)
                    then if (j:num) <= (n:num)
                         then (f:num->num) (j:num)
                         else (p:num) + 1
                    else 0) <=
                   (if 1 <= (k:num)
                    then if (k:num) <= (n:num)
                         then (f:num->num) (k:num)
                         else (p:num) + 1
                    else 0)) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [LE_LT]),4,3,7,6;
      !(k:num).
          1 <= (k:num) /\ (k:num) <= (n:num)
          ==> 1 <= (f:num->num) (k:num) /\
              (f:num->num) (k:num) <= (p:num) [11]
      proof
        let k be num;
        (k:num) <= (n:num)
        ==> 1 <= (k:num)
        ==> 1 <= (f:num->num) (k:num) /\
            (f:num->num) (k:num) <= (p:num) [12]
        proof
          assume (k:num) <= (n:num) [13];
          assume 1 <= (k:num) [14];
          ?(x:num).
              (f:num->num) (k:num) = (f:num->num) (x:num) /\
              1 <= (x:num) /\
              (x:num) <= (n:num) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,7,6,14,13;
          (f:num->num) (k:num) IN (s:num->bool) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_IMAGE; IN_NUMSEG]),4,7,6,14,13,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,3,7,6,14,13,16;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,3,7,6,12;
      (!(k:num).
           1 <= (k:num) /\ (k:num) <= (n:num)
           ==> 1 <= (f:num->num) (k:num) /\
               (f:num->num) (k:num) <= (p:num))
      ==> (!(j:num) (k:num).
               (j:num) <= (n:num) /\
               (k:num) <= (n:num) + 1 /\
               (j:num) < (k:num)
               ==> (if 1 <= (j:num)
                    then if (j:num) <= (n:num)
                         then (f:num->num) (j:num)
                         else (p:num) + 1
                    else 0) <
                   (if 1 <= (k:num)
                    then if (k:num) <= (n:num)
                         then (f:num->num) (k:num)
                         else (p:num) + 1
                    else 0)) [17]
      proof
        assume !(k:num).
                   1 <= (k:num) /\ (k:num) <= (n:num)
                   ==> 1 <= (f:num->num) (k:num) /\
                       (f:num->num) (k:num) <= (p:num) [18];
        !(i:num) (j:num).
            (i:num) <= (n:num) /\
            (j:num) <= (n:num) + 1 /\
            (i:num) < (j:num)
            ==> (if 1 <= (i:num)
                 then if (i:num) <= (n:num)
                      then (f:num->num) (i:num)
                      else (p:num) + 1
                 else 0) <
                (if 1 <= (j:num)
                 then if (j:num) <= (n:num)
                      then (f:num->num) (j:num)
                      else (p:num) + 1
                 else 0) [19]
        proof
          let i j be num;
          (i:num) < (j:num)
          ==> (j:num) <= (n:num) + 1
          ==> (i:num) <= (n:num)
          ==> (if 1 <= (i:num)
               then if (i:num) <= (n:num)
                    then (f:num->num) (i:num)
                    else (p:num) + 1
               else 0) <
              (if 1 <= (j:num)
               then if (j:num) <= (n:num)
                    then (f:num->num) (j:num)
                    else (p:num) + 1
               else 0) [20]
          proof
            assume (i:num) < (j:num) [21];
            assume (j:num) <= (n:num) + 1 [22];
            assume (i:num) <= (n:num) [23];
            ~((j:num) <= (n:num))
            ==> 1 <= (j:num)
            ==> 1 <= (i:num)
            ==> (f:num->num) (i:num) < (p:num) + 1 [24]
            proof
              assume ~((j:num) <= (n:num)) [25];
              assume 1 <= (j:num) [26];
              assume 1 <= (i:num) [27];
              (1 <= (j:num) /\ (j:num) <= (n:num)
               ==> 1 <= (f:num->num) (j:num) /\
                   (f:num->num) (j:num) <= (p:num))
              ==> (1 <= (i:num) /\ (i:num) <= (n:num)
                   ==> 1 <= (f:num->num) (i:num) /\
                       (f:num->num) (i:num) <= (p:num))
              ==> (f:num->num) (i:num) < (p:num) + 1 [28]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,23,22,21,27,26,25;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "i:num") th))
       (MP_TAC (SPEC (parse_term "j:num") th)))),4,3,7,18,23,22,21,27,26,25,28;
            ~(1 <= (j:num))
            ==> 1 <= (i:num)
            ==> (f:num->num) (i:num) < 0 [29]
            proof
              assume ~(1 <= (j:num)) [30];
              assume 1 <= (i:num) [31];
              (1 <= (j:num) /\ (j:num) <= (n:num)
               ==> 1 <= (f:num->num) (j:num) /\
                   (f:num->num) (j:num) <= (p:num))
              ==> (1 <= (i:num) /\ (i:num) <= (n:num)
                   ==> 1 <= (f:num->num) (i:num) /\
                       (f:num->num) (i:num) <= (p:num))
              ==> (f:num->num) (i:num) < 0 [32]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,23,22,21,31,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "i:num") th))
       (MP_TAC (SPEC (parse_term "j:num") th)))),4,3,7,18,23,22,21,31,30,32;
            (j:num) <= (n:num)
            ==> 1 <= (j:num)
            ==> ~(1 <= (i:num))
            ==> 0 < (f:num->num) (j:num) [33]
            proof
              assume (j:num) <= (n:num) [34];
              assume 1 <= (j:num) [35];
              assume ~(1 <= (i:num)) [36];
              (1 <= (j:num) /\ (j:num) <= (n:num)
               ==> 1 <= (f:num->num) (j:num) /\
                   (f:num->num) (j:num) <= (p:num))
              ==> (1 <= (i:num) /\ (i:num) <= (n:num)
                   ==> 1 <= (f:num->num) (i:num) /\
                       (f:num->num) (i:num) <= (p:num))
              ==> 0 < (f:num->num) (j:num) [37]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,23,22,21,36,35,34;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "i:num") th))
       (MP_TAC (SPEC (parse_term "j:num") th)))),4,3,7,18,23,22,21,36,35,34,37;
            ~((j:num) <= (n:num))
            ==> 1 <= (j:num)
            ==> ~(1 <= (i:num))
            ==> 0 < (p:num) + 1 [38]
            proof
              assume ~((j:num) <= (n:num)) [39];
              assume 1 <= (j:num) [40];
              assume ~(1 <= (i:num)) [41];
              (1 <= (j:num) /\ (j:num) <= (n:num)
               ==> 1 <= (f:num->num) (j:num) /\
                   (f:num->num) (j:num) <= (p:num))
              ==> (1 <= (i:num) /\ (i:num) <= (n:num)
                   ==> 1 <= (f:num->num) (i:num) /\
                       (f:num->num) (i:num) <= (p:num))
              ==> 0 < (p:num) + 1 [42]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,23,22,21,41,40,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "i:num") th))
       (MP_TAC (SPEC (parse_term "j:num") th)))),4,3,7,18,23,22,21,41,40,39,42;
            ~(1 <= (j:num)) ==> ~(1 <= (i:num)) ==> 0 < 0 [43]
            proof
              assume ~(1 <= (j:num)) [44];
              assume ~(1 <= (i:num)) [45];
              (1 <= (j:num) /\ (j:num) <= (n:num)
               ==> 1 <= (f:num->num) (j:num) /\
                   (f:num->num) (j:num) <= (p:num))
              ==> (1 <= (i:num) /\ (i:num) <= (n:num)
                   ==> 1 <= (f:num->num) (i:num) /\
                       (f:num->num) (i:num) <= (p:num))
              ==> 0 < 0 [46]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,23,22,21,45,44;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "i:num") th))
       (MP_TAC (SPEC (parse_term "j:num") th)))),4,3,7,18,23,22,21,45,44,46;
            (1 <= (i:num) /\ 1 <= (j:num) /\ (j:num) <= (n:num)
             ==> (f:num->num) (i:num) < (f:num->num) (j:num))
            ==> (if 1 <= (i:num) then (f:num->num) (i:num) else 0) <
                (if 1 <= (j:num)
                 then if (j:num) <= (n:num)
                      then (f:num->num) (j:num)
                      else (p:num) + 1
                 else 0) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 5 (REPEAT (then_ COND_CASES_TAC (ASM_SIMP_TAC []))),4,3,7,18,23,22,21,24,29,33,38,43;
            ((1 <= (i:num) /\ (i:num) <= (n:num)) /\
             (1 <= (j:num) /\ (j:num) <= (n:num)) /\
             (i:num) < (j:num)
             ==> (f:num->num) (i:num) < (f:num->num) (j:num))
            ==> (if 1 <= (i:num)
                 then if (i:num) <= (n:num)
                      then (f:num->num) (i:num)
                      else (p:num) + 1
                 else 0) <
                (if 1 <= (j:num)
                 then if (j:num) <= (n:num)
                      then (f:num->num) (j:num)
                      else (p:num) + 1
                 else 0) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,18,23,22,21,47;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "i:num"; parse_term "j:num"]))),4,3,7,6,18,23,22,21,48;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,7,6,18,20;
        !(j:num) (k:num).
            (j:num) <= (n:num) /\
            (k:num) <= (n:num) + 1 /\
            (j:num) < (k:num)
            ==> (if 1 <= (j:num)
                 then if (j:num) <= (n:num)
                      then (f:num->num) (j:num)
                      else (p:num) + 1
                 else 0) <
                (if 1 <= (k:num)
                 then if (k:num) <= (n:num)
                      then (f:num->num) (k:num)
                      else (p:num) + 1
                 else 0) [49]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "i:num"; parse_term "j:num"]),4,3,7,6,18,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,7,6,18,49;
      !(j:num) (k:num).
          (j:num) <= (n:num) /\
          (k:num) <= (n:num) + 1 /\
          (j:num) < (k:num)
          ==> (if 1 <= (j:num)
               then if (j:num) <= (n:num)
                    then (f:num->num) (j:num)
                    else (p:num) + 1
               else 0) <
              (if 1 <= (k:num)
               then if (k:num) <= (n:num)
                    then (f:num->num) (k:num)
                    else (p:num) + 1
               else 0) [50] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!k. 1 <= k /\\ k <= n ==> 1 <= f(k) /\\ f(k) <= p")
  ASSUME_TAC),4,3,7,6,11,17;
      ((!(j:num) (k:num).
            (j:num) <= (n:num) /\
            (k:num) <= (n:num) + 1 /\
            (j:num) < (k:num)
            ==> (if 1 <= (j:num)
                 then if (j:num) <= (n:num)
                      then (f:num->num) (j:num)
                      else (p:num) + 1
                 else 0) <
                (if 1 <= (k:num)
                 then if (k:num) <= (n:num)
                      then (f:num->num) (k:num)
                      else (p:num) + 1
                 else 0))
       ==> (!(j:num) (k:num).
                (j:num) <= (n:num) /\
                (k:num) <= (n:num) + 1 /\
                (j:num) <= (k:num)
                ==> (if 1 <= (j:num)
                     then if (j:num) <= (n:num)
                          then (f:num->num) (j:num)
                          else (p:num) + 1
                     else 0) <=
                    (if 1 <= (k:num)
                     then if (k:num) <= (n:num)
                          then (f:num->num) (k:num)
                          else (p:num) + 1
                     else 0))) /\
      (!(j:num) (k:num).
           (j:num) <= (n:num) /\
           (k:num) <= (n:num) + 1 /\
           (j:num) < (k:num)
           ==> (if 1 <= (j:num)
                then if (j:num) <= (n:num)
                     then (f:num->num) (j:num)
                     else (p:num) + 1
                else 0) <
               (if 1 <= (k:num)
                then if (k:num) <= (n:num)
                     then (f:num->num) (k:num)
                     else (p:num) + 1
                else 0)) [51]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,6,10,50;
      (!(j:num) (k:num).
           (j:num) <= (n:num) /\
           (k:num) <= (n:num) + 1 /\
           (j:num) < (k:num)
           ==> (if 1 <= (j:num)
                then if (j:num) <= (n:num)
                     then (f:num->num) (j:num)
                     else (p:num) + 1
                else 0) <
               (if 1 <= (k:num)
                then if (k:num) <= (n:num)
                     then (f:num->num) (k:num)
                     else (p:num) + 1
                else 0)) /\
      (!(j:num) (k:num).
           (j:num) <= (n:num) /\
           (k:num) <= (n:num) + 1 /\
           (j:num) <= (k:num)
           ==> (if 1 <= (j:num)
                then if (j:num) <= (n:num)
                     then (f:num->num) (j:num)
                     else (p:num) + 1
                else 0) <=
               (if 1 <= (k:num)
                then if (k:num) <= (n:num)
                     then (f:num->num) (k:num)
                     else (p:num) + 1
                else 0)) [52]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(a ==> b) /\\ a ==> a /\\ b"))),4,3,7,6,51;
      (IMAGE:(num->num)->(num->bool)->num->bool) (f:num->num)
      (1..(n:num)) =
      (IMAGE:(num->num)->(num->bool)->num->bool)
      (\(i:num).
           if 1 <= (i:num)
           then if (i:num) <= (n:num)
                then (f:num->num) (i:num)
                else (p:num) + 1
           else 0)
      (1..(n:num)) /\
      (!(j:num) (k:num).
           (j:num) <= (n:num) /\
           (k:num) <= (n:num) + 1 /\
           (j:num) < (k:num)
           ==> (if 1 <= (j:num)
                then if (j:num) <= (n:num)
                     then (f:num->num) (j:num)
                     else (p:num) + 1
                else 0) <
               (if 1 <= (k:num)
                then if (k:num) <= (n:num)
                     then (f:num->num) (k:num)
                     else (p:num) + 1
                else 0)) /\
      (!(j:num) (k:num).
           (j:num) <= (n:num) /\
           (k:num) <= (n:num) + 1 /\
           (j:num) <= (k:num)
           ==> (if 1 <= (j:num)
                then if (j:num) <= (n:num)
                     then (f:num->num) (j:num)
                     else (p:num) + 1
                else 0) <=
               (if 1 <= (k:num)
                then if (k:num) <= (n:num)
                     then (f:num->num) (k:num)
                     else (p:num) + 1
                else 0)) [53]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,6,9,52;
      (\(i:num).
           if 1 <= (i:num)
           then if (i:num) <= (n:num)
                then (f:num->num) (i:num)
                else (p:num) + 1
           else 0)
      0 =
      0 /\
      (\(i:num).
           if 1 <= (i:num)
           then if (i:num) <= (n:num)
                then (f:num->num) (i:num)
                else (p:num) + 1
           else 0)
      ((n:num) + 1) =
      (p:num) + 1 /\
      (s:num->bool) =
      (IMAGE:(num->num)->(num->bool)->num->bool)
      (\(i:num).
           if 1 <= (i:num)
           then if (i:num) <= (n:num)
                then (f:num->num) (i:num)
                else (p:num) + 1
           else 0)
      (1..(n:num)) /\
      (!(j:num) (k:num).
           (j:num) <= (n:num) /\
           (k:num) <= (n:num) + 1 /\
           (j:num) < (k:num)
           ==> (\(i:num).
                    if 1 <= (i:num)
                    then if (i:num) <= (n:num)
                         then (f:num->num) (i:num)
                         else (p:num) + 1
                    else 0)
               (j:num) <
               (\(i:num).
                    if 1 <= (i:num)
                    then if (i:num) <= (n:num)
                         then (f:num->num) (i:num)
                         else (p:num) + 1
                    else 0)
               (k:num)) /\
      (!(j:num) (k:num).
           (j:num) <= (n:num) /\
           (k:num) <= (n:num) + 1 /\
           (j:num) <= (k:num)
           ==> (\(i:num).
                    if 1 <= (i:num)
                    then if (i:num) <= (n:num)
                         then (f:num->num) (i:num)
                         else (p:num) + 1
                    else 0)
               (j:num) <=
               (\(i:num).
                    if 1 <= (i:num)
                    then if (i:num) <= (n:num)
                         then (f:num->num) (i:num)
                         else (p:num) + 1
                    else 0)
               (k:num)) [54]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH; ARITH_RULE (parse_term "1 <= n + 1 /\\ ~(n + 1 <= n)")])),4,3,7,6,53;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "\\i. if 1 <= i then if i <= n then f i else p + 1 else 0")),4,3,7,6,54;
    (?(f:num->num).
         (s:num->bool) =
         (IMAGE:(num->num)->(num->bool)->num->bool) (f:num->num)
         (1..(n:num)) /\
         (!(j:num) (k:num).
              (1 <= (j:num) /\ (j:num) <= (n:num)) /\
              (1 <= (k:num) /\ (k:num) <= (n:num)) /\
              (j:num) < (k:num)
              ==> (f:num->num) (j:num) < (f:num->num) (k:num)))
    ==> (?(a:num->num).
             (a:num->num) 0 = 0 /\
             (a:num->num) ((n:num) + 1) = (p:num) + 1 /\
             (s:num->bool) =
             (IMAGE:(num->num)->(num->bool)->num->bool) (a:num->num)
             (1..(n:num)) /\
             (!(j:num) (k:num).
                  (j:num) <= (n:num) /\
                  (k:num) <= (n:num) + 1 /\
                  (j:num) < (k:num)
                  ==> (a:num->num) (j:num) < (a:num->num) (k:num)) /\
             (!(j:num) (k:num).
                  (j:num) <= (n:num) /\
                  (k:num) <= (n:num) + 1 /\
                  (j:num) <= (k:num)
                  ==> (a:num->num) (j:num) <= (a:num->num) (k:num))) [55]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:num->num") STRIP_ASSUME_TAC)),4,3,5;
    ((s:num->bool) HAS_SIZE (n:num)
     ==> (?(f:num->num).
              (s:num->bool) =
              (IMAGE:(num->num)->(num->bool)->num->bool) (f:num->num)
              (1..(n:num)) /\
              (!(j:num) (k:num).
                   (j:num) IN 1..(n:num) /\
                   (k:num) IN 1..(n:num) /\
                   (j:num) < (k:num)
                   ==> ~((f:num->num) (k:num) <= (f:num->num) (j:num)))))
    ==> (?(a:num->num).
             (a:num->num) 0 = 0 /\
             (a:num->num) ((n:num) + 1) = (p:num) + 1 /\
             (s:num->bool) =
             (IMAGE:(num->num)->(num->bool)->num->bool) (a:num->num)
             (1..(n:num)) /\
             (!(j:num) (k:num).
                  (j:num) <= (n:num) /\
                  (k:num) <= (n:num) + 1 /\
                  (j:num) < (k:num)
                  ==> (a:num->num) (j:num) < (a:num->num) (k:num)) /\
             (!(j:num) (k:num).
                  (j:num) <= (n:num) /\
                  (k:num) <= (n:num) + 1 /\
                  (j:num) <= (k:num)
                  ==> (a:num->num) (j:num) <= (a:num->num) (k:num))) [56]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [NOT_LE; IN_NUMSEG]),4,3,55;
    (!(n:num) (s:num->bool).
         (s:num->bool) HAS_SIZE (n:num)
         ==> (?(f:num->num).
                  (s:num->bool) =
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (f:num->num)
                  (1..(n:num)) /\
                  (!(j:num) (k:num).
                       (j:num) IN 1..(n:num) /\
                       (k:num) IN 1..(n:num) /\
                       (j:num) < (k:num)
                       ==> ~((f:num->num) (k:num) <=
                             (f:num->num) (j:num)))))
    ==> (?(a:num->num).
             (a:num->num) 0 = 0 /\
             (a:num->num) ((n:num) + 1) = (p:num) + 1 /\
             (s:num->bool) =
             (IMAGE:(num->num)->(num->bool)->num->bool) (a:num->num)
             (1..(n:num)) /\
             (!(j:num) (k:num).
                  (j:num) <= (n:num) /\
                  (k:num) <= (n:num) + 1 /\
                  (j:num) < (k:num)
                  ==> (a:num->num) (j:num) < (a:num->num) (k:num)) /\
             (!(j:num) (k:num).
                  (j:num) <= (n:num) /\
                  (k:num) <= (n:num) + 1 /\
                  (j:num) <= (k:num)
                  ==> (a:num->num) (j:num) <= (a:num->num) (k:num))) [57]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "n:num"; parse_term "s:num->bool"]))),4,3,56;
    ((!(x:num) (y:num).
          (x:num) <= (y:num) /\ (y:num) <= (x:num)
          ==> (x:num) = (y:num)) /\
     (!(x:num) (y:num) (z:num).
          (x:num) <= (y:num) /\ (y:num) <= (z:num)
          ==> (x:num) <= (z:num))
     ==> (!(n:num) (s:num->bool).
              (s:num->bool) HAS_SIZE (n:num)
              ==> (?(f:num->num).
                       (s:num->bool) =
                       (IMAGE:(num->num)->(num->bool)->num->bool)
                       (f:num->num)
                       (1..(n:num)) /\
                       (!(j:num) (k:num).
                            (j:num) IN 1..(n:num) /\
                            (k:num) IN 1..(n:num) /\
                            (j:num) < (k:num)
                            ==> ~((f:num->num) (k:num) <=
                                  (f:num->num) (j:num))))))
    ==> (?(a:num->num).
             (a:num->num) 0 = 0 /\
             (a:num->num) ((n:num) + 1) = (p:num) + 1 /\
             (s:num->bool) =
             (IMAGE:(num->num)->(num->bool)->num->bool) (a:num->num)
             (1..(n:num)) /\
             (!(j:num) (k:num).
                  (j:num) <= (n:num) /\
                  (k:num) <= (n:num) + 1 /\
                  (j:num) < (k:num)
                  ==> (a:num->num) (j:num) < (a:num->num) (k:num)) /\
             (!(j:num) (k:num).
                  (j:num) <= (n:num) /\
                  (k:num) <= (n:num) + 1 /\
                  (j:num) <= (k:num)
                  ==> (a:num->num) (j:num) <= (a:num->num) (k:num))) [58]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_TRANS; LE_ANTISYM]),4,3,57;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (ISPEC (parse_term "(<=):num->num->bool") TOPOLOGICAL_SORT)),4,3,58;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CARD_INTER_0_1 = Miz3_inline.prove
 (`!n s. 0 IN s ==> CARD(s INTER (0..n)) = SUC(CARD(s INTER (1..n)))`,
  ("@binding:Examples/schnirelmann.ml:291:4:CARD_INTER_0_1:0", {miz|forall n s.
    0 IN s ==> CARD (s INTER (0..n)) = SUC (CARD (s INTER (1..n)))
proof
  let n be num;
  let s be num->bool;
  assume 0 IN s [hyp];
  s INTER (0..n) = 0 INSERT (s INTER (1..n)) [first]
  proof
    0 IN s /\ 0..n = 0 INSERT (1..n) [sufficient] by (ASM_REWRITE_TAC [EXTENSION; IN_INSERT; IN_NUMSEG] THEN ARITH_TAC), hyp;
  qed by MATCH_MP_TAC
    (SET_RULE
       (parse_term
          "a IN s /\\ (t = a INSERT u)\n      ==> (s INTER t = a INSERT (s INTER u))")), hyp, sufficient;
  CARD (0 INSERT (s INTER (1..n))) = SUC (CARD (s INTER (1..n))) [second] by SIMP_TAC
    [CARD_CLAUSES;
    FINITE_INTER;
    FINITE_NUMSEG;
    IN_INTER;
    ARITH;
    IN_NUMSEG;
    GSYM REAL_OF_NUM_SUC], hyp;
qed by SUBGOAL_THEN (parse_term "s INTER (0..n) = 0 INSERT (s INTER (1..n))")
  SUBST1_TAC, hyp, first, second;
|miz}));;

let SCHNIRELMANN_SUMSET = Miz3_inline.prove
 (`!s t. 0 IN (s INTER t)
         ==> schnirelmann(s +++ t)
                >= (schnirelmann s + schnirelmann t) -
                   schnirelmann s * schnirelmann t`,
  ("@binding:Examples/schnirelmann.ml:302:4:SCHNIRELMANN_SUMSET:0", {miz|!(s:num->bool) (t:num->bool).
    0 IN (s:num->bool) INTER (t:num->bool)
    ==> (real_ge:real->real->bool)
        ((schnirelmann:(num->bool)->real)
        ((s:num->bool) +++ (t:num->bool)))
        ((real_sub:real->real->real)
         ((real_add:real->real->real)
          ((schnirelmann:(num->bool)->real) (s:num->bool))
         ((schnirelmann:(num->bool)->real) (t:num->bool)))
        ((real_mul:real->real->real)
         ((schnirelmann:(num->bool)->real) (s:num->bool))
        ((schnirelmann:(num->bool)->real) (t:num->bool)))) [1]
proof
  !(s:num->bool) (t:num->bool).
      0 IN (t:num->bool)
      ==> 0 IN (s:num->bool)
      ==> (real_ge:real->real->bool)
          ((schnirelmann:(num->bool)->real)
          ((s:num->bool) +++ (t:num->bool)))
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((schnirelmann:(num->bool)->real) (s:num->bool))
           ((schnirelmann:(num->bool)->real) (t:num->bool)))
          ((real_mul:real->real->real)
           ((schnirelmann:(num->bool)->real) (s:num->bool))
          ((schnirelmann:(num->bool)->real) (t:num->bool)))) [2]
  proof
    let s t be num->bool;
    assume 0 IN (t:num->bool) [3];
    assume 0 IN (s:num->bool) [4];
    !(n:num).
        1 <= (n:num)
        ==> (real_le:real->real->bool)
            ((real_sub:real->real->real)
             ((real_add:real->real->real)
              ((schnirelmann:(num->bool)->real) (s:num->bool))
             ((schnirelmann:(num->bool)->real) (t:num->bool)))
            ((real_mul:real->real->real)
             ((schnirelmann:(num->bool)->real) (s:num->bool))
            ((schnirelmann:(num->bool)->real) (t:num->bool))))
            ((real_div:real->real->real)
             ((real_of_num:num->real)((count:(num->bool)->num->num)
                                      ((s:num->bool) +++ (t:num->bool))
                                     (n:num)))
            ((real_of_num:num->real)(n:num))) [5]
    proof
      let n be num;
      1 <= (n:num)
      ==> (real_le:real->real->bool)
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((schnirelmann:(num->bool)->real) (s:num->bool))
           ((schnirelmann:(num->bool)->real) (t:num->bool)))
          ((real_mul:real->real->real)
           ((schnirelmann:(num->bool)->real) (s:num->bool))
          ((schnirelmann:(num->bool)->real) (t:num->bool))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((count:(num->bool)->num->num)
                                    ((s:num->bool) +++ (t:num->bool))
                                   (n:num)))
          ((real_of_num:num->real)(n:num))) [6]
      proof
        assume 1 <= (n:num) [7];
        !(a:num->num).
            (!(j:num) (k:num).
                 (j:num) <=
                 (CARD:(num->bool)->num)
                 ((s:num->bool) INTER (1..(n:num))) /\
                 (k:num) <=
                 (CARD:(num->bool)->num)
                 ((s:num->bool) INTER (1..(n:num))) +
                 1 /\
                 (j:num) <= (k:num)
                 ==> (a:num->num) (j:num) <= (a:num->num) (k:num))
            ==> (!(j:num) (k:num).
                     (j:num) <=
                     (CARD:(num->bool)->num)
                     ((s:num->bool) INTER (1..(n:num))) /\
                     (k:num) <=
                     (CARD:(num->bool)->num)
                     ((s:num->bool) INTER (1..(n:num))) +
                     1 /\
                     (j:num) < (k:num)
                     ==> (a:num->num) (j:num) < (a:num->num) (k:num))
            ==> (s:num->bool) INTER (1..(n:num)) =
                (IMAGE:(num->num)->(num->bool)->num->bool) (a:num->num)
                (1..
                 (CARD:(num->bool)->num)
                 ((s:num->bool) INTER (1..(n:num))))
            ==> (a:num->num)
                ((CARD:(num->bool)->num)
                 ((s:num->bool) INTER (1..(n:num))) +
                 1) =
                (n:num) + 1
            ==> (a:num->num) 0 = 0
            ==> (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool)))
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool))))
                ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)((CARD:(num->bool)->num)
                                        (((s:num->bool) +++
                                          (t:num->bool)) INTER
                                         (1..(n:num))))) [8]
        proof
          let a be num->num;
          assume !(j:num) (k:num).
                     (j:num) <=
                     (CARD:(num->bool)->num)
                     ((s:num->bool) INTER (1..(n:num))) /\
                     (k:num) <=
                     (CARD:(num->bool)->num)
                     ((s:num->bool) INTER (1..(n:num))) +
                     1 /\
                     (j:num) <= (k:num)
                     ==> (a:num->num) (j:num) <= (a:num->num) (k:num) [9];
          assume !(j:num) (k:num).
                     (j:num) <=
                     (CARD:(num->bool)->num)
                     ((s:num->bool) INTER (1..(n:num))) /\
                     (k:num) <=
                     (CARD:(num->bool)->num)
                     ((s:num->bool) INTER (1..(n:num))) +
                     1 /\
                     (j:num) < (k:num)
                     ==> (a:num->num) (j:num) < (a:num->num) (k:num) [10];
          assume (s:num->bool) INTER (1..(n:num)) =
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (a:num->num)
                 (1..
                  (CARD:(num->bool)->num)
                  ((s:num->bool) INTER (1..(n:num)))) [11];
          assume (a:num->num)
                 ((CARD:(num->bool)->num)
                  ((s:num->bool) INTER (1..(n:num))) +
                  1) =
                 (n:num) + 1 [12];
          assume (a:num->num) 0 = 0 [13];
          !(A:num).
              (CARD:(num->bool)->num)
              ((s:num->bool) INTER (1..(n:num))) =
              (A:num)
              ==> (!(j:num) (k:num).
                       (j:num) <= (A:num) /\
                       (k:num) <= (A:num) + 1 /\
                       (j:num) <= (k:num)
                       ==> (a:num->num) (j:num) <= (a:num->num) (k:num))
              ==> (!(j:num) (k:num).
                       (j:num) <= (A:num) /\
                       (k:num) <= (A:num) + 1 /\
                       (j:num) < (k:num)
                       ==> (a:num->num) (j:num) < (a:num->num) (k:num))
              ==> (s:num->bool) INTER (1..(n:num)) =
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (a:num->num)
                  (1..(A:num))
              ==> (a:num->num) ((A:num) + 1) = (n:num) + 1
              ==> (real_le:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_add:real->real->real)
                     ((schnirelmann:(num->bool)->real) (s:num->bool))
                    ((schnirelmann:(num->bool)->real) (t:num->bool)))
                   ((real_mul:real->real->real)
                    ((schnirelmann:(num->bool)->real) (s:num->bool))
                   ((schnirelmann:(num->bool)->real) (t:num->bool))))
                  ((real_of_num:num->real)(n:num)))
                  ((real_of_num:num->real)((CARD:(num->bool)->num)
                                          (((s:num->bool) +++
                                            (t:num->bool)) INTER
                                           (1..(n:num))))) [14]
          proof
            let A be num;
            assume (CARD:(num->bool)->num)
                   ((s:num->bool) INTER (1..(n:num))) =
                   (A:num) [15];
            assume !(j:num) (k:num).
                       (j:num) <= (A:num) /\
                       (k:num) <= (A:num) + 1 /\
                       (j:num) <= (k:num)
                       ==> (a:num->num) (j:num) <= (a:num->num) (k:num) [16];
            assume !(j:num) (k:num).
                       (j:num) <= (A:num) /\
                       (k:num) <= (A:num) + 1 /\
                       (j:num) < (k:num)
                       ==> (a:num->num) (j:num) < (a:num->num) (k:num) [17];
            assume (s:num->bool) INTER (1..(n:num)) =
                   (IMAGE:(num->num)->(num->bool)->num->bool)
                   (a:num->num)
                   (1..(A:num)) [18];
            assume (a:num->num) ((A:num) + 1) = (n:num) + 1 [19];
            !(k:num).
                (k:num) <= (A:num)
                ==> (a:num->num) (k:num) IN (s:num->bool) /\
                    (a:num->num) (k:num) <= (n:num) [20]
            proof
              let k be num;
              (k:num) <= (A:num)
              ==> (a:num->num) (k:num) IN (s:num->bool) /\
                  (a:num->num) (k:num) <= (n:num) [21]
              proof
                assume (k:num) <= (A:num) [22];
                (k:num) = 0
                ==> ((a:num->num) (k:num) IN
                     (s:num->bool) INTER (1..(n:num))) =
                    ((a:num->num) (k:num) IN
                     (IMAGE:(num->num)->(num->bool)->num->bool)
                     (a:num->num)
                     (1..(A:num)))
                ==> (a:num->num) (k:num) IN (s:num->bool) /\
                    (a:num->num) (k:num) <= (n:num) [23]
                proof
                  assume (k:num) = 0 [24];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_0; IN_INTER; IN_NUMSEG]),4,3,7,13,19,17,16,15,22,24;
                1 <= (k:num)
                ==> ((a:num->num) (k:num) IN
                     (s:num->bool) INTER (1..(n:num))) =
                    ((a:num->num) (k:num) IN
                     (IMAGE:(num->num)->(num->bool)->num->bool)
                     (a:num->num)
                     (1..(A:num)))
                ==> (a:num->num) (k:num) IN (s:num->bool) /\
                    (a:num->num) (k:num) <= (n:num) [25]
                proof
                  assume 1 <= (k:num) [26];
                  ?(x:num).
                      (a:num->num) (k:num) = (a:num->num) (x:num) /\
                      1 <= (x:num) /\
                      (x:num) <= (A:num) [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,13,19,17,16,15,22,26;
                  (a:num->num) (k:num) IN
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (a:num->num)
                  (1..(A:num)) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_NUMSEG]),4,3,7,13,19,17,16,15,22,26,27;
                  ((a:num->num) (k:num) IN (s:num->bool) /\
                   1 <= (a:num->num) (k:num) /\
                   (a:num->num) (k:num) <= (n:num)) =
                  ((a:num->num) (k:num) IN
                   (IMAGE:(num->num)->(num->bool)->num->bool)
                   (a:num->num)
                   (1..(A:num)))
                  ==> (a:num->num) (k:num) IN (s:num->bool) /\
                      (a:num->num) (k:num) <= (n:num) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "d ==> (a /\\ b /\\ c <=> d) ==> a /\\ c"))),4,3,7,13,19,17,16,15,22,26,28;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_0; IN_INTER; IN_NUMSEG]),4,3,7,13,19,17,16,15,22,26,29;
                ((a:num->num) (k:num) IN
                 (s:num->bool) INTER (1..(n:num))) =
                ((a:num->num) (k:num) IN
                 (IMAGE:(num->num)->(num->bool)->num->bool)
                 (a:num->num)
                 (1..(A:num)))
                ==> (a:num->num) (k:num) IN (s:num->bool) /\
                    (a:num->num) (k:num) <= (n:num) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISJ_CASES_TAC (ARITH_RULE (parse_term "k = 0 \\/ 1 <= k"))),4,3,7,13,19,17,16,15,22,23,25;
                (!(x:num).
                     ((x:num) IN (s:num->bool) INTER (1..(n:num))) =
                     ((x:num) IN
                      (IMAGE:(num->num)->(num->bool)->num->bool)
                      (a:num->num)
                      (1..(A:num))))
                ==> (a:num->num) (k:num) IN (s:num->bool) /\
                    (a:num->num) (k:num) <= (n:num) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(a:num->num)(k)")))),4,3,7,13,19,17,16,15,22,30;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [EXTENSION]))),4,3,7,13,19,18,17,16,15,22,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,7,13,19,18,17,16,15,21;
            (!(k:num).
                 (k:num) <= (A:num)
                 ==> (a:num->num) (k:num) IN (s:num->bool) /\
                     (a:num->num) (k:num) <= (n:num))
            ==> (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool)))
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool))))
                ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)((CARD:(num->bool)->num)
                                        (((s:num->bool) +++
                                          (t:num->bool)) INTER
                                         (1..(n:num))))) [32]
            proof
              assume !(k:num).
                         (k:num) <= (A:num)
                         ==> (a:num->num) (k:num) IN (s:num->bool) /\
                             (a:num->num) (k:num) <= (n:num) [33];
              !(i:num) (j:num).
                  (i:num) IN 0..(A:num) /\
                  (j:num) IN 0..(A:num) /\
                  ~((i:num) = (j:num))
                  ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). (a:num->num) (i:num) + (b:num))
                      ((t:num->bool) INTER
                       (0..
                        (a:num->num) ((i:num) + 1) -
                        (a:num->num) (i:num) -
                        1)) INTER
                      (IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). (a:num->num) (j:num) + (b:num))
                      ((t:num->bool) INTER
                       (0..
                        (a:num->num) ((j:num) + 1) -
                        (a:num->num) (j:num) -
                        1)) =
                      {} [34]
              proof
                let i j be num;
                ~((i:num) = (j:num))
                ==> (j:num) IN 0..(A:num)
                ==> (i:num) IN 0..(A:num)
                ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). (a:num->num) (i:num) + (b:num))
                    ((t:num->bool) INTER
                     (0..
                      (a:num->num) ((i:num) + 1) -
                      (a:num->num) (i:num) -
                      1)) INTER
                    (IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). (a:num->num) (j:num) + (b:num))
                    ((t:num->bool) INTER
                     (0..
                      (a:num->num) ((j:num) + 1) -
                      (a:num->num) (j:num) -
                      1)) =
                    {} [35]
                proof
                  assume ~((i:num) = (j:num)) [36];
                  assume (j:num) IN 0..(A:num) [37];
                  assume (i:num) IN 0..(A:num) [38];
                  !(k:num).
                      (k:num) IN
                      (t:num->bool) INTER
                      (0..
                       (a:num->num) ((i:num) + 1) -
                       (a:num->num) (i:num) -
                       1)
                      ==> ~((a:num->num) (i:num) + (k:num) IN
                            (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). (a:num->num) (j:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((j:num) + 1) -
                              (a:num->num) (j:num) -
                              1))) [39]
                  proof
                    let k be num;
                    (k:num) IN
                    (t:num->bool) INTER
                    (0..
                     (a:num->num) ((i:num) + 1) -
                     (a:num->num) (i:num) -
                     1)
                    ==> ~((a:num->num) (i:num) + (k:num) IN
                          (IMAGE:(num->num)->(num->bool)->num->bool)
                          (\(b:num). (a:num->num) (j:num) + (b:num))
                          ((t:num->bool) INTER
                           (0..
                            (a:num->num) ((j:num) + 1) -
                            (a:num->num) (j:num) -
                            1))) [40]
                    proof
                      assume (k:num) IN
                             (t:num->bool) INTER
                             (0..
                              (a:num->num) ((i:num) + 1) -
                              (a:num->num) (i:num) -
                              1) [41];
                      !(l:num).
                          (l:num) IN
                          (t:num->bool) INTER
                          (0..
                           (a:num->num) ((j:num) + 1) -
                           (a:num->num) (j:num) -
                           1)
                          ==> (a:num->num) (i:num) + (k:num) =
                              (a:num->num) (j:num) + (l:num)
                          ==> (F:bool) [42]
                      proof
                        let l be num;
                        assume (l:num) IN
                               (t:num->bool) INTER
                               (0..
                                (a:num->num) ((j:num) + 1) -
                                (a:num->num) (j:num) -
                                1) [43];
                        assume (a:num->num) (i:num) + (k:num) =
                               (a:num->num) (j:num) + (l:num) [44];
                        (l:num) IN (t:num->bool) /\
                        0 <= (l:num) /\
                        (l:num) <=
                        (a:num->num) ((j:num) + 1) -
                        (a:num->num) (j:num) -
                        1
                        ==> (a:num->num) (i:num) + (k:num) =
                            (a:num->num) (j:num) + (l:num)
                        ==> (k:num) IN (t:num->bool) /\
                            0 <= (k:num) /\
                            (k:num) <=
                            (a:num->num) ((i:num) + 1) -
                            (a:num->num) (i:num) -
                            1
                        ==> ~((i:num) = (j:num))
                        ==> 0 <= (j:num) /\ (j:num) <= (A:num)
                        ==> 0 <= (i:num) /\ (i:num) <= (A:num)
                        ==> (F:bool) [45]
                        proof
                          assume (l:num) IN (t:num->bool) /\
                                 0 <= (l:num) /\
                                 (l:num) <=
                                 (a:num->num) ((j:num) + 1) -
                                 (a:num->num) (j:num) -
                                 1 [46];
                          assume (a:num->num) (i:num) + (k:num) =
                                 (a:num->num) (j:num) + (l:num) [47];
                          assume (k:num) IN (t:num->bool) /\
                                 0 <= (k:num) /\
                                 (k:num) <=
                                 (a:num->num) ((i:num) + 1) -
                                 (a:num->num) (i:num) -
                                 1 [48];
                          assume ~((i:num) = (j:num)) [49];
                          assume 0 <= (j:num) /\ (j:num) <= (A:num) [50];
                          assume 0 <= (i:num) /\ (i:num) <= (A:num) [51];
                          (i:num) + 1 <= (j:num)
                          ==> (a:num->num) ((i:num) + 1) <=
                              (a:num->num) (j:num) \/
                              (a:num->num) ((j:num) + 1) <=
                              (a:num->num) (i:num) [52]
                          proof
                            assume (i:num) + 1 <= (j:num) [53];
                            (i:num) + 1 <= (A:num) /\
                            (j:num) <= (A:num) + 1 /\
                            (i:num) + 1 <= (j:num) [54]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,13,19,18,17,15,33,51,50,48,47,46,53;
                            (a:num->num) ((i:num) + 1) <=
                            (a:num->num) (j:num) [55]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,3,7,13,19,18,17,16,15,33,51,50,48,47,46,53,54;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),4,3,7,13,19,18,17,16,15,33,51,50,48,47,46,53,55;
                          (j:num) + 1 <= (i:num)
                          ==> (a:num->num) ((i:num) + 1) <=
                              (a:num->num) (j:num) \/
                              (a:num->num) ((j:num) + 1) <=
                              (a:num->num) (i:num) [56]
                          proof
                            assume (j:num) + 1 <= (i:num) [57];
                            (j:num) + 1 <= (A:num) /\
                            (i:num) <= (A:num) + 1 /\
                            (j:num) + 1 <= (i:num) [58]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,13,19,18,17,15,33,51,50,48,47,46,57;
                            (a:num->num) ((j:num) + 1) <=
                            (a:num->num) (i:num) [59]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,3,7,13,19,18,17,16,15,33,51,50,48,47,46,57,58;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),4,3,7,13,19,18,17,16,15,33,51,50,48,47,46,57,59;
                          (a:num->num) ((i:num) + 1) <=
                          (a:num->num) (j:num) \/
                          (a:num->num) ((j:num) + 1) <=
                          (a:num->num) (i:num) [60]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP
        (ARITH_RULE (parse_term "~(i = j) ==> i + 1 <= j \\/ j + 1 <= i"))))),4,3,7,13,19,18,17,16,15,33,51,50,49,48,47,46,52,56;
                          (i:num) <= (A:num) /\
                          (i:num) + 1 <= (A:num) + 1 /\
                          (i:num) < (i:num) + 1 [61]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,13,19,18,16,15,33,51,50,49,48,47,46;
                          (a:num->num) (i:num) <
                          (a:num->num) ((i:num) + 1) [62]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,3,7,13,19,18,17,16,15,33,51,50,49,48,47,46,61;
                          (j:num) <= (A:num) /\
                          (j:num) + 1 <= (A:num) + 1 /\
                          (j:num) < (j:num) + 1 [63]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,13,19,18,16,15,33,51,50,49,48,47,46;
                          (a:num->num) (j:num) <
                          (a:num->num) ((j:num) + 1) [64]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,3,7,13,19,18,17,16,15,33,51,50,49,48,47,46,63;
                          (a:num->num) (i:num) <
                          (a:num->num) ((i:num) + 1) /\
                          (a:num->num) (j:num) <
                          (a:num->num) ((j:num) + 1) [65]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,13,19,18,17,16,15,33,51,50,49,48,47,46,62,64;
                          (a:num->num) (j:num) <
                          (a:num->num) ((j:num) + 1)
                          ==> (a:num->num) (i:num) <
                              (a:num->num) ((i:num) + 1)
                          ==> (a:num->num) ((i:num) + 1) <=
                              (a:num->num) (j:num) \/
                              (a:num->num) ((j:num) + 1) <=
                              (a:num->num) (i:num)
                          ==> (F:bool) [66]
                          proof
                            assume (a:num->num) (j:num) <
                                   (a:num->num) ((j:num) + 1) [67];
                            assume (a:num->num) (i:num) <
                                   (a:num->num) ((i:num) + 1) [68];
                            (a:num->num) ((i:num) + 1) <=
                            (a:num->num) (j:num) \/
                            (a:num->num) ((j:num) + 1) <=
                            (a:num->num) (i:num)
                            ==> (F:bool) [69]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,13,19,18,17,16,15,33,51,50,49,48,47,46,68,67;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,7,13,19,18,17,16,15,33,51,50,49,48,47,46,68,67,69;
                          (a:num->num) ((i:num) + 1) <=
                          (a:num->num) (j:num) \/
                          (a:num->num) ((j:num) + 1) <=
                          (a:num->num) (i:num)
                          ==> (F:bool) [70] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a:num->num)(i) < a(i + 1) /\\ a(j) < a(j + 1)")
  STRIP_ASSUME_TAC),4,3,7,13,19,18,17,16,15,33,51,50,49,48,47,46,65,66;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "a(i + 1):num <= a(j) \\/ a(j + 1) <= a(i)") MP_TAC),4,3,7,13,19,18,17,16,15,33,51,50,49,48,47,46,60,70;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_NUMSEG; IN_INTER])),4,3,7,13,19,18,17,16,15,33,38,37,36,41,44,43,45;
                      ~(?(x:num).
                            (a:num->num) (i:num) + (k:num) =
                            (a:num->num) (j:num) + (x:num) /\
                            (x:num) IN
                            (t:num->bool) INTER
                            (0..
                             (a:num->num) ((j:num) + 1) -
                             (a:num->num) (j:num) -
                             1)) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "l:num") STRIP_ASSUME_TAC)),4,3,7,13,19,18,17,16,15,33,38,37,36,41,42;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),4,3,7,13,19,18,17,16,15,33,38,37,36,41,71;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,7,13,19,18,17,16,15,33,38,37,36,40;
                  !(x:num).
                      (x:num) IN
                      (t:num->bool) INTER
                      (0..
                       (a:num->num) ((i:num) + 1) -
                       (a:num->num) (i:num) -
                       1)
                      ==> ~((a:num->num) (i:num) + (x:num) IN
                            (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). (a:num->num) (j:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((j:num) + 1) -
                              (a:num->num) (j:num) -
                              1))) [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),4,3,7,13,19,18,17,16,15,33,38,37,36,39;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term "IMAGE f s INTER t = {} <=> !x. x IN s ==> ~(f x IN t)")]),4,3,7,13,19,18,17,16,15,33,38,37,36,72;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,7,13,19,18,17,16,15,33,35;
              (!(i:num) (j:num).
                   (i:num) IN 0..(A:num) /\
                   (j:num) IN 0..(A:num) /\
                   ~((i:num) = (j:num))
                   ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                       (\(b:num). (a:num->num) (i:num) + (b:num))
                       ((t:num->bool) INTER
                        (0..
                         (a:num->num) ((i:num) + 1) -
                         (a:num->num) (i:num) -
                         1)) INTER
                       (IMAGE:(num->num)->(num->bool)->num->bool)
                       (\(b:num). (a:num->num) (j:num) + (b:num))
                       ((t:num->bool) INTER
                        (0..
                         (a:num->num) ((j:num) + 1) -
                         (a:num->num) (j:num) -
                         1)) =
                       {})
              ==> ((!(x:num).
                        (x:num) IN 0..(A:num)
                        ==> (!(x':num).
                                 (x':num) IN 0..(A:num)
                                 ==> ~((IMAGE:(num->num)->(num->bool)->num->bool)
                                       (\(b:num).
                                            (a:num->num) (x:num) +
                                            (b:num))
                                       ((t:num->bool) INTER
                                        (0..
                                         (a:num->num) ((x:num) + 1) -
                                         (a:num->num) (x:num) -
                                         1)) =
                                       (IMAGE:(num->num)->(num->bool)->num->bool)
                                       (\(b:num).
                                            (a:num->num) (x':num) +
                                            (b:num))
                                       ((t:num->bool) INTER
                                        (0..
                                         (a:num->num) ((x':num) + 1) -
                                         (a:num->num) (x':num) -
                                         1)))
                                 ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                                     (\(b:num).
                                          (a:num->num) (x:num) +
                                          (b:num))
                                     ((t:num->bool) INTER
                                      (0..
                                       (a:num->num) ((x:num) + 1) -
                                       (a:num->num) (x:num) -
                                       1)) INTER
                                     (IMAGE:(num->num)->(num->bool)->num->bool)
                                     (\(b:num).
                                          (a:num->num) (x':num) +
                                          (b:num))
                                     ((t:num->bool) INTER
                                      (0..
                                       (a:num->num) ((x':num) + 1) -
                                       (a:num->num) (x':num) -
                                       1)) =
                                     {}))
                   ==> (CARD:(num->bool)->num)
                       ((UNIONS:((num->bool)->bool)->num->bool)
                       ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                        (\(i:num).
                             (IMAGE:(num->num)->(num->bool)->num->bool)
                             (\(b:num). (a:num->num) (i:num) + (b:num))
                             ((t:num->bool) INTER
                              (0..
                               (a:num->num) ((i:num) + 1) -
                               (a:num->num) (i:num) -
                               1)))
                       (0..(A:num)))) =
                       (nsum:((num->bool)->bool)->((num->bool)->num)->num)
                       ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                        (\(i:num).
                             (IMAGE:(num->num)->(num->bool)->num->bool)
                             (\(b:num). (a:num->num) (i:num) + (b:num))
                             ((t:num->bool) INTER
                              (0..
                               (a:num->num) ((i:num) + 1) -
                               (a:num->num) (i:num) -
                               1)))
                       (0..(A:num)))
                       (CARD:(num->bool)->num))
              ==> (real_le:real->real->bool)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_add:real->real->real)
                      ((schnirelmann:(num->bool)->real) (s:num->bool))
                     ((schnirelmann:(num->bool)->real) (t:num->bool)))
                    ((real_mul:real->real->real)
                     ((schnirelmann:(num->bool)->real) (s:num->bool))
                    ((schnirelmann:(num->bool)->real) (t:num->bool))))
                   ((real_of_num:num->real)(n:num)))
                  ((real_of_num:num->real)1))
                  ((real_of_num:num->real)((CARD:(num->bool)->num)
                                          ((UNIONS:((num->bool)->bool)->num->bool)
                                          ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                           (\(i:num).
                                                (IMAGE:(num->num)->(num->bool)->num->bool)
                                                (\(b:num).
                                                   (a:num->num) (i:num) +
                                                   (b:num))
                                                ((t:num->bool) INTER
                                                 (0..
                                                  (a:num->num)
                                                  ((i:num) + 1) -
                                                  (a:num->num) (i:num) -
                                                  1)))
                                          (0..(A:num)))))) [73]
              proof
                assume !(i:num) (j:num).
                           (i:num) IN 0..(A:num) /\
                           (j:num) IN 0..(A:num) /\
                           ~((i:num) = (j:num))
                           ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                               (\(b:num).
                                    (a:num->num) (i:num) + (b:num))
                               ((t:num->bool) INTER
                                (0..
                                 (a:num->num) ((i:num) + 1) -
                                 (a:num->num) (i:num) -
                                 1)) INTER
                               (IMAGE:(num->num)->(num->bool)->num->bool)
                               (\(b:num).
                                    (a:num->num) (j:num) + (b:num))
                               ((t:num->bool) INTER
                                (0..
                                 (a:num->num) ((j:num) + 1) -
                                 (a:num->num) (j:num) -
                                 1)) =
                               {} [74];
                !(i:num).
                    (i:num) IN 0..(A:num)
                    ==> (!(x':num).
                             (x':num) IN 0..(A:num)
                             ==> ~((IMAGE:(num->num)->(num->bool)->num->bool)
                                   (\(b:num).
                                        (a:num->num) (i:num) + (b:num))
                                   ((t:num->bool) INTER
                                    (0..
                                     (a:num->num) ((i:num) + 1) -
                                     (a:num->num) (i:num) -
                                     1)) =
                                   (IMAGE:(num->num)->(num->bool)->num->bool)
                                   (\(b:num).
                                        (a:num->num) (x':num) + (b:num))
                                   ((t:num->bool) INTER
                                    (0..
                                     (a:num->num) ((x':num) + 1) -
                                     (a:num->num) (x':num) -
                                     1)))
                             ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                                 (\(b:num).
                                      (a:num->num) (i:num) + (b:num))
                                 ((t:num->bool) INTER
                                  (0..
                                   (a:num->num) ((i:num) + 1) -
                                   (a:num->num) (i:num) -
                                   1)) INTER
                                 (IMAGE:(num->num)->(num->bool)->num->bool)
                                 (\(b:num).
                                      (a:num->num) (x':num) + (b:num))
                                 ((t:num->bool) INTER
                                  (0..
                                   (a:num->num) ((x':num) + 1) -
                                   (a:num->num) (x':num) -
                                   1)) =
                                 {}) [75]
                proof
                  let i be num;
                  (i:num) IN 0..(A:num)
                  ==> (!(x':num).
                           (x':num) IN 0..(A:num)
                           ==> ~((IMAGE:(num->num)->(num->bool)->num->bool)
                                 (\(b:num).
                                      (a:num->num) (i:num) + (b:num))
                                 ((t:num->bool) INTER
                                  (0..
                                   (a:num->num) ((i:num) + 1) -
                                   (a:num->num) (i:num) -
                                   1)) =
                                 (IMAGE:(num->num)->(num->bool)->num->bool)
                                 (\(b:num).
                                      (a:num->num) (x':num) + (b:num))
                                 ((t:num->bool) INTER
                                  (0..
                                   (a:num->num) ((x':num) + 1) -
                                   (a:num->num) (x':num) -
                                   1)))
                           ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                               (\(b:num).
                                    (a:num->num) (i:num) + (b:num))
                               ((t:num->bool) INTER
                                (0..
                                 (a:num->num) ((i:num) + 1) -
                                 (a:num->num) (i:num) -
                                 1)) INTER
                               (IMAGE:(num->num)->(num->bool)->num->bool)
                               (\(b:num).
                                    (a:num->num) (x':num) + (b:num))
                               ((t:num->bool) INTER
                                (0..
                                 (a:num->num) ((x':num) + 1) -
                                 (a:num->num) (x':num) -
                                 1)) =
                               {}) [76]
                  proof
                    assume (i:num) IN 0..(A:num) [77];
                    !(j:num).
                        (j:num) IN 0..(A:num)
                        ==> ~((IMAGE:(num->num)->(num->bool)->num->bool)
                              (\(b:num).
                                   (a:num->num) (i:num) + (b:num))
                              ((t:num->bool) INTER
                               (0..
                                (a:num->num) ((i:num) + 1) -
                                (a:num->num) (i:num) -
                                1)) =
                              (IMAGE:(num->num)->(num->bool)->num->bool)
                              (\(b:num).
                                   (a:num->num) (j:num) + (b:num))
                              ((t:num->bool) INTER
                               (0..
                                (a:num->num) ((j:num) + 1) -
                                (a:num->num) (j:num) -
                                1)))
                        ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). (a:num->num) (i:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((i:num) + 1) -
                              (a:num->num) (i:num) -
                              1)) INTER
                            (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). (a:num->num) (j:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((j:num) + 1) -
                              (a:num->num) (j:num) -
                              1)) =
                            {} [78]
                    proof
                      let j be num;
                      (j:num) IN 0..(A:num)
                      ==> ~((IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). (a:num->num) (i:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((i:num) + 1) -
                              (a:num->num) (i:num) -
                              1)) =
                            (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). (a:num->num) (j:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((j:num) + 1) -
                              (a:num->num) (j:num) -
                              1)))
                      ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                          (\(b:num). (a:num->num) (i:num) + (b:num))
                          ((t:num->bool) INTER
                           (0..
                            (a:num->num) ((i:num) + 1) -
                            (a:num->num) (i:num) -
                            1)) INTER
                          (IMAGE:(num->num)->(num->bool)->num->bool)
                          (\(b:num). (a:num->num) (j:num) + (b:num))
                          ((t:num->bool) INTER
                           (0..
                            (a:num->num) ((j:num) + 1) -
                            (a:num->num) (j:num) -
                            1)) =
                          {} [79]
                      proof
                        assume (j:num) IN 0..(A:num) [80];
                        (i:num) = (j:num)
                        ==> ~((IMAGE:(num->num)->(num->bool)->num->bool)
                              (\(b:num).
                                   (a:num->num) (i:num) + (b:num))
                              ((t:num->bool) INTER
                               (0..
                                (a:num->num) ((i:num) + 1) -
                                (a:num->num) (i:num) -
                                1)) =
                              (IMAGE:(num->num)->(num->bool)->num->bool)
                              (\(b:num).
                                   (a:num->num) (j:num) + (b:num))
                              ((t:num->bool) INTER
                               (0..
                                (a:num->num) ((j:num) + 1) -
                                (a:num->num) (j:num) -
                                1)))
                        ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). (a:num->num) (i:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((i:num) + 1) -
                              (a:num->num) (i:num) -
                              1)) INTER
                            (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). (a:num->num) (j:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((j:num) + 1) -
                              (a:num->num) (j:num) -
                              1)) =
                            {} [81]
                        proof
                          assume (i:num) = (j:num) [82];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,7,13,19,18,17,16,15,33,74,77,80,82;
                        ~((i:num) = (j:num))
                        ==> ~((IMAGE:(num->num)->(num->bool)->num->bool)
                              (\(b:num).
                                   (a:num->num) (i:num) + (b:num))
                              ((t:num->bool) INTER
                               (0..
                                (a:num->num) ((i:num) + 1) -
                                (a:num->num) (i:num) -
                                1)) =
                              (IMAGE:(num->num)->(num->bool)->num->bool)
                              (\(b:num).
                                   (a:num->num) (j:num) + (b:num))
                              ((t:num->bool) INTER
                               (0..
                                (a:num->num) ((j:num) + 1) -
                                (a:num->num) (j:num) -
                                1)))
                        ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). (a:num->num) (i:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((i:num) + 1) -
                              (a:num->num) (i:num) -
                              1)) INTER
                            (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). (a:num->num) (j:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((j:num) + 1) -
                              (a:num->num) (j:num) -
                              1)) =
                            {} [83]
                        proof
                          assume ~((i:num) = (j:num)) [84];
                          ~((IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). (a:num->num) (i:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((i:num) + 1) -
                              (a:num->num) (i:num) -
                              1)) =
                            (IMAGE:(num->num)->(num->bool)->num->bool)
                            (\(b:num). (a:num->num) (j:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((j:num) + 1) -
                              (a:num->num) (j:num) -
                              1)))
                          ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                              (\(b:num).
                                   (a:num->num) (i:num) + (b:num))
                              ((t:num->bool) INTER
                               (0..
                                (a:num->num) ((i:num) + 1) -
                                (a:num->num) (i:num) -
                                1)) INTER
                              (IMAGE:(num->num)->(num->bool)->num->bool)
                              (\(b:num).
                                   (a:num->num) (j:num) + (b:num))
                              ((t:num->bool) INTER
                               (0..
                                (a:num->num) ((j:num) + 1) -
                                (a:num->num) (j:num) -
                                1)) =
                              {} [85]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,13,19,18,17,16,15,33,74,77,80,84;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,13,19,18,17,16,15,33,74,77,80,84,85;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""] 2 (ASM_CASES_TAC (parse_term "i:num = j")),4,3,7,13,19,18,17,16,15,33,74,77,80,81,83;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (DISCH_TAC),4,3,7,13,19,18,17,16,15,33,74,77,79;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (X_GEN_TAC (parse_term "j:num")),4,3,7,13,19,18,17,16,15,33,74,77,78;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (DISCH_TAC),4,3,7,13,19,18,17,16,15,33,74,76;
                !(x:num).
                    (x:num) IN 0..(A:num)
                    ==> (!(x':num).
                             (x':num) IN 0..(A:num)
                             ==> ~((IMAGE:(num->num)->(num->bool)->num->bool)
                                   (\(b:num).
                                        (a:num->num) (x:num) + (b:num))
                                   ((t:num->bool) INTER
                                    (0..
                                     (a:num->num) ((x:num) + 1) -
                                     (a:num->num) (x:num) -
                                     1)) =
                                   (IMAGE:(num->num)->(num->bool)->num->bool)
                                   (\(b:num).
                                        (a:num->num) (x':num) + (b:num))
                                   ((t:num->bool) INTER
                                    (0..
                                     (a:num->num) ((x':num) + 1) -
                                     (a:num->num) (x':num) -
                                     1)))
                             ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                                 (\(b:num).
                                      (a:num->num) (x:num) + (b:num))
                                 ((t:num->bool) INTER
                                  (0..
                                   (a:num->num) ((x:num) + 1) -
                                   (a:num->num) (x:num) -
                                   1)) INTER
                                 (IMAGE:(num->num)->(num->bool)->num->bool)
                                 (\(b:num).
                                      (a:num->num) (x':num) + (b:num))
                                 ((t:num->bool) INTER
                                  (0..
                                   (a:num->num) ((x':num) + 1) -
                                   (a:num->num) (x':num) -
                                   1)) =
                                 {}) [86]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (X_GEN_TAC (parse_term "i:num")),4,3,7,13,19,18,17,16,15,33,74,75;
                !(j:num) (i:num).
                    (i:num) IN 0..(A:num) /\
                    (j:num) IN 0..(A:num) /\
                    ~((i:num) = (j:num)) /\
                    (IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). (a:num->num) (i:num) + (b:num))
                    ((t:num->bool) INTER
                     (0..
                      (a:num->num) ((i:num) + 1) -
                      (a:num->num) (i:num) -
                      1)) =
                    (IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). (a:num->num) (j:num) + (b:num))
                    ((t:num->bool) INTER
                     (0..
                      (a:num->num) ((j:num) + 1) -
                      (a:num->num) (j:num) -
                      1))
                    ==> (CARD:(num->bool)->num)
                        ((IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (i:num) + (b:num))
                        ((t:num->bool) INTER
                         (0..
                          (a:num->num) ((i:num) + 1) -
                          (a:num->num) (i:num) -
                          1))) =
                        0 [87]
                proof
                  let j i be num;
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (\(b:num). (a:num->num) (i:num) + (b:num))
                  ((t:num->bool) INTER
                   (0..
                    (a:num->num) ((i:num) + 1) -
                    (a:num->num) (i:num) -
                    1)) =
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (\(b:num). (a:num->num) (j:num) + (b:num))
                  ((t:num->bool) INTER
                   (0..
                    (a:num->num) ((j:num) + 1) -
                    (a:num->num) (j:num) -
                    1))
                  ==> ~((i:num) = (j:num))
                  ==> (j:num) IN 0..(A:num)
                  ==> (i:num) IN 0..(A:num)
                  ==> (CARD:(num->bool)->num)
                      ((IMAGE:(num->num)->(num->bool)->num->bool)
                       (\(b:num). (a:num->num) (i:num) + (b:num))
                      ((t:num->bool) INTER
                       (0..
                        (a:num->num) ((i:num) + 1) -
                        (a:num->num) (i:num) -
                        1))) =
                      0 [88]
                  proof
                    assume (IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). (a:num->num) (i:num) + (b:num))
                           ((t:num->bool) INTER
                            (0..
                             (a:num->num) ((i:num) + 1) -
                             (a:num->num) (i:num) -
                             1)) =
                           (IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). (a:num->num) (j:num) + (b:num))
                           ((t:num->bool) INTER
                            (0..
                             (a:num->num) ((j:num) + 1) -
                             (a:num->num) (j:num) -
                             1)) [89];
                    assume ~((i:num) = (j:num)) [90];
                    assume (j:num) IN 0..(A:num) [91];
                    assume (i:num) IN 0..(A:num) [92];
                    (IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). (a:num->num) (j:num) + (b:num))
                    ((t:num->bool) INTER
                     (0..
                      (a:num->num) ((j:num) + 1) -
                      (a:num->num) (j:num) -
                      1)) =
                    {}
                    ==> (CARD:(num->bool)->num)
                        ((IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (j:num) + (b:num))
                        ((t:num->bool) INTER
                         (0..
                          (a:num->num) ((j:num) + 1) -
                          (a:num->num) (j:num) -
                          1))) =
                        0 [93]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [CARD_CLAUSES]),4,3,7,13,19,18,17,16,15,33,92,91,90,89;
                    ((i:num) IN 0..(A:num) /\
                     (j:num) IN 0..(A:num) /\
                     ~((i:num) = (j:num))
                     ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (i:num) + (b:num))
                         ((t:num->bool) INTER
                          (0..
                           (a:num->num) ((i:num) + 1) -
                           (a:num->num) (i:num) -
                           1)) INTER
                         (IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (j:num) + (b:num))
                         ((t:num->bool) INTER
                          (0..
                           (a:num->num) ((j:num) + 1) -
                           (a:num->num) (j:num) -
                           1)) =
                         {})
                    ==> (CARD:(num->bool)->num)
                        ((IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (i:num) + (b:num))
                        ((t:num->bool) INTER
                         (0..
                          (a:num->num) ((i:num) + 1) -
                          (a:num->num) (i:num) -
                          1))) =
                        0 [94]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [INTER_ACI]),4,3,7,13,19,18,17,16,15,33,92,91,90,89,93;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (REMOVE_THEN "*" ((o) MP_TAC (SPECL [parse_term "i:num"; parse_term "j:num"]))),4,3,7,13,19,18,17,16,15,33,74,92,91,90,89,94;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (STRIP_TAC),4,3,7,13,19,18,17,16,15,33,74,88;
                !(x:num) (y:num).
                    (x:num) IN 0..(A:num) /\
                    (y:num) IN 0..(A:num) /\
                    ~((x:num) = (y:num)) /\
                    (IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). (a:num->num) (x:num) + (b:num))
                    ((t:num->bool) INTER
                     (0..
                      (a:num->num) ((x:num) + 1) -
                      (a:num->num) (x:num) -
                      1)) =
                    (IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). (a:num->num) (y:num) + (b:num))
                    ((t:num->bool) INTER
                     (0..
                      (a:num->num) ((y:num) + 1) -
                      (a:num->num) (y:num) -
                      1))
                    ==> (CARD:(num->bool)->num)
                        ((IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (x:num) + (b:num))
                        ((t:num->bool) INTER
                         (0..
                          (a:num->num) ((x:num) + 1) -
                          (a:num->num) (x:num) -
                          1))) =
                        0 [95]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (MAP_EVERY X_GEN_TAC [parse_term "i:num"; parse_term "j:num"]),4,3,7,13,19,18,17,16,15,33,74,87;
                (FINITE:(num->bool)->bool) (0..(A:num)) /\
                (!(x:num) (y:num).
                     (x:num) IN 0..(A:num) /\
                     (y:num) IN 0..(A:num) /\
                     ~((x:num) = (y:num)) /\
                     (IMAGE:(num->num)->(num->bool)->num->bool)
                     (\(b:num). (a:num->num) (x:num) + (b:num))
                     ((t:num->bool) INTER
                      (0..
                       (a:num->num) ((x:num) + 1) -
                       (a:num->num) (x:num) -
                       1)) =
                     (IMAGE:(num->num)->(num->bool)->num->bool)
                     (\(b:num). (a:num->num) (y:num) + (b:num))
                     ((t:num->bool) INTER
                      (0..
                       (a:num->num) ((y:num) + 1) -
                       (a:num->num) (y:num) -
                       1))
                     ==> (CARD:(num->bool)->num)
                         ((IMAGE:(num->num)->(num->bool)->num->bool)
                          (\(b:num). (a:num->num) (x:num) + (b:num))
                         ((t:num->bool) INTER
                          (0..
                           (a:num->num) ((x:num) + 1) -
                           (a:num->num) (x:num) -
                           1))) =
                         0) [96]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [FINITE_NUMSEG]),4,3,7,13,19,18,17,16,15,33,74,95;
                (real_le:real->real->bool)
                ((schnirelmann:(num->bool)->real) (t:num->bool))
                ((real_of_num:num->real)1) [97]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] (REWRITE_TAC [SCHNIRELMANN_BOUNDS]),4,3,7,13,19,18,17,16,15,33,74;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                ((schnirelmann:(num->bool)->real) (t:num->bool))) /\
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((schnirelmann:(num->bool)->real) (s:num->bool))
                ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)((CARD:(num->bool)->num)
                                        ((s:num->bool) INTER
                                         (1..(n:num))))) [98]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [REAL_SUB_LE; SCHNIRELMANN_UBOUND_MUL; GSYM count]),4,3,7,13,19,18,17,16,15,33,74,97;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                ((schnirelmann:(num->bool)->real) (t:num->bool))) /\
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((schnirelmann:(num->bool)->real) (s:num->bool))
                ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)(A:num)) [99]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (EXPAND_TAC "A"),4,3,7,13,19,18,17,16,15,33,74,98;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((schnirelmann:(num->bool)->real) (t:num->bool)))
                ((real_mul:real->real->real)
                 ((schnirelmann:(num->bool)->real) (s:num->bool))
                ((real_of_num:num->real)(n:num))))
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((schnirelmann:(num->bool)->real) (t:num->bool)))
                ((real_of_num:num->real)(A:num))) [100]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (MATCH_MP_TAC REAL_LE_LMUL),4,3,7,13,19,18,17,16,15,33,74,99;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool)))
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool))))
                ((real_of_num:num->real)(n:num)))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (t:num->bool))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)(A:num))))
                ((real_of_num:num->real)(A:num))) [101]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(&1 - t) * s * n <= (&1 - t) * a\n    ==> ((s + t) - s * t) * n <= t * (n - a) + a"))),4,3,7,13,19,18,17,16,15,33,74,100;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool)))
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool))))
                ((real_of_num:num->real)(n:num)))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (t:num->bool))
                 ((real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  ((real_of_num:num->real)1))
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(A:num))
                 ((real_of_num:num->real)1))))
                ((real_of_num:num->real)(A:num))) [102]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(n + &1) - (a + &1) = n - a")]),4,3,7,13,19,18,17,16,15,33,74,101;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool)))
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool))))
                ((real_of_num:num->real)(n:num)))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (t:num->bool))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)((n:num) + 1))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(((A:num) + 1) - 0))
                 ((real_of_num:num->real)1))))
                ((real_of_num:num->real)(A:num))) [103]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [SUB_0; GSYM REAL_OF_NUM_ADD; REAL_MUL_RID]),4,3,7,13,19,18,17,16,15,33,74,102;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool)))
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool))))
                ((real_of_num:num->real)(n:num)))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (t:num->bool))
                 ((real_neg:real->real)
                 ((real_add:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)((a:num->num) 0))
                  ((real_of_num:num->real)((a:num->num) ((A:num) + 1))))
                 ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                 (\(i:num). (real_of_num:num->real)1)))))
                ((real_of_num:num->real)(A:num))) [104]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (ASM_REWRITE_TAC
  [REAL_ARITH (parse_term "--(&0 - a + b) = a - b"); SUM_CONST_NUMSEG]),4,3,7,13,19,18,17,16,15,33,74,103;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool)))
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool))))
                ((real_of_num:num->real)(n:num)))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (t:num->bool))
                 ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                 (\(i:num).
                      (real_neg:real->real)
                      ((real_add:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)((a:num->num) (i:num)))
                       ((real_of_num:num->real)((a:num->num)
                                               ((i:num) + 1))))
                      ((real_of_num:num->real)1)))))
                ((real_of_num:num->real)(A:num))) [105]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [SUM_NEG; SUM_ADD_NUMSEG; SUM_DIFFS; LE_0]),4,3,7,13,19,18,17,16,15,33,74,104;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool)))
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool))))
                ((real_of_num:num->real)(n:num)))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (t:num->bool))
                 ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                 (\(i:num).
                      (real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)((a:num->num)
                                               ((i:num) + 1)))
                      ((real_of_num:num->real)((a:num->num) (i:num))))
                      ((real_of_num:num->real)1))))
                ((real_of_num:num->real)(A:num))) [106]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a - b - c:real = --((b - a) + c)")]),4,3,7,13,19,18,17,16,15,33,74,105;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool)))
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool))))
                ((real_of_num:num->real)(n:num)))
                ((real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                      ((real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)((a:num->num)
                                                ((i:num) + 1)))
                       ((real_of_num:num->real)((a:num->num) (i:num))))
                      ((real_of_num:num->real)1))))
                ((real_of_num:num->real)(A:num))) [107]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [SUM_LMUL]),4,3,7,13,19,18,17,16,15,33,74,106;
                !(i:num).
                    0 <= (i:num) /\ (i:num) <= (A:num)
                    ==> (real_le:real->real->bool)
                        ((\(i:num).
                              (real_mul:real->real->real)
                              ((schnirelmann:(num->bool)->real)
                              (t:num->bool))
                              ((real_sub:real->real->real)
                               ((real_sub:real->real->real)
                                ((real_of_num:num->real)
                                ((a:num->num)
                                ((i:num) + 1)))
                               ((real_of_num:num->real)
                               ((a:num->num)
                               (i:num))))
                              ((real_of_num:num->real)1)))
                        (i:num))
                        ((\(i:num).
                              (real_mul:real->real->real)
                              ((schnirelmann:(num->bool)->real)
                              (t:num->bool))
                              ((real_of_num:num->real)
                              ((a:num->num) ((i:num) + 1) -
                               (a:num->num) (i:num) -
                               1)))
                        (i:num)) [108]
                proof
                  let i be num;
                  (i:num) <= (A:num)
                  ==> 0 <= (i:num)
                  ==> (real_le:real->real->bool)
                      ((\(i:num).
                            (real_mul:real->real->real)
                            ((schnirelmann:(num->bool)->real)
                            (t:num->bool))
                            ((real_sub:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)((a:num->num)
                                                      ((i:num) + 1)))
                             ((real_of_num:num->real)((a:num->num)
                                                     (i:num))))
                            ((real_of_num:num->real)1)))
                      (i:num))
                      ((\(i:num).
                            (real_mul:real->real->real)
                            ((schnirelmann:(num->bool)->real)
                            (t:num->bool))
                            ((real_of_num:num->real)((a:num->num)
                                                     ((i:num) + 1) -
                                                     (a:num->num)
                                                     (i:num) -
                                                     1)))
                      (i:num)) [109]
                  proof
                    assume (i:num) <= (A:num) [110];
                    assume 0 <= (i:num) [111];
                    (i:num) <= (A:num) /\
                    (i:num) + 1 <= (A:num) + 1 /\
                    (i:num) < (i:num) + 1 [112]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""] (ASM_ARITH_TAC),4,3,7,13,19,18,16,15,33,74,111,110;
                    (a:num->num) (i:num) < (a:num->num) ((i:num) + 1) [113]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,3,7,13,19,18,17,16,15,33,74,111,110,112;
                    (a:num->num) (i:num) < (a:num->num) ((i:num) + 1)
                    ==> (real_le:real->real->bool)
                        ((\(i:num).
                              (real_mul:real->real->real)
                              ((schnirelmann:(num->bool)->real)
                              (t:num->bool))
                              ((real_sub:real->real->real)
                               ((real_sub:real->real->real)
                                ((real_of_num:num->real)((a:num->num)
                                                        ((i:num) + 1)))
                               ((real_of_num:num->real)((a:num->num)
                                                       (i:num))))
                              ((real_of_num:num->real)1)))
                        (i:num))
                        ((\(i:num).
                              (real_mul:real->real->real)
                              ((schnirelmann:(num->bool)->real)
                              (t:num->bool))
                              ((real_of_num:num->real)((a:num->num)
                                                       ((i:num) + 1) -
                                                       (a:num->num)
                                                       (i:num) -
                                                       1)))
                        (i:num)) [114]
                    proof
                      assume (a:num->num) (i:num) <
                             (a:num->num) ((i:num) + 1) [115];
                      (real_le:real->real->bool)
                      ((\(i:num).
                            (real_mul:real->real->real)
                            ((schnirelmann:(num->bool)->real)
                            (t:num->bool))
                            ((real_sub:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)((a:num->num)
                                                      ((i:num) + 1)))
                             ((real_of_num:num->real)((a:num->num)
                                                     (i:num))))
                            ((real_of_num:num->real)1)))
                      (i:num))
                      ((\(i:num).
                            (real_mul:real->real->real)
                            ((schnirelmann:(num->bool)->real)
                            (t:num->bool))
                            ((real_of_num:num->real)((a:num->num)
                                                     ((i:num) + 1) -
                                                     (a:num->num)
                                                     (i:num) -
                                                     1)))
                      (i:num)) [116] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_OF_NUM_SUB;
  LT_IMP_LE;
  ARITH_RULE (parse_term "a < b ==> 1 <= b - a");
  REAL_LE_REFL])),4,3,7,13,19,18,17,16,15,33,74,111,110,115;
                    qed
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (ALL_TAC)),4,3,7,13,19,18,17,16,15,33,74,111,110,115,116;
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""] 2 (SUBGOAL_THEN (parse_term "a(i):num < a(i + 1)") ASSUME_TAC)),4,3,7,13,19,18,17,16,15,33,74,111,110,113,114;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (STRIP_TAC)),4,3,7,13,19,18,17,16,15,33,74,109;
                (real_le:real->real->bool)
                ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((schnirelmann:(num->bool)->real) (t:num->bool))
                     ((real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)((a:num->num)
                                               ((i:num) + 1)))
                      ((real_of_num:num->real)((a:num->num) (i:num))))
                     ((real_of_num:num->real)1))))
                ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((schnirelmann:(num->bool)->real) (t:num->bool))
                     ((real_of_num:num->real)((a:num->num)
                                              ((i:num) + 1) -
                                              (a:num->num) (i:num) -
                                              1)))) [117]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (MATCH_MP_TAC SUM_LE_NUMSEG),4,3,7,13,19,18,17,16,15,33,74,108;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                      ((real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)((a:num->num)
                                                ((i:num) + 1)))
                       ((real_of_num:num->real)((a:num->num) (i:num))))
                      ((real_of_num:num->real)1))))
                ((real_of_num:num->real)(A:num)))
                ((real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                      ((real_of_num:num->real)((a:num->num)
                                               ((i:num) + 1) -
                                               (a:num->num) (i:num) -
                                               1))))
                ((real_of_num:num->real)(A:num))) [118]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [REAL_LE_RADD]),4,3,7,13,19,18,17,16,15,33,74,117;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool)))
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool))))
                ((real_of_num:num->real)(n:num)))
                ((real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                      ((real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)((a:num->num)
                                                ((i:num) + 1)))
                       ((real_of_num:num->real)((a:num->num) (i:num))))
                      ((real_of_num:num->real)1))))
                ((real_of_num:num->real)(A:num))) /\
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                      ((real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)((a:num->num)
                                                ((i:num) + 1)))
                       ((real_of_num:num->real)((a:num->num) (i:num))))
                      ((real_of_num:num->real)1))))
                ((real_of_num:num->real)(A:num)))
                ((real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                      ((real_of_num:num->real)((a:num->num)
                                               ((i:num) + 1) -
                                               (a:num->num) (i:num) -
                                               1))))
                ((real_of_num:num->real)(A:num))) [119]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 2 (CONJ_TAC),4,3,7,13,19,18,17,16,15,33,74,107,118;
                ?(y:real).
                    (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_add:real->real->real)
                       ((schnirelmann:(num->bool)->real) (s:num->bool))
                      ((schnirelmann:(num->bool)->real) (t:num->bool)))
                     ((real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (s:num->bool))
                     ((schnirelmann:(num->bool)->real) (t:num->bool))))
                    ((real_of_num:num->real)(n:num)))
                    (y:real) /\
                    (real_le:real->real->bool) (y:real)
                    ((real_add:real->real->real)
                     ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                     (\(i:num).
                          (real_mul:real->real->real)
                          ((schnirelmann:(num->bool)->real)
                          (t:num->bool))
                          ((real_of_num:num->real)((a:num->num)
                                                   ((i:num) + 1) -
                                                   (a:num->num) (i:num) -
                                                   1))))
                    ((real_of_num:num->real)(A:num))) [120]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (EXISTS_TAC
  (parse_term
     "sum(0..A) (\\i. schnirelmann t * (&(a(i + 1)) - &(a i) - &1)) + &A")),4,3,7,13,19,18,17,16,15,33,74,119;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool)))
                 ((real_mul:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool))))
                ((real_of_num:num->real)(n:num)))
                ((real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                      ((real_of_num:num->real)((a:num->num)
                                               ((i:num) + 1) -
                                               (a:num->num) (i:num) -
                                               1))))
                ((real_of_num:num->real)(A:num))) [121]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,3,7,13,19,18,17,16,15,33,74,120;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_add:real->real->real)
                    ((schnirelmann:(num->bool)->real) (s:num->bool))
                   ((schnirelmann:(num->bool)->real) (t:num->bool)))
                  ((real_mul:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool))))
                 ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)1))
                ((real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                      ((real_of_num:num->real)((a:num->num)
                                               ((i:num) + 1) -
                                               (a:num->num) (i:num) -
                                               1))))
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(A:num))
                ((real_of_num:num->real)1))) [122]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [REAL_ADD_ASSOC; REAL_LE_RADD]),4,3,7,13,19,18,17,16,15,33,74,121;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_add:real->real->real)
                    ((schnirelmann:(num->bool)->real) (s:num->bool))
                   ((schnirelmann:(num->bool)->real) (t:num->bool)))
                  ((real_mul:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool))))
                 ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)1))
                ((real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                      ((real_of_num:num->real)((a:num->num)
                                               ((i:num) + 1) -
                                               (a:num->num) (i:num) -
                                               1))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(((A:num) + 1) - 0))
                ((real_of_num:num->real)1))) [123]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [SUB_0; GSYM REAL_OF_NUM_ADD; REAL_MUL_RID]),4,3,7,13,19,18,17,16,15,33,74,122;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_add:real->real->real)
                    ((schnirelmann:(num->bool)->real) (s:num->bool))
                   ((schnirelmann:(num->bool)->real) (t:num->bool)))
                  ((real_mul:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool))))
                 ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)1))
                ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                (\(i:num).
                     (real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                     ((real_of_num:num->real)((a:num->num)
                                              ((i:num) + 1) -
                                              (a:num->num) (i:num) -
                                              1)))
                     ((real_of_num:num->real)1))) [124]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [SUM_ADD_NUMSEG; SUM_CONST_NUMSEG]),4,3,7,13,19,18,17,16,15,33,74,123;
                !(i:num).
                    0 <= (i:num) /\ (i:num) <= (A:num)
                    ==> (real_le:real->real->bool)
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real)
                          ((schnirelmann:(num->bool)->real)
                          (t:num->bool))
                         ((real_of_num:num->real)((a:num->num)
                                                  ((i:num) + 1) -
                                                  (a:num->num) (i:num) -
                                                  1)))
                        ((real_of_num:num->real)1))
                        ((real_add:real->real->real)
                         ((real_of_num:num->real)((CARD:(num->bool)->num)
                                                 ((t:num->bool) INTER
                                                  (1..
                                                   (a:num->num)
                                                   ((i:num) + 1) -
                                                   (a:num->num) (i:num) -
                                                   1))))
                        ((real_of_num:num->real)1)) [125]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] (SIMP_TAC [GSYM count; SCHNIRELMANN_UBOUND_MUL; REAL_LE_RADD]),4,3,7,13,19,18,17,16,15,33,74;
                !(i:num).
                    0 <= (i:num) /\ (i:num) <= (A:num)
                    ==> (real_le:real->real->bool)
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real)
                          ((schnirelmann:(num->bool)->real)
                          (t:num->bool))
                         ((real_of_num:num->real)((a:num->num)
                                                  ((i:num) + 1) -
                                                  (a:num->num) (i:num) -
                                                  1)))
                        ((real_of_num:num->real)1))
                        ((real_of_num:num->real)((CARD:(num->bool)->num)
                                                ((t:num->bool) INTER
                                                 (0..
                                                  (a:num->num)
                                                  ((i:num) + 1) -
                                                  (a:num->num) (i:num) -
                                                  1)))) [126]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (ASM_SIMP_TAC [CARD_INTER_0_1; SUMSET_0; GSYM REAL_OF_NUM_SUC]),4,3,7,13,19,18,17,16,15,33,74,125;
                !(i:num).
                    0 <= (i:num) /\ (i:num) <= (A:num)
                    ==> (real_le:real->real->bool)
                        ((\(i:num).
                              (real_add:real->real->real)
                              ((real_mul:real->real->real)
                               ((schnirelmann:(num->bool)->real)
                               (t:num->bool))
                              ((real_of_num:num->real)
                              ((a:num->num) ((i:num) + 1) -
                               (a:num->num) (i:num) -
                               1)))
                              ((real_of_num:num->real)1))
                        (i:num))
                        ((\(x:num).
                              (real_of_num:num->real)(
                                                     (CARD:(num->bool)->num)
                                                     ((t:num->bool) INTER
                                                     (0..
                                                     (a:num->num)
                                                     ((x:num) + 1) -
                                                     (a:num->num)
                                                     (x:num) -
                                                     1))))
                        (i:num)) [127]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [])),4,3,7,13,19,18,17,16,15,33,74,126;
                (real_le:real->real->bool)
                ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                (\(i:num).
                     (real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                     ((real_of_num:num->real)((a:num->num)
                                              ((i:num) + 1) -
                                              (a:num->num) (i:num) -
                                              1)))
                     ((real_of_num:num->real)1)))
                ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                (\(x:num).
                     (real_of_num:num->real)((CARD:(num->bool)->num)
                                            ((t:num->bool) INTER
                                             (0..
                                              (a:num->num)
                                              ((x:num) + 1) -
                                              (a:num->num) (x:num) -
                                              1))))) [128]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (MATCH_MP_TAC SUM_LE_NUMSEG),4,3,7,13,19,18,17,16,15,33,74,127;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_add:real->real->real)
                    ((schnirelmann:(num->bool)->real) (s:num->bool))
                   ((schnirelmann:(num->bool)->real) (t:num->bool)))
                  ((real_mul:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool))))
                 ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)1))
                ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                (\(i:num).
                     (real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                     ((real_of_num:num->real)((a:num->num)
                                              ((i:num) + 1) -
                                              (a:num->num) (i:num) -
                                              1)))
                     ((real_of_num:num->real)1))) /\
                (real_le:real->real->bool)
                ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                (\(i:num).
                     (real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((schnirelmann:(num->bool)->real) (t:num->bool))
                     ((real_of_num:num->real)((a:num->num)
                                              ((i:num) + 1) -
                                              (a:num->num) (i:num) -
                                              1)))
                     ((real_of_num:num->real)1)))
                ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                (\(x:num).
                     (real_of_num:num->real)((CARD:(num->bool)->num)
                                            ((t:num->bool) INTER
                                             (0..
                                              (a:num->num)
                                              ((x:num) + 1) -
                                              (a:num->num) (x:num) -
                                              1))))) [129]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 2 (CONJ_TAC),4,3,7,13,19,18,17,16,15,33,74,124,128;
                ?(y:real).
                    (real_le:real->real->bool)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_add:real->real->real)
                        ((schnirelmann:(num->bool)->real)
                        (s:num->bool))
                       ((schnirelmann:(num->bool)->real) (t:num->bool)))
                      ((real_mul:real->real->real)
                       ((schnirelmann:(num->bool)->real) (s:num->bool))
                      ((schnirelmann:(num->bool)->real) (t:num->bool))))
                     ((real_of_num:num->real)(n:num)))
                    ((real_of_num:num->real)1))
                    (y:real) /\
                    (real_le:real->real->bool) (y:real)
                    ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                    (\(x:num).
                         (real_of_num:num->real)((CARD:(num->bool)->num)
                                                ((t:num->bool) INTER
                                                 (0..
                                                  (a:num->num)
                                                  ((x:num) + 1) -
                                                  (a:num->num) (x:num) -
                                                  1))))) [130]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (EXISTS_TAC
  (parse_term "sum(0..A) (\\i. schnirelmann t * &(a(i + 1) - a(i) - 1) + &1)")),4,3,7,13,19,18,17,16,15,33,74,129;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_add:real->real->real)
                    ((schnirelmann:(num->bool)->real) (s:num->bool))
                   ((schnirelmann:(num->bool)->real) (t:num->bool)))
                  ((real_mul:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool))))
                 ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)1))
                ((sum:(num->bool)->(num->real)->real) (0..(A:num))
                (\(x:num).
                     (real_of_num:num->real)((CARD:(num->bool)->num)
                                            ((t:num->bool) INTER
                                             (0..
                                              (a:num->num)
                                              ((x:num) + 1) -
                                              (a:num->num) (x:num) -
                                              1))))) [131]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,3,7,13,19,18,17,16,15,33,74,130;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_add:real->real->real)
                    ((schnirelmann:(num->bool)->real) (s:num->bool))
                   ((schnirelmann:(num->bool)->real) (t:num->bool)))
                  ((real_mul:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool))))
                 ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)1))
                ((real_of_num:num->real)((nsum:(num->bool)->(num->num)->num)
                                         (0..(A:num))
                                        (\(x:num).
                                             (CARD:(num->bool)->num)
                                             ((t:num->bool) INTER
                                              (0..
                                               (a:num->num)
                                               ((x:num) + 1) -
                                               (a:num->num) (x:num) -
                                               1))))) [132]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (SIMP_TAC [REAL_OF_NUM_SUM; FINITE_INTER; FINITE_NUMSEG]),4,3,7,13,19,18,17,16,15,33,74,131;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_add:real->real->real)
                    ((schnirelmann:(num->bool)->real) (s:num->bool))
                   ((schnirelmann:(num->bool)->real) (t:num->bool)))
                  ((real_mul:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool))))
                 ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)1))
                ((real_of_num:num->real)((nsum:(num->bool)->(num->num)->num)
                                         (0..(A:num))
                                        (\(x:num).
                                             (CARD:(num->bool)->num)
                                             ((IMAGE:(num->num)->(num->bool)->num->bool)
                                              (\(b:num).
                                                   (a:num->num) (x:num) +
                                                   (b:num))
                                             ((t:num->bool) INTER
                                              (0..
                                               (a:num->num)
                                               ((x:num) + 1) -
                                               (a:num->num) (x:num) -
                                               1)))))) [133]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (SIMP_TAC [EQ_ADD_LCANCEL; CARD_IMAGE_INJ; FINITE_INTER; FINITE_NUMSEG]),4,3,7,13,19,18,17,16,15,33,74,132;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_add:real->real->real)
                    ((schnirelmann:(num->bool)->real) (s:num->bool))
                   ((schnirelmann:(num->bool)->real) (t:num->bool)))
                  ((real_mul:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool))))
                 ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)1))
                ((real_of_num:num->real)((nsum:(num->bool)->(num->num)->num)
                                         (0..(A:num))
                                        ((CARD:(num->bool)->num) o
                                         (\(i:num).
                                              (IMAGE:(num->num)->(num->bool)->num->bool)
                                              (\(b:num).
                                                   (a:num->num) (i:num) +
                                                   (b:num))
                                              ((t:num->bool) INTER
                                               (0..
                                                (a:num->num)
                                                ((i:num) + 1) -
                                                (a:num->num) (i:num) -
                                                1)))))) [134]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [o_DEF]),4,3,7,13,19,18,17,16,15,33,74,133;
                (nsum:((num->bool)->bool)->((num->bool)->num)->num)
                ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                 (\(i:num).
                      (IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). (a:num->num) (i:num) + (b:num))
                      ((t:num->bool) INTER
                       (0..
                        (a:num->num) ((i:num) + 1) -
                        (a:num->num) (i:num) -
                        1)))
                (0..(A:num)))
                (CARD:(num->bool)->num) =
                (nsum:(num->bool)->(num->num)->num) (0..(A:num))
                ((CARD:(num->bool)->num) o
                 (\(i:num).
                      (IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). (a:num->num) (i:num) + (b:num))
                      ((t:num->bool) INTER
                       (0..
                        (a:num->num) ((i:num) + 1) -
                        (a:num->num) (i:num) -
                        1))))
                ==> (real_le:real->real->bool)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_add:real->real->real)
                        ((schnirelmann:(num->bool)->real)
                        (s:num->bool))
                       ((schnirelmann:(num->bool)->real) (t:num->bool)))
                      ((real_mul:real->real->real)
                       ((schnirelmann:(num->bool)->real) (s:num->bool))
                      ((schnirelmann:(num->bool)->real) (t:num->bool))))
                     ((real_of_num:num->real)(n:num)))
                    ((real_of_num:num->real)1))
                    ((real_of_num:num->real)((nsum:((num->bool)->bool)->((num->bool)->num)->num)
                                             ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                              (\(i:num).
                                                   (IMAGE:(num->num)->(num->bool)->num->bool)
                                                   (\(b:num).
                                                     (a:num->num)
                                                     (i:num) +
                                                     (b:num))
                                                   ((t:num->bool) INTER
                                                    (0..
                                                     (a:num->num)
                                                     ((i:num) + 1) -
                                                     (a:num->num)
                                                     (i:num) -
                                                     1)))
                                             (0..(A:num)))
                                            (CARD:(num->bool)->num))) [135]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (DISCH_THEN SUBST1_TAC),4,3,7,13,19,18,17,16,15,33,74,134;
                ((FINITE:(num->bool)->bool) (0..(A:num)) /\
                 (!(x:num) (y:num).
                      (x:num) IN 0..(A:num) /\
                      (y:num) IN 0..(A:num) /\
                      ~((x:num) = (y:num)) /\
                      (IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). (a:num->num) (x:num) + (b:num))
                      ((t:num->bool) INTER
                       (0..
                        (a:num->num) ((x:num) + 1) -
                        (a:num->num) (x:num) -
                        1)) =
                      (IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). (a:num->num) (y:num) + (b:num))
                      ((t:num->bool) INTER
                       (0..
                        (a:num->num) ((y:num) + 1) -
                        (a:num->num) (y:num) -
                        1))
                      ==> (CARD:(num->bool)->num)
                          ((IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). (a:num->num) (x:num) + (b:num))
                          ((t:num->bool) INTER
                           (0..
                            (a:num->num) ((x:num) + 1) -
                            (a:num->num) (x:num) -
                            1))) =
                          0)
                 ==> (nsum:((num->bool)->bool)->((num->bool)->num)->num)
                     ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                      (\(i:num).
                           (IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). (a:num->num) (i:num) + (b:num))
                           ((t:num->bool) INTER
                            (0..
                             (a:num->num) ((i:num) + 1) -
                             (a:num->num) (i:num) -
                             1)))
                     (0..(A:num)))
                     (CARD:(num->bool)->num) =
                     (nsum:(num->bool)->(num->num)->num) (0..(A:num))
                     ((CARD:(num->bool)->num) o
                      (\(i:num).
                           (IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). (a:num->num) (i:num) + (b:num))
                           ((t:num->bool) INTER
                            (0..
                             (a:num->num) ((i:num) + 1) -
                             (a:num->num) (i:num) -
                             1)))))
                ==> (real_le:real->real->bool)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_add:real->real->real)
                        ((schnirelmann:(num->bool)->real)
                        (s:num->bool))
                       ((schnirelmann:(num->bool)->real) (t:num->bool)))
                      ((real_mul:real->real->real)
                       ((schnirelmann:(num->bool)->real) (s:num->bool))
                      ((schnirelmann:(num->bool)->real) (t:num->bool))))
                     ((real_of_num:num->real)(n:num)))
                    ((real_of_num:num->real)1))
                    ((real_of_num:num->real)((nsum:((num->bool)->bool)->((num->bool)->num)->num)
                                             ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                              (\(i:num).
                                                   (IMAGE:(num->num)->(num->bool)->num->bool)
                                                   (\(b:num).
                                                     (a:num->num)
                                                     (i:num) +
                                                     (b:num))
                                                   ((t:num->bool) INTER
                                                    (0..
                                                     (a:num->num)
                                                     ((i:num) + 1) -
                                                     (a:num->num)
                                                     (i:num) -
                                                     1)))
                                             (0..(A:num)))
                                            (CARD:(num->bool)->num))) [136]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 2 (ANTS_TAC),4,3,7,13,19,18,17,16,15,33,74,96,135;
                ((FINITE:(num->bool)->bool) (0..(A:num)) /\
                 (!(x:num) (y:num).
                      (x:num) IN 0..(A:num) /\
                      (y:num) IN 0..(A:num) /\
                      ~((x:num) = (y:num)) /\
                      (\(i:num).
                           (IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). (a:num->num) (i:num) + (b:num))
                           ((t:num->bool) INTER
                            (0..
                             (a:num->num) ((i:num) + 1) -
                             (a:num->num) (i:num) -
                             1)))
                      (x:num) =
                      (\(i:num).
                           (IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). (a:num->num) (i:num) + (b:num))
                           ((t:num->bool) INTER
                            (0..
                             (a:num->num) ((i:num) + 1) -
                             (a:num->num) (i:num) -
                             1)))
                      (y:num)
                      ==> (CARD:(num->bool)->num)
                          ((\(i:num).
                                (IMAGE:(num->num)->(num->bool)->num->bool)
                                (\(b:num).
                                     (a:num->num) (i:num) + (b:num))
                                ((t:num->bool) INTER
                                 (0..
                                  (a:num->num) ((i:num) + 1) -
                                  (a:num->num) (i:num) -
                                  1)))
                          (x:num)) =
                          0)
                 ==> (nsum:((num->bool)->bool)->((num->bool)->num)->num)
                     ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                      (\(i:num).
                           (IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). (a:num->num) (i:num) + (b:num))
                           ((t:num->bool) INTER
                            (0..
                             (a:num->num) ((i:num) + 1) -
                             (a:num->num) (i:num) -
                             1)))
                     (0..(A:num)))
                     (CARD:(num->bool)->num) =
                     (nsum:(num->bool)->(num->num)->num) (0..(A:num))
                     ((CARD:(num->bool)->num) o
                      (\(i:num).
                           (IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). (a:num->num) (i:num) + (b:num))
                           ((t:num->bool) INTER
                            (0..
                             (a:num->num) ((i:num) + 1) -
                             (a:num->num) (i:num) -
                             1)))))
                ==> (real_le:real->real->bool)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_add:real->real->real)
                        ((schnirelmann:(num->bool)->real)
                        (s:num->bool))
                       ((schnirelmann:(num->bool)->real) (t:num->bool)))
                      ((real_mul:real->real->real)
                       ((schnirelmann:(num->bool)->real) (s:num->bool))
                      ((schnirelmann:(num->bool)->real) (t:num->bool))))
                     ((real_of_num:num->real)(n:num)))
                    ((real_of_num:num->real)1))
                    ((real_of_num:num->real)((nsum:((num->bool)->bool)->((num->bool)->num)->num)
                                             ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                              (\(i:num).
                                                   (IMAGE:(num->num)->(num->bool)->num->bool)
                                                   (\(b:num).
                                                     (a:num->num)
                                                     (i:num) +
                                                     (b:num))
                                                   ((t:num->bool) INTER
                                                    (0..
                                                     (a:num->num)
                                                     ((i:num) + 1) -
                                                     (a:num->num)
                                                     (i:num) -
                                                     1)))
                                             (0..(A:num)))
                                            (CARD:(num->bool)->num))) [137]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [])),4,3,7,13,19,18,17,16,15,33,74,136;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_add:real->real->real)
                    ((schnirelmann:(num->bool)->real) (s:num->bool))
                   ((schnirelmann:(num->bool)->real) (t:num->bool)))
                  ((real_mul:real->real->real)
                   ((schnirelmann:(num->bool)->real) (s:num->bool))
                  ((schnirelmann:(num->bool)->real) (t:num->bool))))
                 ((real_of_num:num->real)(n:num)))
                ((real_of_num:num->real)1))
                ((real_of_num:num->real)((nsum:((num->bool)->bool)->((num->bool)->num)->num)
                                         ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                          (\(i:num).
                                               (IMAGE:(num->num)->(num->bool)->num->bool)
                                               (\(b:num).
                                                    (a:num->num)
                                                    (i:num) +
                                                    (b:num))
                                               ((t:num->bool) INTER
                                                (0..
                                                 (a:num->num)
                                                 ((i:num) + 1) -
                                                 (a:num->num) (i:num) -
                                                 1)))
                                         (0..(A:num)))
                                        (CARD:(num->bool)->num))) [138] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (W
  ((o)
     ((o)
        ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) NSUM_IMAGE_NONZERO)) rand)
        rand) snd)),4,3,7,13,19,18,17,16,15,33,74,137;
                (CARD:(num->bool)->num)
                ((UNIONS:((num->bool)->bool)->num->bool)
                ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                 (\(i:num).
                      (IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). (a:num->num) (i:num) + (b:num))
                      ((t:num->bool) INTER
                       (0..
                        (a:num->num) ((i:num) + 1) -
                        (a:num->num) (i:num) -
                        1)))
                (0..(A:num)))) =
                (nsum:((num->bool)->bool)->((num->bool)->num)->num)
                ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                 (\(i:num).
                      (IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). (a:num->num) (i:num) + (b:num))
                      ((t:num->bool) INTER
                       (0..
                        (a:num->num) ((i:num) + 1) -
                        (a:num->num) (i:num) -
                        1)))
                (0..(A:num)))
                (CARD:(num->bool)->num)
                ==> (real_le:real->real->bool)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_add:real->real->real)
                        ((schnirelmann:(num->bool)->real)
                        (s:num->bool))
                       ((schnirelmann:(num->bool)->real) (t:num->bool)))
                      ((real_mul:real->real->real)
                       ((schnirelmann:(num->bool)->real) (s:num->bool))
                      ((schnirelmann:(num->bool)->real) (t:num->bool))))
                     ((real_of_num:num->real)(n:num)))
                    ((real_of_num:num->real)1))
                    ((real_of_num:num->real)((CARD:(num->bool)->num)
                                            ((UNIONS:((num->bool)->bool)->num->bool)
                                            ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                             (\(i:num).
                                                  (IMAGE:(num->num)->(num->bool)->num->bool)
                                                  (\(b:num).
                                                     (a:num->num)
                                                     (i:num) +
                                                     (b:num))
                                                  ((t:num->bool) INTER
                                                   (0..
                                                    (a:num->num)
                                                    ((i:num) + 1) -
                                                    (a:num->num)
                                                    (i:num) -
                                                    1)))
                                            (0..(A:num)))))) [139]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (DISCH_THEN SUBST1_TAC),4,3,7,13,19,18,17,16,15,33,74,138;
                ((!(x:num).
                      (x:num) IN 0..(A:num)
                      ==> (!(x':num).
                               (x':num) IN 0..(A:num)
                               ==> ~((IMAGE:(num->num)->(num->bool)->num->bool)
                                     (\(b:num).
                                          (a:num->num) (x:num) +
                                          (b:num))
                                     ((t:num->bool) INTER
                                      (0..
                                       (a:num->num) ((x:num) + 1) -
                                       (a:num->num) (x:num) -
                                       1)) =
                                     (IMAGE:(num->num)->(num->bool)->num->bool)
                                     (\(b:num).
                                          (a:num->num) (x':num) +
                                          (b:num))
                                     ((t:num->bool) INTER
                                      (0..
                                       (a:num->num) ((x':num) + 1) -
                                       (a:num->num) (x':num) -
                                       1)))
                               ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                                   (\(b:num).
                                        (a:num->num) (x:num) + (b:num))
                                   ((t:num->bool) INTER
                                    (0..
                                     (a:num->num) ((x:num) + 1) -
                                     (a:num->num) (x:num) -
                                     1)) INTER
                                   (IMAGE:(num->num)->(num->bool)->num->bool)
                                   (\(b:num).
                                        (a:num->num) (x':num) + (b:num))
                                   ((t:num->bool) INTER
                                    (0..
                                     (a:num->num) ((x':num) + 1) -
                                     (a:num->num) (x':num) -
                                     1)) =
                                   {}))
                 ==> (CARD:(num->bool)->num)
                     ((UNIONS:((num->bool)->bool)->num->bool)
                     ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                      (\(i:num).
                           (IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). (a:num->num) (i:num) + (b:num))
                           ((t:num->bool) INTER
                            (0..
                             (a:num->num) ((i:num) + 1) -
                             (a:num->num) (i:num) -
                             1)))
                     (0..(A:num)))) =
                     (nsum:((num->bool)->bool)->((num->bool)->num)->num)
                     ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                      (\(i:num).
                           (IMAGE:(num->num)->(num->bool)->num->bool)
                           (\(b:num). (a:num->num) (i:num) + (b:num))
                           ((t:num->bool) INTER
                            (0..
                             (a:num->num) ((i:num) + 1) -
                             (a:num->num) (i:num) -
                             1)))
                     (0..(A:num)))
                     (CARD:(num->bool)->num))
                ==> (real_le:real->real->bool)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_add:real->real->real)
                        ((schnirelmann:(num->bool)->real)
                        (s:num->bool))
                       ((schnirelmann:(num->bool)->real) (t:num->bool)))
                      ((real_mul:real->real->real)
                       ((schnirelmann:(num->bool)->real) (s:num->bool))
                      ((schnirelmann:(num->bool)->real) (t:num->bool))))
                     ((real_of_num:num->real)(n:num)))
                    ((real_of_num:num->real)1))
                    ((real_of_num:num->real)((CARD:(num->bool)->num)
                                            ((UNIONS:((num->bool)->bool)->num->bool)
                                            ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                             (\(i:num).
                                                  (IMAGE:(num->num)->(num->bool)->num->bool)
                                                  (\(b:num).
                                                     (a:num->num)
                                                     (i:num) +
                                                     (b:num))
                                                  ((t:num->bool) INTER
                                                   (0..
                                                    (a:num->num)
                                                    ((i:num) + 1) -
                                                    (a:num->num)
                                                    (i:num) -
                                                    1)))
                                            (0..(A:num)))))) [140]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 2 (ANTS_TAC),4,3,7,13,19,18,17,16,15,33,74,86,139;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (ALL_TAC),4,3,7,13,19,18,17,16,15,33,74,140;
              ((!(x:num).
                    (x:num) IN 0..(A:num)
                    ==> (!(x':num).
                             (x':num) IN 0..(A:num)
                             ==> ~((IMAGE:(num->num)->(num->bool)->num->bool)
                                   (\(b:num).
                                        (a:num->num) (x:num) + (b:num))
                                   ((t:num->bool) INTER
                                    (0..
                                     (a:num->num) ((x:num) + 1) -
                                     (a:num->num) (x:num) -
                                     1)) =
                                   (IMAGE:(num->num)->(num->bool)->num->bool)
                                   (\(b:num).
                                        (a:num->num) (x':num) + (b:num))
                                   ((t:num->bool) INTER
                                    (0..
                                     (a:num->num) ((x':num) + 1) -
                                     (a:num->num) (x':num) -
                                     1)))
                             ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                                 (\(b:num).
                                      (a:num->num) (x:num) + (b:num))
                                 ((t:num->bool) INTER
                                  (0..
                                   (a:num->num) ((x:num) + 1) -
                                   (a:num->num) (x:num) -
                                   1)) INTER
                                 (IMAGE:(num->num)->(num->bool)->num->bool)
                                 (\(b:num).
                                      (a:num->num) (x':num) + (b:num))
                                 ((t:num->bool) INTER
                                  (0..
                                   (a:num->num) ((x':num) + 1) -
                                   (a:num->num) (x':num) -
                                   1)) =
                                 {}))
               ==> (CARD:(num->bool)->num)
                   ((UNIONS:((num->bool)->bool)->num->bool)
                   ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                    (\(i:num).
                         (IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (i:num) + (b:num))
                         ((t:num->bool) INTER
                          (0..
                           (a:num->num) ((i:num) + 1) -
                           (a:num->num) (i:num) -
                           1)))
                   (0..(A:num)))) =
                   (nsum:((num->bool)->bool)->((num->bool)->num)->num)
                   ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                    (\(i:num).
                         (IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (i:num) + (b:num))
                         ((t:num->bool) INTER
                          (0..
                           (a:num->num) ((i:num) + 1) -
                           (a:num->num) (i:num) -
                           1)))
                   (0..(A:num)))
                   (CARD:(num->bool)->num))
              ==> (real_le:real->real->bool)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_add:real->real->real)
                      ((schnirelmann:(num->bool)->real) (s:num->bool))
                     ((schnirelmann:(num->bool)->real) (t:num->bool)))
                    ((real_mul:real->real->real)
                     ((schnirelmann:(num->bool)->real) (s:num->bool))
                    ((schnirelmann:(num->bool)->real) (t:num->bool))))
                   ((real_of_num:num->real)(n:num)))
                  ((real_of_num:num->real)1))
                  ((real_of_num:num->real)((CARD:(num->bool)->num)
                                          ((UNIONS:((num->bool)->bool)->num->bool)
                                          ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                           (\(i:num).
                                                (IMAGE:(num->num)->(num->bool)->num->bool)
                                                (\(b:num).
                                                   (a:num->num) (i:num) +
                                                   (b:num))
                                                ((t:num->bool) INTER
                                                 (0..
                                                  (a:num->num)
                                                  ((i:num) + 1) -
                                                  (a:num->num) (i:num) -
                                                  1)))
                                          (0..(A:num)))))) [141] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!i j. i IN 0..A /\\ j IN 0..A /\\ ~(i = j)\n               ==> IMAGE (\\b. a i + b) (t INTER (0..a (i + 1) - a i - 1)) INTER\n                   IMAGE (\\b. a j + b) (t INTER (0..a (j + 1) - a j - 1)) = {}")
  (LABEL_TAC "*")),4,3,7,13,19,18,17,16,15,33,34,73;
              ((FINITE:((num->bool)->bool)->bool)
               ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                (\(i:num).
                     (IMAGE:(num->num)->(num->bool)->num->bool)
                     (\(b:num). (a:num->num) (i:num) + (b:num))
                     ((t:num->bool) INTER
                      (0..
                       (a:num->num) ((i:num) + 1) -
                       (a:num->num) (i:num) -
                       1)))
               (0..(A:num)))
               ==> (!(x:num).
                        (x:num) IN 0..(A:num)
                        ==> (FINITE:(num->bool)->bool)
                            ((IMAGE:(num->num)->(num->bool)->num->bool)
                             (\(b:num). (a:num->num) (x:num) + (b:num))
                            ((t:num->bool) INTER
                             (0..
                              (a:num->num) ((x:num) + 1) -
                              (a:num->num) (x:num) -
                              1))))
               ==> (!(x:num).
                        (x:num) IN 0..(A:num)
                        ==> (!(x':num).
                                 (x':num) IN 0..(A:num)
                                 ==> ~((IMAGE:(num->num)->(num->bool)->num->bool)
                                       (\(b:num).
                                            (a:num->num) (x:num) +
                                            (b:num))
                                       ((t:num->bool) INTER
                                        (0..
                                         (a:num->num) ((x:num) + 1) -
                                         (a:num->num) (x:num) -
                                         1)) =
                                       (IMAGE:(num->num)->(num->bool)->num->bool)
                                       (\(b:num).
                                            (a:num->num) (x':num) +
                                            (b:num))
                                       ((t:num->bool) INTER
                                        (0..
                                         (a:num->num) ((x':num) + 1) -
                                         (a:num->num) (x':num) -
                                         1)))
                                 ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                                     (\(b:num).
                                          (a:num->num) (x:num) +
                                          (b:num))
                                     ((t:num->bool) INTER
                                      (0..
                                       (a:num->num) ((x:num) + 1) -
                                       (a:num->num) (x:num) -
                                       1)) INTER
                                     (IMAGE:(num->num)->(num->bool)->num->bool)
                                     (\(b:num).
                                          (a:num->num) (x':num) +
                                          (b:num))
                                     ((t:num->bool) INTER
                                      (0..
                                       (a:num->num) ((x':num) + 1) -
                                       (a:num->num) (x':num) -
                                       1)) =
                                     {}))
               ==> (CARD:(num->bool)->num)
                   ((UNIONS:((num->bool)->bool)->num->bool)
                   ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                    (\(i:num).
                         (IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (i:num) + (b:num))
                         ((t:num->bool) INTER
                          (0..
                           (a:num->num) ((i:num) + 1) -
                           (a:num->num) (i:num) -
                           1)))
                   (0..(A:num)))) =
                   (nsum:((num->bool)->bool)->((num->bool)->num)->num)
                   ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                    (\(i:num).
                         (IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (i:num) + (b:num))
                         ((t:num->bool) INTER
                          (0..
                           (a:num->num) ((i:num) + 1) -
                           (a:num->num) (i:num) -
                           1)))
                   (0..(A:num)))
                   (CARD:(num->bool)->num))
              ==> (real_le:real->real->bool)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_add:real->real->real)
                      ((schnirelmann:(num->bool)->real) (s:num->bool))
                     ((schnirelmann:(num->bool)->real) (t:num->bool)))
                    ((real_mul:real->real->real)
                     ((schnirelmann:(num->bool)->real) (s:num->bool))
                    ((schnirelmann:(num->bool)->real) (t:num->bool))))
                   ((real_of_num:num->real)(n:num)))
                  ((real_of_num:num->real)1))
                  ((real_of_num:num->real)((CARD:(num->bool)->num)
                                          ((UNIONS:((num->bool)->bool)->num->bool)
                                          ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                           (\(i:num).
                                                (IMAGE:(num->num)->(num->bool)->num->bool)
                                                (\(b:num).
                                                   (a:num->num) (i:num) +
                                                   (b:num))
                                                ((t:num->bool) INTER
                                                 (0..
                                                  (a:num->num)
                                                  ((i:num) + 1) -
                                                  (a:num->num) (i:num) -
                                                  1)))
                                          (0..(A:num)))))) [142]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [FINITE_IMAGE; FINITE_NUMSEG; FINITE_INTER]),4,3,7,13,19,18,17,16,15,33,141;
              ((FINITE:((num->bool)->bool)->bool)
               ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                (\(i:num).
                     (IMAGE:(num->num)->(num->bool)->num->bool)
                     (\(b:num). (a:num->num) (i:num) + (b:num))
                     ((t:num->bool) INTER
                      (0..
                       (a:num->num) ((i:num) + 1) -
                       (a:num->num) (i:num) -
                       1)))
               (0..(A:num))) /\
               (!(t':num->bool).
                    (t':num->bool) IN
                    (IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                    (\(i:num).
                         (IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (i:num) + (b:num))
                         ((t:num->bool) INTER
                          (0..
                           (a:num->num) ((i:num) + 1) -
                           (a:num->num) (i:num) -
                           1)))
                    (0..(A:num))
                    ==> (FINITE:(num->bool)->bool) (t':num->bool)) /\
               (!(t':num->bool) (u:num->bool).
                    (t':num->bool) IN
                    (IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                    (\(i:num).
                         (IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (i:num) + (b:num))
                         ((t:num->bool) INTER
                          (0..
                           (a:num->num) ((i:num) + 1) -
                           (a:num->num) (i:num) -
                           1)))
                    (0..(A:num)) /\
                    (u:num->bool) IN
                    (IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                    (\(i:num).
                         (IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (i:num) + (b:num))
                         ((t:num->bool) INTER
                          (0..
                           (a:num->num) ((i:num) + 1) -
                           (a:num->num) (i:num) -
                           1)))
                    (0..(A:num)) /\
                    ~((t':num->bool) = (u:num->bool))
                    ==> (t':num->bool) INTER (u:num->bool) = {})
               ==> (CARD:(num->bool)->num)
                   ((UNIONS:((num->bool)->bool)->num->bool)
                   ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                    (\(i:num).
                         (IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (i:num) + (b:num))
                         ((t:num->bool) INTER
                          (0..
                           (a:num->num) ((i:num) + 1) -
                           (a:num->num) (i:num) -
                           1)))
                   (0..(A:num)))) =
                   (nsum:((num->bool)->bool)->((num->bool)->num)->num)
                   ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                    (\(i:num).
                         (IMAGE:(num->num)->(num->bool)->num->bool)
                         (\(b:num). (a:num->num) (i:num) + (b:num))
                         ((t:num->bool) INTER
                          (0..
                           (a:num->num) ((i:num) + 1) -
                           (a:num->num) (i:num) -
                           1)))
                   (0..(A:num)))
                   (CARD:(num->bool)->num))
              ==> (real_le:real->real->bool)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_add:real->real->real)
                      ((schnirelmann:(num->bool)->real) (s:num->bool))
                     ((schnirelmann:(num->bool)->real) (t:num->bool)))
                    ((real_mul:real->real->real)
                     ((schnirelmann:(num->bool)->real) (s:num->bool))
                    ((schnirelmann:(num->bool)->real) (t:num->bool))))
                   ((real_of_num:num->real)(n:num)))
                  ((real_of_num:num->real)1))
                  ((real_of_num:num->real)((CARD:(num->bool)->num)
                                          ((UNIONS:((num->bool)->bool)->num->bool)
                                          ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                           (\(i:num).
                                                (IMAGE:(num->num)->(num->bool)->num->bool)
                                                (\(b:num).
                                                   (a:num->num) (i:num) +
                                                   (b:num))
                                                ((t:num->bool) INTER
                                                 (0..
                                                  (a:num->num)
                                                  ((i:num) + 1) -
                                                  (a:num->num) (i:num) -
                                                  1)))
                                          (0..(A:num)))))) [143]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM]),4,3,7,13,19,18,17,16,15,33,142;
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_sub:real->real->real)
                 ((real_add:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool)))
                ((real_mul:real->real->real)
                 ((schnirelmann:(num->bool)->real) (s:num->bool))
                ((schnirelmann:(num->bool)->real) (t:num->bool))))
               ((real_of_num:num->real)(n:num)))
              ((real_of_num:num->real)1))
              ((real_of_num:num->real)((CARD:(num->bool)->num)
                                      ((UNIONS:((num->bool)->bool)->num->bool)
                                      ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                       (\(i:num).
                                            (IMAGE:(num->num)->(num->bool)->num->bool)
                                            (\(b:num).
                                                 (a:num->num) (i:num) +
                                                 (b:num))
                                            ((t:num->bool) INTER
                                             (0..
                                              (a:num->num)
                                              ((i:num) + 1) -
                                              (a:num->num) (i:num) -
                                              1)))
                                      (0..(A:num)))))) [144] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o)
     ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) CARD_UNIONS)) rand)
        rand) snd)),4,3,7,13,19,18,17,16,15,33,143;
              !(k:num).
                  (k:num) IN 0..(A:num)
                  ==> (!(x':num).
                           (x':num) IN
                           (t:num->bool) INTER
                           (0..
                            (a:num->num) ((k:num) + 1) -
                            (a:num->num) (k:num) -
                            1)
                           ==> (a:num->num) (k:num) + (x':num) IN
                               ((s:num->bool) +++ (t:num->bool)) INTER
                               (0..(n:num))) [145]
              proof
                let k be num;
                (k:num) IN 0..(A:num)
                ==> (!(x':num).
                         (x':num) IN
                         (t:num->bool) INTER
                         (0..
                          (a:num->num) ((k:num) + 1) -
                          (a:num->num) (k:num) -
                          1)
                         ==> (a:num->num) (k:num) + (x':num) IN
                             ((s:num->bool) +++ (t:num->bool)) INTER
                             (0..(n:num))) [146]
                proof
                  assume (k:num) IN 0..(A:num) [147];
                  !(l:num).
                      (l:num) IN
                      (t:num->bool) INTER
                      (0..
                       (a:num->num) ((k:num) + 1) -
                       (a:num->num) (k:num) -
                       1)
                      ==> (a:num->num) (k:num) + (l:num) IN
                          ((s:num->bool) +++ (t:num->bool)) INTER
                          (0..(n:num)) [148]
                  proof
                    let l be num;
                    (l:num) IN
                    0..
                    (a:num->num) ((k:num) + 1) -
                    (a:num->num) (k:num) -
                    1
                    ==> (l:num) IN (t:num->bool)
                    ==> (a:num->num) (k:num) + (l:num) IN
                        (s:num->bool) +++ (t:num->bool) [149]
                    proof
                      assume (l:num) IN
                             0..
                             (a:num->num) ((k:num) + 1) -
                             (a:num->num) (k:num) -
                             1 [150];
                      assume (l:num) IN (t:num->bool) [151];
                      0 <= (l:num) /\
                      (l:num) <=
                      (a:num->num) ((k:num) + 1) -
                      (a:num->num) (k:num) -
                      1
                      ==> (l:num) IN (t:num->bool)
                      ==> 0 <= (k:num) /\ (k:num) <= (A:num)
                      ==> (a:num->num) (k:num) + (l:num) IN
                          (s:num->bool) +++ (t:num->bool) [152]
                      proof
                        assume 0 <= (l:num) /\
                               (l:num) <=
                               (a:num->num) ((k:num) + 1) -
                               (a:num->num) (k:num) -
                               1 [153];
                        assume (l:num) IN (t:num->bool) [154];
                        assume 0 <= (k:num) /\ (k:num) <= (A:num) [155];
                        ?(x:num) (y:num).
                            ((x:num) IN (s:num->bool) /\
                             (y:num) IN (t:num->bool)) /\
                            (a:num->num) (k:num) + (l:num) =
                            (x:num) + (y:num) [156]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,13,19,18,17,16,15,33,155,154,153;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [sumset; IN_ELIM_THM]),4,3,7,13,19,18,17,16,15,33,155,154,153,156;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_NUMSEG])),4,3,7,13,19,18,17,16,15,33,147,151,150,152;
                    (l:num) IN
                    0..
                    (a:num->num) ((k:num) + 1) -
                    (a:num->num) (k:num) -
                    1
                    ==> (l:num) IN (t:num->bool)
                    ==> (a:num->num) (k:num) + (l:num) IN 0..(n:num) [157]
                    proof
                      assume (l:num) IN
                             0..
                             (a:num->num) ((k:num) + 1) -
                             (a:num->num) (k:num) -
                             1 [158];
                      assume (l:num) IN (t:num->bool) [159];
                      0 <= (l:num) /\
                      (l:num) <=
                      (a:num->num) ((k:num) + 1) -
                      (a:num->num) (k:num) -
                      1
                      ==> (l:num) IN (t:num->bool)
                      ==> 0 <= (k:num) /\ (k:num) <= (A:num)
                      ==> (a:num->num) (k:num) + (l:num) IN 0..(n:num) [160]
                      proof
                        assume 0 <= (l:num) /\
                               (l:num) <=
                               (a:num->num) ((k:num) + 1) -
                               (a:num->num) (k:num) -
                               1 [161];
                        assume (l:num) IN (t:num->bool) [162];
                        assume 0 <= (k:num) /\ (k:num) <= (A:num) [163];
                        (k:num) <= (A:num) /\
                        (k:num) + 1 <= (A:num) + 1 /\
                        (k:num) < (k:num) + 1 [164]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,13,19,18,16,15,33,163,162,161;
                        (a:num->num) (k:num) <
                        (a:num->num) ((k:num) + 1) [165]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,3,7,13,19,18,17,16,15,33,163,162,161,164;
                        (k:num) = (A:num)
                        ==> (a:num->num) ((k:num) + 1) <= (n:num) + 1 [166]
                        proof
                          assume (k:num) = (A:num) [167];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_REFL]),4,3,7,13,19,18,17,16,15,33,163,162,161,167;
                        ~((k:num) = (A:num))
                        ==> (a:num->num) ((k:num) + 1) <= (n:num) + 1 [168]
                        proof
                          assume ~((k:num) = (A:num)) [169];
                          (!(k':num).
                               (k:num) + 1 <= (A:num) /\
                               (k':num) <= (A:num) + 1 /\
                               (k:num) + 1 < (k':num)
                               ==> (a:num->num) ((k:num) + 1) <
                                   (a:num->num) (k':num))
                          ==> (!(k':num).
                                   (k:num) + 1 <= (A:num) /\
                                   (k':num) <= (A:num) + 1 /\
                                   (k:num) + 1 <= (k':num)
                                   ==> (a:num->num) ((k:num) + 1) <=
                                       (a:num->num) (k':num))
                          ==> ((k:num) + 1 <= (A:num)
                               ==> (a:num->num) ((k:num) + 1) IN
                                   (s:num->bool) /\
                                   (a:num->num) ((k:num) + 1) <=
                                   (n:num))
                          ==> (a:num->num) ((k:num) + 1) <= (n:num) + 1 [170]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,13,19,18,15,163,162,161,169;
                          (a:num->num) ((k:num) + 1) <= (n:num) + 1 [171]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "k + 1"))))),4,3,7,13,19,18,17,16,15,33,163,162,161,169,170;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_REFL]),4,3,7,13,19,18,17,16,15,33,163,162,161,169,171;
                        (a:num->num) ((k:num) + 1) <= (n:num) + 1 [172]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k:num = A")),4,3,7,13,19,18,17,16,15,33,163,162,161,166,168;
                        (a:num->num) (k:num) <
                        (a:num->num) ((k:num) + 1) /\
                        (a:num->num) ((k:num) + 1) <= (n:num) + 1 [173]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,13,19,18,17,16,15,33,163,162,161,165,172;
                        (a:num->num) (k:num) <
                        (a:num->num) ((k:num) + 1) /\
                        (a:num->num) ((k:num) + 1) <= (n:num) + 1 /\
                        (l:num) <=
                        (a:num->num) ((k:num) + 1) -
                        (a:num->num) (k:num) -
                        1 [174]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,13,19,18,17,16,15,33,163,162,161,173;
                        (a:num->num) (k:num) + (l:num) <= (n:num) [175]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "a(k) < a(k + 1) /\\ a(k + 1) <= n + 1 /\\ l <= a(k + 1) - a(k) - 1\n      ==> a(k) + l <= n"))),4,3,7,13,19,18,17,16,15,33,163,162,161,174;
                        (a:num->num) (k:num) + (l:num) IN 0..(n:num) [176]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG; LE_0]),4,3,7,13,19,18,17,16,15,33,163,162,161,175;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,7,13,19,18,17,16,15,33,163,162,161,176;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_NUMSEG])),4,3,7,13,19,18,17,16,15,33,147,159,158,160;
                    (l:num) IN (t:num->bool) /\
                    (l:num) IN
                    0..
                    (a:num->num) ((k:num) + 1) -
                    (a:num->num) (k:num) -
                    1
                    ==> (a:num->num) (k:num) + (l:num) IN
                        (s:num->bool) +++ (t:num->bool) /\
                        (a:num->num) (k:num) + (l:num) IN 0..(n:num) [177]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),4,3,7,13,19,18,17,16,15,33,147,149,157;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INTER]),4,3,7,13,19,18,17,16,15,33,147,177;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "l:num")),4,3,7,13,19,18,17,16,15,33,147,148;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,7,13,19,18,17,16,15,33,146;
              !(x:num).
                  (x:num) IN 0..(A:num)
                  ==> (!(x':num).
                           (x':num) IN
                           (t:num->bool) INTER
                           (0..
                            (a:num->num) ((x:num) + 1) -
                            (a:num->num) (x:num) -
                            1)
                           ==> (a:num->num) (x:num) + (x':num) IN
                               ((s:num->bool) +++ (t:num->bool)) INTER
                               (0..(n:num))) [178]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),4,3,7,13,19,18,17,16,15,33,145;
              !(x:num).
                  (x:num) IN 0..(A:num)
                  ==> (IMAGE:(num->num)->(num->bool)->num->bool)
                      (\(b:num). (a:num->num) (x:num) + (b:num))
                      ((t:num->bool) INTER
                       (0..
                        (a:num->num) ((x:num) + 1) -
                        (a:num->num) (x:num) -
                        1)) SUBSET
                      ((s:num->bool) +++ (t:num->bool)) INTER
                      (0..(n:num)) [179]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE]),4,3,7,13,19,18,17,16,15,33,178;
              (UNIONS:((num->bool)->bool)->num->bool)
              ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
               (\(i:num).
                    (IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). (a:num->num) (i:num) + (b:num))
                    ((t:num->bool) INTER
                     (0..
                      (a:num->num) ((i:num) + 1) -
                      (a:num->num) (i:num) -
                      1)))
              (0..(A:num))) SUBSET
              ((s:num->bool) +++ (t:num->bool)) INTER (0..(n:num)) /\
              (FINITE:(num->bool)->bool)
              (((s:num->bool) +++ (t:num->bool)) INTER (0..(n:num))) [180]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [FINITE_INTER; FINITE_NUMSEG; UNIONS_SUBSET; FORALL_IN_IMAGE]),4,3,7,13,19,18,17,16,15,33,179;
              (CARD:(num->bool)->num)
              ((UNIONS:((num->bool)->bool)->num->bool)
              ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
               (\(i:num).
                    (IMAGE:(num->num)->(num->bool)->num->bool)
                    (\(b:num). (a:num->num) (i:num) + (b:num))
                    ((t:num->bool) INTER
                     (0..
                      (a:num->num) ((i:num) + 1) -
                      (a:num->num) (i:num) -
                      1)))
              (0..(A:num)))) <=
              (CARD:(num->bool)->num)
              (((s:num->bool) +++ (t:num->bool)) INTER (0..(n:num))) [181]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),4,3,7,13,19,18,17,16,15,33,180;
              (real_le:real->real->bool)
              ((real_of_num:num->real)((CARD:(num->bool)->num)
                                      ((UNIONS:((num->bool)->bool)->num->bool)
                                      ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                       (\(i:num).
                                            (IMAGE:(num->num)->(num->bool)->num->bool)
                                            (\(b:num).
                                                 (a:num->num) (i:num) +
                                                 (b:num))
                                            ((t:num->bool) INTER
                                             (0..
                                              (a:num->num)
                                              ((i:num) + 1) -
                                              (a:num->num) (i:num) -
                                              1)))
                                      (0..(A:num))))))
              ((real_of_num:num->real)((CARD:(num->bool)->num)
                                      (((s:num->bool) +++
                                        (t:num->bool)) INTER
                                       (0..(n:num))))) [182]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),4,3,7,13,19,18,17,16,15,33,181;
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_sub:real->real->real)
                 ((real_add:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool)))
                ((real_mul:real->real->real)
                 ((schnirelmann:(num->bool)->real) (s:num->bool))
                ((schnirelmann:(num->bool)->real) (t:num->bool))))
               ((real_of_num:num->real)(n:num)))
              ((real_of_num:num->real)1))
              ((real_of_num:num->real)((CARD:(num->bool)->num)
                                      ((UNIONS:((num->bool)->bool)->num->bool)
                                      ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                       (\(i:num).
                                            (IMAGE:(num->num)->(num->bool)->num->bool)
                                            (\(b:num).
                                                 (a:num->num) (i:num) +
                                                 (b:num))
                                            ((t:num->bool) INTER
                                             (0..
                                              (a:num->num)
                                              ((i:num) + 1) -
                                              (a:num->num) (i:num) -
                                              1)))
                                      (0..(A:num)))))) /\
              (real_le:real->real->bool)
              ((real_of_num:num->real)((CARD:(num->bool)->num)
                                      ((UNIONS:((num->bool)->bool)->num->bool)
                                      ((IMAGE:(num->num->bool)->(num->bool)->(num->bool)->bool)
                                       (\(i:num).
                                            (IMAGE:(num->num)->(num->bool)->num->bool)
                                            (\(b:num).
                                                 (a:num->num) (i:num) +
                                                 (b:num))
                                            ((t:num->bool) INTER
                                             (0..
                                              (a:num->num)
                                              ((i:num) + 1) -
                                              (a:num->num) (i:num) -
                                              1)))
                                      (0..(A:num))))))
              ((real_of_num:num->real)((CARD:(num->bool)->num)
                                      (((s:num->bool) +++
                                        (t:num->bool)) INTER
                                       (0..(n:num))))) [183]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,13,19,18,17,16,15,33,144,182;
              ?(y:real).
                  (real_le:real->real->bool)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_add:real->real->real)
                      ((schnirelmann:(num->bool)->real) (s:num->bool))
                     ((schnirelmann:(num->bool)->real) (t:num->bool)))
                    ((real_mul:real->real->real)
                     ((schnirelmann:(num->bool)->real) (s:num->bool))
                    ((schnirelmann:(num->bool)->real) (t:num->bool))))
                   ((real_of_num:num->real)(n:num)))
                  ((real_of_num:num->real)1))
                  (y:real) /\
                  (real_le:real->real->bool) (y:real)
                  ((real_of_num:num->real)((CARD:(num->bool)->num)
                                          (((s:num->bool) +++
                                            (t:num->bool)) INTER
                                           (0..(n:num))))) [184]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "&(CARD(UNIONS(IMAGE (\\i. (IMAGE (\\b. a i + b)\n                                    (t INTER (0..(a(i+1) - a(i) - 1)))))\n                        (0..A))))")),4,3,7,13,19,18,17,16,15,33,183;
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_sub:real->real->real)
                 ((real_add:real->real->real)
                  ((schnirelmann:(num->bool)->real) (s:num->bool))
                 ((schnirelmann:(num->bool)->real) (t:num->bool)))
                ((real_mul:real->real->real)
                 ((schnirelmann:(num->bool)->real) (s:num->bool))
                ((schnirelmann:(num->bool)->real) (t:num->bool))))
               ((real_of_num:num->real)(n:num)))
              ((real_of_num:num->real)1))
              ((real_of_num:num->real)((CARD:(num->bool)->num)
                                      (((s:num->bool) +++
                                        (t:num->bool)) INTER
                                       (0..(n:num))))) [185]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,3,7,13,19,18,17,16,15,33,184;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real)
                ((real_add:real->real->real)
                 ((schnirelmann:(num->bool)->real) (s:num->bool))
                ((schnirelmann:(num->bool)->real) (t:num->bool)))
               ((real_mul:real->real->real)
                ((schnirelmann:(num->bool)->real) (s:num->bool))
               ((schnirelmann:(num->bool)->real) (t:num->bool))))
              ((real_of_num:num->real)(n:num)))
              ((real_sub:real->real->real)
               ((real_of_num:num->real)((CARD:(num->bool)->num)
                                       (((s:num->bool) +++
                                         (t:num->bool)) INTER
                                        (0..(n:num)))))
              ((real_of_num:num->real)1)) [186]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_SUB_LADD]),4,3,7,13,19,18,17,16,15,33,185;
              (real_le:real->real->bool)
              ((real_sub:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)((CARD:(num->bool)->num)
                                        (((s:num->bool) +++
                                          (t:num->bool)) INTER
                                         (1..(n:num)))))
               ((real_of_num:num->real)1))
              ((real_of_num:num->real)1))
              ((real_of_num:num->real)((CARD:(num->bool)->num)
                                      (((s:num->bool) +++
                                        (t:num->bool)) INTER
                                       (1..(n:num))))) [187]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,7,13,19,18,17,16,15,33;
              (real_le:real->real->bool)
              ((real_sub:real->real->real)
               ((real_of_num:num->real)((CARD:(num->bool)->num)
                                       (((s:num->bool) +++
                                         (t:num->bool)) INTER
                                        (0..(n:num)))))
              ((real_of_num:num->real)1))
              ((real_of_num:num->real)((CARD:(num->bool)->num)
                                      (((s:num->bool) +++
                                        (t:num->bool)) INTER
                                       (1..(n:num))))) [188]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_INTER_0_1; SUMSET_0; GSYM REAL_OF_NUM_SUC]),4,3,7,13,19,18,17,16,15,33,187;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real)
                ((real_add:real->real->real)
                 ((schnirelmann:(num->bool)->real) (s:num->bool))
                ((schnirelmann:(num->bool)->real) (t:num->bool)))
               ((real_mul:real->real->real)
                ((schnirelmann:(num->bool)->real) (s:num->bool))
               ((schnirelmann:(num->bool)->real) (t:num->bool))))
              ((real_of_num:num->real)(n:num)))
              ((real_sub:real->real->real)
               ((real_of_num:num->real)((CARD:(num->bool)->num)
                                       (((s:num->bool) +++
                                         (t:num->bool)) INTER
                                        (0..(n:num)))))
              ((real_of_num:num->real)1)) /\
              (real_le:real->real->bool)
              ((real_sub:real->real->real)
               ((real_of_num:num->real)((CARD:(num->bool)->num)
                                       (((s:num->bool) +++
                                         (t:num->bool)) INTER
                                        (0..(n:num)))))
              ((real_of_num:num->real)1))
              ((real_of_num:num->real)((CARD:(num->bool)->num)
                                      (((s:num->bool) +++
                                        (t:num->bool)) INTER
                                       (1..(n:num))))) [189]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,13,19,18,17,16,15,33,186,188;
              ?(y:real).
                  (real_le:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_add:real->real->real)
                     ((schnirelmann:(num->bool)->real) (s:num->bool))
                    ((schnirelmann:(num->bool)->real) (t:num->bool)))
                   ((real_mul:real->real->real)
                    ((schnirelmann:(num->bool)->real) (s:num->bool))
                   ((schnirelmann:(num->bool)->real) (t:num->bool))))
                  ((real_of_num:num->real)(n:num)))
                  (y:real) /\
                  (real_le:real->real->bool) (y:real)
                  ((real_of_num:num->real)((CARD:(num->bool)->num)
                                          (((s:num->bool) +++
                                            (t:num->bool)) INTER
                                           (1..(n:num))))) [190]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&(CARD ((s +++ t) INTER (0..n))) - &1")),4,3,7,13,19,18,17,16,15,33,189;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real)
                ((real_add:real->real->real)
                 ((schnirelmann:(num->bool)->real) (s:num->bool))
                ((schnirelmann:(num->bool)->real) (t:num->bool)))
               ((real_mul:real->real->real)
                ((schnirelmann:(num->bool)->real) (s:num->bool))
               ((schnirelmann:(num->bool)->real) (t:num->bool))))
              ((real_of_num:num->real)(n:num)))
              ((real_of_num:num->real)((CARD:(num->bool)->num)
                                      (((s:num->bool) +++
                                        (t:num->bool)) INTER
                                       (1..(n:num))))) [191]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,3,7,13,19,18,17,16,15,33,190;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,7,13,19,18,17,16,15,33,191;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!k. k <= A ==> (a:num->num)(k) IN s /\\ a(k) <= n")
  ASSUME_TAC),4,3,7,13,19,18,17,16,15,20,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "A = CARD(s INTER (1..n))")),4,3,7,13,12,11,10,9,14;
        (?(a:num->num).
             (a:num->num) 0 = 0 /\
             (a:num->num)
             ((CARD:(num->bool)->num)
              ((s:num->bool) INTER (1..(n:num))) +
              1) =
             (n:num) + 1 /\
             (s:num->bool) INTER (1..(n:num)) =
             (IMAGE:(num->num)->(num->bool)->num->bool) (a:num->num)
             (1..
              (CARD:(num->bool)->num)
              ((s:num->bool) INTER (1..(n:num)))) /\
             (!(j:num) (k:num).
                  (j:num) <=
                  (CARD:(num->bool)->num)
                  ((s:num->bool) INTER (1..(n:num))) /\
                  (k:num) <=
                  (CARD:(num->bool)->num)
                  ((s:num->bool) INTER (1..(n:num))) +
                  1 /\
                  (j:num) < (k:num)
                  ==> (a:num->num) (j:num) < (a:num->num) (k:num)) /\
             (!(j:num) (k:num).
                  (j:num) <=
                  (CARD:(num->bool)->num)
                  ((s:num->bool) INTER (1..(n:num))) /\
                  (k:num) <=
                  (CARD:(num->bool)->num)
                  ((s:num->bool) INTER (1..(n:num))) +
                  1 /\
                  (j:num) <= (k:num)
                  ==> (a:num->num) (j:num) <= (a:num->num) (k:num)))
        ==> (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((schnirelmann:(num->bool)->real) (s:num->bool))
              ((schnirelmann:(num->bool)->real) (t:num->bool)))
             ((real_mul:real->real->real)
              ((schnirelmann:(num->bool)->real) (s:num->bool))
             ((schnirelmann:(num->bool)->real) (t:num->bool))))
            ((real_of_num:num->real)(n:num)))
            ((real_of_num:num->real)((CARD:(num->bool)->num)
                                    (((s:num->bool) +++ (t:num->bool)) INTER
                                     (1..(n:num))))) [192]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "a:num->num") STRIP_ASSUME_TAC)),4,3,7,8;
        ((!(k:num).
              (k:num) IN (s:num->bool) INTER (1..(n:num))
              ==> 1 <= (k:num) /\ (k:num) <= (n:num))
         ==> (?(a:num->num).
                  (a:num->num) 0 = 0 /\
                  (a:num->num)
                  ((CARD:(num->bool)->num)
                   ((s:num->bool) INTER (1..(n:num))) +
                   1) =
                  (n:num) + 1 /\
                  (s:num->bool) INTER (1..(n:num)) =
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (a:num->num)
                  (1..
                   (CARD:(num->bool)->num)
                   ((s:num->bool) INTER (1..(n:num)))) /\
                  (!(j:num) (k:num).
                       (j:num) <=
                       (CARD:(num->bool)->num)
                       ((s:num->bool) INTER (1..(n:num))) /\
                       (k:num) <=
                       (CARD:(num->bool)->num)
                       ((s:num->bool) INTER (1..(n:num))) +
                       1 /\
                       (j:num) < (k:num)
                       ==> (a:num->num) (j:num) < (a:num->num) (k:num)) /\
                  (!(j:num) (k:num).
                       (j:num) <=
                       (CARD:(num->bool)->num)
                       ((s:num->bool) INTER (1..(n:num))) /\
                       (k:num) <=
                       (CARD:(num->bool)->num)
                       ((s:num->bool) INTER (1..(n:num))) +
                       1 /\
                       (j:num) <= (k:num)
                       ==> (a:num->num) (j:num) <= (a:num->num) (k:num))))
        ==> (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((schnirelmann:(num->bool)->real) (s:num->bool))
              ((schnirelmann:(num->bool)->real) (t:num->bool)))
             ((real_mul:real->real->real)
              ((schnirelmann:(num->bool)->real) (s:num->bool))
             ((schnirelmann:(num->bool)->real) (t:num->bool))))
            ((real_of_num:num->real)(n:num)))
            ((real_of_num:num->real)((CARD:(num->bool)->num)
                                    (((s:num->bool) +++ (t:num->bool)) INTER
                                     (1..(n:num))))) [193]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [IN_INTER; IN_NUMSEG]),4,3,7,192;
        ((s:num->bool) INTER (1..(n:num)) HAS_SIZE
         (count:(num->bool)->num->num) (s:num->bool) (n:num) /\
         (!(k:num).
              (k:num) IN (s:num->bool) INTER (1..(n:num))
              ==> 1 <= (k:num) /\ (k:num) <= (n:num))
         ==> (?(a:num->num).
                  (a:num->num) 0 = 0 /\
                  (a:num->num)
                  ((count:(num->bool)->num->num) (s:num->bool) (n:num) +
                   1) =
                  (n:num) + 1 /\
                  (s:num->bool) INTER (1..(n:num)) =
                  (IMAGE:(num->num)->(num->bool)->num->bool)
                  (a:num->num)
                  (1..
                   (count:(num->bool)->num->num) (s:num->bool) (n:num)) /\
                  (!(j:num) (k:num).
                       (j:num) <=
                       (count:(num->bool)->num->num) (s:num->bool)
                       (n:num) /\
                       (k:num) <=
                       (count:(num->bool)->num->num) (s:num->bool)
                       (n:num) +
                       1 /\
                       (j:num) < (k:num)
                       ==> (a:num->num) (j:num) < (a:num->num) (k:num)) /\
                  (!(j:num) (k:num).
                       (j:num) <=
                       (count:(num->bool)->num->num) (s:num->bool)
                       (n:num) /\
                       (k:num) <=
                       (count:(num->bool)->num->num) (s:num->bool)
                       (n:num) +
                       1 /\
                       (j:num) <= (k:num)
                       ==> (a:num->num) (j:num) <= (a:num->num) (k:num))))
        ==> (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((schnirelmann:(num->bool)->real) (s:num->bool))
              ((schnirelmann:(num->bool)->real) (t:num->bool)))
             ((real_mul:real->real->real)
              ((schnirelmann:(num->bool)->real) (s:num->bool))
             ((schnirelmann:(num->bool)->real) (t:num->bool))))
            ((real_of_num:num->real)(n:num)))
            ((real_of_num:num->real)((count:(num->bool)->num->num)
                                     ((s:num->bool) +++ (t:num->bool))
                                    (n:num))) [194]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [count; HAS_SIZE; FINITE_INTER; FINITE_NUMSEG]),4,3,7,193;
        (real_le:real->real->bool)
        ((real_mul:real->real->real)
         ((real_sub:real->real->real)
          ((real_add:real->real->real)
           ((schnirelmann:(num->bool)->real) (s:num->bool))
          ((schnirelmann:(num->bool)->real) (t:num->bool)))
         ((real_mul:real->real->real)
          ((schnirelmann:(num->bool)->real) (s:num->bool))
         ((schnirelmann:(num->bool)->real) (t:num->bool))))
        ((real_of_num:num->real)(n:num)))
        ((real_of_num:num->real)((count:(num->bool)->num->num)
                                 ((s:num->bool) +++ (t:num->bool))
                                (n:num))) [195] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "count s n";
     parse_term "s INTER (1..n)";
     parse_term "n:num"] ENUMERATION_LEMMA)),4,3,7,194;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1]),4,3,7,195;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((real_add:real->real->real)
      ((schnirelmann:(num->bool)->real) (s:num->bool))
     ((schnirelmann:(num->bool)->real) (t:num->bool)))
    ((real_mul:real->real->real)
     ((schnirelmann:(num->bool)->real) (s:num->bool))
    ((schnirelmann:(num->bool)->real) (t:num->bool))))
    ((schnirelmann:(num->bool)->real)
    ((s:num->bool) +++ (t:num->bool))) [196]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SCHNIRELMANN_LBOUND),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_ge]),4,3,196;
  !(s:num->bool) (t:num->bool).
      0 IN (s:num->bool) /\ 0 IN (t:num->bool)
      ==> (real_ge:real->real->bool)
          ((schnirelmann:(num->bool)->real)
          ((s:num->bool) +++ (t:num->bool)))
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((schnirelmann:(num->bool)->real) (s:num->bool))
           ((schnirelmann:(num->bool)->real) (t:num->bool)))
          ((real_mul:real->real->real)
           ((schnirelmann:(num->bool)->real) (s:num->bool))
          ((schnirelmann:(num->bool)->real) (t:num->bool)))) [197]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_INTER]),197;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now an iterative form.                                                    *)
(* ------------------------------------------------------------------------- *)

let SCHNIRELMANN_SUMSET_GEN = Miz3_inline.prove
 (`!a s. FINITE s /\ (!i:A. i IN s ==> 0 IN a i)
         ==> schnirelmann(iterate(+++) s a)
             >= &1 - product s (\i. &1 - schnirelmann(a i))`,
  ("@binding:Examples/schnirelmann.ml:432:4:SCHNIRELMANN_SUMSET_GEN:0", {miz|!(a:A->num->bool) (s:A->bool). (FINITE s /\ (forall i. i IN s ==> 0 IN a i)
==> schnirelmann (iterate (+++) s a) >=
    &1 - product s (\i. &1 - schnirelmann (a i)))
proof
  let a be A->num->bool;
  forall s.
      FINITE s
      ==> (forall i. i IN s ==> 0 IN a i)
      ==> schnirelmann (iterate (+++) s a) >=
          &1 - product s (\i. &1 - schnirelmann (a i)) [sufficient]
  proof
    ((forall i. i IN {} ==> 0 IN a i)
     ==> schnirelmann (iterate (+++) {} a) >=
         &1 - product {} (\i. &1 - schnirelmann (a i))) /\
    (forall x s.
         ((forall i. i IN s ==> 0 IN a i)
          ==> schnirelmann (iterate (+++) s a) >=
              &1 - product s (\i. &1 - schnirelmann (a i))) /\
         ~(x IN s) /\
         FINITE s
         ==> (forall i. i IN x INSERT s ==> 0 IN a i)
         ==> schnirelmann (iterate (+++) (x INSERT s) a) >=
             &1 - product (x INSERT s) (\i. &1 - schnirelmann (a i))) [sufficient2]
    proof
      forall x s.
          ((forall i. i IN s ==> 0 IN a i)
           ==> &1 - product s (\i. &1 - schnirelmann (a i)) <=
               schnirelmann (iterate (+++) s a)) /\
          ~(x IN s) /\
          FINITE s
          ==> (forall i. i IN x INSERT s ==> 0 IN a i)
          ==> &1 -
              (&1 - schnirelmann (a x)) *
              product s (\i. &1 - schnirelmann (a i)) <=
              schnirelmann (iterate (+++) (x INSERT s) a) [sufficient3]
      proof
        now [sufficient4]
          let k be A;
          let s be A->bool;
          thus ((forall i. i IN s ==> 0 IN a i)
           ==> &1 - product s (\i. &1 - schnirelmann (a i)) <=
               schnirelmann (iterate (+++) s a)) /\
          ~(k IN s) /\
          FINITE s
          ==> (forall i. i IN k INSERT s ==> 0 IN a i)
          ==> &1 -
              (&1 - schnirelmann (a k)) * product s (\i. &1 - schnirelmann (a i)) <=
              schnirelmann (iterate (+++) (k INSERT s) a)
          proof
            assume ((forall i. i IN s ==> 0 IN a i)
             ==> &1 - product s (\i. &1 - schnirelmann (a i)) <=
                 schnirelmann (iterate (+++) s a)) /\
            ~(k IN s) /\
            FINITE s [hyp];
            (forall i. i IN s ==> 0 IN a i)
            ==> &1 - product s (\i. &1 - schnirelmann (a i)) <=
                schnirelmann (iterate (+++) s a) [part] by MESON_TAC, hyp;
            ~(k IN s) [part2] by MESON_TAC, hyp;
            FINITE s [part3] by MESON_TAC, hyp;
            assume forall i. i IN k INSERT s ==> 0 IN a i [hyp2];
            (forall i. i IN s ==> 0 IN a i)
            ==> &1 - product s (\i. &1 - schnirelmann (a i)) <=
                schnirelmann (iterate (+++) s a) [instance] by MATCH_ACCEPT_TAC, part;
            forall i. i IN s ==> 0 IN a i [condition] by ASM_MESON_TAC [IN_INSERT], part, part2, part3, hyp2;
            &1 - product s (\i. &1 - schnirelmann (a i)) <=
            schnirelmann (iterate (+++) s a) [obtained] by MATCH_MP_TAC, instance, condition;
            &1 -
            (&1 - schnirelmann (a k)) * product s (\i. &1 - schnirelmann (a i)) <=
            schnirelmann (a k +++ iterate (+++) s a) [sufficient5]
            proof
              exists y.
                  &1 -
                  (&1 - schnirelmann (a k)) * product s (\i. &1 - schnirelmann (a i)) <=
                  y /\
                  y <= schnirelmann (a k +++ iterate (+++) s a) [sufficient6]
              proof
                take &1 -
                (&1 - schnirelmann (a k)) * (&1 - schnirelmann (iterate (+++) s a));
                thus &1 -
                (&1 - schnirelmann (a k)) * product s (\i. &1 - schnirelmann (a i)) <=
                &1 -
                (&1 - schnirelmann (a k)) * (&1 - schnirelmann (iterate (+++) s a))
                proof
                  (&1 - schnirelmann (a k)) * (&1 - schnirelmann (iterate (+++) s a)) <=
                  (&1 - schnirelmann (a k)) * product s (\i. &1 - schnirelmann (a i)) [sufficient9]
                  proof
                    &0 <= &1 - schnirelmann (a k) /\
                    &1 - schnirelmann (iterate (+++) s a) <=
                    product s (\i. &1 - schnirelmann (a i)) [sufficient10] by (ASM_REWRITE_TAC [REAL_SUB_LE; SCHNIRELMANN_BOUNDS] THEN ASM_REAL_ARITH_TAC), part, part2, part3, hyp2, obtained;
                  qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient10;
                qed by MATCH_MP_TAC (REAL_ARITH (parse_term "a <= b ==> &1 - b <= &1 - a")), sufficient9;
                thus &1 -
                (&1 - schnirelmann (a k)) * (&1 - schnirelmann (iterate (+++) s a)) <=
                schnirelmann (a k +++ iterate (+++) s a)
                proof
                  schnirelmann (a k +++ iterate (+++) s a) >=
                  (schnirelmann (a k) + schnirelmann (iterate (+++) s a)) -
                  schnirelmann (a k) * schnirelmann (iterate (+++) s a) [sufficient7]
                  proof
                    0 IN a k INTER iterate (+++) s a [sufficient8] by ASM_SIMP_TAC [IN_INTER; IN_INSERT; SUMSET_0_ITER], part3, hyp2;
                  qed by MATCH_MP_TAC SCHNIRELMANN_SUMSET, sufficient8;
                qed by REWRITE_TAC
                  [REAL_ARITH
                     (parse_term
                        "&1 - (&1 - s) * (&1 - t) <= u <=>\n                            u >= (s + t) - s * t")], part, part2, part3, hyp2, obtained, sufficient7;
              end;
            qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient6;
          qed by ASM_SIMP_TAC [ITERATE_CLAUSES; MONOIDAL_SUMSET], part, part2, part3, hyp2, obtained, sufficient5;
        end;
      qed by MAP_EVERY X_GEN_TAC [parse_term "k:A"; parse_term "s:A->bool"], sufficient4;
    qed by SIMP_TAC [PRODUCT_CLAUSES; real_ge; REAL_SUB_REFL; SCHNIRELMANN_BOUNDS], sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let SCHNIRELMANN_SUMSET_POW = Miz3_inline.prove
 (`!i s. FINITE i /\ 0 IN s
         ==> schnirelmann(iterate(+++) i (\k:A. s))
             >= &1 - (&1 - schnirelmann s) pow (CARD i)`,
  ("@binding:Examples/schnirelmann.ml:456:4:SCHNIRELMANN_SUMSET_POW:0", {miz|!(i:A->bool) (s:num->bool).
    (FINITE:(A->bool)->bool) (i:A->bool) /\ 0 IN (s:num->bool)
    ==> (real_ge:real->real->bool)
        ((schnirelmann:(num->bool)->real)
        ((iterate:((num->bool)->(num->bool)->num->bool)->(A->bool)->(A->num->bool)->num->bool)
         ((+++):(num->bool)->(num->bool)->num->bool)
         (i:A->bool)
        (\(k:A). (s:num->bool))))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_pow:real->num->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((schnirelmann:(num->bool)->real) (s:num->bool)))
        ((CARD:(A->bool)->num) (i:A->bool)))) [1]
proof
  !(s:num->bool) (i:A->bool).
      0 IN (s:num->bool)
      ==> (FINITE:(A->bool)->bool) (i:A->bool)
      ==> (real_ge:real->real->bool)
          ((schnirelmann:(num->bool)->real)
          ((iterate:((num->bool)->(num->bool)->num->bool)->(A->bool)->(A->num->bool)->num->bool)
           ((+++):(num->bool)->(num->bool)->num->bool)
           (i:A->bool)
          (\(k:A). (s:num->bool))))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_pow:real->num->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((schnirelmann:(num->bool)->real) (s:num->bool)))
          ((CARD:(A->bool)->num) (i:A->bool)))) [2]
  proof
    let s be num->bool;
    let i be A->bool;
    assume 0 IN (s:num->bool) [3];
    assume (FINITE:(A->bool)->bool) (i:A->bool) [4];
    ((FINITE:(A->bool)->bool) (i:A->bool) /\
     (!(i':A).
          (i':A) IN (i:A->bool) ==> 0 IN (\(i:A). (s:num->bool)) (i':A))
     ==> (real_ge:real->real->bool)
         ((schnirelmann:(num->bool)->real)
         ((iterate:((num->bool)->(num->bool)->num->bool)->(A->bool)->(A->num->bool)->num->bool)
          ((+++):(num->bool)->(num->bool)->num->bool)
          (i:A->bool)
         (\(i:A). (s:num->bool))))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((product:(A->bool)->(A->real)->real) (i:A->bool)
         (\(i:A).
              (real_sub:real->real->real) ((real_of_num:num->real)1)
              ((schnirelmann:(num->bool)->real)
              ((\(i:A). (s:num->bool)) (i:A)))))))
    ==> (real_ge:real->real->bool)
        ((schnirelmann:(num->bool)->real)
        ((iterate:((num->bool)->(num->bool)->num->bool)->(A->bool)->(A->num->bool)->num->bool)
         ((+++):(num->bool)->(num->bool)->num->bool)
         (i:A->bool)
        (\(k:A). (s:num->bool))))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_pow:real->num->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((schnirelmann:(num->bool)->real) (s:num->bool)))
        ((CARD:(A->bool)->num) (i:A->bool)))) [5]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [PRODUCT_CONST])),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL [parse_term "\\i:A. (s:num->bool)"; parse_term "i:A->bool"]
     SCHNIRELMANN_SUMSET_GEN)),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SCHNIRELMANN = Miz3_inline.prove
 (`!s. 0 IN s /\ schnirelmann s > &0
       ==> ?k. !i. i HAS_SIZE k ==> iterate(+++) i (\a:A. s) = (:num)`,
  ("@binding:Examples/schnirelmann.ml:465:4:SCHNIRELMANN:0", {miz|!(s:num->bool). (0 IN s /\ schnirelmann s > &0
==> (exists k.
         forall (i :A->bool).
             (i :A->bool) HAS_SIZE k
             ==> iterate (+++) (i :A->bool) (\a. s) = (:num)))
proof
  let s be num->bool;
  assume 0 IN s /\ schnirelmann s > &0 [hyp];
  0 IN s [part] by MESON_TAC, hyp;
  schnirelmann s > &0 [part2] by MESON_TAC, hyp;
  exists k.
      forall i.
          (FINITE :(A->bool)->bool) i /\ CARD i = k
          ==> iterate (+++) i (\a. s) = (:num) [sufficient]
  proof
    (&0 < &1 / &2 /\ &1 - schnirelmann s < &1
     ==> (exists n. (&1 - schnirelmann s) pow n < &1 / &2))
    ==> (exists k.
             forall i.
                 (FINITE :(A->bool)->bool) i /\ CARD i = k
                 ==> iterate (+++) i (\a. s) = (:num)) [sufficient2]
    proof
      &0 < &1 / &2 /\ &1 - schnirelmann s < &1 [first] by ASM_REAL_ARITH_TAC, part, part2;
      (exists n. (&1 - schnirelmann s) pow n < &1 / &2)
      ==> (exists k.
               forall i.
                   (FINITE :(A->bool)->bool) i /\ CARD i = k
                   ==> iterate (+++) i (\a. s) = (:num)) [second]
      proof
        assume exists n. (&1 - schnirelmann s) pow n < &1 / &2 [given];
        consider n such that (&1 - schnirelmann s) pow n < &1 / &2 [given_fact] by MESON_TAC, given;
        take 2 * n;
        let i be A->bool;
        assume FINITE i /\ CARD i = 2 * n [hyp2];
        FINITE i [part3] by MESON_TAC, hyp2;
        CARD i = 2 * n [part4] by MESON_TAC, hyp2;
        exists j k.
            i = j UNION k /\ j INTER k = {} /\ j HAS_SIZE n /\ k HAS_SIZE n [first2]
        proof
          (n <= CARD i ==> (exists t. t SUBSET i /\ t HAS_SIZE n))
          ==> (exists j k.
                   i = j UNION k /\
                   j INTER k = {} /\
                   j HAS_SIZE n /\
                   k HAS_SIZE n) [sufficient3]
          proof
            (exists t. t SUBSET i /\ t HAS_SIZE n)
            ==> (exists j k.
                     i = j UNION k /\
                     j INTER k = {} /\
                     j HAS_SIZE n /\
                     k HAS_SIZE n) [sufficient4]
            proof
              forall t.
                  t SUBSET i /\ t HAS_SIZE n
                  ==> (exists k.
                           i = t UNION k /\
                           t INTER k = {} /\
                           t HAS_SIZE n /\
                           k HAS_SIZE n) [sufficient5]
              proof
                now [sufficient6]
                  let j be A->bool;
                  thus j SUBSET i /\ j HAS_SIZE n
                  ==> (exists k.
                           i = j UNION k /\
                           j INTER k = {} /\
                           j HAS_SIZE n /\
                           k HAS_SIZE n)
                  proof
                    assume j SUBSET i /\ j HAS_SIZE n [hyp3];
                    j SUBSET i [part5] by MESON_TAC, hyp3;
                    j HAS_SIZE n [part6] by MESON_TAC, hyp3;
                    take i DIFF j;
                    (i = j UNION i DIFF j /\ j INTER (i DIFF j) = {} /\ j HAS_SIZE n) /\
                    (i = j UNION i DIFF j /\ j INTER (i DIFF j) = {} /\ j HAS_SIZE n
                     ==> i DIFF j HAS_SIZE n) [sufficient7]
                    proof
                      thus i = j UNION i DIFF j /\ j INTER (i DIFF j) = {} /\ j HAS_SIZE n by ASM SET_TAC [], part, part2, given_fact, part3, part4, part5, part6;
                      thus i = j UNION i DIFF j /\ j INTER (i DIFF j) = {} /\ j HAS_SIZE n
                      ==> i DIFF j HAS_SIZE n
                      proof
                        now [sufficient8]
                          assume i = j UNION i DIFF j [hyp4];
                          assume j INTER (i DIFF j) = {} [hyp5];
                          thus i DIFF j HAS_SIZE n
                          proof
                            i DIFF j HAS_SIZE 2 * n - n [sufficient9]
                            proof
                              i HAS_SIZE 2 * n /\ j HAS_SIZE n /\ j SUBSET i [sufficient10] by ASM_REWRITE_TAC [HAS_SIZE], part, part2, given_fact, part3, part4, part5, part6, hyp4, hyp5;
                            qed by MATCH_MP_TAC HAS_SIZE_DIFF, sufficient10;
                          qed by GEN_REWRITE_TAC RAND_CONV [ARITH_RULE (parse_term "n = 2 * n - n")], part, part2, given_fact, part3, part4, part5, part6, hyp4, hyp5, sufficient9;
                        end;
                      qed by STRIP_TAC, part, part2, given_fact, part3, part4, part5, part6, sufficient8;
                    end;
                  qed by MATCH_MP_TAC
                    (TAUT
                       (parse_term
                          "(a /\\ b /\\ c) /\\ (a /\\ b /\\ c ==> d) ==> a /\\ b /\\ c /\\ d")), part, part2, given_fact, part3, part4, part5, part6, sufficient7;
                end;
              qed by X_GEN_TAC (parse_term "j:A->bool"), part, part2, given_fact, part3, part4, sufficient6;
            qed by MATCH_MP_TAC MONO_EXISTS, sufficient5;
          qed by ASM_REWRITE_TAC [ARITH_RULE (parse_term "n <= 2 * n")], part, part2, given_fact, part3, part4, sufficient4;
        qed by FIRST_ASSUM
          ((o) ((o) MP_TAC (SPEC (parse_term "n:num"))) (MATCH_MP CHOOSE_SUBSET)), part, part2, given_fact, part3, part4, sufficient3;
        now [second2]
          let j k be A->bool;
          assume j INTER k = {} [hyp6];
          assume j HAS_SIZE n [hyp7];
          assume k HAS_SIZE n [hyp8];
          thus iterate (+++) (j UNION k) (\a. s) = (:num)
          proof
            now [sufficient11]
              assume DISJOINT j k [hyp9];
              assume FINITE j /\ CARD j = n [hyp10];
              assume FINITE k /\ CARD k = n [hyp11];
              thus iterate (+++) (j UNION k) (\a. s) = (:num)
              proof
                iterate (+++) j (\a. s) +++ iterate (+++) k (\a. s) = (:num) [sufficient12]
                proof
                  0 IN iterate (+++) j (\a. s) INTER iterate (+++) k (\a. s) /\
                  schnirelmann (iterate (+++) j (\a. s)) +
                  schnirelmann (iterate (+++) k (\a. s)) >=
                  &1 [sufficient13]
                  proof
                    schnirelmann (iterate (+++) j (\a. s)) +
                    schnirelmann (iterate (+++) k (\a. s)) >=
                    &1 [sufficient14]
                    proof
                      (FINITE j /\ 0 IN s
                       ==> schnirelmann (iterate (+++) j (\k. s)) >=
                           &1 - (&1 - schnirelmann s) pow CARD j)
                      ==> schnirelmann (iterate (+++) j (\a. s)) +
                          schnirelmann (iterate (+++) k (\a. s)) >=
                          &1 [sufficient15]
                      proof
                        (FINITE k /\ 0 IN s
                         ==> schnirelmann (iterate (+++) k (\k. s)) >=
                             &1 - (&1 - schnirelmann s) pow CARD k)
                        ==> (FINITE j /\ 0 IN s
                             ==> schnirelmann (iterate (+++) j (\k. s)) >=
                                 &1 - (&1 - schnirelmann s) pow CARD j)
                        ==> schnirelmann (iterate (+++) j (\a. s)) +
                            schnirelmann (iterate (+++) k (\a. s)) >=
                            &1 [sufficient16]
                        proof
                          schnirelmann (iterate (+++) k (\k. s)) >=
                          &1 - (&1 - schnirelmann s) pow n
                          ==> schnirelmann (iterate (+++) j (\k. s)) >=
                              &1 - (&1 - schnirelmann s) pow n
                          ==> schnirelmann (iterate (+++) j (\a. s)) +
                              schnirelmann (iterate (+++) k (\a. s)) >=
                              &1 [sufficient17] by MATCH_MP_TAC
                            (REAL_ARITH
                               (parse_term
                                  "a < &1 / &2 ==> y >= &1 - a ==> x >= &1 - a ==> x + y >= &1")), part, part2, given_fact, part3, part4, hyp9, hyp10, hyp11, given_fact;
                        qed by ASM_SIMP_TAC [], part, part2, given_fact, part3, part4, hyp9, hyp10, hyp11, sufficient17;
                      qed by MP_TAC
                        (SPECL [parse_term "k:A->bool"; parse_term "s:num->bool"]
                           SCHNIRELMANN_SUMSET_POW), part, part2, given_fact, part3, part4, hyp9, hyp10, hyp11, sufficient16;
                    qed by MP_TAC
                      (SPECL [parse_term "j:A->bool"; parse_term "s:num->bool"]
                         SCHNIRELMANN_SUMSET_POW), part, part2, given_fact, part3, part4, hyp9, hyp10, hyp11, sufficient15;
                  qed by ASM_SIMP_TAC [SUMSET_0_ITER; IN_INTER], part, part2, given_fact, part3, part4, hyp9, hyp10, hyp11, sufficient14;
                qed by MATCH_MP_TAC SCHNIRELMANN_THEOREM, sufficient13;
              qed by ASM_SIMP_TAC [MONOIDAL_SUMSET; ITERATE_UNION], part, part2, given_fact, part3, part4, hyp9, hyp10, hyp11, sufficient12;
            end;
          qed by RULE_ASSUM_TAC (REWRITE_RULE [GSYM DISJOINT; HAS_SIZE]), part, part2, given_fact, part3, part4, hyp6, hyp7, hyp8, sufficient11;
        end;
      qed by SUBGOAL_THEN
        (parse_term
           "?j k:A->bool. i = j UNION k /\\ j INTER k = {} /\\\n                  j HAS_SIZE n /\\ k HAS_SIZE n")
        (REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)), part, part2, given_fact, part3, part4, first2, second2;
    qed by ANTS_TAC, part, part2, first, second;
  qed by MP_TAC
    (ISPECL [parse_term "&1 - schnirelmann s"; parse_term "&1 / &2"]
       REAL_ARCH_POW_INV), part, part2, sufficient2;
qed by REWRITE_TAC [HAS_SIZE], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A more direct version, without the techicality of 0 and sumsets.          *)
(* ------------------------------------------------------------------------- *)

let SCHNIRELMANN_DIRECT = Miz3_inline.prove
 (`!s. schnirelmann s > &0
       ==> ?k. !n. ?m f. m <= k /\ (!i. i IN 1..m ==> f(i) IN s) /\
                         n = nsum (1..m) f`,
  ("@binding:Examples/schnirelmann.ml:502:4:SCHNIRELMANN_DIRECT:0", {miz|!(s:num->bool).
    (real_gt:real->real->bool)
    ((schnirelmann:(num->bool)->real) (s:num->bool))
    ((real_of_num:num->real)0)
    ==> (?(k:num).
             !(n:num).
                 ?(m:num) (f:num->num).
                     (m:num) <= (k:num) /\
                     (!(i:num).
                          (i:num) IN 1..(m:num)
                          ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                     (n:num) =
                     (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                     (f:num->num)) [1]
proof
  let s be num->bool;
  (real_gt:real->real->bool)
  ((schnirelmann:(num->bool)->real) (s:num->bool))
  ((real_of_num:num->real)0)
  ==> (?(k:num).
           !(n:num).
               ?(m:num) (f:num->num).
                   (m:num) <= (k:num) /\
                   (!(i:num).
                        (i:num) IN 1..(m:num)
                        ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                   (n:num) =
                   (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                   (f:num->num)) [2]
  proof
    assume (real_gt:real->real->bool)
           ((schnirelmann:(num->bool)->real) (s:num->bool))
           ((real_of_num:num->real)0) [3];
    !(n:num).
        1 <= (n:num)
        ==> ((n:num) IN (s:num->bool)) =
            ((n:num) IN 0 INSERT (s:num->bool)) [4]
      from SIMP_TAC [IN_INSERT; LE_1];
    (schnirelmann:(num->bool)->real) (s:num->bool) =
    (schnirelmann:(num->bool)->real) (0 INSERT (s:num->bool)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SCHNIRELMANN_INSENSITIVE),4;
    (real_gt:real->real->bool)
    ((schnirelmann:(num->bool)->real) (s:num->bool)) =
    (real_gt:real->real->bool)
    ((schnirelmann:(num->bool)->real) (0 INSERT (s:num->bool))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),5;
    (real_gt:real->real->bool)
    ((schnirelmann:(num->bool)->real) (s:num->bool))
    ((real_of_num:num->real)0) =
    (real_gt:real->real->bool)
    ((schnirelmann:(num->bool)->real) (0 INSERT (s:num->bool)))
    ((real_of_num:num->real)0) [7]
      by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),6;
    (real_gt:real->real->bool)
    ((schnirelmann:(num->bool)->real) (s:num->bool))
    ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool)
        ((schnirelmann:(num->bool)->real) (0 INSERT (s:num->bool)))
        ((real_of_num:num->real)0) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC EQ_IMP),7;
    (real_gt:real->real->bool)
    ((schnirelmann:(num->bool)->real) (0 INSERT (s:num->bool)))
    ((real_of_num:num->real)0) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,8;
    0 IN 0 INSERT (s:num->bool) /\
    (real_gt:real->real->bool)
    ((schnirelmann:(num->bool)->real) (0 INSERT (s:num->bool)))
    ((real_of_num:num->real)0) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_INSERT]),3,9;
    ?(k:num).
        !(i:num->bool).
            (i:num->bool) HAS_SIZE (k:num)
            ==> (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                ((+++):(num->bool)->(num->bool)->num->bool)
                (i:num->bool)
                (\(a:num). 0 INSERT (s:num->bool)) =
                (:num) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SCHNIRELMANN),3,10;
    !(k:num).
        (!(i:num->bool).
             (i:num->bool) HAS_SIZE (k:num)
             ==> (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                 ((+++):(num->bool)->(num->bool)->num->bool)
                 (i:num->bool)
                 (\(a:num). 0 INSERT (s:num->bool)) =
                 (:num))
        ==> (!(n:num).
                 ?(m:num) (f:num->num).
                     (m:num) <= (k:num) /\
                     (!(i:num).
                          (i:num) IN 1..(m:num)
                          ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                     (n:num) =
                     (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                     (f:num->num)) [12]
    proof
      let k be num;
      !(n:num).
          (n:num) = 0
          ==> (?(m:num) (f:num->num).
                   (m:num) <= 0 /\
                   (!(i:num).
                        (i:num) IN 1..(m:num)
                        ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                   (n:num) =
                   (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                   (f:num->num)) [13]
      proof
        let n be num;
        ?(f:num->num).
            !(i:num).
                1 <= (i:num) /\ (i:num) <= 0
                ==> (f:num->num) (i:num) IN (s:num->bool) [14]
          from REWRITE_TAC [ARITH_RULE (parse_term "~(1 <= i /\\ i <= 0)")];
        ?(f:num->num).
            0 <= 0 /\
            (!(i:num).
                 (i:num) IN 1..0
                 ==> (f:num->num) (i:num) IN (s:num->bool)) /\
            0 = (nsum:(num->bool)->(num->num)->num) (1..0) (f:num->num) [15] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [NSUM_CLAUSES_NUMSEG;
  CARD_CLAUSES;
  EMPTY_SUBSET;
  FINITE_RULES;
  IN_NUMSEG;
  LE_REFL;
  ARITH]),14;
        ?(m:num) (f:num->num).
            (m:num) <= 0 /\
            (!(i:num).
                 (i:num) IN 1..(m:num)
                 ==> (f:num->num) (i:num) IN (s:num->bool)) /\
            0 =
            (nsum:(num->bool)->(num->num)->num) (1..(m:num))
            (f:num->num) [16]
          by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "0")),15;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),16;
      !(n:num).
          (n:num) IN
          (neutral:((num->bool)->(num->bool)->num->bool)->num->bool)
          ((+++):(num->bool)->(num->bool)->num->bool)
          ==> (?(m:num) (f:num->num).
                   (m:num) <= 0 /\
                   (!(i:num).
                        (i:num) IN 1..(m:num)
                        ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                   (n:num) =
                   (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                   (f:num->num)) [17]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NEUTRAL_SUMSET; IN_SING]),13;
      !(n:num).
          (n:num) IN
          (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
          ((+++):(num->bool)->(num->bool)->num->bool)
          {}
          (\(a:num). 0 INSERT (s:num->bool))
          ==> (?(m:num) (f:num->num).
                   (m:num) <= 0 /\
                   (!(i:num).
                        (i:num) IN 1..(m:num)
                        ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                   (n:num) =
                   (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                   (f:num->num)) [18]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ITERATE_CLAUSES; MONOIDAL_SUMSET; FINITE_NUMSEG]),17;
      !(n:num).
          (n:num) IN
          (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
          ((+++):(num->bool)->(num->bool)->num->bool)
          (1..0)
          (\(a:num). 0 INSERT (s:num->bool))
          ==> (?(m:num) (f:num->num).
                   (m:num) <= 0 /\
                   (!(i:num).
                        (i:num) IN 1..(m:num)
                        ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                   (n:num) =
                   (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                   (f:num->num)) [19]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NUMSEG_CLAUSES; ARITH; ARITH_RULE (parse_term "1 <= SUC k")]),18;
      !(k:num).
          (!(n:num).
               (n:num) IN
               (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
               ((+++):(num->bool)->(num->bool)->num->bool)
               (1..(k:num))
               (\(a:num). 0 INSERT (s:num->bool))
               ==> (?(m:num) (f:num->num).
                        (m:num) <= (k:num) /\
                        (!(i:num).
                             (i:num) IN 1..(m:num)
                             ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                        (n:num) =
                        (nsum:(num->bool)->(num->num)->num)
                        (1..(m:num))
                        (f:num->num)))
          ==> (!(n:num).
                   (n:num) IN
                   (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                   ((+++):(num->bool)->(num->bool)->num->bool)
                   (1..(SUC:num->num) (k:num))
                   (\(a:num). 0 INSERT (s:num->bool))
                   ==> (?(m:num) (f:num->num).
                            (m:num) <= (SUC:num->num) (k:num) /\
                            (!(i:num).
                                 (i:num) IN 1..(m:num)
                                 ==> (f:num->num) (i:num) IN
                                     (s:num->bool)) /\
                            (n:num) =
                            (nsum:(num->bool)->(num->num)->num)
                            (1..(m:num))
                            (f:num->num))) [20]
      proof
        let k be num;
        assume !(n:num).
               (n:num) IN
               (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
               ((+++):(num->bool)->(num->bool)->num->bool)
               (1..(k:num))
               (\(a:num). 0 INSERT (s:num->bool))
               ==> (?(m:num) (f:num->num).
                   (m:num) <= (k:num) /\
                   (!(i:num).
                        (i:num) IN 1..(m:num)
                        ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                   (n:num) =
                   (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                   (f:num->num)) [21];
        !(n:num).
            (?(x:num) (y:num).
                 (((x:num) = 0 \/ (x:num) IN (s:num->bool)) /\
                  (y:num) IN
                  (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                  ((+++):(num->bool)->(num->bool)->num->bool)
                  (1..(k:num))
                  (\(a:num). 0 INSERT (s:num->bool))) /\
                 (n:num) = (x:num) + (y:num))
            ==> (?(m:num) (f:num->num).
                     (m:num) <= (SUC:num->num) (k:num) /\
                     (!(i:num).
                          1 <= (i:num) /\ (i:num) <= (m:num)
                          ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                     (n:num) =
                     (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                     (f:num->num)) [22]
        proof
          let n be num;
          !(x:num).
              (?(y:num).
                   (((x:num) = 0 \/ (x:num) IN (s:num->bool)) /\
                    (y:num) IN
                    (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                    ((+++):(num->bool)->(num->bool)->num->bool)
                    (1..(k:num))
                    (\(a:num). 0 INSERT (s:num->bool))) /\
                   (n:num) = (x:num) + (y:num))
              ==> (?(m:num) (f:num->num).
                       (m:num) <= (SUC:num->num) (k:num) /\
                       (!(i:num).
                            1 <= (i:num) /\ (i:num) <= (m:num)
                            ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                       (n:num) =
                       (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                       (f:num->num)) [23]
          proof
            let x be num;
            (x:num) = 0
            ==> (?(y:num).
                     (((x:num) = 0 \/ (x:num) IN (s:num->bool)) /\
                      (y:num) IN
                      (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                      ((+++):(num->bool)->(num->bool)->num->bool)
                      (1..(k:num))
                      (\(a:num). 0 INSERT (s:num->bool))) /\
                     (n:num) = (x:num) + (y:num))
            ==> (?(m:num) (f:num->num).
                     (m:num) <= (SUC:num->num) (k:num) /\
                     (!(i:num).
                          1 <= (i:num) /\ (i:num) <= (m:num)
                          ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                     (n:num) =
                     (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                     (f:num->num)) [24]
            proof
              assume (x:num) = 0 [25];
              (?(y:num).
                   (y:num) IN
                   (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                   ((+++):(num->bool)->(num->bool)->num->bool)
                   (1..(k:num))
                   (\(a:num). 0 INSERT (s:num->bool)) /\
                   (n:num) = (y:num))
              ==> (?(m:num) (f:num->num).
                       (m:num) <= (SUC:num->num) (k:num) /\
                       (!(i:num).
                            1 <= (i:num) /\ (i:num) <= (m:num)
                            ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                       (n:num) =
                       (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                       (f:num->num)) [26]
                by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [IN_NUMSEG; ARITH_RULE (parse_term "x <= k ==> x <= SUC k")]),21,25;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES]),21,25,26;
            ~((x:num) = 0)
            ==> (?(y:num).
                     (((x:num) = 0 \/ (x:num) IN (s:num->bool)) /\
                      (y:num) IN
                      (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                      ((+++):(num->bool)->(num->bool)->num->bool)
                      (1..(k:num))
                      (\(a:num). 0 INSERT (s:num->bool))) /\
                     (n:num) = (x:num) + (y:num))
            ==> (?(m:num) (f:num->num).
                     (m:num) <= (SUC:num->num) (k:num) /\
                     (!(i:num).
                          1 <= (i:num) /\ (i:num) <= (m:num)
                          ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                     (n:num) =
                     (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                     (f:num->num)) [27]
            proof
              assume ~((x:num) = 0) [28];
              !(y:num).
                  (n:num) = (x:num) + (y:num)
                  ==> (y:num) IN
                      (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                      ((+++):(num->bool)->(num->bool)->num->bool)
                      (1..(k:num))
                      (\(a:num). 0 INSERT (s:num->bool))
                  ==> (x:num) IN (s:num->bool)
                  ==> (?(m:num) (f:num->num).
                           (m:num) <= (SUC:num->num) (k:num) /\
                           (!(i:num).
                                1 <= (i:num) /\ (i:num) <= (m:num)
                                ==> (f:num->num) (i:num) IN
                                    (s:num->bool)) /\
                           (n:num) =
                           (nsum:(num->bool)->(num->num)->num)
                           (1..(m:num))
                           (f:num->num)) [29]
              proof
                let y be num;
                assume (n:num) = (x:num) + (y:num) [30];
                assume (y:num) IN
                       (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                       ((+++):(num->bool)->(num->bool)->num->bool)
                       (1..(k:num))
                       (\(a:num). 0 INSERT (s:num->bool)) [31];
                assume (x:num) IN (s:num->bool) [32];
                !(m:num) (f:num->num).
                    (m:num) <= (k:num) /\
                    (!(i:num).
                         (i:num) IN 1..(m:num)
                         ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                    (y:num) =
                    (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                    (f:num->num)
                    ==> (?(m:num) (f:num->num).
                             (m:num) <= (SUC:num->num) (k:num) /\
                             (!(i:num).
                                  1 <= (i:num) /\ (i:num) <= (m:num)
                                  ==> (f:num->num) (i:num) IN
                                      (s:num->bool)) /\
                             (x:num) + (y:num) =
                             (nsum:(num->bool)->(num->num)->num)
                             (1..(m:num))
                             (f:num->num)) [33]
                proof
                  let m be num;
                  let f be num->num;
                  (y:num) =
                  (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                  (f:num->num)
                  ==> (!(i:num).
                           (i:num) IN 1..(m:num)
                           ==> (f:num->num) (i:num) IN (s:num->bool))
                  ==> (m:num) <= (k:num)
                  ==> (?(m:num) (f:num->num).
                           (m:num) <= (SUC:num->num) (k:num) /\
                           (!(i:num).
                                1 <= (i:num) /\ (i:num) <= (m:num)
                                ==> (f:num->num) (i:num) IN
                                    (s:num->bool)) /\
                           (x:num) + (y:num) =
                           (nsum:(num->bool)->(num->num)->num)
                           (1..(m:num))
                           (f:num->num)) [34]
                  proof
                    assume (y:num) =
                           (nsum:(num->bool)->(num->num)->num)
                           (1..(m:num))
                           (f:num->num) [35];
                    assume !(i:num).
                               (i:num) IN 1..(m:num)
                               ==> (f:num->num) (i:num) IN
                                   (s:num->bool) [36];
                    assume (m:num) <= (k:num) [37];
                    !(i:num).
                        1 <= (i:num) /\
                        ((i:num) = (SUC:num->num) (m:num) \/
                         (i:num) <= (m:num))
                        ==> (if (i:num) = (SUC:num->num) (m:num)
                             then (x:num)
                             else (f:num->num) (i:num)) IN
                            (s:num->bool) [38]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "~(SUC n <= n)"); IN_NUMSEG]),28,32,31,30,37,36,35;
                    !(x':num).
                        (x':num) IN 1..(m:num)
                        ==> (f:num->num) (x':num) =
                            (\(i:num).
                                 if (i:num) = (SUC:num->num) (m:num)
                                 then (x:num)
                                 else (f:num->num) (i:num))
                            (x':num) [39]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "~(SUC n <= n)"); IN_NUMSEG])),28,32,31,30,37,36,35;
                    (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                    (f:num->num) =
                    (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                    (\(i:num).
                         if (i:num) = (SUC:num->num) (m:num)
                         then (x:num)
                         else (f:num->num) (i:num)) [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NSUM_EQ),28,32,31,30,37,36,35,39;
                    (x:num) +
                    (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                    (f:num->num) =
                    (x:num) +
                    (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                    (\(i:num).
                         if (i:num) = (SUC:num->num) (m:num)
                         then (x:num)
                         else (f:num->num) (i:num)) [41]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),28,32,31,30,37,36,35,40;
                    (x:num) +
                    (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                    (f:num->num) =
                    (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                    (\(i:num).
                         if (i:num) = (SUC:num->num) (m:num)
                         then (x:num)
                         else (f:num->num) (i:num)) +
                    (x:num) [42]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [ADD_SYM]),28,32,31,30,37,36,35,41;
                    (x:num) +
                    (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                    (f:num->num) =
                    (if 1 = (SUC:num->num) (m:num) \/ 1 <= (m:num)
                     then (nsum:(num->bool)->(num->num)->num)
                          (1..(m:num))
                          (\(i:num).
                               if (i:num) = (SUC:num->num) (m:num)
                               then (x:num)
                               else (f:num->num) (i:num)) +
                          (x:num)
                     else (nsum:(num->bool)->(num->num)->num)
                          (1..(m:num))
                          (\(i:num).
                               if (i:num) = (SUC:num->num) (m:num)
                               then (x:num)
                               else (f:num->num) (i:num))) [43]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 = SUC m \\/ 1 <= m")]),28,32,31,30,37,36,35,42;
                    (!(i:num).
                         1 <= (i:num) /\
                         ((i:num) = (SUC:num->num) (m:num) \/
                          (i:num) <= (m:num))
                         ==> (if (i:num) = (SUC:num->num) (m:num)
                              then (x:num)
                              else (f:num->num) (i:num)) IN
                             (s:num->bool)) /\
                    (x:num) +
                    (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                    (f:num->num) =
                    (if 1 = (SUC:num->num) (m:num) \/ 1 <= (m:num)
                     then (nsum:(num->bool)->(num->num)->num)
                          (1..(m:num))
                          (\(i:num).
                               if (i:num) = (SUC:num->num) (m:num)
                               then (x:num)
                               else (f:num->num) (i:num)) +
                          (x:num)
                     else (nsum:(num->bool)->(num->num)->num)
                          (1..(m:num))
                          (\(i:num).
                               if (i:num) = (SUC:num->num) (m:num)
                               then (x:num)
                               else (f:num->num) (i:num))) [44]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),28,32,31,30,37,36,35,38,43;
                    (SUC:num->num) (m:num) <= (SUC:num->num) (k:num) /\
                    (!(i:num).
                         1 <= (i:num) /\
                         (i:num) <= (SUC:num->num) (m:num)
                         ==> (\(i:num).
                                  if (i:num) = (SUC:num->num) (m:num)
                                  then (x:num)
                                  else (f:num->num) (i:num))
                             (i:num) IN
                             (s:num->bool)) /\
                    (x:num) + (y:num) =
                    (nsum:(num->bool)->(num->num)->num)
                    (1..(SUC:num->num) (m:num))
                    (\(i:num).
                         if (i:num) = (SUC:num->num) (m:num)
                         then (x:num)
                         else (f:num->num) (i:num)) [45]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LE_SUC; LE; NSUM_CLAUSES_NUMSEG])),28,32,31,30,37,36,35,44;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "SUC m"; parse_term "\\i. if i = SUC m then x:num else f i"]),28,32,31,30,37,36,35,45;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),28,32,31,30,34;
                ((y:num) IN
                 (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                 ((+++):(num->bool)->(num->bool)->num->bool)
                 (1..(k:num))
                 (\(a:num). 0 INSERT (s:num->bool))
                 ==> (?(m:num) (f:num->num).
                          (m:num) <= (k:num) /\
                          (!(i:num).
                               (i:num) IN 1..(m:num)
                               ==> (f:num->num) (i:num) IN
                                   (s:num->bool)) /\
                          (y:num) =
                          (nsum:(num->bool)->(num->num)->num)
                          (1..(m:num))
                          (f:num->num)))
                ==> (?(m:num) (f:num->num).
                         (m:num) <= (SUC:num->num) (k:num) /\
                         (!(i:num).
                              1 <= (i:num) /\ (i:num) <= (m:num)
                              ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                         (n:num) =
                         (nsum:(num->bool)->(num->num)->num)
                         (1..(m:num))
                         (f:num->num)) [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),28,32,31,30,33;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "y:num")))),21,28,32,31,30,46;
              (?(y:num).
                   ((x:num) IN (s:num->bool) /\
                    (y:num) IN
                    (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                    ((+++):(num->bool)->(num->bool)->num->bool)
                    (1..(k:num))
                    (\(a:num). 0 INSERT (s:num->bool))) /\
                   (n:num) = (x:num) + (y:num))
              ==> (?(m:num) (f:num->num).
                       (m:num) <= (SUC:num->num) (k:num) /\
                       (!(i:num).
                            1 <= (i:num) /\ (i:num) <= (m:num)
                            ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                       (n:num) =
                       (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                       (f:num->num)) [47]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "y:num") STRIP_ASSUME_TAC)),21,28,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES]),21,28,47;
          qed
            by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "x = 0")),21,24,27;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:num") MP_TAC)),21,23;
        !(n:num).
            (n:num) IN
            {(x:num) + (y:num) | (x:num) IN 0 INSERT (s:num->bool) /\
                                 (y:num) IN
                                 (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                                 ((+++):(num->bool)->(num->bool)->num->bool)
                                 (1..(k:num))
                                 (\(a:num). 0 INSERT (s:num->bool))}
            ==> (?(m:num) (f:num->num).
                     (m:num) <= (SUC:num->num) (k:num) /\
                     (!(i:num).
                          1 <= (i:num) /\ (i:num) <= (m:num)
                          ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                     (n:num) =
                     (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                     (f:num->num)) [48]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_INSERT]),21,22;
        !(n:num).
            (n:num) IN
            0 INSERT (s:num->bool) +++
            (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
            ((+++):(num->bool)->(num->bool)->num->bool)
            (1..(k:num))
            (\(a:num). 0 INSERT (s:num->bool))
            ==> (?(m:num) (f:num->num).
                     (m:num) <= (SUC:num->num) (k:num) /\
                     (!(i:num).
                          1 <= (i:num) /\ (i:num) <= (m:num)
                          ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                     (n:num) =
                     (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                     (f:num->num)) [49]
          by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [sumset]),21,48;
        !(n:num).
            (n:num) IN
            (if (SUC:num->num) (k:num) IN 1..(k:num)
             then (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                  ((+++):(num->bool)->(num->bool)->num->bool)
                  (1..(k:num))
                  (\(a:num). 0 INSERT (s:num->bool))
             else 0 INSERT (s:num->bool) +++
                  (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                  ((+++):(num->bool)->(num->bool)->num->bool)
                  (1..(k:num))
                  (\(a:num). 0 INSERT (s:num->bool)))
            ==> (?(m:num) (f:num->num).
                     (m:num) <= (SUC:num->num) (k:num) /\
                     (!(i:num).
                          (i:num) IN 1..(m:num)
                          ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                     (n:num) =
                     (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                     (f:num->num)) [50]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_NUMSEG; ARITH_RULE (parse_term "~(SUC n <= n)")]),21,49;
        !(n:num).
            (n:num) IN
            (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
            ((+++):(num->bool)->(num->bool)->num->bool)
            ((SUC:num->num) (k:num) INSERT (1..(k:num)))
            (\(a:num). 0 INSERT (s:num->bool))
            ==> (?(m:num) (f:num->num).
                     (m:num) <= (SUC:num->num) (k:num) /\
                     (!(i:num).
                          (i:num) IN 1..(m:num)
                          ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                     (n:num) =
                     (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                     (f:num->num)) [51]
          by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [ITERATE_CLAUSES; MONOIDAL_SUMSET; FINITE_NUMSEG]),21,50;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [NUMSEG_CLAUSES; ARITH; ARITH_RULE (parse_term "1 <= SUC k")]),21,51;
      !(k:num) (n:num).
          (n:num) IN
          (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
          ((+++):(num->bool)->(num->bool)->num->bool)
          (1..(k:num))
          (\(a:num). 0 INSERT (s:num->bool))
          ==> (?(m:num) (f:num->num).
                   (m:num) <= (k:num) /\
                   (!(i:num).
                        (i:num) IN 1..(m:num)
                        ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                   (n:num) =
                   (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                   (f:num->num)) [52]
        by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),19,20;
      !(n:num).
          (n:num) IN
          (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
          ((+++):(num->bool)->(num->bool)->num->bool)
          (1..(k:num))
          (\(a:num). 0 INSERT (s:num->bool))
          ==> (?(m:num) (f:num->num).
                   (m:num) <= (k:num) /\
                   (!(i:num).
                        (i:num) IN 1..(m:num)
                        ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                   (n:num) =
                   (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                   (f:num->num)) [53]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "k:num"), (parse_term "k:num"))),3,52;
      (!(x:num).
           (x:num) IN
           (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
           ((+++):(num->bool)->(num->bool)->num->bool)
           (1..(k:num))
           (\(a:num). 0 INSERT (s:num->bool)))
      ==> (!(n:num).
               ?(m:num) (f:num->num).
                   (m:num) <= (k:num) /\
                   (!(i:num).
                        (i:num) IN 1..(m:num)
                        ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                   (n:num) =
                   (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                   (f:num->num)) [54]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_FORALL),3,53;
      (1..(k:num) HAS_SIZE (k:num)
       ==> (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
           ((+++):(num->bool)->(num->bool)->num->bool)
           (1..(k:num))
           (\(a:num). 0 INSERT (s:num->bool)) =
           (:num))
      ==> (!(n:num).
               ?(m:num) (f:num->num).
                   (m:num) <= (k:num) /\
                   (!(i:num).
                        (i:num) IN 1..(m:num)
                        ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                   (n:num) =
                   (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                   (f:num->num)) [55]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; HAS_SIZE_NUMSEG_1; IN_UNIV]),3,54;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "1..k")))),3,55;
    (?(k:num).
         !(i:num->bool).
             (i:num->bool) HAS_SIZE (k:num)
             ==> (iterate:((num->bool)->(num->bool)->num->bool)->(num->bool)->(num->num->bool)->num->bool)
                 ((+++):(num->bool)->(num->bool)->num->bool)
                 (i:num->bool)
                 (\(a:num). 0 INSERT (s:num->bool)) =
                 (:num))
    ==> (?(k:num).
             !(n:num).
                 ?(m:num) (f:num->num).
                     (m:num) <= (k:num) /\
                     (!(i:num).
                          (i:num) IN 1..(m:num)
                          ==> (f:num->num) (i:num) IN (s:num->bool)) /\
                     (n:num) =
                     (nsum:(num->bool)->(num->num)->num) (1..(m:num))
                     (f:num->num)) [56]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),3,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "?k. !i:num->bool.\n           i HAS_SIZE k ==> iterate (+++) i (\\a. 0 INSERT s) = (:num)")
  MP_TAC),3,11,56;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ========================================================================= *)
(* Independence of the parallel postulate. The statement and some ideas are  *)
(* taken from Tim Makarios's MSc thesis "A mechanical verification of the    *)
(* independence of Tarski's Euclidean axiom".                                *)
(*                                                                           *)
(* In the file Multivariate/tarski.ml it is shown that all 11 of Tarski's    *)
(* axioms for geometry hold for the Euclidean plane `:real^2`, with          *)
(* betweenness and congruence of segments as:                                *)
(*                                                                           *)
(*      B x y z  <=> between y (x,z)                                         *)
(*      ab == pq <=> dist(a,b) = dist(p,q)                                   *)
(*                                                                           *)
(* The present file shows that the Klein model of the hyperbolic plane (type *)
(* `:plane`) satisfies all Tarski's axioms except that it satisfies the      *)
(* negation of the Euclidean axiom (10), with betweenness and congruence of  *)
(* segments as:                                                              *)
(*                                                                           *)
(*      B x y z  <=> pbetween y (x,z)                                        *)
(*      ab == pq <=> pdist(a,b) = pdist(p,q)                                 *)
(*                                                                           *)
(* Collectively, these two results show that the Euclidean axiom is          *)
(* independent of the others. For more references regarding Tarski's axioms  *)
(* for geometry see "http://en.wikipedia.org/wiki/Tarski's_axioms".          *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;
needs "Multivariate/tarski.ml";;

(* ------------------------------------------------------------------------- *)
(* The semimetric we will use, directly on real^N first. Choose a sensible   *)
(* default outside unit ball so some handy theorems become unconditional.    *)
(* ------------------------------------------------------------------------- *)

let ddist = new_definition
 `ddist(x:real^N,y:real^N) =
    if norm(x) < &1 /\ norm(y) < &1 then
     (&1 - x dot y) pow 2 / ((&1 - norm(x) pow 2) * (&1 - norm(y) pow 2)) - &1
    else dist(x,y)`;;

let DDIST_INCREASES_ONLINE = Miz3_inline.prove
 (`!a b x:real^N.
      norm a < &1 /\ norm b < &1 /\ norm x < &1 /\ between x (a,b) /\ ~(x = b)
      ==> ddist(a,x) < ddist(a,b)`,
  ("@binding:100/independence.ml:40:4:DDIST_INCREASES_ONLINE:0", {miz|!(a :real^N) b x.
    real_lt (vector_norm (a :real^N)) (real_of_num 1) /\
    real_lt (vector_norm b) (real_of_num 1) /\
    real_lt (vector_norm x) (real_of_num 1) /\
    between x ((a :real^N),b) /\
    ~(x = b)
    ==> real_lt (ddist ((a :real^N),x)) (ddist ((a :real^N),b)) [1]
proof
  !(x :real^N) a b.
      ~((x :real^N) = b)
      ==> between (x :real^N) (a,b)
      ==> real_lt (vector_norm (x :real^N)) (real_of_num 1)
      ==> real_lt (vector_norm b) (real_of_num 1)
      ==> real_lt (vector_norm a) (real_of_num 1)
      ==> real_lt (ddist (a,(x :real^N))) (ddist (a,b)) [2]
  proof
    let x a b be real^N;
    assume ~(x = b) [3];
    assume between x (a,b) [4];
    assume real_lt (vector_norm x) (real_of_num 1) [5];
    assume real_lt (vector_norm b) (real_of_num 1) [6];
    assume real_lt (vector_norm a) (real_of_num 1) [7];
    b = a ==> real_lt (ddist (a,x)) (ddist (a,b)) [8]
    proof
      assume b = a [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [BETWEEN_REFL_EQ]),7,6,5,4,3,9;
    ~(b = a) ==> real_lt (ddist (a,x)) (ddist (a,b)) [10]
    proof
      assume ~(b = a) [11];
      real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
      real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
      real_lt (real_pow (vector_norm x) 2) (real_of_num 1) [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ABS_SQUARE_LT_1; REAL_ABS_NORM]),7,6,5,4,3,11;
      real_le (real_of_num 0) (vector_norm a) /\
      real_lt (vector_norm a) (real_of_num 1) /\
      real_le (real_of_num 0) (vector_norm b) /\
      real_lt (vector_norm b) (real_of_num 1) [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [NORM_POS_LE]),7,6,5,4,3,11;
      real_lt (real_mul (vector_norm a) (vector_norm b))
      (real_mul (real_of_num 1) (real_of_num 1)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL2),7,6,5,4,3,11,13;
      real_lt (real_mul (vector_norm a) (vector_norm b))
      (real_of_num 1) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]),7,6,5,4,3,11,14;
      real_lt (a dot b) (real_of_num 1) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [REAL_LET_TRANS; NORM_CAUCHY_SCHWARZ]
     (parse_term "norm(x) * norm(y) < &1 ==> (x:real^N) dot y < &1"))),7,6,5,4,3,11,15;
      real_le (real_of_num 0) (vector_norm a) /\
      real_lt (vector_norm a) (real_of_num 1) /\
      real_le (real_of_num 0) (vector_norm x) /\
      real_lt (vector_norm x) (real_of_num 1) [17]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [NORM_POS_LE]),7,6,5,4,3,11;
      real_lt (real_mul (vector_norm a) (vector_norm x))
      (real_mul (real_of_num 1) (real_of_num 1)) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL2),7,6,5,4,3,11,17;
      real_lt (real_mul (vector_norm a) (vector_norm x))
      (real_of_num 1) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]),7,6,5,4,3,11,18;
      real_lt (a dot x) (real_of_num 1) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [REAL_LET_TRANS; NORM_CAUCHY_SCHWARZ]
     (parse_term "norm(x) * norm(y) < &1 ==> (x:real^N) dot y < &1"))),7,6,5,4,3,11,19;
      real_lt (a dot b) (real_of_num 1) /\
      real_lt (a dot x) (real_of_num 1) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,11,16,20;
      !u.
          real_le (real_of_num 0) u /\
          real_le u (real_of_num 1) /\
          x = vector_add (real_sub (real_of_num 1) u % a) (u % b)
          ==> real_lt (a dot b) (real_of_num 1) /\
              real_lt (a dot x) (real_of_num 1)
          ==> real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
              real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
              real_lt (real_pow (vector_norm x) 2) (real_of_num 1)
          ==> real_lt
              (real_mul
               (real_pow (real_sub (real_of_num 1) (a dot x)) 2)
              (real_sub (real_of_num 1) (real_pow (vector_norm b) 2)))
              (real_mul
               (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
              (real_sub (real_of_num 1) (real_pow (vector_norm x) 2))) [22]
      proof
        let u be real;
        u = (real_of_num 1)
        ==> real_le (real_of_num 0) u /\
            real_le u (real_of_num 1) /\
            x = vector_add (real_sub (real_of_num 1) u % a) (u % b)
        ==> real_lt (a dot b) (real_of_num 1) /\
            real_lt (a dot x) (real_of_num 1)
        ==> real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
            real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
            real_lt (real_pow (vector_norm x) 2) (real_of_num 1)
        ==> real_lt
            (real_mul (real_pow (real_sub (real_of_num 1) (a dot x)) 2)
            (real_sub (real_of_num 1) (real_pow (vector_norm b) 2)))
            (real_mul (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
            (real_sub (real_of_num 1) (real_pow (vector_norm x) 2))) [23]
        proof
          assume u = (real_of_num 1) [24];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [VECTOR_ARITH (parse_term "(&1 - &1) % a + &1 % b:real^N = b")]),7,6,5,3,11,24;
        ~(u = (real_of_num 1))
        ==> real_le (real_of_num 0) u /\
            real_le u (real_of_num 1) /\
            x = vector_add (real_sub (real_of_num 1) u % a) (u % b)
        ==> real_lt (a dot b) (real_of_num 1) /\
            real_lt (a dot x) (real_of_num 1)
        ==> real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
            real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
            real_lt (real_pow (vector_norm x) 2) (real_of_num 1)
        ==> real_lt
            (real_mul (real_pow (real_sub (real_of_num 1) (a dot x)) 2)
            (real_sub (real_of_num 1) (real_pow (vector_norm b) 2)))
            (real_mul (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
            (real_sub (real_of_num 1) (real_pow (vector_norm x) 2))) [25]
        proof
          assume ~(u = (real_of_num 1)) [26];
          x = vector_add (real_sub (real_of_num 1) u % a) (u % b)
          ==> real_le u (real_of_num 1)
          ==> real_le (real_of_num 0) u
          ==> real_lt (a dot b) (real_of_num 1) /\
              real_lt
              (a dot
               vector_add (real_sub (real_of_num 1) u % a) (u % b))
              (real_of_num 1)
          ==> real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
              real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
              real_lt
              (real_pow
               (vector_norm
               (vector_add (real_sub (real_of_num 1) u % a) (u % b)))
              2)
              (real_of_num 1)
          ==> real_lt
              (real_mul
               (real_pow
                (real_sub (real_of_num 1)
                (a dot
                 vector_add (real_sub (real_of_num 1) u % a) (u % b)))
               2)
              (real_sub (real_of_num 1) (real_pow (vector_norm b) 2)))
              (real_mul
               (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
              (real_sub (real_of_num 1)
              (real_pow
               (vector_norm
               (vector_add (real_sub (real_of_num 1) u % a) (u % b)))
              2))) [27]
          proof
            assume x =
                   vector_add (real_sub (real_of_num 1) u % a) (u % b) [28];
            assume real_le u (real_of_num 1) [29];
            assume real_le (real_of_num 0) u [30];
            !c.
                vector_sub b a = c
                ==> real_lt (a dot b) (real_of_num 1) /\
                    real_lt (a dot vector_add a (u % c))
                    (real_of_num 1)
                ==> real_lt (real_pow (vector_norm a) 2)
                    (real_of_num 1) /\
                    real_lt (real_pow (vector_norm b) 2)
                    (real_of_num 1) /\
                    real_lt
                    (real_pow (vector_norm (vector_add a (u % c))) 2)
                    (real_of_num 1)
                ==> real_lt
                    (real_mul
                     (real_pow
                      (real_sub (real_of_num 1)
                      (a dot vector_add a (u % c)))
                     2)
                    (real_sub (real_of_num 1)
                    (real_pow (vector_norm b) 2)))
                    (real_mul
                     (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
                    (real_sub (real_of_num 1)
                    (real_pow (vector_norm (vector_add a (u % c))) 2))) [31]
            proof
              let c be real^N;
              assume vector_sub b a = c [32];
              b = vector_add a (vector_sub b a) [33]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (VECTOR_ARITH_TAC),7,6,5,3,11,26,30,29,28,32;
              b = vector_add a c [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "c"),7,6,5,3,11,26,30,29,28,32,33;
              vector_sub (vector_add a c) a = c
              ==> x =
                  vector_add (real_sub (real_of_num 1) u % a)
                  (u % vector_add a c)
              ==> real_le u (real_of_num 1)
              ==> real_le (real_of_num 0) u
              ==> ~(u = (real_of_num 1))
              ==> ~(vector_add a c = a)
              ==> ~(x = vector_add a c)
              ==> real_lt (vector_norm x) (real_of_num 1)
              ==> real_lt (vector_norm (vector_add a c))
                  (real_of_num 1)
              ==> real_lt (a dot vector_add a c) (real_of_num 1) /\
                  real_lt (a dot vector_add a (u % c)) (real_of_num 1)
              ==> real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
                  real_lt (real_pow (vector_norm (vector_add a c)) 2)
                  (real_of_num 1) /\
                  real_lt
                  (real_pow (vector_norm (vector_add a (u % c))) 2)
                  (real_of_num 1)
              ==> real_lt
                  (real_mul
                   (real_pow
                    (real_sub (real_of_num 1)
                    (a dot vector_add a (u % c)))
                   2)
                  (real_sub (real_of_num 1)
                  (real_pow (vector_norm (vector_add a c)) 2)))
                  (real_mul
                   (real_pow
                    (real_sub (real_of_num 1) (a dot vector_add a c))
                   2)
                  (real_sub (real_of_num 1)
                  (real_pow (vector_norm (vector_add a (u % c))) 2))) [35]
              proof
                assume vector_sub (vector_add a c) a = c [36];
                assume x =
                       vector_add (real_sub (real_of_num 1) u % a)
                       (u % vector_add a c) [37];
                assume real_le u (real_of_num 1) [38];
                assume real_le (real_of_num 0) u [39];
                assume ~(u = (real_of_num 1)) [40];
                assume ~(vector_add a c = a) [41];
                assume ~(x = vector_add a c) [42];
                assume real_lt (vector_norm x) (real_of_num 1) [43];
                assume real_lt (vector_norm (vector_add a c))
                       (real_of_num 1) [44];
                vector_sub (vector_add a c) a = c
                ==> x =
                    vector_add (real_sub (real_of_num 1) u % a)
                    (u % vector_add a c)
                ==> real_le u (real_of_num 1)
                ==> real_le (real_of_num 0) u
                ==> ~(u = (real_of_num 1))
                ==> ~(c = vec 0)
                ==> real_lt (a dot vector_add a c) (real_of_num 1) /\
                    real_lt (a dot vector_add a (u % c))
                    (real_of_num 1)
                ==> real_lt (real_pow (vector_norm a) 2)
                    (real_of_num 1) /\
                    real_lt (real_pow (vector_norm (vector_add a c)) 2)
                    (real_of_num 1) /\
                    real_lt
                    (real_pow (vector_norm (vector_add a (u % c))) 2)
                    (real_of_num 1)
                ==> real_lt
                    (real_mul
                     (real_pow
                      (real_sub (real_of_num 1)
                      (a dot vector_add a (u % c)))
                     2)
                    (real_sub (real_of_num 1)
                    (real_pow (vector_norm (vector_add a c)) 2)))
                    (real_mul
                     (real_pow
                      (real_sub (real_of_num 1) (a dot vector_add a c))
                     2)
                    (real_sub (real_of_num 1)
                    (real_pow (vector_norm (vector_add a (u % c))) 2))) [45]
                proof
                  assume vector_sub (vector_add a c) a = c [46];
                  assume x =
                         vector_add (real_sub (real_of_num 1) u % a)
                         (u % vector_add a c) [47];
                  assume real_le u (real_of_num 1) [48];
                  assume real_le (real_of_num 0) u [49];
                  assume ~(u = (real_of_num 1)) [50];
                  assume ~(c = vec 0) [51];
                  real_lt
                  (real_add (a dot a)
                  (real_add
                   (real_mul (real_of_num 2) (real_mul u (a dot c)))
                  (real_mul u (real_mul u (c dot c)))))
                  (real_of_num 1)
                  ==> real_lt
                      (real_add (a dot a)
                      (real_add (real_mul (real_of_num 2) (a dot c))
                      (c dot c)))
                      (real_of_num 1)
                  ==> real_lt (a dot a) (real_of_num 1)
                  ==> real_lt
                      (real_add (a dot a) (real_mul u (a dot c)))
                      (real_of_num 1)
                  ==> real_lt (real_add (a dot a) (a dot c))
                      (real_of_num 1)
                  ==> real_lt
                      (real_mul
                       (real_pow
                        (real_sub (real_of_num 1)
                        (real_add (a dot a) (real_mul u (a dot c))))
                       2)
                      (real_sub (real_of_num 1)
                      (real_add (a dot a)
                      (real_add (real_mul (real_of_num 2) (a dot c))
                      (c dot c)))))
                      (real_mul
                       (real_pow
                        (real_sub (real_of_num 1)
                        (real_add (a dot a) (a dot c)))
                       2)
                      (real_sub (real_of_num 1)
                      (real_add (a dot a)
                      (real_add
                       (real_mul (real_of_num 2)
                       (real_mul u (a dot c)))
                      (real_mul u (real_mul u (c dot c))))))) [52]
                  proof
                    assume real_lt
                           (real_add (a dot a)
                           (real_add
                            (real_mul (real_of_num 2)
                            (real_mul u (a dot c)))
                           (real_mul u (real_mul u (c dot c)))))
                           (real_of_num 1) [53];
                    assume real_lt
                           (real_add (a dot a)
                           (real_add
                            (real_mul (real_of_num 2) (a dot c))
                           (c dot c)))
                           (real_of_num 1) [54];
                    assume real_lt (a dot a) (real_of_num 1) [55];
                    assume real_lt
                           (real_add (a dot a) (real_mul u (a dot c)))
                           (real_of_num 1) [56];
                    assume real_lt (real_add (a dot a) (a dot c))
                           (real_of_num 1) [57];
                    real_lt (real_of_num 0)
                    (real_sub (real_sub (real_of_num 1) (a dot a))
                    (real_mul (a dot c) u)) [58]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_REAL_ARITH_TAC),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53;
                    real_lt (real_of_num 0)
                    (real_sub (real_of_num 1) (a dot a)) /\
                    real_lt (real_of_num 0) (c dot c) [59]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [DOT_POS_LT; REAL_SUB_LT]),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53;
                    real_lt (real_of_num 0)
                    (real_mul (real_sub (real_of_num 1) (a dot a))
                    (c dot c)) [60]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53,59;
                    real_lt (real_of_num 0)
                    (real_mul (real_sub (real_of_num 1) (a dot a))
                    (c dot c)) /\
                    real_le (real_of_num 0) (real_pow (a dot c) 2) [61]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_POW_2]),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53,60;
                    real_lt (real_of_num 0)
                    (real_add
                     (real_mul (real_sub (real_of_num 1) (a dot a))
                     (c dot c))
                    (real_pow (a dot c) 2)) [62]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_ADD),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53,61;
                    real_lt (real_of_num 0)
                    (real_sub (real_of_num 1) u) [63]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_REAL_ARITH_TAC),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53;
                    real_lt (real_of_num 0)
                    (real_mul
                     (real_sub (real_sub (real_of_num 1) (a dot a))
                     (real_mul (a dot c) u))
                    (real_mul
                     (real_add
                      (real_mul (real_sub (real_of_num 1) (a dot a))
                      (c dot c))
                     (real_pow (a dot c) 2))
                    (real_sub (real_of_num 1) u))) [64]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT (then_ (MATCH_MP_TAC REAL_LT_MUL) CONJ_TAC)),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53,58,62,63;
                    real_le (real_of_num 0)
                    (real_sub (real_sub (real_of_num 1) (a dot a))
                    (a dot c)) [65]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_REAL_ARITH_TAC),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53;
                    real_le (real_of_num 0)
                    (real_add
                     (real_mul (real_sub (real_of_num 1) (a dot a))
                     (c dot c))
                    (real_pow (a dot c) 2)) [66]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRY (MATCH_MP_TAC REAL_LT_IMP_LE)),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53,62;
                    real_le (real_of_num 0)
                    (real_sub (real_of_num 1) u) [67]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_REAL_ARITH_TAC),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53;
                    real_le (real_of_num 0)
                    (real_mul
                     (real_sub (real_sub (real_of_num 1) (a dot a))
                     (a dot c))
                    (real_mul
                     (real_add
                      (real_mul (real_sub (real_of_num 1) (a dot a))
                      (c dot c))
                     (real_pow (a dot c) 2))
                    (real_mul (real_sub (real_of_num 1) u) u))) [68]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT (then_ (MATCH_MP_TAC REAL_LE_MUL) CONJ_TAC)),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53,65,66,67,49;
                    real_lt (real_of_num 0)
                    (real_mul
                     (real_sub (real_sub (real_of_num 1) (a dot a))
                     (real_mul (a dot c) u))
                    (real_mul
                     (real_add
                      (real_mul (real_sub (real_of_num 1) (a dot a))
                      (c dot c))
                     (real_pow (a dot c) 2))
                    (real_sub (real_of_num 1) u))) /\
                    real_le (real_of_num 0)
                    (real_mul
                     (real_sub (real_sub (real_of_num 1) (a dot a))
                     (a dot c))
                    (real_mul
                     (real_add
                      (real_mul (real_sub (real_of_num 1) (a dot a))
                      (c dot c))
                     (real_pow (a dot c) 2))
                    (real_mul (real_sub (real_of_num 1) u) u))) [69]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53,64,68;
                    real_lt (real_of_num 0)
                    (real_add
                     (real_mul
                      (real_sub (real_sub (real_of_num 1) (a dot a))
                      (real_mul (a dot c) u))
                     (real_mul
                      (real_add
                       (real_mul (real_sub (real_of_num 1) (a dot a))
                       (c dot c))
                      (real_pow (a dot c) 2))
                     (real_sub (real_of_num 1) u)))
                    (real_mul
                     (real_sub (real_sub (real_of_num 1) (a dot a))
                     (a dot c))
                    (real_mul
                     (real_add
                      (real_mul (real_sub (real_of_num 1) (a dot a))
                      (c dot c))
                     (real_pow (a dot c) 2))
                    (real_mul (real_sub (real_of_num 1) u) u)))) [70]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_ADD),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53,69;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(&1 - (a + x * b)) pow 2 * (&1 - (a + &2 * b + c)) <\n    (&1 - (a + b)) pow 2 * (&1 - (a + &2 * x * b + x * x * c)) <=>\n    &0 < (&1 - a - b * x) * ((&1 - a) * c + b pow 2) * (&1 - x) +\n         (&1 - a - b) * ((&1 - a) * c + b pow 2) * (&1 - x) * x")]),7,44,43,42,51,50,49,48,47,46,57,56,55,54,53,70;
                  real_lt (real_add (a dot a) (a dot c))
                  (real_of_num 1) /\
                  real_lt (real_add (a dot a) (real_mul u (a dot c)))
                  (real_of_num 1)
                  ==> real_lt (a dot a) (real_of_num 1) /\
                      real_lt
                      (real_add (a dot a)
                      (real_add (real_mul (real_of_num 2) (a dot c))
                      (c dot c)))
                      (real_of_num 1) /\
                      real_lt
                      (real_add (a dot a)
                      (real_add
                       (real_mul (real_of_num 2)
                       (real_mul u (a dot c)))
                      (real_mul u (real_mul u (c dot c)))))
                      (real_of_num 1)
                  ==> real_lt
                      (real_mul
                       (real_pow
                        (real_sub (real_of_num 1)
                        (real_add (a dot a) (real_mul u (a dot c))))
                       2)
                      (real_sub (real_of_num 1)
                      (real_add (a dot a)
                      (real_add (real_mul (real_of_num 2) (a dot c))
                      (c dot c)))))
                      (real_mul
                       (real_pow
                        (real_sub (real_of_num 1)
                        (real_add (a dot a) (a dot c)))
                       2)
                      (real_sub (real_of_num 1)
                      (real_add (a dot a)
                      (real_add
                       (real_mul (real_of_num 2)
                       (real_mul u (a dot c)))
                      (real_mul u (real_mul u (c dot c))))))) [71]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),7,44,43,42,51,50,49,48,47,46,52;
                  real_lt (real_add (a dot a) (a dot c))
                  (real_of_num 1) /\
                  real_lt (real_add (a dot a) (real_mul u (a dot c)))
                  (real_of_num 1)
                  ==> real_lt (a dot a) (real_of_num 1) /\
                      real_lt
                      (real_add (a dot a)
                      (real_add (real_mul (real_of_num 2) (a dot c))
                      (c dot c)))
                      (real_of_num 1) /\
                      real_lt
                      (real_add (a dot a)
                      (real_add
                       (real_mul (real_of_num 2)
                       (real_mul u (a dot c)))
                      (real_mul u (u % c dot c))))
                      (real_of_num 1)
                  ==> real_lt
                      (real_mul
                       (real_pow
                        (real_sub (real_of_num 1)
                        (real_add (a dot a) (real_mul u (a dot c))))
                       2)
                      (real_sub (real_of_num 1)
                      (real_add (a dot a)
                      (real_add (real_mul (real_of_num 2) (a dot c))
                      (c dot c)))))
                      (real_mul
                       (real_pow
                        (real_sub (real_of_num 1)
                        (real_add (a dot a) (a dot c)))
                       2)
                      (real_sub (real_of_num 1)
                      (real_add (a dot a)
                      (real_add
                       (real_mul (real_of_num 2)
                       (real_mul u (a dot c)))
                      (real_mul u (u % c dot c)))))) [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DOT_LMUL]),7,44,43,42,51,50,49,48,47,46,71;
                  real_lt (a dot vector_add a c) (real_of_num 1) /\
                  real_lt (a dot vector_add a (u % c)) (real_of_num 1)
                  ==> real_lt (a dot a) (real_of_num 1) /\
                      real_lt
                      (real_add (a dot a)
                      (real_add (real_mul (real_of_num 2) (a dot c))
                      (c dot c)))
                      (real_of_num 1) /\
                      real_lt
                      (real_add (a dot a)
                      (real_add
                       (real_mul (real_of_num 2) (a dot u % c))
                      (u % c dot u % c)))
                      (real_of_num 1)
                  ==> real_lt
                      (real_mul
                       (real_pow
                        (real_sub (real_of_num 1)
                        (a dot vector_add a (u % c)))
                       2)
                      (real_sub (real_of_num 1)
                      (real_add (a dot a)
                      (real_add (real_mul (real_of_num 2) (a dot c))
                      (c dot c)))))
                      (real_mul
                       (real_pow
                        (real_sub (real_of_num 1)
                        (a dot vector_add a c))
                       2)
                      (real_sub (real_of_num 1)
                      (real_add (a dot a)
                      (real_add
                       (real_mul (real_of_num 2) (a dot u % c))
                      (u % c dot u % c))))) [73]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DOT_RADD; DOT_RMUL]),7,44,43,42,51,50,49,48,47,46,72;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [NORM_POW_2;
  VECTOR_ARITH
    (parse_term
       "(a + b:real^N) dot (a + b) = a dot a + &2 * a dot b + b dot b")]),7,44,43,42,51,50,49,48,47,46,73;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC
  (SIMP_RULE [VECTOR_ARITH (parse_term "a + c:real^N = a <=> c = vec 0")])),7,44,43,42,41,40,39,38,37,36,45;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "b:real^N = a + c") SUBST_ALL_TAC),7,6,5,3,11,26,30,29,28,32,34,35;
            real_lt (a dot b) (real_of_num 1) /\
            real_lt (a dot vector_add a (u % vector_sub b a))
            (real_of_num 1)
            ==> real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
                real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
                real_lt
                (real_pow
                 (vector_norm (vector_add a (u % vector_sub b a)))
                2)
                (real_of_num 1)
            ==> real_lt
                (real_mul
                 (real_pow
                  (real_sub (real_of_num 1)
                  (a dot vector_add a (u % vector_sub b a)))
                 2)
                (real_sub (real_of_num 1) (real_pow (vector_norm b) 2)))
                (real_mul
                 (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
                (real_sub (real_of_num 1)
                (real_pow
                 (vector_norm (vector_add a (u % vector_sub b a)))
                2))) [74]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "c:real^N = b - a")),7,6,5,3,11,26,30,29,28,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [VECTOR_ARITH (parse_term "(&1 - u) % a + u % b:real^N = a + u % (b - a)")]),7,6,5,3,11,26,30,29,28,74;
          real_le (real_of_num 0) u /\
          real_le u (real_of_num 1) /\
          x = vector_add (real_sub (real_of_num 1) u % a) (u % b)
          ==> real_lt (a dot b) (real_of_num 1) /\
              real_lt
              (a dot
               vector_add (real_sub (real_of_num 1) u % a) (u % b))
              (real_of_num 1)
          ==> real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
              real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
              real_lt
              (real_pow
               (vector_norm
               (vector_add (real_sub (real_of_num 1) u % a) (u % b)))
              2)
              (real_of_num 1)
          ==> real_lt
              (real_mul
               (real_pow
                (real_sub (real_of_num 1)
                (a dot
                 vector_add (real_sub (real_of_num 1) u % a) (u % b)))
               2)
              (real_sub (real_of_num 1) (real_pow (vector_norm b) 2)))
              (real_mul
               (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
              (real_sub (real_of_num 1)
              (real_pow
               (vector_norm
               (vector_add (real_sub (real_of_num 1) u % a) (u % b)))
              2))) [75]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,3,11,26,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [VECTOR_ARITH (parse_term "(&1 - &1) % a + &1 % b:real^N = b")]),7,6,5,3,11,26,75;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u = &1")),7,6,5,3,11,23,25;
      x IN closed_segment [a,b]
      ==> real_lt (a dot b) (real_of_num 1) /\
          real_lt (a dot x) (real_of_num 1)
      ==> real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
          real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
          real_lt (real_pow (vector_norm x) 2) (real_of_num 1)
      ==> real_lt
          (real_mul (real_pow (real_sub (real_of_num 1) (a dot x)) 2)
          (real_sub (real_of_num 1) (real_pow (vector_norm b) 2)))
          (real_mul (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
          (real_sub (real_of_num 1) (real_pow (vector_norm x) 2))) [76]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT; LEFT_IMP_EXISTS_THM]),7,6,5,3,11,22;
      real_lt (a dot b) (real_of_num 1) /\
      real_lt (a dot x) (real_of_num 1)
      ==> real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
          real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
          real_lt (real_pow (vector_norm x) 2) (real_of_num 1)
      ==> real_lt
          (real_mul (real_pow (real_sub (real_of_num 1) (a dot x)) 2)
          (real_sub (real_of_num 1) (real_pow (vector_norm b) 2)))
          (real_mul (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
          (real_sub (real_of_num 1) (real_pow (vector_norm x) 2))) [77]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [BETWEEN_IN_SEGMENT]))),7,6,5,4,3,11,76;
      real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
      real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
      real_lt (real_pow (vector_norm x) 2) (real_of_num 1)
      ==> real_lt
          (real_mul (real_pow (real_sub (real_of_num 1) (a dot x)) 2)
          (real_sub (real_of_num 1) (real_pow (vector_norm b) 2)))
          (real_mul (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
          (real_sub (real_of_num 1) (real_pow (vector_norm x) 2))) [78] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a:real^N) dot b < &1 /\\ (a:real^N) dot x < &1")
  MP_TAC),7,6,5,4,3,11,21,77;
      real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
      real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
      real_lt (real_pow (vector_norm x) 2) (real_of_num 1)
      ==> real_lt (real_pow (real_sub (real_of_num 1) (a dot x)) 2)
          (real_div
           (real_mul (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
           (real_sub (real_of_num 1) (real_pow (vector_norm x) 2)))
          (real_sub (real_of_num 1) (real_pow (vector_norm b) 2))) [79]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_LT_RDIV_EQ; REAL_SUB_LT]),7,6,5,4,3,11,78;
      real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
      real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
      real_lt (real_pow (vector_norm x) 2) (real_of_num 1)
      ==> real_lt (real_pow (real_sub (real_of_num 1) (a dot x)) 2)
          (real_mul
           (real_mul (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
           (real_inv
           (real_sub (real_of_num 1) (real_pow (vector_norm b) 2))))
          (real_sub (real_of_num 1) (real_pow (vector_norm x) 2))) [80]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH (parse_term "(a * inv b) * c:real = (a * c) / b")]),7,6,5,4,3,11,79;
      real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
      real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
      real_lt (real_pow (vector_norm x) 2) (real_of_num 1)
      ==> real_lt
          (real_div
           (real_div (real_pow (real_sub (real_of_num 1) (a dot x)) 2)
           (real_sub (real_of_num 1) (real_pow (vector_norm x) 2)))
          (real_sub (real_of_num 1) (real_pow (vector_norm a) 2)))
          (real_div
           (real_mul (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
           (real_inv
           (real_sub (real_of_num 1) (real_pow (vector_norm b) 2))))
          (real_sub (real_of_num 1) (real_pow (vector_norm a) 2))) [81]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_LT_DIV2_EQ; REAL_LT_LDIV_EQ; REAL_SUB_LT]),7,6,5,4,3,11,80;
      real_lt (real_pow (vector_norm a) 2) (real_of_num 1) /\
      real_lt (real_pow (vector_norm b) 2) (real_of_num 1) /\
      real_lt (real_pow (vector_norm x) 2) (real_of_num 1)
      ==> real_lt
          (real_sub
           (real_mul (real_pow (real_sub (real_of_num 1) (a dot x)) 2)
           (real_mul
            (real_inv
            (real_sub (real_of_num 1) (real_pow (vector_norm a) 2)))
           (real_inv
           (real_sub (real_of_num 1) (real_pow (vector_norm x) 2)))))
          (real_of_num 1))
          (real_sub
           (real_mul (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
           (real_mul
            (real_inv
            (real_sub (real_of_num 1) (real_pow (vector_norm a) 2)))
           (real_inv
           (real_sub (real_of_num 1) (real_pow (vector_norm b) 2)))))
          (real_of_num 1)) [82]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "a * inv x * inv b - &1 < c * inv x * d - &1 <=>\n                          (a / b) / x < (c * d) / x")]),7,6,5,4,3,11,81;
      real_lt
      (real_sub
       (real_mul (real_pow (real_sub (real_of_num 1) (a dot x)) 2)
       (real_mul
        (real_inv
        (real_sub (real_of_num 1) (real_pow (vector_norm a) 2)))
       (real_inv
       (real_sub (real_of_num 1) (real_pow (vector_norm x) 2)))))
      (real_of_num 1))
      (real_sub
       (real_mul (real_pow (real_sub (real_of_num 1) (a dot b)) 2)
       (real_mul
        (real_inv
        (real_sub (real_of_num 1) (real_pow (vector_norm a) 2)))
       (real_inv
       (real_sub (real_of_num 1) (real_pow (vector_norm b) 2)))))
      (real_of_num 1)) [83] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "norm(a:real^N) pow 2 < &1 /\\ norm(b:real^N) pow 2 < &1 /\\\n    norm(x:real^N) pow 2 < &1")
  MP_TAC),7,6,5,4,3,11,12,82;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ddist; real_div; REAL_INV_MUL]),7,6,5,4,3,11,83;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "b:real^N = a")),7,6,5,4,3,8,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DDIST_REFL = Miz3_inline.prove
 (`!x:real^N. ddist(x,x) = &0`,
  ("@binding:100/independence.ml:87:4:DDIST_REFL:0", {miz|!(x:real^N). (ddist (x,x) = &0)
proof
  let x be real^N;
qed by (REWRITE_TAC [ddist; DIST_REFL; NORM_POW_2; NORM_LT_SQUARE] THEN CONV_TAC REAL_FIELD);
|miz}));;

let DDIST_SYM = Miz3_inline.prove
 (`!x y:real^N. ddist(x,y) = ddist(y,x)`,
  ("@binding:100/independence.ml:92:4:DDIST_SYM:0", {miz|!(x:real^N) y. (ddist (x,y) = ddist (y,x)) by REWRITE_TAC [ddist; CONJ_ACI; REAL_MUL_AC; DIST_SYM; DOT_SYM];
|miz}));;

let DDIST_POS_LT = Miz3_inline.prove
 (`!x y:real^N. ~(x = y) ==> &0 < ddist(x,y)`,
  ("@binding:100/independence.ml:96:4:DDIST_POS_LT:0", {miz|!(x:real^N) y. (~(x = y) ==> &0 < ddist (x,y))
proof
  let x y be real^N;
  assume ~(x = y) [hyp];
  cases;
  suppose norm x < &1 /\ norm y < &1 [case_hyp];
  qed by ASM_MESON_TAC [DDIST_INCREASES_ONLINE; DDIST_REFL; BETWEEN_REFL], hyp, case_hyp;
  suppose ~(norm x < &1 /\ norm y < &1) [case_hyp2];
  qed by ASM_SIMP_TAC [ddist; DIST_POS_LT], hyp, case_hyp2;
end;
|miz}));;

let DDIST_POS_LE = Miz3_inline.prove
 (`!x y:real^N. &0 <= ddist(x,y)`,
  ("@binding:100/independence.ml:103:4:DDIST_POS_LE:0", {miz|!(x:real^N) y. (&0 <= ddist (x,y))
proof
  let x y be real^N;
  cases;
  suppose x = y [case_hyp];
  qed by ASM_SIMP_TAC [DDIST_REFL; DDIST_POS_LT; REAL_LE_LT], case_hyp;
  suppose ~(x = y) [case_hyp2];
  qed by ASM_SIMP_TAC [DDIST_REFL; DDIST_POS_LT; REAL_LE_LT], case_hyp2;
end;
|miz}));;

let DDIST_EQ_0 = Miz3_inline.prove
 (`!x y:real^N. ddist(x,y) = &0 <=> x = y`,
  ("@binding:100/independence.ml:108:4:DDIST_EQ_0:0", {miz|!(x:real^N) y. (ddist (x,y) = &0 <=> x = y) by MESON_TAC [DDIST_REFL; DDIST_POS_LT; REAL_LT_REFL];
|miz}));;

let BETWEEN_COLLINEAR_DDIST_EQ = Miz3_inline.prove
 (`!a b x:real^N.
        norm(a) < &1 /\ norm(b) < &1 /\ norm(x) < &1
        ==> (between x (a,b) <=>
             collinear {a, x, b} /\
             ddist(x,a) <= ddist (a,b) /\ ddist(x,b) <= ddist(a,b))`,
  ("@binding:100/independence.ml:112:4:BETWEEN_COLLINEAR_DDIST_EQ:0", {miz|!(a :real^N) b x.
    real_lt (vector_norm (a :real^N)) (real_of_num 1) /\
    real_lt (vector_norm b) (real_of_num 1) /\
    real_lt (vector_norm x) (real_of_num 1)
    ==> between x ((a :real^N),b) =
        (collinear {(a :real^N), x, b} /\
         real_le (ddist (x,(a :real^N))) (ddist ((a :real^N),b)) /\
         real_le (ddist (x,b)) (ddist ((a :real^N),b))) [1]
proof
  !x (a :real^N) b.
      real_lt (vector_norm (a :real^N)) (real_of_num 1) /\
      real_lt (vector_norm b) (real_of_num 1) /\
      real_lt (vector_norm x) (real_of_num 1)
      ==> between x ((a :real^N),b) =
          (collinear {(a :real^N), x, b} /\
           real_le (ddist (x,(a :real^N))) (ddist ((a :real^N),b)) /\
           real_le (ddist (x,b)) (ddist ((a :real^N),b))) [2]
  proof
    let x a b be real^N;
    real_lt (vector_norm x) (real_of_num 1)
    ==> real_lt (vector_norm b) (real_of_num 1)
    ==> real_lt (vector_norm a) (real_of_num 1)
    ==> between x (a,b) =
    (collinear {a, x, b} /\
    real_le (ddist (x,a)) (ddist (a,b)) /\
    real_le (ddist (x,b)) (ddist (a,b))) [3]
    proof
      assume real_lt (vector_norm x) (real_of_num 1) [4];
      assume real_lt (vector_norm b) (real_of_num 1) [5];
      assume real_lt (vector_norm a) (real_of_num 1) [6];
      between x (a,b)
      ==> real_le (ddist (x,a)) (ddist (a,b)) /\
          real_le (ddist (x,b)) (ddist (a,b)) [7] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [DDIST_INCREASES_ONLINE;
  DDIST_SYM;
  REAL_LT_IMP_LE;
  REAL_LE_REFL;
  BETWEEN_SYM;
  REAL_NOT_LE;
  BETWEEN_REFL]),6,5,4;
      between x (a,b)
      ==> collinear {a, x, b} /\
          real_le (ddist (x,a)) (ddist (a,b)) /\
          real_le (ddist (x,b)) (ddist (a,b)) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [BETWEEN_IMP_COLLINEAR]),6,5,4,7;
      (between a (x,b) \/ between x (b,a) \/ between b (a,x)) /\
      real_le (ddist (x,a)) (ddist (a,b)) /\
      real_le (ddist (x,b)) (ddist (a,b))
      ==> between x (a,b) [9] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [DDIST_INCREASES_ONLINE;
  DDIST_SYM;
  REAL_LT_IMP_LE;
  REAL_LE_REFL;
  BETWEEN_SYM;
  REAL_NOT_LE;
  BETWEEN_REFL]),6,5,4;
      collinear {a, x, b} /\
      real_le (ddist (x,a)) (ddist (a,b)) /\
      real_le (ddist (x,b)) (ddist (a,b))
      ==> between x (a,b) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COLLINEAR_BETWEEN_CASES]),6,5,4,9;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),6,5,4,8,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CONTINUOUS_AT_LIFT_DDIST = Miz3_inline.prove
 (`!a x:real^N.
      norm(a) < &1 /\ norm(x) < &1 ==> (\x. lift(ddist(a,x))) continuous at x`,
  ("@binding:100/independence.ml:124:4:CONTINUOUS_AT_LIFT_DDIST:0", {miz|!(a:real^N) x. (norm a < &1 /\ norm x < &1 ==> (\x. lift (ddist (a,x))) continuous at x)
proof
  let a x be real^N;
  assume norm a < &1 /\ norm x < &1 [hyp];
  exists f d.
      &0 < d /\
      (forall x'. dist (x',x) < d ==> f x' = (\x. lift (ddist (a,x))) x') /\
      f continuous at x [sufficient]
  proof
    take \x.
        lift
        ((&1 - a dot x) pow 2 / ((&1 - norm a pow 2) * (&1 - norm x pow 2)) -
         &1);
    take &1 - norm x;
    (forall x'.
         dist (x',x) < &1 - norm x
         ==> lift
             ((&1 - a dot x') pow 2 /
              ((&1 - norm a pow 2) * (&1 - norm x' pow 2)) -
              &1) =
             lift (ddist (a,x'))) /\
    (\x.
         lift
         ((&1 - a dot x) pow 2 /
          ((&1 - norm a pow 2) * (&1 - norm x pow 2)) -
          &1)) continuous
    at x [sufficient2]
    proof
      thus forall x'.
          dist (x',x) < &1 - norm x
          ==> lift
              ((&1 - a dot x') pow 2 /
               ((&1 - norm a pow 2) * (&1 - norm x' pow 2)) -
               &1) =
              lift (ddist (a,x'))
      proof
        now [sufficient12]
          let y be real^N;
          thus dist (y,x) < &1 - norm x
          ==> lift
              ((&1 - a dot y) pow 2 / ((&1 - norm a pow 2) * (&1 - norm y pow 2)) -
               &1) =
              lift (ddist (a,y))
          proof
            norm y < &1
            ==> lift
                ((&1 - a dot y) pow 2 / ((&1 - norm a pow 2) * (&1 - norm y pow 2)) -
                 &1) =
                lift (ddist (a,y)) [sufficient13] by ASM_SIMP_TAC [ddist], hyp;
          qed by DISCH_THEN
            ((o) MP_TAC
               (MATCH_MP
                  (NORM_ARITH `dist(y,x) < &1 - norm x ==> norm y < &1`))), hyp, sufficient13;
        end;
      qed by X_GEN_TAC `y:real^N`, hyp, sufficient12;
      thus (\x.
           lift
           ((&1 - a dot x) pow 2 /
            ((&1 - norm a pow 2) * (&1 - norm x pow 2)) -
            &1)) continuous
      at x
      proof
        lift o (\x. (&1 - a dot x) pow 2) continuous at x [branch]
        proof
          (\x. lift (&1) - lift (a dot x)) continuous at x [sufficient8] by SIMP_TAC
            [GSYM REAL_POW_2;
            NORM_POW_2;
            CONTINUOUS_CONST;
            CONTINUOUS_AT_ID;
            CONTINUOUS_SUB;
            CONTINUOUS_LIFT_DOT2];
          (\x. lift (&1 - a dot x)) continuous at x /\
          (\x. lift (&1 - a dot x)) continuous at x [sufficient7] by ASM_SIMP_TAC
            [REAL_ARITH `x < &1 * &1 ==> ~(&1 - x = &0)`;
            REAL_LT_MUL2;
            NORM_POS_LE;
            LIFT_SUB], hyp, sufficient8;
          (\x. (&1 - a dot x) % lift (&1 - a dot x)) continuous at x [sufficient6] by MATCH_MP_TAC (REWRITE_RULE [o_DEF] CONTINUOUS_MUL), sufficient7;
        qed by SIMP_TAC [CONTINUOUS_CONST; o_DEF; REAL_POW_2; LIFT_CMUL], hyp, sufficient6;
        lift o (\x. inv (&1 - norm a pow 2)) continuous at x [branch2] by SIMP_TAC [CONTINUOUS_CONST; o_DEF; REAL_POW_2; LIFT_CMUL];
        (\x. lift (inv (&1 - norm x pow 2))) continuous at x [branch3]
        proof
          (\x. lift (&1) - lift (norm x * norm x)) continuous at x [sufficient11] by SIMP_TAC
            [GSYM REAL_POW_2;
            NORM_POW_2;
            CONTINUOUS_CONST;
            CONTINUOUS_AT_ID;
            CONTINUOUS_SUB;
            CONTINUOUS_LIFT_DOT2];
          (\x. lift (&1 - norm x * norm x)) continuous at x /\
          ~(&1 - norm x * norm x = &0) [sufficient10] by ASM_SIMP_TAC
            [REAL_ARITH `x < &1 * &1 ==> ~(&1 - x = &0)`;
            REAL_LT_MUL2;
            NORM_POS_LE;
            LIFT_SUB], hyp, sufficient11;
          (\x. lift (inv (&1 - norm x * norm x))) continuous at x [sufficient9] by MATCH_MP_TAC (REWRITE_RULE [o_DEF] CONTINUOUS_AT_INV), sufficient10;
        qed by SIMP_TAC [CONTINUOUS_CONST; o_DEF; REAL_POW_2; LIFT_CMUL], hyp, sufficient9;
        (\x.
             (&1 - a dot x) pow 2 %
             inv (&1 - norm a pow 2) %
             lift (inv (&1 - norm x pow 2))) continuous
        at x [sufficient5] by REPEAT (then_ (MATCH_MP_TAC CONTINUOUS_MUL) CONJ_TAC), hyp, branch, branch2, branch3;
        (\x.
             (&1 - a dot x) pow 2 %
             inv (&1 - norm a pow 2) %
             lift (inv (&1 - norm x pow 2))) continuous
        at x /\
        (\x. lift (&1)) continuous at x [sufficient4] by SIMP_TAC [CONTINUOUS_CONST], hyp, sufficient5;
        (\x.
             (&1 - a dot x) pow 2 %
             inv (&1 - norm a pow 2) %
             lift (inv (&1 - norm x pow 2)) -
             lift (&1)) continuous
        at x [sufficient3] by MATCH_MP_TAC CONTINUOUS_SUB, sufficient4;
      qed by REWRITE_TAC [LIFT_SUB; real_div; LIFT_CMUL; REAL_INV_MUL], sufficient3;
    end;
  qed by ASM_REWRITE_TAC [REAL_SUB_LT], hyp, sufficient2;
qed by MATCH_MP_TAC CONTINUOUS_TRANSFORM_AT, sufficient;
|miz}));;

let HYPERBOLIC_MIDPOINT = Miz3_inline.prove
 (`!a b:real^N.
        norm a < &1 /\ norm b < &1
        ==> ?x. between x (a,b) /\ ddist(x,a) = ddist(x,b)`,
  ("@binding:100/independence.ml:145:4:HYPERBOLIC_MIDPOINT:0", {miz|!(a:real^N) b. (norm a < &1 /\ norm b < &1
==> (exists x. between x (a,b) /\ ddist (x,a) = ddist (x,b)))
proof
  let a b be real^N;
  assume norm a < &1 /\ norm b < &1 [hyp];
  (\x. lift (ddist (x,a) - ddist (x,b))) continuous_on segment [a,b] /\
  connected (segment [a,b]) [first]
  proof
    forall x.
        x IN segment [a,b]
        ==> (\x. lift (ddist (x,a)) - lift (ddist (x,b))) continuous at x [sufficient3]
    proof
      let x be real^N;
      assume (x IN segment [a,b]) [hyp2];
      (\x. lift (ddist (a,x))) continuous at x /\
      (\x. lift (ddist (b,x))) continuous at x [sufficient5]
      proof
        thus (\x. lift (ddist (a,x))) continuous at x
        proof
          norm a < &1 /\ norm x < &1 [sufficient7] by ASM_MESON_TAC [BETWEEN_NORM_LT; BETWEEN_IN_SEGMENT], hyp, hyp2;
        qed by MATCH_MP_TAC CONTINUOUS_AT_LIFT_DDIST, sufficient7;
        thus (\x. lift (ddist (b,x))) continuous at x
        proof
          norm b < &1 /\ norm x < &1 [sufficient6] by ASM_MESON_TAC [BETWEEN_NORM_LT; BETWEEN_IN_SEGMENT], hyp, hyp2;
        qed by MATCH_MP_TAC CONTINUOUS_AT_LIFT_DDIST, sufficient6;
      end;
      (\x. lift (ddist (x,a))) continuous at x /\
      (\x. lift (ddist (x,b))) continuous at x [sufficient4] by ONCE_REWRITE_TAC [DDIST_SYM], sufficient5;
    qed by MATCH_MP_TAC CONTINUOUS_SUB, sufficient4;
    ((\x. lift (ddist (x,a)) - lift (ddist (x,b))) continuous_on
    segment [a,b]) [sufficient2] by MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON, sufficient3;
  qed by REWRITE_TAC [CONNECTED_SEGMENT; LIFT_SUB], sufficient2;
  connected
  (IMAGE (\x. lift (ddist (x,a) - ddist (x,b))) (segment [a,b]))
  ==> (exists x. between x (a,b) /\ ddist (x,a) = ddist (x,b)) [second]
  proof
    (&0 <= ddist (a,b) /\ &0 <= ddist (b,a)
     ==> (exists x.
              lift (&0) = lift (ddist (x,a) - ddist (x,b)) /\
              x IN segment [a,b]))
    ==> (exists x. between x (a,b) /\ ddist (x,a) = ddist (x,b)) [sufficient13] by (ASM_SIMP_TAC [DDIST_POS_LE; LIFT_EQ; BETWEEN_IN_SEGMENT] THEN ASM_MESON_TAC [REAL_SUB_0; DDIST_SYM]), hyp;
    (&0 - ddist (a,b) <= &0 /\ &0 <= ddist (b,a) - &0
     ==> (exists x.
              lift (&0) = lift (ddist (x,a) - ddist (x,b)) /\
              x IN segment [a,b]))
    ==> (exists x. between x (a,b) /\ ddist (x,a) = ddist (x,b)) [sufficient12] by REWRITE_TAC
      [REAL_SUB_RZERO; REAL_ARITH `&0 - x <= &0 <=> &0 <= x`], sufficient13;
    (((a IN segment [a,b] /\ b IN segment [a,b]) /\
      ddist (a,a) - ddist (a,b) <= drop (lift (&0))) /\
     drop (lift (&0)) <= ddist (b,a) - ddist (b,b)
     ==> lift (&0) IN
         IMAGE (\x. lift (ddist (x,a) - ddist (x,b))) (segment [a,b]))
    ==> (exists x. between x (a,b) /\ ddist (x,a) = ddist (x,b)) [sufficient11] by ASM_SIMP_TAC [DDIST_REFL; LIFT_DROP; ENDS_IN_SEGMENT; IN_IMAGE], hyp, sufficient12;
    (forall x x' x''.
         ((x IN segment [a,b] /\ x' IN segment [a,b]) /\
          ddist (x,a) - ddist (x,b) <= drop x'') /\
         drop x'' <= ddist (x',a) - ddist (x',b)
         ==> x'' IN
             IMAGE (\x. lift (ddist (x,a) - ddist (x,b))) (segment [a,b]))
    ==> (exists x. between x (a,b) /\ ddist (x,a) = ddist (x,b)) [sufficient10] by DISCH_THEN
      ((o) MP_TAC
         (SPECL
            [`a:real^N`; `b:real^N`; `lift(&0)`])), hyp, sufficient11;
    (forall x.
         x IN segment [a,b]
         ==> (forall x'.
                  x' IN segment [a,b]
                  ==> (forall x''.
                           drop (lift (ddist (x,a) - ddist (x,b))) <=
                           drop x''
                           ==> drop x'' <=
                               drop (lift (ddist (x',a) - ddist (x',b)))
                           ==> x'' IN
                               IMAGE (\x. lift (ddist (x,a) - ddist (x,b)))
                               (segment [a,b]))))
    ==> (exists x. between x (a,b) /\ ddist (x,a) = ddist (x,b)) [sufficient9] by REWRITE_TAC [IMP_IMP; RIGHT_IMP_FORALL_THM; LIFT_DROP], sufficient10;
    (forall a' b' x.
         a' IN IMAGE (\x. lift (ddist (x,a) - ddist (x,b))) (segment [a,b]) /\
         b' IN IMAGE (\x. lift (ddist (x,a) - ddist (x,b))) (segment [a,b]) /\
         drop a' <= drop x /\
         drop x <= drop b'
         ==> x IN
             IMAGE (\x. lift (ddist (x,a) - ddist (x,b))) (segment [a,b]))
    ==> (exists x. between x (a,b) /\ ddist (x,a) = ddist (x,b)) [sufficient8] by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE], sufficient9;
  qed by REWRITE_TAC [GSYM IS_INTERVAL_CONNECTED_1; IS_INTERVAL_1], sufficient8;
  ((\x. lift (ddist (x,a) - ddist (x,b))) continuous_on segment [a,b] /\
   connected (segment [a,b])
   ==> connected
       (IMAGE (\x. lift (ddist (x,a) - ddist (x,b))) (segment [a,b])))
  ==> (exists x. between x (a,b) /\ ddist (x,a) = ddist (x,b)) [sufficient] by ANTS_TAC, hyp, first, second;
qed by MP_TAC
  (ISPECL
     [`\x:real^N. lift(ddist(x,a) - ddist(x,b))`;
     `segment[a:real^N,b]`] CONNECTED_CONTINUOUS_IMAGE), hyp, sufficient;
|miz}));;

let DDIST_EQ_ORIGIN = Miz3_inline.prove
 (`!x:real^N y:real^N.
        norm x < &1 /\ norm y < &1
        ==> (ddist(vec 0,x) = ddist(vec 0,y) <=> norm x = norm y)`,
  ("@binding:100/independence.ml:167:4:DDIST_EQ_ORIGIN:0", {miz|!(x:real^N) (y:real^N). (norm x < &1 /\ norm y < &1
==> (ddist (vec 0,x) = ddist (vec 0,y) <=> norm x = norm y))
proof
  let x y be real^N;
  assume norm x < &1 /\ norm y < &1 [hyp];
  &1 / (&1 * (&1 - norm x pow 2)) - &1 =
  &1 / (&1 * (&1 - norm y pow 2)) - &1 <=>
  norm x = norm y [sufficient3] by REWRITE_TAC [real_div; REAL_MUL_LID; REAL_EQ_INV2; REAL_ARITH `x - &1 = y - &1 <=> x = y`; REAL_ARITH `&1 - x = &1 - y <=> x = y`; GSYM REAL_EQ_SQUARE_ABS; REAL_ABS_NORM];
  (&1 - &0) pow 2 / ((&1 - &0 pow 2) * (&1 - norm x pow 2)) - &1 =
  (&1 - &0) pow 2 / ((&1 - &0 pow 2) * (&1 - norm y pow 2)) - &1 <=>
  norm x = norm y [sufficient2] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, sufficient3;
  (&1 - vec 0 dot x) pow 2 / ((&1 - &0 pow 2) * (&1 - norm x pow 2)) - &1 =
  (&1 - vec 0 dot y) pow 2 / ((&1 - &0 pow 2) * (&1 - norm y pow 2)) - &1 <=>
  norm x = norm y [sufficient] by REWRITE_TAC [DOT_LZERO], sufficient2;
qed by ASM_SIMP_TAC [ddist; NORM_0; REAL_LT_01], hyp, sufficient;
|miz}));;

let DDIST_CONGRUENT_TRIPLES_0 = Miz3_inline.prove
 (`!a b:real^N a' b':real^N.
        norm a < &1 /\ norm b < &1 /\ norm a' < &1 /\ norm b' < &1
        ==> (ddist(vec 0,a) = ddist(vec 0,a') /\ ddist(a,b) = ddist(a',b') /\
             ddist(b,vec 0) = ddist(b',vec 0) <=>
             dist(vec 0,a) = dist(vec 0,a') /\ dist(a,b) = dist(a',b') /\
             dist(b,vec 0) = dist(b',vec 0))`,
  ("@binding:100/independence.ml:178:4:DDIST_CONGRUENT_TRIPLES_0:0", {miz|!(a:real^N) b (a':real^N) b'. (norm a < &1 /\ norm b < &1 /\ norm a' < &1 /\ norm b' < &1
==> (ddist (vec 0,a) = ddist (vec 0,a') /\
     ddist (a,b) = ddist (a',b') /\
     ddist (b,vec 0) = ddist (b',vec 0) <=>
     dist (vec 0,a) = dist (vec 0,a') /\
     dist (a,b) = dist (a',b') /\
     dist (b,vec 0) = dist (b',vec 0)))
proof
  let a b a' b' be real^N;
  assume norm a < &1 /\ norm b < &1 /\ norm a' < &1 /\ norm b' < &1 [hyp];
  norm a < &1 [part] by MESON_TAC, hyp;
  norm b < &1 [part2] by MESON_TAC, hyp;
  norm a' < &1 [part3] by MESON_TAC, hyp;
  norm b' < &1 [part4] by MESON_TAC, hyp;
  norm a = norm a' /\ norm b = norm b'
  ==> (ddist (a,b) = ddist (a',b') <=> dist (a,b) = dist (a',b')) [sufficient3]
  proof
    assume norm a = norm a' /\ norm b = norm b' [hyp2];
    norm a = norm a' [part5] by MESON_TAC, hyp2;
    norm b = norm b' [part6] by MESON_TAC, hyp2;
    now [sufficient9]
      assume a dot a = a' dot a' [hyp3];
      assume b dot b = b' dot b' [hyp4];
      thus &1 - a dot b = &1 - a' dot b' <=>
      a dot a - a dot b - (a dot b - b dot b) =
      a' dot a' - a' dot b' - (a' dot b' - b' dot b') by ASM_REAL_ARITH_TAC, part, part2, part3, part4, hyp3, hyp4;
    end;
    &1 - a dot b = &1 - a' dot b' <=>
    a dot a - a dot b - (a dot b - b dot b) =
    a' dot a' - a' dot b' - (a' dot b' - b' dot b') [sufficient8] by RULE_ASSUM_TAC (REWRITE_RULE [NORM_EQ]), part, part2, part3, part4, part5, part6, sufficient9;
    (if a dot b <= &1 then &1 - a dot b else --(&1 - a dot b)) =
    (if a' dot b' <= &1 then &1 - a' dot b' else --(&1 - a' dot b')) \/
    &1 = a' dot a' \/
    &1 = b' dot b' <=>
    a dot a - a dot b - (a dot b - b dot b) =
    a' dot a' - a' dot b' - (a' dot b' - b' dot b') [sufficient7] by ASM_SIMP_TAC
      [ABS_SQUARE_LT_1;
      REAL_ABS_NORM;
      REAL_LT_IMP_NE;
      REAL_LT_IMP_LE;
      MESON
        [NORM_CAUCHY_SCHWARZ;
        REAL_LET_TRANS;
        NORM_POS_LE;
        REAL_LT_MUL2;
        REAL_MUL_RID;
        REAL_LT_IMP_LE]
        `norm x < &1 /\ norm y < &1 ==> x dot y < &1`], part, part2, part3, part4, part5, part6, sufficient8;
    abs (&1 - a dot b) = abs (&1 - a' dot b') \/
    inv (&1 - a' dot a') = &0 \/
    inv (&1 - b' dot b') = &0 <=>
    a dot a - a dot b - (a dot b - b dot b) =
    a' dot a' - a' dot b' - (a' dot b' - b' dot b') [sufficient6] by ASM_SIMP_TAC [REAL_INV_EQ_0; real_abs; REAL_SUB_LE; REAL_SUB_0], part, part2, part3, part4, part5, part6, sufficient7;
    (&1 - a dot b) pow 2 = (&1 - a' dot b') pow 2 \/
    inv (&1 - a' dot a') = &0 \/
    inv (&1 - b' dot b') = &0 <=>
    a dot a - a dot b - (a dot b - b dot b) =
    a' dot a' - a' dot b' - (a' dot b' - b' dot b') [sufficient5] by REWRITE_TAC [GSYM REAL_EQ_SQUARE_ABS; NORM_POW_2], sufficient6;
    (&1 - a dot b) pow 2 = (&1 - a' dot b') pow 2 \/
    inv (&1 - norm a' pow 2) = &0 \/
    inv (&1 - norm b' pow 2) = &0 <=>
    dist (a,b) pow 2 = dist (a',b') pow 2 [sufficient4] by REWRITE_TAC [dist; NORM_POW_2; DOT_LSUB; DOT_RSUB; DOT_SYM], sufficient5;
  qed by ASM_SIMP_TAC
    [ddist;
    DIST_EQ;
    real_div;
    REAL_INV_MUL;
    REAL_RING
      `x * a * b - &1 = y * a * b - &1 <=> x = y \/ a = &0 \/ b = &0`], part, part2, part3, part4, part5, part6, sufficient4;
  norm a = norm a' /\ ddist (a,b) = ddist (a',b') /\ norm b = norm b' <=>
  norm a = norm a' /\ dist (a,b) = dist (a',b') /\ norm b = norm b' [sufficient2] by MATCH_MP_TAC
    (TAUT
       `(a /\ b ==> (x <=> y)) ==> (a /\ x /\ b <=> a /\ y /\ b)`), sufficient3;
  norm a = norm a' /\ ddist (a,b) = ddist (a',b') /\ norm b = norm b' <=>
  dist (vec 0,a) = dist (vec 0,a') /\
  dist (a,b) = dist (a',b') /\
  dist (b,vec 0) = dist (b',vec 0) [sufficient] by REWRITE_TAC [DIST_0; NORM_0; REAL_LT_01], sufficient2;
qed by ASM_SIMP_TAC [DDIST_EQ_ORIGIN; REWRITE_RULE [DDIST_SYM] DDIST_EQ_ORIGIN], part, part2, part3, part4, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Deduce existence of hyperbolic translations via the Poincare disc model.  *)
(* Use orthogonal projection onto a hemisphere touching the unit disc,       *)
(* then stereographic projection back from the other pole of the sphere plus *)
(* scaling. See Greenberg's "Euclidean & Non-Euclidean Geometries" fig 7.13. *)
(* ------------------------------------------------------------------------- *)

let kleinify = new_definition
 `kleinify z = Cx(&2 / (&1 + norm(z) pow 2)) * z`;;

let poincarify = new_definition
 `poincarify x = Cx((&1 - sqrt(&1 - norm(x) pow 2)) / norm(x) pow 2) * x`;;

let KLEINIFY_0,POINCARIFY_0 = ((Miz3_inline.theorem "@binding:100/independence.ml:213:4:KLEINIFY_0:0" {miz|kleinify (Cx (real_of_num 0)) = Cx (real_of_num 0) [1]
proof
  kleinify (Cx (real_of_num 0)) = Cx (real_of_num 0) /\
  poincarify (Cx (real_of_num 0)) = Cx (real_of_num 0) [2]
    by REWRITE_TAC [kleinify; poincarify; COMPLEX_MUL_RZERO];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "kleinify (Cx(&0)) = Cx(&0) /\\ poincarify (Cx(&0)) = Cx(&0)") (ACCEPT_TAC o CONJUNCT1)),2;
|miz}),(Miz3_inline.theorem "@binding:100/independence.ml:213:15:POINCARIFY_0:0" {miz|poincarify (Cx (real_of_num 0)) = Cx (real_of_num 0) [1]
proof
  kleinify (Cx (real_of_num 0)) = Cx (real_of_num 0) /\
  poincarify (Cx (real_of_num 0)) = Cx (real_of_num 0) [2]
    by REWRITE_TAC [kleinify; poincarify; COMPLEX_MUL_RZERO];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "kleinify (Cx(&0)) = Cx(&0) /\\ poincarify (Cx(&0)) = Cx(&0)") (ACCEPT_TAC o CONJUNCT2)),2;
|miz}));;

let NORM_KLEINIFY = Miz3_inline.prove
 (`!z. norm(kleinify z) = (&2 * norm(z)) / (&1 + norm(z) pow 2)`,
  ("@binding:100/independence.ml:217:4:NORM_KLEINIFY:0", {miz|forall z. norm (kleinify z) = (&2 * norm z) / (&1 + norm z pow 2)
proof
  forall z.
      abs (&2) / abs (&1 + (norm :real^2->real) z pow 2) *
      (norm :real^2->real) z =
      (&2 * (norm :real^2->real) z) / (&1 + (norm :real^2->real) z pow 2) [sufficient] by (SIMP_TAC
    [REAL_LE_POW_2; REAL_ARITH `&0 <= x ==> abs(&1 + x) = &1 + x`] THEN REAL_ARITH_TAC);
qed by REWRITE_TAC [kleinify; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_DIV], sufficient;
|miz}));;

let NORM_KLEINIFY_LT = Miz3_inline.prove
 (`!z. norm(kleinify z) < &1 <=> ~(norm z = &1)`,
  ("@binding:100/independence.ml:223:4:NORM_KLEINIFY_LT:0", {miz|forall z. norm (kleinify z) < &1 <=> ~(norm z = &1)
proof
  forall z.
      &0 < ((norm :real^2->real) z - &1) pow 2 <=>
      ~((norm :real^2->real) z = &1) [sufficient2] by (REWRITE_TAC [REAL_POW_2; REAL_LT_SQUARE] THEN REAL_ARITH_TAC);
  forall z.
      &2 * (norm :real^2->real) z < &1 + (norm :real^2->real) z pow 2 <=>
      ~((norm :real^2->real) z = &1) [sufficient] by SIMP_TAC
    [REAL_ARITH `&2 * z < (&1 + z pow 2) <=> &0 < (z - &1) pow 2`], sufficient2;
qed by ASM_SIMP_TAC
  [NORM_KLEINIFY;
  REAL_LE_POW_2;
  REAL_LT_LDIV_EQ;
  REAL_MUL_LID;
  REAL_ARITH `&0 <= x ==> &0 < &1 + x`], sufficient;
|miz}));;

let NORM_POINCARIFY_LT = Miz3_inline.prove
 (`!x. norm(x) < &1 ==> norm(poincarify x) < &1`,
  ("@binding:100/independence.ml:230:4:NORM_POINCARIFY_LT:0", {miz|forall x. norm x < &1 ==> norm (poincarify x) < &1
proof
  let x be real^2;
  assume norm x < &1 [hyp];
  abs (&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2 <= &1 [sufficient6]
  proof
    cases;
    suppose x = vec 0 [case_hyp];
    qed by (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; NORM_POS_LT; REAL_POW_LT; NORM_0] THEN REAL_ARITH_TAC), hyp, case_hyp;
    suppose ~(x = vec 0) [case_hyp2];
      sqrt (&1 - norm x pow 2) <= &1 /\
      &1 - norm x pow 2 <= sqrt (&1 - norm x pow 2) [sufficient9]
      proof
        thus sqrt (&1 - norm x pow 2) <= &1
        proof
          &1 - norm x pow 2 <= &1 [sufficient12] by ASM_SIMP_TAC
            [REAL_ARITH `(&1 - x) pow 2 <= &1 - x <=> &0 <= x * (&1 - x)`;
            REAL_ARITH `&1 - x <= &1 <=> &0 <= x`;
            REAL_LE_MUL;
            REAL_POW_LE;
            REAL_SUB_LE;
            ABS_SQUARE_LE_1;
            REAL_LT_IMP_LE;
            REAL_ABS_NORM;
            NORM_POS_LE];
          &0 <= &1 /\ &1 - norm x pow 2 <= &1 pow 2 [sufficient11] by REWRITE_TAC [REAL_SUB_LE; REAL_POS; REAL_MUL_LID; REAL_POW_ONE], sufficient12;
        qed by MATCH_MP_TAC REAL_LE_LSQRT, sufficient11;
        thus &1 - norm x pow 2 <= sqrt (&1 - norm x pow 2)
        proof
          (&1 - norm x pow 2) pow 2 <= &1 - norm x pow 2 [sufficient10] by ASM_SIMP_TAC
            [REAL_ARITH `(&1 - x) pow 2 <= &1 - x <=> &0 <= x * (&1 - x)`;
            REAL_ARITH `&1 - x <= &1 <=> &0 <= x`;
            REAL_LE_MUL;
            REAL_POW_LE;
            REAL_SUB_LE;
            ABS_SQUARE_LE_1;
            REAL_LT_IMP_LE;
            REAL_ABS_NORM;
            NORM_POS_LE], hyp;
        qed by MATCH_MP_TAC REAL_LE_RSQRT, sufficient10;
      end;
      abs (&1 - sqrt (&1 - norm x pow 2)) <= norm x pow 2 [sufficient8] by MATCH_MP_TAC
        (REAL_ARITH `s <= &1 /\ &1 - x <= s ==> abs(&1 - s) <= x`), sufficient9;
      abs (&1 - sqrt (&1 - norm x pow 2)) <= &1 * norm x pow 2 [sufficient7] by REWRITE_TAC [REAL_MUL_LID], sufficient8;
    qed by ASM_SIMP_TAC [REAL_LE_LDIV_EQ; NORM_POS_LT; REAL_POW_LT; NORM_0], hyp, case_hyp2, sufficient7;
  end;
  abs ((&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2) <= &1 [sufficient5] by REWRITE_TAC [REAL_ABS_DIV; REAL_ABS_NORM; REAL_ABS_POW], sufficient6;
  norm (Cx ((&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2)) <= &1 /\
  &0 <= norm x [sufficient4] by REWRITE_TAC [NORM_POS_LE; COMPLEX_NORM_MUL; COMPLEX_NORM_CX], sufficient5;
  norm (Cx ((&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2)) * norm x <=
  &1 * norm x [sufficient3] by MATCH_MP_TAC REAL_LE_RMUL, sufficient4;
  norm (Cx ((&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2)) * norm x <=
  &1 * norm x /\
  norm x < &1 [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  norm (Cx ((&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2)) * norm x <
  &1 [sufficient] by MATCH_MP_TAC
    (REAL_ARITH `x * y <= &1 * y /\ y < &1 ==> x * y < &1`), sufficient2;
qed by REWRITE_TAC [poincarify; COMPLEX_NORM_MUL], sufficient;
|miz}));;

let KLEINIFY_POINCARIFY = Miz3_inline.prove
 (`!x. norm(x) < &1 ==> kleinify(poincarify x) = x`,
  ("@binding:100/independence.ml:247:4:KLEINIFY_POINCARIFY:0", {miz|forall x. norm x < &1 ==> kleinify (poincarify x) = x
proof
  let x be real^2;
  assume norm x < &1 [hyp];
  ~(x = Cx (&0))
  ==> Cx
      (&2 /
       (&1 +
        norm (Cx ((&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2) * x) pow
        2)) *
      Cx ((&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2) =
      Cx (&1) [sufficient2]
  proof
    assume ~(x = Cx (&0)) [hyp2];
    &0 < &1 - sqrt (&1 - norm x pow 2) /\
    &2 * (&1 - sqrt (&1 - norm x pow 2)) =
    norm x pow 2 + (&1 - sqrt (&1 - norm x pow 2)) pow 2 [sufficient8]
    proof
      thus &0 < &1 - sqrt (&1 - norm x pow 2)
      proof
        &0 <= &1 /\ &1 - norm x pow 2 < &1 pow 2 [sufficient11] by (REWRITE_TAC
          [REAL_POS; REAL_ARITH `&1 - x < &1 pow 2 <=> &0 < x`] THEN ASM_SIMP_TAC [REAL_POW_LT; COMPLEX_NORM_NZ]), hyp, hyp2;
        sqrt (&1 - norm x pow 2) < &1 [sufficient10] by MATCH_MP_TAC REAL_LT_LSQRT, sufficient11;
      qed by REWRITE_TAC [REAL_SUB_LT], sufficient10;
      thus &2 * (&1 - sqrt (&1 - norm x pow 2)) =
      norm x pow 2 + (&1 - sqrt (&1 - norm x pow 2)) pow 2
      proof
        sqrt (&1 - norm x pow 2) pow 2 = &1 - norm x pow 2 [first]
        proof
          &0 <= &1 - norm x pow 2 [sufficient9] by ASM_SIMP_TAC [REAL_SUB_LE; ABS_SQUARE_LE_1; REAL_ABS_NORM; REAL_LT_IMP_LE], hyp;
        qed by MATCH_MP_TAC SQRT_POW_2, sufficient9;
        sqrt (&1 - norm x pow 2) pow 2 = &1 - norm x pow 2
        ==> &2 * (&1 - sqrt (&1 - norm x pow 2)) =
            norm x pow 2 + (&1 - sqrt (&1 - norm x pow 2)) pow 2 [second] by CONV_TAC REAL_FIELD, hyp, hyp2;
      qed by SUBGOAL_THEN
        `sqrt(&1 - norm(x:real^2) pow 2) pow 2 = &1 - norm x pow 2`
        MP_TAC, hyp, hyp2, first, second;
    end;
    &2 *
    inv (norm x pow 2 + (&1 - sqrt (&1 - norm x pow 2)) pow 2) *
    (&1 - sqrt (&1 - norm x pow 2)) =
    &1 [sufficient7] by MATCH_MP_TAC
      (REAL_FIELD `&0 < y /\ &2 * y = x ==> &2 * inv(x) * y = &1`), sufficient8;
    (&2 *
     inv (norm x pow 2 + (&1 - sqrt (&1 - norm x pow 2)) pow 2) *
     norm x pow 2) *
    (&1 - sqrt (&1 - norm x pow 2)) *
    inv (norm x pow 2) =
    &1 [sufficient6] by ASM_SIMP_TAC
      [COMPLEX_NORM_ZERO;
      REAL_FIELD
        `~(y = &0) ==> (&2 * x * y pow 2) * z * inv(y pow 2) = &2 * x * z`], hyp, hyp2, sufficient7;
    &2 /
    ((norm x pow 2 + abs (&1 - sqrt (&1 - norm x pow 2)) pow 2) /
     norm x pow 2) *
    (&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2 =
    &1 [sufficient5] by REWRITE_TAC [REAL_POW2_ABS; real_div; REAL_INV_MUL; REAL_INV_INV], sufficient6;
    &2 /
    (&1 +
     (abs (&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2 * norm x) pow 2) *
    (&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2 =
    &1 [sufficient4] by ASM_SIMP_TAC
      [COMPLEX_NORM_ZERO;
      REAL_FIELD
        `~(y = &0)
        ==> (&1 + (a / y pow 2 * y) pow 2) = (y pow 2 + a pow 2) / y pow 2`], hyp, hyp2, sufficient5;
    &2 /
    (&1 +
     (norm (Cx ((&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2)) * norm x) pow
     2) *
    (&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2 =
    &1 [sufficient3] by REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_DIV; REAL_ABS_NORM; REAL_ABS_POW], sufficient4;
  qed by REWRITE_TAC [GSYM CX_MUL; CX_INJ; COMPLEX_NORM_MUL], sufficient3;
  Cx
  (&2 /
   (&1 +
    norm (Cx ((&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2) * x) pow 2)) *
  Cx ((&1 - sqrt (&1 - norm x pow 2)) / norm x pow 2) *
  x =
  x [sufficient] by MATCH_MP_TAC
    (COMPLEX_RING
       `(~(x = Cx(&0)) ==> w * z = Cx(&1)) ==> w * z * x = x`), sufficient2;
qed by REWRITE_TAC [kleinify; poincarify], sufficient;
|miz}));;

let POINCARIFY_KLEINIFY = Miz3_inline.prove
 (`!x. norm(x) < &1 ==> poincarify(kleinify x) = x`,
  ("@binding:100/independence.ml:268:4:POINCARIFY_KLEINIFY:0", {miz|forall x. norm x < &1 ==> poincarify (kleinify x) = x
proof
  let x be real^2;
  assume norm x < &1 [hyp];
  ~(x = Cx (&0))
  ==> Cx
      ((&1 - sqrt (&1 - norm (Cx (&2 / (&1 + norm x pow 2)) * x) pow 2)) /
       norm (Cx (&2 / (&1 + norm x pow 2)) * x) pow 2) *
      Cx (&2 / (&1 + norm x pow 2)) =
      Cx (&1) [sufficient2]
  proof
    assume ~(x = Cx (&0)) [hyp2];
    ~(&1 + norm x pow 2 = &0) [first]
    proof
      abs (norm x pow 2) < &1 [sufficient18] by ASM_REWRITE_TAC [REAL_ABS_POW; REAL_ABS_NORM; ABS_SQUARE_LT_1], hyp;
    qed by MATCH_MP_TAC (REAL_ARITH `abs(x) < &1 ==> ~(&1 + x = &0)`), sufficient18;
    ~(&1 + norm x pow 2 = &0)
    ==> (&1 - &2 * norm x pow 2 / (&1 + norm x pow 2)) pow 2 =
        &1 - &2 pow 2 * inv (&1 + norm x pow 2) pow 2 * norm x pow 2 [second] by CONV_TAC REAL_FIELD, hyp, hyp2;
    (&1 - &2 * norm x pow 2 / (&1 + norm x pow 2)) pow 2 =
    &1 - &2 pow 2 * inv (&1 + norm x pow 2) pow 2 * norm x pow 2 [sufficient17] by SUBGOAL_THEN `~(&1 + norm(x:complex) pow 2 = &0)` MP_TAC, hyp, hyp2, first, second;
    norm x pow 2 <= &1 /\
    (&1 - &2 * norm x pow 2 / (&1 + norm x pow 2)) pow 2 =
    &1 - &2 pow 2 * inv (&1 + norm x pow 2) pow 2 * norm x pow 2 [sufficient16] by ASM_SIMP_TAC [ABS_SQUARE_LE_1; REAL_ABS_NORM; REAL_LT_IMP_LE], hyp, hyp2, sufficient17;
    &2 * norm x pow 2 <= &1 * (&1 + norm x pow 2) /\
    (&1 - &2 * norm x pow 2 / (&1 + norm x pow 2)) pow 2 =
    &1 - &2 pow 2 * inv (&1 + norm x pow 2) pow 2 * norm x pow 2 [sufficient15] by REWRITE_TAC [REAL_ARITH `&2 * x <= &1 * (&1 + x) <=> x <= &1`], sufficient16;
    (&2 * norm x pow 2) / (&1 + norm x pow 2) <= &1 /\
    (&1 - &2 * norm x pow 2 / (&1 + norm x pow 2)) pow 2 =
    &1 - &2 pow 2 * inv (&1 + norm x pow 2) pow 2 * norm x pow 2 [sufficient14] by SIMP_TAC
      [REAL_LE_LDIV_EQ;
      REAL_POW_LE;
      NORM_POS_LE;
      REAL_ARITH `&0 <= x ==> &0 < &1 + x`], hyp, hyp2, sufficient15;
    &0 <= &1 - &2 * norm x pow 2 / (&1 + norm x pow 2) /\
    (&1 - &2 * norm x pow 2 / (&1 + norm x pow 2)) pow 2 =
    &1 - &2 pow 2 * inv (&1 + norm x pow 2) pow 2 * norm x pow 2 [sufficient13] by REWRITE_TAC
      [REAL_ARITH `&0 <= &1 - &2 * x / y <=> (&2 * x) / y <= &1`], sufficient14;
    sqrt (&1 - &2 pow 2 * inv (&1 + norm x pow 2) pow 2 * norm x pow 2) =
    &1 - &2 * norm x pow 2 / (&1 + norm x pow 2) [sufficient12] by MATCH_MP_TAC SQRT_UNIQUE, sufficient13;
    &1 -
    sqrt (&1 - &2 pow 2 * inv (&1 + norm x pow 2) pow 2 * norm x pow 2) =
    &2 * norm x pow 2 / (&1 + norm x pow 2) [sufficient11] by MATCH_MP_TAC (REAL_ARITH `x = &1 - y ==> &1 - x = y`), sufficient12;
    ~(norm x pow 2 = &0) /\
    abs (norm x pow 2) < &1 /\
    &1 -
    sqrt (&1 - &2 pow 2 * inv (&1 + norm x pow 2) pow 2 * norm x pow 2) =
    &2 * norm x pow 2 / (&1 + norm x pow 2) [sufficient10] by ASM_REWRITE_TAC
      [REAL_ABS_NORM;
      COMPLEX_NORM_ZERO;
      REAL_ABS_POW;
      ABS_SQUARE_LT_1;
      REAL_POW_EQ_0], hyp, hyp2, sufficient11;
    (&1 -
     sqrt (&1 - &2 pow 2 * inv (&1 + norm x pow 2) pow 2 * norm x pow 2)) *
    (&1 + norm x pow 2) pow 2 =
    &2 * norm x pow 2 * (&1 + norm x pow 2) [sufficient9] by MATCH_MP_TAC
      (REAL_FIELD
         `~(x = &0) /\ abs x < &1 /\ a = &2 * x / (&1 + x)
        ==> a * (&1 + x) pow 2 = &2 * x * (&1 + x)`), sufficient10;
    abs (abs (norm x)) < &1 /\
    (&1 -
     sqrt
     (&1 - &2 pow 2 * inv (abs (&1 + norm x pow 2)) pow 2 * norm x pow 2)) *
    abs (&1 + norm x pow 2) pow 2 =
    &2 * norm x pow 2 * (&1 + norm x pow 2) [sufficient8] by ASM_SIMP_TAC
      [REAL_ABS_NORM;
      REAL_POW_LE;
      NORM_POS_LE;
      REAL_ARITH `&0 <= x ==> abs(&1 + x) = &1 + x`], hyp, hyp2, sufficient9;
    ~(norm x = &0) /\
    abs (norm x pow 2) < &1 /\
    (&1 -
     sqrt
     (&1 - &2 pow 2 * inv (abs (&1 + norm x pow 2)) pow 2 * norm x pow 2)) *
    abs (&1 + norm x pow 2) pow 2 =
    &2 * norm x pow 2 * (&1 + norm x pow 2) [sufficient7] by ASM_REWRITE_TAC [REAL_ABS_POW; COMPLEX_NORM_ZERO; ABS_SQUARE_LT_1], hyp, hyp2, sufficient8;
    (&1 -
     sqrt
     (&1 - &2 pow 2 * inv (abs (&1 + norm x pow 2)) pow 2 * norm x pow 2)) *
    inv (&2) pow 2 *
    abs (&1 + norm x pow 2) pow 2 *
    inv (norm x) pow 2 *
    &2 *
    inv (&1 + norm x pow 2) =
    &1 [sufficient6] by MATCH_MP_TAC
      (REAL_FIELD
         `~(c = &0) /\ abs d < &1 /\ a * b = &2 * c pow 2 * (&1 + d)
        ==> a * inv(&2) pow 2 * b * inv(c) pow 2 * &2 * inv(&1 + d) = &1`), sufficient7;
    (&1 - sqrt (&1 - (&2 / abs (&1 + norm x pow 2) * norm x) pow 2)) /
    (&2 / abs (&1 + norm x pow 2) * norm x) pow 2 *
    &2 / (&1 + norm x pow 2) =
    &1 [sufficient5] by REWRITE_TAC
      [real_div;
      REAL_INV_MUL;
      REAL_INV_INV;
      GSYM REAL_MUL_ASSOC;
      REAL_INV_POW;
      REAL_POW_MUL], sufficient6;
    (&1 - sqrt (&1 - (abs (&2 / (&1 + norm x pow 2)) * norm x) pow 2)) /
    (abs (&2 / (&1 + norm x pow 2)) * norm x) pow 2 *
    &2 / (&1 + norm x pow 2) =
    &1 [sufficient4] by REWRITE_TAC [REAL_ABS_DIV; REAL_ABS_NORM; REAL_ABS_POW; REAL_ABS_NUM], sufficient5;
    (&1 - sqrt (&1 - norm (Cx (&2 / (&1 + norm x pow 2)) * x) pow 2)) /
    norm (Cx (&2 / (&1 + norm x pow 2)) * x) pow 2 *
    &2 / (&1 + norm x pow 2) =
    &1 [sufficient3] by REWRITE_TAC [COMPLEX_NORM_MUL; COMPLEX_NORM_CX], sufficient4;
  qed by REWRITE_TAC [GSYM CX_MUL; CX_INJ], sufficient3;
  Cx
  ((&1 - sqrt (&1 - norm (Cx (&2 / (&1 + norm x pow 2)) * x) pow 2)) /
   norm (Cx (&2 / (&1 + norm x pow 2)) * x) pow 2) *
  Cx (&2 / (&1 + norm x pow 2)) *
  x =
  x [sufficient] by MATCH_MP_TAC
    (COMPLEX_RING
       `(~(x = Cx(&0)) ==> w * z = Cx(&1)) ==> w * z * x = x`), sufficient2;
qed by REWRITE_TAC [kleinify; poincarify], sufficient;
|miz}));;

let DDIST_KLEINIFY = Miz3_inline.prove
 (`!w z. ~(norm w = &1) /\ ~(norm z = &1)
         ==> ddist(kleinify w,kleinify z) =
             &4 * (&1 / &2 + norm(w - z) pow 2 /
                             ((&1 - norm w pow 2) * (&1 - norm z pow 2))) pow 2
             - &1`,
  ("@binding:100/independence.ml:301:4:DDIST_KLEINIFY:0", {miz|!w z.
    ~(vector_norm w = (real_of_num 1)) /\
    ~(vector_norm z = (real_of_num 1))
    ==> ddist (kleinify w,kleinify z) =
        real_sub
        (real_mul (real_of_num 4)
        (real_pow
         (real_add (real_div (real_of_num 1) (real_of_num 2))
         (real_div (real_pow (vector_norm (vector_sub w z)) 2)
         (real_mul
          (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
         (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))))
        2))
        (real_of_num 1) [1]
proof
  !w z.
      ~(vector_norm z = (real_of_num 1))
      ==> ~(vector_norm w = (real_of_num 1))
      ==> ddist (kleinify w,kleinify z) =
          real_sub
          (real_mul (real_of_num 4)
          (real_pow
           (real_add (real_div (real_of_num 1) (real_of_num 2))
           (real_div (real_pow (vector_norm (vector_sub w z)) 2)
           (real_mul
            (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
           (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))))
          2))
          (real_of_num 1) [2]
  proof
    let w z be real^2;
    assume ~(vector_norm z = (real_of_num 1)) [3];
    assume ~(vector_norm w = (real_of_num 1)) [4];
    real_lt (real_pow (vector_norm (kleinify w)) 2) (real_of_num 1) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [REAL_POW_1_LT; NORM_KLEINIFY_LT; NORM_POS_LE; ARITH]),4,3;
    ~(real_sub (real_of_num 1) (real_pow (vector_norm (kleinify w)) 2) =
    (real_of_num 0)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x < &1 ==> ~(&1 - x = &0)"))),4,3,5;
    real_lt (real_pow (vector_norm (kleinify z)) 2) (real_of_num 1) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [REAL_POW_1_LT; NORM_KLEINIFY_LT; NORM_POS_LE; ARITH]),4,3;
    ~(real_sub (real_of_num 1) (real_pow (vector_norm (kleinify z)) 2) =
    (real_of_num 0)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x < &1 ==> ~(&1 - x = &0)"))),4,3,7;
    ~(real_sub (real_of_num 1) (real_pow (vector_norm (kleinify w)) 2) =
    (real_of_num 0)) /\
    ~(real_sub (real_of_num 1) (real_pow (vector_norm (kleinify z)) 2) =
    (real_of_num 0)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,6,8;
    ~(real_mul (real_sub (real_of_num 1) (real_pow (vector_norm (kleinify w)) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm (kleinify z)) 2)) =
    (real_of_num 0)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ENTIRE; DE_MORGAN_THM]),4,3,9;
    ~(2 = 0) [11] by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,3;
    ~(real_abs (real_pow (vector_norm z) 2) = (real_of_num 1)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [REAL_ABS_POW; REAL_POW_EQ_1; REAL_ABS_NORM]),4,3,11;
    ~(real_add (real_of_num 1) (real_pow (vector_norm z) 2) = (real_of_num 0)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "~(abs x = &1) ==> ~(&1 + x = &0)"))),4,3,12;
    ~(real_abs (real_pow (vector_norm w) 2) = (real_of_num 1)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [REAL_ABS_POW; REAL_POW_EQ_1; REAL_ABS_NORM]),4,3,11;
    ~(real_add (real_of_num 1) (real_pow (vector_norm w) 2) = (real_of_num 0)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "~(abs x = &1) ==> ~(&1 + x = &0)"))),4,3,14;
    ~(real_add (real_of_num 1) (real_pow (vector_norm z) 2) = (real_of_num 0)) /\
    ~(real_add (real_of_num 1) (real_pow (vector_norm w) 2) = (real_of_num 0)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,13,15;
    ~(real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2 =
    (real_of_num 0)) /\
    ~(real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2 =
    (real_of_num 0)) [17] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [REAL_POW_EQ_0;
  REAL_POW_EQ_1;
  REAL_ABS_NORM;
  ARITH;
  REAL_ARITH (parse_term "&1 - x = &0 <=> x = &1")]),4,3;
    real_sub
    (real_pow
    (real_sub
    (real_mul (real_add (real_of_num 1) (w dot w))
    (real_add (real_of_num 1) (z dot z)))
    (real_mul (real_of_num 4) (w dot z)))
    2)
    (real_mul (real_pow (real_sub (real_of_num 1) (w dot w)) 2)
    (real_pow (real_sub (real_of_num 1) (z dot z)) 2)) =
    real_mul (real_of_num 4)
    (real_mul
    (real_sub (real_sub (w dot w) (w dot z)) (real_sub (w dot z) (z dot z)))
    (real_add
    (real_mul (real_sub (real_of_num 1) (w dot w))
    (real_sub (real_of_num 1) (z dot z)))
    (real_sub (real_sub (w dot w) (w dot z)) (real_sub (w dot z) (z dot z))))) [18]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,3;
    real_sub
    (real_pow
    (real_sub
    (real_mul (real_add (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_mul (real_of_num 4) (w dot z)))
    2)
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)) =
    real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NORM_POW_2; DOT_LSUB; DOT_RSUB; DOT_SYM]),4,3,18;
    (~(real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2 =
    (real_of_num 0)) /\
    ~(real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2 =
    (real_of_num 0))) /\
    real_sub
    (real_pow
    (real_sub
    (real_mul (real_add (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_mul (real_of_num 4) (w dot z)))
    2)
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)) =
    real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,17,19;
    real_pow
    (real_sub
    (real_mul (real_add (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_mul (real_of_num 4) (w dot z)))
    2 =
    real_mul
    (real_add
    (real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)))
    (real_of_num 1))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_FIELD
     (parse_term
        "(~(y = &0) /\\ ~(y' = &0)) /\\ a - y * y' = b\n          ==> a = (b / (y * y') + &1) * y * y'"))),4,3,20;
    real_pow
    (real_sub
    (real_mul (real_add (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_mul (real_of_num 4) (w dot z)))
    2 =
    real_mul
    (real_add
    (real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)))
    (real_of_num 1))
    (real_mul
    (real_sub
    (real_pow (real_add (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_mul (real_of_num 4) (real_pow (vector_norm w) 2)))
    (real_sub
    (real_pow (real_add (real_of_num 1) (real_pow (vector_norm z) 2)) 2)
    (real_mul (real_of_num 4) (real_pow (vector_norm z) 2)))) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REAL_RING (parse_term "(&1 + x) pow 2 - &4 * x = (&1 - x) pow 2")]),4,3,21;
    (~(real_add (real_of_num 1) (real_pow (vector_norm z) 2) = (real_of_num 0)) /\
    ~(real_add (real_of_num 1) (real_pow (vector_norm w) 2) = (real_of_num 0))) /\
    real_pow
    (real_sub
    (real_mul (real_add (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_mul (real_of_num 4) (w dot z)))
    2 =
    real_mul
    (real_add
    (real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)))
    (real_of_num 1))
    (real_mul
    (real_sub
    (real_pow (real_add (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_mul (real_of_num 4) (real_pow (vector_norm w) 2)))
    (real_sub
    (real_pow (real_add (real_of_num 1) (real_pow (vector_norm z) 2)) 2)
    (real_mul (real_of_num 4) (real_pow (vector_norm z) 2)))) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,16,22;
    real_pow
    (real_sub (real_of_num 1)
    (real_mul
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm w) 2)))
    (real_mul
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2)))
    (w dot z))))
    2 =
    real_mul
    (real_add
    (real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)))
    (real_of_num 1))
    (real_mul
    (real_sub (real_of_num 1)
    (real_pow
    (real_mul
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm w) 2)))
    (vector_norm w))
    2))
    (real_sub (real_of_num 1)
    (real_pow
    (real_mul
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2)))
    (vector_norm z))
    2))) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_FIELD
     (parse_term
        "(~(y' = &0) /\\ ~(y = &0)) /\\\n        (y * y' - &4 * d) pow 2 =\n        b * (y pow 2 - &4 * x pow 2) * (y' pow 2 - &4 * x' pow 2)\n        ==> (&1 - &2 / y * &2 / y' * d) pow 2 =\n            b * (&1 - (&2 / y * x) pow 2) * (&1 - (&2 / y' * x') pow 2)"))),4,3,23;
    real_pow
    (real_sub (real_of_num 1)
    (real_mul
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm w) 2)))
    (real_mul
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2)))
    (w dot z))))
    2 =
    real_mul
    (real_add
    (real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)))
    (real_of_num 1))
    (real_mul
    (real_sub (real_of_num 1)
    (real_pow
    (real_mul
    (real_abs
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm w) 2))))
    (vector_norm w))
    2))
    (real_sub (real_of_num 1)
    (real_pow
    (real_mul
    (real_abs
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2))))
    (vector_norm z))
    2))) [25] by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [REAL_ABS_DIV;
  REAL_ABS_NUM;
  REAL_POW_LE;
  NORM_POS_LE;
  REAL_ARITH (parse_term "&0 <= x ==> abs(&1 + x) = &1 + x")]),4,3,24;
    real_pow
    (real_sub (real_of_num 1)
    (real_mul
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm w) 2)))
    (w dot
    real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2)) %
    z)))
    2 =
    real_mul
    (real_add
    (real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)))
    (real_of_num 1))
    (real_mul
    (real_sub (real_of_num 1)
    (real_pow
    (real_mul
    (real_abs
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm w) 2))))
    (vector_norm w))
    2))
    (real_sub (real_of_num 1)
    (real_pow
    (real_mul
    (real_abs
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2))))
    (vector_norm z))
    2))) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DOT_RMUL]),4,3,25;
    real_pow
    (real_sub (real_of_num 1)
    (complex_mul
    (Cx
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm w) 2))))
    w dot
    complex_mul
    (Cx
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2))))
    z))
    2 =
    real_mul
    (real_add
    (real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)))
    (real_of_num 1))
    (real_mul
    (real_sub (real_of_num 1)
    (real_pow
    (real_mul
    (real_abs
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm w) 2))))
    (vector_norm w))
    2))
    (real_sub (real_of_num 1)
    (real_pow
    (real_mul
    (real_abs
    (real_div (real_of_num 2)
    (real_add (real_of_num 1) (real_pow (vector_norm z) 2))))
    (vector_norm z))
    2))) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM COMPLEX_CMUL; DOT_LMUL]),4,3,26;
    real_pow (real_sub (real_of_num 1) (kleinify w dot kleinify z)) 2 =
    real_mul
    (real_add
    (real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)))
    (real_of_num 1))
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm (kleinify w)) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm (kleinify z)) 2))) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [kleinify; COMPLEX_NORM_MUL; COMPLEX_NORM_CX]),4,3,27;
    ~(real_mul (real_sub (real_of_num 1) (real_pow (vector_norm (kleinify w)) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm (kleinify z)) 2)) =
    (real_of_num 0)) /\
    real_pow (real_sub (real_of_num 1) (kleinify w dot kleinify z)) 2 =
    real_mul
    (real_add
    (real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)))
    (real_of_num 1))
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm (kleinify w)) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm (kleinify z)) 2))) [29]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,10,28;
    real_sub
    (real_div (real_pow (real_sub (real_of_num 1) (kleinify w dot kleinify z)) 2)
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm (kleinify w)) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm (kleinify z)) 2))))
    (real_of_num 1) =
    real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)) [30]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_FIELD
     (parse_term "~(y = &0) /\\ z = (w + &1) * y ==> z / y - &1 = w"))),4,3,29;
    ddist (kleinify w,kleinify z) =
    real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)) [31]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ddist; NORM_KLEINIFY_LT]),4,3,30;
    ~(real_le (real_of_num 0) (real_of_num 1) /\
    real_pow (vector_norm w) 2 = real_pow (real_of_num 1) 2)
    ==> ~(real_le (real_of_num 0) (real_of_num 1) /\
    real_pow (vector_norm z) 2 = real_pow (real_of_num 1) 2)
    ==> real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)) =
    real_sub
    (real_mul (real_of_num 4)
    (real_pow
    (real_add (real_div (real_of_num 1) (real_of_num 2))
    (real_div (real_pow (vector_norm (vector_sub w z)) 2)
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))))
    2))
    (real_of_num 1) [32] from CONV_TAC REAL_FIELD;
    ~(vector_norm w = (real_of_num 1))
    ==> ~(vector_norm z = (real_of_num 1))
    ==> real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)) =
    real_sub
    (real_mul (real_of_num 4)
    (real_pow
    (real_add (real_div (real_of_num 1) (real_of_num 2))
    (real_div (real_pow (vector_norm (vector_sub w z)) 2)
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))))
    2))
    (real_of_num 1) [33]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NORM_EQ_SQUARE; GSYM NORM_POW_2]),32;
    real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)) =
    real_sub
    (real_mul (real_of_num 4)
    (real_pow
    (real_add (real_div (real_of_num 1) (real_of_num 2))
    (real_div (real_pow (vector_norm (vector_sub w z)) 2)
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))))
    2))
    (real_of_num 1) [34]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,33;
    ddist (kleinify w,kleinify z) =
    real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)) /\
    real_div
    (real_mul (real_of_num 4)
    (real_mul (real_pow (vector_norm (vector_sub w z)) 2)
    (real_add
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))
    (real_pow (vector_norm (vector_sub w z)) 2))))
    (real_mul
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm w) 2)) 2)
    (real_pow (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)) 2)) =
    real_sub
    (real_mul (real_of_num 4)
    (real_pow
    (real_add (real_div (real_of_num 1) (real_of_num 2))
    (real_div (real_pow (vector_norm (vector_sub w z)) 2)
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))))
    2))
    (real_of_num 1) [35]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,31,34;
    ?y.
    ddist (kleinify w,kleinify z) = y /\
    y =
    real_sub
    (real_mul (real_of_num 4)
    (real_pow
    (real_add (real_div (real_of_num 1) (real_of_num 2))
    (real_div (real_pow (vector_norm (vector_sub w z)) 2)
    (real_mul (real_sub (real_of_num 1) (real_pow (vector_norm w) 2))
    (real_sub (real_of_num 1) (real_pow (vector_norm z) 2)))))
    2))
    (real_of_num 1) [36]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "(&4 * norm(w - z:real^2) pow 2 *\n     ((&1 - norm w pow 2) * (&1 - norm z pow 2) + norm(w - z) pow 2)) /\n    ((&1 - norm w pow 2) pow 2 * (&1 - norm z pow 2) pow 2)")),4,3,35;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),4,3,36;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DDIST_KLEINIFY_EQ = Miz3_inline.prove
 (`!w z w' z'.
      ~(norm w = &1) /\ ~(norm z = &1) /\ ~(norm w' = &1) /\ ~(norm z' = &1) /\
      norm(w - z) pow 2 * (&1 - norm w' pow 2) * (&1 - norm z' pow 2) =
      norm(w' - z') pow 2 * (&1 - norm w pow 2) * (&1 - norm z pow 2)
      ==> ddist(kleinify w,kleinify z) = ddist(kleinify w',kleinify z')`,
  ("@binding:100/independence.ml:344:4:DDIST_KLEINIFY_EQ:0", {miz|forall w z w' z'.
    ~(norm w = &1) /\
    ~(norm z = &1) /\
    ~(norm w' = &1) /\
    ~(norm z' = &1) /\
    norm (w - z) pow 2 * (&1 - norm w' pow 2) * (&1 - norm z' pow 2) =
    norm (w' - z') pow 2 * (&1 - norm w pow 2) * (&1 - norm z pow 2)
    ==> ddist (kleinify w,kleinify z) = ddist (kleinify w',kleinify z') by (SIMP_TAC [DDIST_KLEINIFY; NORM_EQ_SQUARE; GSYM NORM_POW_2; REAL_POS] THEN CONV_TAC REAL_FIELD);
|miz}));;

let NORM_KLEINIFY_MOEBIUS_LT = Miz3_inline.prove
 (`!w x. norm w < &1 /\ norm x < &1
         ==> norm(kleinify(moebius_function (&0) w x)) < &1`,
  ("@binding:100/independence.ml:353:4:NORM_KLEINIFY_MOEBIUS_LT:0", {miz|forall w x.
    norm w < &1 /\ norm x < &1
    ==> norm (kleinify (moebius_function (&0) w x)) < &1 by SIMP_TAC [MOEBIUS_FUNCTION_NORM_LT_1; NORM_KLEINIFY_LT; REAL_LT_IMP_NE];
|miz}));;

let DDIST_KLEINIFY_MOEBIUS = Miz3_inline.prove
 (`!w x y. norm w < &1 /\ norm x < &1 /\ norm y < &1
           ==> ddist(kleinify(moebius_function (&0) w x),
                     kleinify(moebius_function (&0) w y)) =
               ddist(kleinify x,kleinify y)`,
  ("@binding:100/independence.ml:358:4:DDIST_KLEINIFY_MOEBIUS:0", {miz|forall w x y.
    norm w < &1 /\ norm x < &1 /\ norm y < &1
    ==> ddist
        (kleinify (moebius_function (&0) w x),
         kleinify (moebius_function (&0) w y)) =
        ddist (kleinify x,kleinify y)
proof
  let w x y be real^2;
  assume norm w < &1 /\ norm x < &1 /\ norm y < &1 [hyp];
  ~(Cx (&1) - cnj w * x = Cx (&0)) /\ ~(Cx (&1) - cnj w * y = Cx (&0)) [first]
  proof
    ~(Cx (&1) = cnj w * x) /\ ~(Cx (&1) = cnj w * y) [sufficient4]
    proof
      thus ~(Cx (&1) = cnj w * x)
      proof
        &0 <= norm (cnj w) /\ norm (cnj w) < &1 /\ &0 <= norm x /\ norm x < &1 [sufficient12] by (REWRITE_TAC [NORM_POS_LE] THEN ASM_REWRITE_TAC [COMPLEX_NORM_CNJ]), hyp;
        norm (cnj w) * norm x < &1 * &1 [sufficient11] by MATCH_MP_TAC REAL_LT_MUL2, sufficient12;
        norm (cnj w) * norm x < &1 [sufficient10] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID], hyp, sufficient11;
        norm (cnj w * x) < norm (Cx (&1)) [sufficient9] by REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_NORM_MUL], sufficient10;
      qed by MATCH_MP_TAC
        (MESON [REAL_LT_REFL] `norm(x) < norm(y) ==> ~(y = x)`), sufficient9;
      thus ~(Cx (&1) = cnj w * y)
      proof
        &0 <= norm (cnj w) /\ norm (cnj w) < &1 /\ &0 <= norm y /\ norm y < &1 [sufficient8] by (REWRITE_TAC [NORM_POS_LE] THEN ASM_REWRITE_TAC [COMPLEX_NORM_CNJ]), hyp;
        norm (cnj w) * norm y < &1 * &1 [sufficient7] by MATCH_MP_TAC REAL_LT_MUL2, sufficient8;
        norm (cnj w) * norm y < &1 [sufficient6] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID], hyp, sufficient7;
        norm (cnj w * y) < norm (Cx (&1)) [sufficient5] by REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_NORM_MUL], sufficient6;
      qed by MATCH_MP_TAC
        (MESON [REAL_LT_REFL] `norm(x) < norm(y) ==> ~(y = x)`), sufficient5;
    end;
  qed by REWRITE_TAC [COMPLEX_SUB_0], sufficient4;
  now [second]
    assume ~(Cx (&1) - cnj w * x = Cx (&0)) [hyp2];
    assume ~(Cx (&1) - cnj w * y = Cx (&0)) [hyp3];
    thus norm
    ((x - w) / (Cx (&1) - cnj w * x) - (y - w) / (Cx (&1) - cnj w * y)) pow
    2 *
    (&1 - norm x pow 2) *
    (&1 - norm y pow 2) =
    norm (x - y) pow 2 *
    (&1 - norm ((x - w) / (Cx (&1) - cnj w * x)) pow 2) *
    (&1 - norm ((y - w) / (Cx (&1) - cnj w * y)) pow 2)
    proof
      (((&1 + --(Re w * Re w - Im w * --Im w)) * (Re x + --Re y) -
        (&0 + --(Re w * --Im w + Im w * Re w)) * (Im x + --Im y)) *
       ((&1 + --(Re w * Re w - Im w * --Im w)) * (Re x + --Re y) -
        (&0 + --(Re w * --Im w + Im w * Re w)) * (Im x + --Im y)) +
       ((&1 + --(Re w * Re w - Im w * --Im w)) * (Im x + --Im y) +
        (&0 + --(Re w * --Im w + Im w * Re w)) * (Re x + --Re y)) *
       ((&1 + --(Re w * Re w - Im w * --Im w)) * (Im x + --Im y) +
        (&0 + --(Re w * --Im w + Im w * Re w)) * (Re x + --Re y))) *
      (&1 - (Re x * Re x + Im x * Im x)) *
      (&1 - (Re y * Re y + Im y * Im y)) =
      ((Re x + --Re y) * (Re x + --Re y) + (Im x + --Im y) * (Im x + --Im y)) *
      (((&1 + --(Re w * Re x - --Im w * Im x)) *
        (&1 + --(Re w * Re x - --Im w * Im x)) +
        (&0 + --(Re w * Im x + --Im w * Re x)) *
        (&0 + --(Re w * Im x + --Im w * Re x))) -
       ((Re x + --Re w) * (Re x + --Re w) +
        (Im x + --Im w) * (Im x + --Im w))) *
      (((&1 + --(Re w * Re y - --Im w * Im y)) *
        (&1 + --(Re w * Re y - --Im w * Im y)) +
        (&0 + --(Re w * Im y + --Im w * Re y)) *
        (&0 + --(Re w * Im y + --Im w * Re y))) -
       ((Re y + --Re w) * (Re y + --Re w) +
        (Im y + --Im w) * (Im y + --Im w))) [sufficient21] by REAL_ARITH_TAC, hyp, hyp2, hyp3;
      (((Cx (&1) - w * cnj w) * (x - y))$1 *
       ((Cx (&1) - w * cnj w) * (x - y))$1 +
       ((Cx (&1) - w * cnj w) * (x - y))$2 *
       ((Cx (&1) - w * cnj w) * (x - y))$2) *
      (&1 - (x$1 * x$1 + x$2 * x$2)) *
      (&1 - (y$1 * y$1 + y$2 * y$2)) =
      ((x - y)$1 * (x - y)$1 + (x - y)$2 * (x - y)$2) *
      (((Cx (&1) - cnj w * x)$1 * (Cx (&1) - cnj w * x)$1 +
        (Cx (&1) - cnj w * x)$2 * (Cx (&1) - cnj w * x)$2) -
       ((x - w)$1 * (x - w)$1 + (x - w)$2 * (x - w)$2)) *
      (((Cx (&1) - cnj w * y)$1 * (Cx (&1) - cnj w * y)$1 +
        (Cx (&1) - cnj w * y)$2 * (Cx (&1) - cnj w * y)$2) -
       ((y - w)$1 * (y - w)$1 + (y - w)$2 * (y - w)$2)) [sufficient20] by REWRITE_TAC
        [GSYM RE_DEF;
        GSYM IM_DEF;
        complex_sub;
        complex_mul;
        CX_DEF;
        complex_add;
        RE;
        IM;
        cnj;
        complex_neg], sufficient21;
      norm ((Cx (&1) - w * cnj w) * (x - y)) pow 2 *
      (&1 - norm x pow 2) *
      (&1 - norm y pow 2) =
      norm (x - y) pow 2 *
      (norm (Cx (&1) - cnj w * x) pow 2 - norm (x - w) pow 2) *
      (norm (Cx (&1) - cnj w * y) pow 2 - norm (y - w) pow 2) [sufficient19] by REWRITE_TAC [NORM_POW_2; DOT_2], sufficient20;
      (norm (Cx (&1) - w * cnj w) * norm (x - y)) pow 2 *
      (&1 - norm x pow 2) *
      (&1 - norm y pow 2) =
      norm (x - y) pow 2 *
      (norm (Cx (&1) - cnj w * x) pow 2 - norm (x - w) pow 2) *
      (norm (Cx (&1) - cnj w * y) pow 2 - norm (y - w) pow 2) [sufficient18] by REWRITE_TAC [GSYM COMPLEX_NORM_MUL], sufficient19;
      ((norm (Cx (&1) - w * cnj w) * norm (x - y)) pow 2 *
       inv ((norm (Cx (&1) - cnj w * x) * norm (Cx (&1) - cnj w * y)) pow 2)) *
      (&1 - norm x pow 2) *
      (&1 - norm y pow 2) =
      norm (x - y) pow 2 *
      ((norm (Cx (&1) - cnj w * x) pow 2 - norm (x - w) pow 2) *
       (norm (Cx (&1) - cnj w * y) pow 2 - norm (y - w) pow 2)) *
      inv ((norm (Cx (&1) - cnj w * x) * norm (Cx (&1) - cnj w * y)) pow 2) [sufficient17] by MATCH_MP_TAC
        (REAL_RING `x * y:real = w * z ==> (x * i) * y = w * z * i`), sufficient18;
      (norm (Cx (&1) - w * cnj w) * norm (x - y)) pow 2 /
      (norm (Cx (&1) - cnj w * x) * norm (Cx (&1) - cnj w * y)) pow 2 *
      (&1 - norm x pow 2) *
      (&1 - norm y pow 2) =
      norm (x - y) pow 2 *
      ((norm (Cx (&1) - cnj w * x) pow 2 - norm (x - w) pow 2) *
       (norm (Cx (&1) - cnj w * y) pow 2 - norm (y - w) pow 2)) /
      (norm (Cx (&1) - cnj w * x) * norm (Cx (&1) - cnj w * y)) pow 2 [sufficient16] by REWRITE_TAC [real_div], sufficient17;
      (norm ((Cx (&1) - w * cnj w) * (x - y)) /
       norm ((Cx (&1) - cnj w * x) * (Cx (&1) - cnj w * y))) pow
      2 *
      (&1 - norm x pow 2) *
      (&1 - norm y pow 2) =
      norm (x - y) pow 2 *
      ((norm (Cx (&1) - cnj w * x) pow 2 - norm (x - w) pow 2) *
       (norm (Cx (&1) - cnj w * y) pow 2 - norm (y - w) pow 2)) /
      (norm (Cx (&1) - cnj w * x) * norm (Cx (&1) - cnj w * y)) pow 2 [sufficient15] by REWRITE_TAC [REAL_POW_DIV; COMPLEX_NORM_MUL], sufficient16;
      (norm ((Cx (&1) - w * cnj w) * (x - y)) /
       norm ((Cx (&1) - cnj w * x) * (Cx (&1) - cnj w * y))) pow
      2 *
      (&1 - norm x pow 2) *
      (&1 - norm y pow 2) =
      norm (x - y) pow 2 *
      (&1 - (norm (x - w) / norm (Cx (&1) - cnj w * x)) pow 2) *
      (&1 - (norm (y - w) / norm (Cx (&1) - cnj w * y)) pow 2) [sufficient14] by ASM_SIMP_TAC
        [COMPLEX_NORM_ZERO;
        REAL_FIELD
          `~(y = &0) /\ ~(y' = &0)
            ==> (&1 - (x / y) pow 2) * (&1 - (x' / y') pow 2) =
                ((y pow 2 - x pow 2) * (y' pow 2 - x' pow 2)) / (y * y') pow 2`], hyp, hyp2, hyp3, sufficient15;
      norm
      (((Cx (&1) - w * cnj w) * (x - y)) /
       ((Cx (&1) - cnj w * x) * (Cx (&1) - cnj w * y))) pow
      2 *
      (&1 - norm x pow 2) *
      (&1 - norm y pow 2) =
      norm (x - y) pow 2 *
      (&1 - norm ((x - w) / (Cx (&1) - cnj w * x)) pow 2) *
      (&1 - norm ((y - w) / (Cx (&1) - cnj w * y)) pow 2) [sufficient13] by REWRITE_TAC [COMPLEX_NORM_DIV; COMPLEX_NORM_POW], sufficient14;
    qed by ASM_SIMP_TAC
      [COMPLEX_FIELD
         `~(Cx(&1) - cnj w * x = Cx(&0)) /\ ~(Cx(&1) - cnj w * y = Cx(&0))
          ==> (x - w) / (Cx (&1) - cnj w * x) - (y - w) / (Cx (&1) - cnj w * y) =
              ((Cx(&1) - w * cnj w) * (x - y)) /
              ((Cx (&1) - cnj w * x) * (Cx (&1) - cnj w * y))`], hyp, hyp2, hyp3, sufficient13;
  end;
  norm
  ((x - w) / (Cx (&1) - cnj w * x) - (y - w) / (Cx (&1) - cnj w * y)) pow
  2 *
  (&1 - norm x pow 2) *
  (&1 - norm y pow 2) =
  norm (x - y) pow 2 *
  (&1 - norm ((x - w) / (Cx (&1) - cnj w * x)) pow 2) *
  (&1 - norm ((y - w) / (Cx (&1) - cnj w * y)) pow 2) [sufficient3] by SUBGOAL_THEN
    `~(Cx(&1) - cnj w * x = Cx(&0)) /\ ~(Cx(&1) - cnj w * y = Cx(&0))`
    STRIP_ASSUME_TAC, hyp, first, second;
  norm (moebius_function (&0) w x - moebius_function (&0) w y) pow 2 *
  (&1 - norm x pow 2) *
  (&1 - norm y pow 2) =
  norm (x - y) pow 2 *
  (&1 - norm (moebius_function (&0) w x) pow 2) *
  (&1 - norm (moebius_function (&0) w y) pow 2) [sufficient2] by REWRITE_TAC [MOEBIUS_FUNCTION_SIMPLE], sufficient3;
  ~(norm (moebius_function (&0) w x) = &1) /\
  ~(norm (moebius_function (&0) w y) = &1) /\
  ~(norm x = &1) /\
  ~(norm y = &1) /\
  norm (moebius_function (&0) w x - moebius_function (&0) w y) pow 2 *
  (&1 - norm x pow 2) *
  (&1 - norm y pow 2) =
  norm (x - y) pow 2 *
  (&1 - norm (moebius_function (&0) w x) pow 2) *
  (&1 - norm (moebius_function (&0) w y) pow 2) [sufficient] by ASM_SIMP_TAC [MOEBIUS_FUNCTION_NORM_LT_1; REAL_LT_IMP_NE], hyp, sufficient2;
qed by MATCH_MP_TAC DDIST_KLEINIFY_EQ, sufficient;
|miz}));;

let COLLINEAR_KLEINIFY_MOEBIUS = Miz3_inline.prove
 (`!w x y z. norm w < &1 /\ norm x < &1 /\ norm y < &1 /\ norm z < &1
             ==> (collinear {kleinify(moebius_function (&0) w x),
                             kleinify(moebius_function (&0) w y),
                             kleinify(moebius_function (&0) w z)} <=>
                  collinear {kleinify x,kleinify y,kleinify z})`,
  ("@binding:100/independence.ml:392:4:COLLINEAR_KLEINIFY_MOEBIUS:0", {miz|!w x y z. norm w < &1 /\ norm x < &1 /\ norm y < &1 /\ norm z < &1
             ==> (collinear {kleinify(moebius_function (&0) w x),
                             kleinify(moebius_function (&0) w y),
                             kleinify(moebius_function (&0) w z)} <=>
                  collinear {kleinify x,kleinify y,kleinify z}) by exec_tactic "REPEAT STRIP_TAC THEN\n  REWRITE_TAC[COLLINEAR_3_2D; kleinify; GSYM RE_DEF; GSYM IM_DEF] THEN\n  REWRITE_TAC[RE_MUL_CX; IM_MUL_CX] THEN\n  SIMP_TAC[NORM_POS_LE; REAL_POW_LE; REAL_ARITH `&0 <= x ==> ~(&1 + x = &0)`;\n     REAL_FIELD\n     `~(nx = &0) /\\ ~(ny = &0) /\\ ~(nz = &0)\n      ==> ((&2 / nz * rz - &2 / nx * rx) * (&2 / ny * iy - &2 / nx * ix) =\n           (&2 / ny * ry - &2 / nx * rx) * (&2 / nz * iz - &2 / nx * ix) <=>\n           (nx * rz - nz * rx) * (nx * iy - ny * ix) =\n           (nx * ry - ny * rx) * (nx * iz - nz * ix))`] THEN\n  REWRITE_TAC[COMPLEX_NORM_DIV; MOEBIUS_FUNCTION_SIMPLE] THEN\n  ONCE_REWRITE_TAC[COMPLEX_DIV_CNJ] THEN\n  REWRITE_TAC[RE_DIV_CX; GSYM CX_POW; IM_DIV_CX] THEN\n  SUBGOAL_THEN\n   `~(Cx (&1) - cnj w * x = Cx(&0)) /\\ ~(Cx (&1) - cnj w * y = Cx(&0)) /\\\n    ~(Cx (&1) - cnj w * z = Cx(&0))`\n  STRIP_ASSUME_TAC THENL\n   [REWRITE_TAC[COMPLEX_SUB_0] THEN REPEAT CONJ_TAC THEN\n    MATCH_MP_TAC(MESON[REAL_LT_REFL] `norm x < norm y ==> ~(y = x)`) THEN\n    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX] THEN\n    ONCE_REWRITE_TAC[REAL_ARITH `abs(&1) = &1 * &1`] THEN\n    MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];\n    ALL_TAC] THEN\n  ASM_SIMP_TAC[COMPLEX_NORM_ZERO; REAL_FIELD\n   `~(nx = &0) /\\ ~(ny = &0) /\\ ~(nz = &0)\n    ==>(((&1 + (nxw / nx) pow 2) * rz / nz pow 2 -\n         (&1 + (nzw / nz) pow 2) * rx / nx pow 2) *\n        ((&1 + (nxw / nx) pow 2) * iy / ny pow 2 -\n         (&1 + (nyw / ny) pow 2) * ix / nx pow 2) =\n        ((&1 + (nxw / nx) pow 2) * ry / ny pow 2 -\n         (&1 + (nyw / ny) pow 2) * rx / nx pow 2) *\n        ((&1 + (nxw / nx) pow 2) * iz / nz pow 2 -\n         (&1 + (nzw / nz) pow 2) * ix / nx pow 2) <=>\n        ((nx pow 2 + nxw pow 2) * rz - (nz pow 2 + nzw pow 2) * rx) *\n        ((nx pow 2 + nxw pow 2) * iy - (ny pow 2 + nyw pow 2) * ix) =\n        ((nx pow 2 + nxw pow 2) * ry - (ny pow 2 + nyw pow 2) * rx) *\n        ((nx pow 2 + nxw pow 2) * iz - (nz pow 2 + nzw pow 2) * ix))`] THEN\n  REWRITE_TAC[COMPLEX_SQNORM; complex_sub; complex_mul; complex_add;\n              complex_neg; cnj; CX_DEF; RE; IM] THEN\n  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN MATCH_MP_TAC(REAL_RING\n   `!a b. a * lhs = b * rhs /\\ ~(a = &0) /\\ ~(b = &0)\n          ==> (lhs = &0 <=> rhs = &0)`) THEN\n  EXISTS_TAC `Re x pow 2 + Im x pow 2 + &1` THEN\n  EXISTS_TAC `--(Re w pow 2 + Im w pow 2 - &1) pow 3 *\n              ((&1 - Re(x) pow 2 - Im(x) pow 2) *\n               (&1 - Re(w) pow 2 - Im(w) pow 2) +\n               &2 * (Re w - Re x) pow 2 + &2 * (Im w - Im x) pow 2)` THEN\n  REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM; REAL_POW_EQ_0; ARITH_EQ] THEN\n  REPEAT CONJ_TAC THENL\n   [REAL_ARITH_TAC;\n    MATCH_MP_TAC(REAL_ARITH `&0 <= x + y ==> ~(x + y + &1 = &0)`) THEN\n    ASM_SIMP_TAC[GSYM COMPLEX_SQNORM; REAL_LE_POW_2];\n    MATCH_MP_TAC(REAL_ARITH `x + y < &1 ==> ~(--(x + y - &1) = &0)`) THEN\n    ASM_SIMP_TAC[GSYM COMPLEX_SQNORM; REAL_POW_1_LT; NORM_POS_LE; ARITH];\n    MATCH_MP_TAC(REAL_ARITH `&0 < x /\\ &0 <= y ==> ~(x + y = &0)`) THEN\n    SIMP_TAC[REAL_LE_ADD; REAL_LE_MUL; REAL_POS; REAL_LE_POW_2] THEN\n    MATCH_MP_TAC REAL_LT_MUL THEN\n    ASM_REWRITE_TAC[REAL_ARITH `&0 < &1 - x - y <=> x + y < &1`] THEN\n    ASM_SIMP_TAC[GSYM COMPLEX_SQNORM; REAL_POW_1_LT; NORM_POS_LE; ARITH]]";
|miz}));;

let BETWEEN_KLEINIFY_MOEBIUS = Miz3_inline.prove
 (`!w x y z. norm w < &1 /\ norm x < &1 /\ norm y < &1 /\ norm z < &1
             ==> (between (kleinify(moebius_function (&0) w x))
                          (kleinify(moebius_function (&0) w y),
                           kleinify(moebius_function (&0) w z)) <=>
                  between (kleinify x) (kleinify y,kleinify z))`,
  ("@binding:100/independence.ml:458:4:BETWEEN_KLEINIFY_MOEBIUS:0", {miz|forall w x y z.
    norm w < &1 /\ norm x < &1 /\ norm y < &1 /\ norm z < &1
    ==> (between (kleinify (moebius_function (&0) w x))
         (kleinify (moebius_function (&0) w y),
          kleinify (moebius_function (&0) w z)) <=>
         between (kleinify x) (kleinify y,kleinify z)) by SIMP_TAC
  [BETWEEN_COLLINEAR_DDIST_EQ;
  NORM_KLEINIFY_MOEBIUS_LT;
  NORM_KLEINIFY_LT;
  REAL_LT_IMP_NE;
  COLLINEAR_KLEINIFY_MOEBIUS;
  DDIST_KLEINIFY_MOEBIUS];
|miz}));;

let hyperbolic_isometry = new_definition
 `hyperbolic_isometry (f:real^2->real^2) <=>
    (!x. norm x < &1 ==> norm(f x) < &1) /\
    (!x y. norm x < &1 /\ norm y < &1 ==> ddist(f x,f y) = ddist(x,y)) /\
    (!x y z. norm x < &1 /\ norm y < &1 /\ norm z < &1
             ==> (between (f x) (f y,f z) <=> between x (y,z)))`;;

let HYPERBOLIC_TRANSLATION = Miz3_inline.prove
 (`!w. norm w < &1
       ==> ?f:real^2->real^2 g:real^2->real^2.
                hyperbolic_isometry f /\ hyperbolic_isometry g /\
                f(w) = vec 0 /\ g(vec 0) = w /\
                (!x. norm x < &1 ==> f(g x) = x) /\
                (!x. norm x < &1 ==> g(f x) = x)`,
  ("@binding:100/independence.ml:475:4:HYPERBOLIC_TRANSLATION:0", {miz|!w. (norm w < &1
==> (exists f g.
         hyperbolic_isometry f /\
         hyperbolic_isometry g /\
         f w = vec 0 /\
         g (vec 0) = w /\
         (forall x. norm x < &1 ==> f (g x) = x) /\
         (forall x. norm x < &1 ==> g (f x) = x)))
proof
  let w be real^2;
  assume norm w < &1 [hyp];
  kleinify (moebius_function (&0) (poincarify w) (poincarify w)) = vec 0 /\
  kleinify (moebius_function (&0) (--poincarify w) (poincarify (vec 0))) =
  w [sufficient3] by ASM_SIMP_TAC
    [MOEBIUS_FUNCTION_SIMPLE;
    COMPLEX_SUB_REFL;
    complex_div;
    COMPLEX_VEC_0;
    KLEINIFY_0;
    POINCARIFY_0;
    COMPLEX_MUL_LZERO;
    COMPLEX_MUL_RZERO;
    COMPLEX_SUB_LZERO;
    COMPLEX_NEG_NEG;
    COMPLEX_SUB_RZERO;
    COMPLEX_INV_1;
    COMPLEX_MUL_RID;
    KLEINIFY_POINCARIFY], hyp;
  ((forall x.
        norm x < &1
        ==> norm
            ((\x.
                  kleinify
                  (moebius_function (&0) (poincarify w) (poincarify x)))
            x) <
            &1) /\
   (forall x y.
        norm x < &1 /\ norm y < &1
        ==> ddist
            ((\x.
                  kleinify
                  (moebius_function (&0) (poincarify w) (poincarify x)))
             x,
             (\x.
                  kleinify
                  (moebius_function (&0) (poincarify w) (poincarify x)))
             y) =
            ddist (x,y)) /\
   (forall x y z.
        norm x < &1 /\ norm y < &1 /\ norm z < &1
        ==> (between
             ((\x.
                   kleinify
                   (moebius_function (&0) (poincarify w) (poincarify x)))
             x)
             ((\x.
                   kleinify
                   (moebius_function (&0) (poincarify w) (poincarify x)))
              y,
              (\x.
                   kleinify
                   (moebius_function (&0) (poincarify w) (poincarify x)))
              z) <=>
             between x (y,z)))) /\
  ((forall x.
        norm x < &1
        ==> norm
            ((\x.
                  kleinify
                  (moebius_function (&0) (--poincarify w) (poincarify x)))
            x) <
            &1) /\
   (forall x y.
        norm x < &1 /\ norm y < &1
        ==> ddist
            ((\x.
                  kleinify
                  (moebius_function (&0) (--poincarify w) (poincarify x)))
             x,
             (\x.
                  kleinify
                  (moebius_function (&0) (--poincarify w) (poincarify x)))
             y) =
            ddist (x,y)) /\
   (forall x y z.
        norm x < &1 /\ norm y < &1 /\ norm z < &1
        ==> (between
             ((\x.
                   kleinify
                   (moebius_function (&0) (--poincarify w)
                   (poincarify x)))
             x)
             ((\x.
                   kleinify
                   (moebius_function (&0) (--poincarify w)
                   (poincarify x)))
              y,
              (\x.
                   kleinify
                   (moebius_function (&0) (--poincarify w)
                   (poincarify x)))
              z) <=>
             between x (y,z)))) /\
  (\x. kleinify (moebius_function (&0) (poincarify w) (poincarify x))) w =
  vec 0 /\
  (\x. kleinify (moebius_function (&0) (--poincarify w) (poincarify x)))
  (vec 0) =
  w /\
  (forall x.
       norm x < &1
       ==> (\x.
                kleinify
                (moebius_function (&0) (poincarify w) (poincarify x)))
           ((\x.
                 kleinify
                 (moebius_function (&0) (--poincarify w) (poincarify x)))
           x) =
           x) /\
  (forall x.
       norm x < &1
       ==> (\x.
                kleinify
                (moebius_function (&0) (--poincarify w) (poincarify x)))
           ((\x.
                 kleinify
                 (moebius_function (&0) (poincarify w) (poincarify x)))
           x) =
           x) [sufficient2] by ASM_SIMP_TAC
    [NORM_KLEINIFY_MOEBIUS_LT;
    NORM_POINCARIFY_LT;
    DDIST_KLEINIFY_MOEBIUS;
    KLEINIFY_POINCARIFY;
    VECTOR_NEG_NEG;
    BETWEEN_KLEINIFY_MOEBIUS;
    NORM_NEG;
    MOEBIUS_FUNCTION_COMPOSE;
    POINCARIFY_KLEINIFY;
    MOEBIUS_FUNCTION_NORM_LT_1], hyp, sufficient3;
  exists f g.
      ((forall x.
            (norm :real^2->real) x < &1
            ==> (norm :real^2->real) (f x) < &1) /\
       (forall x y.
            (norm :real^2->real) x < &1 /\ (norm :real^2->real) y < &1
            ==> ddist (f x,f y) = ddist (x,y)) /\
       (forall x y z.
            (norm :real^2->real) x < &1 /\
            (norm :real^2->real) y < &1 /\
            (norm :real^2->real) z < &1
            ==> (between (f x) (f y,f z) <=> between x (y,z)))) /\
      ((forall x.
            (norm :real^2->real) x < &1
            ==> (norm :real^2->real) (g x) < &1) /\
       (forall x y.
            (norm :real^2->real) x < &1 /\ (norm :real^2->real) y < &1
            ==> ddist (g x,g y) = ddist (x,y)) /\
       (forall x y z.
            (norm :real^2->real) x < &1 /\
            (norm :real^2->real) y < &1 /\
            (norm :real^2->real) z < &1
            ==> (between (g x) (g y,g z) <=> between x (y,z)))) /\
      f w = vec 0 /\
      g (vec 0) = w /\
      (forall x. (norm :real^2->real) x < &1 ==> f (g x) = x) /\
      (forall x. (norm :real^2->real) x < &1 ==> g (f x) = x) [sufficient] by MAP_EVERY EXISTS_TAC
    [`\x. kleinify(moebius_function(&0) (poincarify w) (poincarify x))`;
    `\x. kleinify(moebius_function(&0) (--(poincarify w)) (poincarify x))`], hyp, sufficient2;
qed by SIMP_TAC [hyperbolic_isometry], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Our model.                                                                *)
(* ------------------------------------------------------------------------- *)

let plane_tybij =
  let th = Miz3_inline.prove
   (`?x:real^2. norm x < &1`,
    ("@binding:100/independence.ml:500:11:__miz3_local_26900:0", {miz|exists x. (norm :real^2->real) x < &1
proof
  take (vec :num->real^2) 0;
qed by NORM_ARITH_TAC;
|miz})) in
  new_type_definition "plane" ("mk_plane","dest_plane") th;;

let pbetween = new_definition
 `pbetween y (x,z) <=> between (dest_plane y) (dest_plane x,dest_plane z)`;;

let pdist = new_definition
 `pdist(x,y) = ddist(dest_plane x,dest_plane y)`;;

let DEST_PLANE_NORM_LT = Miz3_inline.prove
 (`!x. norm(dest_plane x) < &1`,
  ("@binding:100/independence.ml:511:4:DEST_PLANE_NORM_LT:0", {miz|forall x. norm (dest_plane x) < &1 by MESON_TAC [plane_tybij];
|miz}));;

let DEST_PLANE_EQ = Miz3_inline.prove
 (`!x y. dest_plane x = dest_plane y <=> x = y`,
  ("@binding:100/independence.ml:515:4:DEST_PLANE_EQ:0", {miz|forall x y. dest_plane x = dest_plane y <=> x = y by MESON_TAC [plane_tybij];
|miz}));;

let FORALL_DEST_PLANE = Miz3_inline.prove
 (`!P. (!x. P(dest_plane x)) <=> (!x. norm x < &1 ==> P x)`,
  ("@binding:100/independence.ml:519:4:FORALL_DEST_PLANE:0", {miz|forall P.
    (forall x. P (dest_plane x)) <=> (forall x. norm x < &1 ==> P x) by MESON_TAC [plane_tybij];
|miz}));;

let EXISTS_DEST_PLANE = Miz3_inline.prove
 (`!P. (?x. P(dest_plane x)) <=> (?x. norm x < &1 /\ P x)`,
  ("@binding:100/independence.ml:523:4:EXISTS_DEST_PLANE:0", {miz|forall P.
    (exists x. P (dest_plane x)) <=> (exists x. norm x < &1 /\ P x) by MESON_TAC [plane_tybij];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 1 (reflexivity for equidistance).                                   *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_1_NONEUCLIDEAN = Miz3_inline.prove
 (`!a b. pdist(a,b) = pdist(b,a)`,
  ("@binding:100/independence.ml:531:4:TARSKI_AXIOM_1_NONEUCLIDEAN:0", {miz|forall a b. pdist (a,b) = pdist (b,a) by REWRITE_TAC [pdist; DDIST_SYM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 2 (transitivity for equidistance).                                  *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_2_NONEUCLIDEAN = Miz3_inline.prove
 (`!a b p q r s.
        pdist(a,b) = pdist(p,q) /\ pdist(a,b) = pdist(r,s)
        ==> pdist(p,q) = pdist(r,s)`,
  ("@binding:100/independence.ml:539:4:TARSKI_AXIOM_2_NONEUCLIDEAN:0", {miz|forall a b p q r s.
    pdist (a,b) = pdist (p,q) /\ pdist (a,b) = pdist (r,s)
    ==> pdist (p,q) = pdist (r,s) by REAL_ARITH_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 3 (identity for equidistance).                                      *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_3_NONEUCLIDEAN = Miz3_inline.prove
 (`!a b c. pdist(a,b) = pdist(c,c) ==> a = b`,
  ("@binding:100/independence.ml:549:4:TARSKI_AXIOM_3_NONEUCLIDEAN:0", {miz|forall a b c. pdist (a,b) = pdist (c,c) ==> a = b by SIMP_TAC [FORALL_DEST_PLANE; pdist; DDIST_REFL; DDIST_EQ_0; DEST_PLANE_EQ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 4 (segment construction).                                           *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_4_NONEUCLIDEAN = Miz3_inline.prove
 (`!a q b c. ?x. pbetween a (q,x) /\ pdist(a,x) = pdist(b,c)`,
  ("@binding:100/independence.ml:557:4:TARSKI_AXIOM_4_NONEUCLIDEAN:0", {miz|!a q b c. ?x. pbetween a (q,x) /\ pdist (a,x) = pdist (b,c) [1]
proof
  !q a b c.
      real_lt ((vector_norm :real^2->real) a) (real_of_num 1) /\
      real_lt ((vector_norm :real^2->real) q) (real_of_num 1) /\
      real_lt ((vector_norm :real^2->real) b) (real_of_num 1) /\
      real_lt ((vector_norm :real^2->real) c) (real_of_num 1)
      ==> (?x.
               real_lt ((vector_norm :real^2->real) x) (real_of_num 1) /\
               between a (q,x) /\
               ddist (a,x) = ddist (b,c)) [2]
  proof
    let q a b c be real^2;
    real_lt (vector_norm a) (real_of_num 1) /\
    real_lt (vector_norm q) (real_of_num 1) /\
    real_lt (vector_norm b) (real_of_num 1) /\
    real_lt (vector_norm c) (real_of_num 1)
    ==> (?x.
    real_lt (vector_norm x) (real_of_num 1) /\
    between a (q,x) /\
    ddist (a,x) = ddist (b,c)) [3]
    proof
      assume real_lt (vector_norm a) (real_of_num 1) /\
             real_lt (vector_norm q) (real_of_num 1) /\
             real_lt (vector_norm b) (real_of_num 1) /\
             real_lt (vector_norm c) (real_of_num 1) [4];
      (?f g.
           ((!x.
                 real_lt ((vector_norm :real^2->real) x)
                 (real_of_num 1)
                 ==> real_lt ((vector_norm :real^2->real) (f x))
                     (real_of_num 1)) /\
            (!x y.
                 real_lt ((vector_norm :real^2->real) x)
                 (real_of_num 1) /\
                 real_lt ((vector_norm :real^2->real) y)
                 (real_of_num 1)
                 ==> ddist (f x,f y) = ddist (x,y)) /\
            (!x y z.
                 real_lt ((vector_norm :real^2->real) x)
                 (real_of_num 1) /\
                 real_lt ((vector_norm :real^2->real) y)
                 (real_of_num 1) /\
                 real_lt ((vector_norm :real^2->real) z)
                 (real_of_num 1)
                 ==> between (f x) (f y,f z) = between x (y,z))) /\
           ((!x.
                 real_lt ((vector_norm :real^2->real) x)
                 (real_of_num 1)
                 ==> real_lt ((vector_norm :real^2->real) (g x))
                     (real_of_num 1)) /\
            (!x y.
                 real_lt ((vector_norm :real^2->real) x)
                 (real_of_num 1) /\
                 real_lt ((vector_norm :real^2->real) y)
                 (real_of_num 1)
                 ==> ddist (g x,g y) = ddist (x,y)) /\
            (!x y z.
                 real_lt ((vector_norm :real^2->real) x)
                 (real_of_num 1) /\
                 real_lt ((vector_norm :real^2->real) y)
                 (real_of_num 1) /\
                 real_lt ((vector_norm :real^2->real) z)
                 (real_of_num 1)
                 ==> between (g x) (g y,g z) = between x (y,z))) /\
           f b = vec 0 /\
           g (vec 0) = b /\
           (!x.
                real_lt ((vector_norm :real^2->real) x) (real_of_num 1)
                ==> f (g x) = x) /\
           (!x.
                real_lt ((vector_norm :real^2->real) x) (real_of_num 1)
                ==> g (f x) = x))
      ==> (?d.
               real_lt ((vector_norm :real^2->real) d) (real_of_num 1) /\
               ddist (b,c) = ddist (vec 0,d)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
      (real_lt ((vector_norm :real^2->real) b) (real_of_num 1)
       ==> (?f g.
                hyperbolic_isometry f /\
                hyperbolic_isometry g /\
                f b = vec 0 /\
                g (vec 0) = b /\
                (!x.
                     real_lt ((vector_norm :real^2->real) x)
                     (real_of_num 1)
                     ==> f (g x) = x) /\
                (!x.
                     real_lt ((vector_norm :real^2->real) x)
                     (real_of_num 1)
                     ==> g (f x) = x)))
      ==> (?d.
               real_lt ((vector_norm :real^2->real) d) (real_of_num 1) /\
               ddist (b,c) = ddist (vec 0,d)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [hyperbolic_isometry]),4,5;
      ?d.
          real_lt ((vector_norm :real^2->real) d) (real_of_num 1) /\
          ddist (b,c) = ddist (vec 0,d) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "b:real^2") HYPERBOLIC_TRANSLATION)),4,6;
      !d.
          (ddist :real^2#real^2->real) (b,c) =
          (ddist :real^2#real^2->real) (vec 0,d)
          ==> real_lt (vector_norm d) (real_of_num 1)
          ==> (?x.
                   real_lt (vector_norm x) (real_of_num 1) /\
                   between a (q,x) /\
                   (ddist :real^2#real^2->real) (a,x) =
                   (ddist :real^2#real^2->real) (b,c)) [8]
      proof
        let d be real^2;
        assume ddist (b,c) = ddist (vec 0,d) [9];
        assume real_lt (vector_norm d) (real_of_num 1) [10];
        real_lt (vector_norm a) (real_of_num 1) /\
        real_lt (vector_norm q) (real_of_num 1) /\
        real_lt (vector_norm d) (real_of_num 1) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,10,9;
        (!q b c.
             ?x.
                 between ((vec :num->real^2) 0) (q,x) /\
                 (distance :real^2#real^2->real)
                 ((vec :num->real^2) 0,x) =
                 (distance :real^2#real^2->real) (b,c))
        ==> (!q d.
                 real_lt (vector_norm q) (real_of_num 1) /\
                 real_lt (vector_norm d) (real_of_num 1)
                 ==> (?x.
                          real_lt (vector_norm x) (real_of_num 1) /\
                          between ((vec :num->real^2) 0) (q,x) /\
                          ddist ((vec :num->real^2) 0,x) =
                          ddist ((vec :num->real^2) 0,d))) [12]
          from MESON_TAC [DIST_0; DDIST_EQ_ORIGIN];
        !q d.
            real_lt ((vector_norm :real^2->real) q) (real_of_num 1) /\
            real_lt ((vector_norm :real^2->real) d) (real_of_num 1)
            ==> (?x.
                     real_lt ((vector_norm :real^2->real) x)
                     (real_of_num 1) /\
                     between (vec 0) (q,x) /\
                     ddist (vec 0,x) = ddist (vec 0,d)) [13]
          by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPEC (parse_term "vec 0:real^2") TARSKI_AXIOM_4_EUCLIDEAN)),12;
        (!q d.
             real_lt ((vector_norm :real^2->real) q) (real_of_num 1) /\
             real_lt ((vector_norm :real^2->real) d) (real_of_num 1)
             ==> (?x.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1) /\
                      between (vec 0) (q,x) /\
                      ddist (vec 0,x) = ddist (vec 0,d)))
        ==> (!a q d.
                 real_lt ((vector_norm :real^2->real) a)
                 (real_of_num 1) /\
                 real_lt ((vector_norm :real^2->real) q)
                 (real_of_num 1) /\
                 real_lt ((vector_norm :real^2->real) d)
                 (real_of_num 1)
                 ==> (?x.
                          real_lt ((vector_norm :real^2->real) x)
                          (real_of_num 1) /\
                          between a (q,x) /\
                          ddist (a,x) = ddist (vec 0,d))) [14]
        proof
          assume !q d.
                     real_lt ((vector_norm :real^2->real) q)
                     (real_of_num 1) /\
                     real_lt ((vector_norm :real^2->real) d)
                     (real_of_num 1)
                     ==> (?x.
                              real_lt ((vector_norm :real^2->real) x)
                              (real_of_num 1) /\
                              between (vec 0) (q,x) /\
                              ddist (vec 0,x) = ddist (vec 0,d)) [15];
          !q a d.
              real_lt ((vector_norm :real^2->real) d) (real_of_num 1)
              ==> real_lt ((vector_norm :real^2->real) q)
                  (real_of_num 1)
              ==> real_lt ((vector_norm :real^2->real) a)
                  (real_of_num 1)
              ==> (?x.
                       real_lt ((vector_norm :real^2->real) x)
                       (real_of_num 1) /\
                       between a (q,x) /\
                       ddist (a,x) = ddist (vec 0,d)) [16]
          proof
            let q a d be real^2;
            assume real_lt (vector_norm d) (real_of_num 1) [17];
            assume real_lt (vector_norm q) (real_of_num 1) [18];
            assume real_lt (vector_norm a) (real_of_num 1) [19];
            !g f.
                ((!x.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1)
                      ==> real_lt ((vector_norm :real^2->real) (f x))
                          (real_of_num 1)) /\
                 (!x y.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1) /\
                      real_lt ((vector_norm :real^2->real) y)
                      (real_of_num 1)
                      ==> ddist (f x,f y) = ddist (x,y)) /\
                 (!x y z.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1) /\
                      real_lt ((vector_norm :real^2->real) y)
                      (real_of_num 1) /\
                      real_lt ((vector_norm :real^2->real) z)
                      (real_of_num 1)
                      ==> between (f x) (f y,f z) = between x (y,z))) /\
                ((!x.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1)
                      ==> real_lt ((vector_norm :real^2->real) (g x))
                          (real_of_num 1)) /\
                 (!x y.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1) /\
                      real_lt ((vector_norm :real^2->real) y)
                      (real_of_num 1)
                      ==> ddist (g x,g y) = ddist (x,y)) /\
                 (!x y z.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1) /\
                      real_lt ((vector_norm :real^2->real) y)
                      (real_of_num 1) /\
                      real_lt ((vector_norm :real^2->real) z)
                      (real_of_num 1)
                      ==> between (g x) (g y,g z) = between x (y,z))) /\
                f a = vec 0 /\
                g (vec 0) = a /\
                (!x.
                     real_lt ((vector_norm :real^2->real) x)
                     (real_of_num 1)
                     ==> f (g x) = x) /\
                (!x.
                     real_lt ((vector_norm :real^2->real) x)
                     (real_of_num 1)
                     ==> g (f x) = x)
                ==> (?x.
                         real_lt ((vector_norm :real^2->real) x)
                         (real_of_num 1) /\
                         between a (q,x) /\
                         ddist (a,x) = ddist (vec 0,d)) [20]
            proof
              let g f be real^2->real^2;
              (!x.
                   real_lt (vector_norm x) (real_of_num 1)
                   ==> g (f x) = x)
              ==> (!x.
                       real_lt (vector_norm x) (real_of_num 1)
                       ==> f (g x) = x)
              ==> g (vec 0) = a
              ==> f a = vec 0
              ==> (!x y z.
                       real_lt (vector_norm x) (real_of_num 1) /\
                       real_lt (vector_norm y) (real_of_num 1) /\
                       real_lt (vector_norm z) (real_of_num 1)
                       ==> between (g x) (g y,g z) = between x (y,z))
              ==> (!x y.
                       real_lt (vector_norm x) (real_of_num 1) /\
                       real_lt (vector_norm y) (real_of_num 1)
                       ==> ddist (g x,g y) = ddist (x,y))
              ==> (!x.
                       real_lt (vector_norm x) (real_of_num 1)
                       ==> real_lt (vector_norm (g x)) (real_of_num 1))
              ==> (!x y z.
                       real_lt (vector_norm x) (real_of_num 1) /\
                       real_lt (vector_norm y) (real_of_num 1) /\
                       real_lt (vector_norm z) (real_of_num 1)
                       ==> between (f x) (f y,f z) = between x (y,z))
              ==> (!x y.
                       real_lt (vector_norm x) (real_of_num 1) /\
                       real_lt (vector_norm y) (real_of_num 1)
                       ==> ddist (f x,f y) = ddist (x,y))
              ==> (!x.
                       real_lt (vector_norm x) (real_of_num 1)
                       ==> real_lt (vector_norm (f x)) (real_of_num 1))
              ==> (?x.
                       real_lt (vector_norm x) (real_of_num 1) /\
                       between a (q,x) /\
                       ddist (a,x) = ddist (vec 0,d)) [21]
              proof
                assume !x.
                           real_lt (vector_norm x) (real_of_num 1)
                           ==> g (f x) = x [22];
                assume !x.
                           real_lt (vector_norm x) (real_of_num 1)
                           ==> f (g x) = x [23];
                assume g (vec 0) = a [24];
                assume f a = vec 0 [25];
                assume !x y z.
                           real_lt (vector_norm x) (real_of_num 1) /\
                           real_lt (vector_norm y) (real_of_num 1) /\
                           real_lt (vector_norm z) (real_of_num 1)
                           ==> between (g x) (g y,g z) =
                               between x (y,z) [26];
                assume !x y.
                           real_lt (vector_norm x) (real_of_num 1) /\
                           real_lt (vector_norm y) (real_of_num 1)
                           ==> ddist (g x,g y) = ddist (x,y) [27];
                assume !x.
                           real_lt (vector_norm x) (real_of_num 1)
                           ==> real_lt (vector_norm (g x))
                               (real_of_num 1) [28];
                assume !x y z.
                           real_lt (vector_norm x) (real_of_num 1) /\
                           real_lt (vector_norm y) (real_of_num 1) /\
                           real_lt (vector_norm z) (real_of_num 1)
                           ==> between (f x) (f y,f z) =
                               between x (y,z) [29];
                assume !x y.
                           real_lt (vector_norm x) (real_of_num 1) /\
                           real_lt (vector_norm y) (real_of_num 1)
                           ==> ddist (f x,f y) = ddist (x,y) [30];
                assume !x.
                           real_lt (vector_norm x) (real_of_num 1)
                           ==> real_lt (vector_norm (f x))
                               (real_of_num 1) [31];
                !x.
                    ddist (vec 0,x) = ddist (vec 0,d)
                    ==> between (vec 0) (f q,x)
                    ==> real_lt (vector_norm x) (real_of_num 1)
                    ==> (?x.
                             real_lt (vector_norm x) (real_of_num 1) /\
                             between a (q,x) /\
                             ddist (a,x) = ddist (vec 0,d)) [32]
                proof
                  let x be real^2;
                  assume ddist (vec 0,x) = ddist (vec 0,d) [33];
                  assume between (vec 0) (f q,x) [34];
                  assume real_lt (vector_norm x) (real_of_num 1) [35];
                  real_lt (vector_norm (g x)) (real_of_num 1) /\
                  between a (q,g x) /\
                  ddist (a,g x) = ddist (vec 0,d) [36]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),19,18,17,31,30,29,28,27,26,25,24,23,22,35,34,33;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(g:real^2->real^2) x")),19,18,17,31,30,29,28,27,26,25,24,23,22,35,34,33,36;
                (?x.
                     real_lt (vector_norm x) (real_of_num 1) /\
                     between (vec 0) (f q,x) /\
                     ddist (vec 0,x) = ddist (vec 0,d))
                ==> (?x.
                         real_lt (vector_norm x) (real_of_num 1) /\
                         between a (q,x) /\
                         ddist (a,x) = ddist (vec 0,d)) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:real^2") STRIP_ASSUME_TAC)),19,18,17,31,30,29,28,27,26,25,24,23,22,32;
                (real_lt (vector_norm (f q)) (real_of_num 1) /\
                 real_lt (vector_norm d) (real_of_num 1)
                 ==> (?x.
                          real_lt (vector_norm x) (real_of_num 1) /\
                          between (vec 0) (f q,x) /\
                          ddist (vec 0,x) = ddist (vec 0,d)))
                ==> (?x.
                         real_lt (vector_norm x) (real_of_num 1) /\
                         between a (q,x) /\
                         ddist (a,x) = ddist (vec 0,d)) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),19,18,17,31,30,29,28,27,26,25,24,23,22,37;
              qed
                by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "*"
  ((o) MP_TAC
     (SPECL [parse_term "(f:real^2->real^2) q"; parse_term "d:real^2"]))),15,19,18,17,31,30,29,28,27,26,25,24,23,22,38;
            qed
              by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""] 1 (STRIP_TAC),15,19,18,17,21;
            !f g.
                ((!x.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1)
                      ==> real_lt ((vector_norm :real^2->real) (f x))
                          (real_of_num 1)) /\
                 (!x y.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1) /\
                      real_lt ((vector_norm :real^2->real) y)
                      (real_of_num 1)
                      ==> ddist (f x,f y) = ddist (x,y)) /\
                 (!x y z.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1) /\
                      real_lt ((vector_norm :real^2->real) y)
                      (real_of_num 1) /\
                      real_lt ((vector_norm :real^2->real) z)
                      (real_of_num 1)
                      ==> between (f x) (f y,f z) = between x (y,z))) /\
                ((!x.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1)
                      ==> real_lt ((vector_norm :real^2->real) (g x))
                          (real_of_num 1)) /\
                 (!x y.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1) /\
                      real_lt ((vector_norm :real^2->real) y)
                      (real_of_num 1)
                      ==> ddist (g x,g y) = ddist (x,y)) /\
                 (!x y z.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1) /\
                      real_lt ((vector_norm :real^2->real) y)
                      (real_of_num 1) /\
                      real_lt ((vector_norm :real^2->real) z)
                      (real_of_num 1)
                      ==> between (g x) (g y,g z) = between x (y,z))) /\
                f a = vec 0 /\
                g (vec 0) = a /\
                (!x.
                     real_lt ((vector_norm :real^2->real) x)
                     (real_of_num 1)
                     ==> f (g x) = x) /\
                (!x.
                     real_lt ((vector_norm :real^2->real) x)
                     (real_of_num 1)
                     ==> g (f x) = x)
                ==> (?x.
                         real_lt ((vector_norm :real^2->real) x)
                         (real_of_num 1) /\
                         between a (q,x) /\
                         ddist (a,x) = ddist (vec 0,d)) [39]
              by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "f:real^2->real^2"; parse_term "g:real^2->real^2"]),15,19,18,17,20;
            (real_lt (vector_norm a) (real_of_num 1)
             ==> (?f g.
                      hyperbolic_isometry f /\
                      hyperbolic_isometry g /\
                      f a = vec 0 /\
                      g (vec 0) = a /\
                      (!x.
                           real_lt (vector_norm x) (real_of_num 1)
                           ==> f (g x) = x) /\
                      (!x.
                           real_lt (vector_norm x) (real_of_num 1)
                           ==> g (f x) = x)))
            ==> (?x.
                     real_lt (vector_norm x) (real_of_num 1) /\
                     between a (q,x) /\
                     ddist (a,x) = ddist (vec 0,d)) [40]
              by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""] 1 (ASM_REWRITE_TAC [hyperbolic_isometry; LEFT_IMP_EXISTS_THM]),15,19,18,17,39;
          qed
            by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "a:real^2") HYPERBOLIC_TRANSLATION)),15,19,18,17,40;
        qed by MIZ3_HOL_BRANCHES ["*"] 1 (REPEAT STRIP_TAC),15,16;
        (!q d.
             real_lt ((vector_norm :real^2->real) q) (real_of_num 1) /\
             real_lt ((vector_norm :real^2->real) d) (real_of_num 1)
             ==> (?x.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1) /\
                      between (vec 0) (q,x) /\
                      ddist (vec 0,x) = ddist (vec 0,d))) /\
        ((!q d.
              real_lt ((vector_norm :real^2->real) q) (real_of_num 1) /\
              real_lt ((vector_norm :real^2->real) d) (real_of_num 1)
              ==> (?x.
                       real_lt ((vector_norm :real^2->real) x)
                       (real_of_num 1) /\
                       between (vec 0) (q,x) /\
                       ddist (vec 0,x) = ddist (vec 0,d)))
         ==> (!a q d.
                  real_lt ((vector_norm :real^2->real) a)
                  (real_of_num 1) /\
                  real_lt ((vector_norm :real^2->real) q)
                  (real_of_num 1) /\
                  real_lt ((vector_norm :real^2->real) d)
                  (real_of_num 1)
                  ==> (?x.
                           real_lt ((vector_norm :real^2->real) x)
                           (real_of_num 1) /\
                           between a (q,x) /\
                           ddist (a,x) = ddist (vec 0,d)))) [41]
          by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),13,14;
        (!q d.
             real_lt ((vector_norm :real^2->real) (vec 0))
             (real_of_num 1) /\
             real_lt ((vector_norm :real^2->real) q) (real_of_num 1) /\
             real_lt ((vector_norm :real^2->real) d) (real_of_num 1)
             ==> (?x.
                      real_lt ((vector_norm :real^2->real) x)
                      (real_of_num 1) /\
                      between (vec 0) (q,x) /\
                      ddist (vec 0,x) = ddist (vec 0,d))) /\
        ((!q d.
              real_lt ((vector_norm :real^2->real) (vec 0))
              (real_of_num 1) /\
              real_lt ((vector_norm :real^2->real) q) (real_of_num 1) /\
              real_lt ((vector_norm :real^2->real) d) (real_of_num 1)
              ==> (?x.
                       real_lt ((vector_norm :real^2->real) x)
                       (real_of_num 1) /\
                       between (vec 0) (q,x) /\
                       ddist (vec 0,x) = ddist (vec 0,d)))
         ==> (!a q d.
                  real_lt ((vector_norm :real^2->real) a)
                  (real_of_num 1) /\
                  real_lt ((vector_norm :real^2->real) q)
                  (real_of_num 1) /\
                  real_lt ((vector_norm :real^2->real) d)
                  (real_of_num 1)
                  ==> (?x.
                           real_lt ((vector_norm :real^2->real) x)
                           (real_of_num 1) /\
                           between a (q,x) /\
                           ddist (a,x) = ddist (vec 0,d)))) [42]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NORM_0; REAL_LT_01]),41;
        !a q d.
            real_lt ((vector_norm :real^2->real) a) (real_of_num 1) /\
            real_lt ((vector_norm :real^2->real) q) (real_of_num 1) /\
            real_lt ((vector_norm :real^2->real) d) (real_of_num 1)
            ==> (?x.
                     real_lt ((vector_norm :real^2->real) x)
                     (real_of_num 1) /\
                     between a (q,x) /\
                     ddist (a,x) = ddist (vec 0,d)) [43]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (MESON [] (parse_term "P(vec 0) /\\ (P(vec 0) ==> !x. P x) ==> !x. P x"))),42;
        real_lt (vector_norm a) (real_of_num 1) /\
        real_lt (vector_norm q) (real_of_num 1) /\
        real_lt (vector_norm d) (real_of_num 1)
        ==> (?x.
                 real_lt (vector_norm x) (real_of_num 1) /\
                 between a (q,x) /\
                 ddist (a,x) = ddist (vec 0,d)) [44]
          by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t))
  [parse_term "d:real^2"; parse_term "q:real^2"; parse_term "a:real^2"]),43;
        ?x.
            real_lt (vector_norm x) (real_of_num 1) /\
            between a (q,x) /\
            ddist (a,x) = ddist (vec 0,d) [45] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "norm(a:real^2) < &1 /\\ norm(q:real^2) < &1 /\\ norm(d:real^2) < &1")
  MP_TAC),4,10,9,11,44;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,9,45;
    qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "?d:real^2. norm d < &1 /\\ ddist(b:real^2,c) = ddist(vec 0,d)")
  STRIP_ASSUME_TAC),4,7,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !a q b c.
      real_lt ((vector_norm :real^2->real) a) (real_of_num 1) /\
      real_lt ((vector_norm :real^2->real) q) (real_of_num 1) /\
      real_lt ((vector_norm :real^2->real) b) (real_of_num 1) /\
      real_lt ((vector_norm :real^2->real) c) (real_of_num 1)
      ==> (?x.
               real_lt ((vector_norm :real^2->real) x) (real_of_num 1) /\
               between a (q,x) /\
               ddist (a,x) = ddist (b,c)) [46]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !a.
      real_lt ((vector_norm :real^2->real) a) (real_of_num 1)
      ==> (!q.
               real_lt ((vector_norm :real^2->real) q) (real_of_num 1)
               ==> (!b.
                        real_lt ((vector_norm :real^2->real) b)
                        (real_of_num 1)
                        ==> (!c.
                                 real_lt
                                 ((vector_norm :real^2->real) c)
                                 (real_of_num 1)
                                 ==> (?x.
                                          real_lt
                                          ((vector_norm :real^2->real)
                                          x)
                                          (real_of_num 1) /\
                                          between a (q,x) /\
                                          ddist (a,x) = ddist (b,c))))) [47]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_IMP_FORALL_THM; IMP_IMP; GSYM CONJ_ASSOC]),46;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pbetween; pdist; FORALL_DEST_PLANE; EXISTS_DEST_PLANE]),47;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 5 (five-segments axiom).                                            *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_5_NONEUCLIDEAN = Miz3_inline.prove
 (`!a b c x a' b' c' x'.
        ~(a = b) /\
        pdist(a,b) = pdist(a',b') /\
        pdist(a,c) = pdist(a',c') /\
        pdist(b,c) = pdist(b',c') /\
        pbetween b (a,x) /\ pbetween b' (a',x') /\ pdist(b,x) = pdist(b',x')
        ==> pdist(c,x) = pdist(c',x')`,
  ("@binding:100/independence.ml:589:4:TARSKI_AXIOM_5_NONEUCLIDEAN:0", {miz|forall a b c x a' b' c' x'.
    ~(a = b) /\
    pdist (a,b) = pdist (a',b') /\
    pdist (a,c) = pdist (a',c') /\
    pdist (b,c) = pdist (b',c') /\
    pbetween b (a,x) /\
    pbetween b' (a',x') /\
    pdist (b,x) = pdist (b',x')
    ==> pdist (c,x) = pdist (c',x')
proof
  forall a.
      (norm :real^2->real) a < &1
      ==> (forall b.
               (norm :real^2->real) b < &1
               ==> (forall c.
                        (norm :real^2->real) c < &1
                        ==> (forall x.
                                 (norm :real^2->real) x < &1
                                 ==> (forall a'.
                                          (norm :real^2->real) a' < &1
                                          ==> (forall b'.
                                                   (norm :real^2->real)
                                                   b' <
                                                   &1
                                                   ==> (forall c'.
                                                            (norm :real^2->real)
                                                            c' <
                                                            &1
                                                            ==> (forall x'.
                                                                     (norm :real^2->real)
                                                                     x' <
                                                                     &1
                                                                     ==> 
                                                                     ~(a =
                                                                      b) /\
                                                                     ddist
                                                                     (a,
                                                                      b) =
                                                                     ddist
                                                                     (a',
                                                                      b') /\
                                                                     ddist
                                                                     (a,
                                                                      c) =
                                                                     ddist
                                                                     (a',
                                                                      c') /\
                                                                     ddist
                                                                     (b,
                                                                      c) =
                                                                     ddist
                                                                     (b',
                                                                      c') /\
                                                                     between
                                                                     b
                                                                     (a,
                                                                      x) /\
                                                                     between
                                                                     b'
                                                                     (a',
                                                                      x') /\
                                                                     ddist
                                                                     (b,
                                                                      x) =
                                                                     ddist
                                                                     (b',
                                                                      x')
                                                                     ==> 
                                                                     ddist
                                                                     (c,
                                                                      x) =
                                                                     ddist
                                                                     (c',
                                                                      x')))))))) [sufficient]
  proof
    let a be real^2;
    assume norm a < &1 [hyp];
    let b be real^2;
    assume norm b < &1 [hyp2];
    let c be real^2;
    assume norm c < &1 [hyp3];
    let x be real^2;
    assume norm x < &1 [hyp4];
    let a' be real^2;
    assume norm a' < &1 [hyp5];
    let b' be real^2;
    assume norm b' < &1 [hyp6];
    let c' be real^2;
    assume norm c' < &1 [hyp7];
    let x' be real^2;
    assume norm x' < &1 [hyp8];
    assume ~(a = b) /\
    ddist (a,b) = ddist (a',b') /\
    ddist (a,c) = ddist (a',c') /\
    ddist (b,c) = ddist (b',c') /\
    between b (a,x) /\
    between b' (a',x') /\
    ddist (b,x) = ddist (b',x') [hyp9];
    ~(a = b) [part] by MESON_TAC, hyp9;
    ddist (a,b) = ddist (a',b') [part2] by MESON_TAC, hyp9;
    ddist (a,c) = ddist (a',c') [part3] by MESON_TAC, hyp9;
    ddist (b,c) = ddist (b',c') [part4] by MESON_TAC, hyp9;
    between b (a,x) [part5] by MESON_TAC, hyp9;
    between b' (a',x') [part6] by MESON_TAC, hyp9;
    ddist (b,x) = ddist (b',x') [part7] by MESON_TAC, hyp9;
    now [sufficient6]
      let f' f g' g be real^2->real^2;
      thus ((forall x. norm x < &1 ==> norm (f x) < &1) /\
       (forall x y.
            norm x < &1 /\ norm y < &1 ==> ddist (f x,f y) = ddist (x,y)) /\
       (forall x y z.
            norm x < &1 /\ norm y < &1 /\ norm z < &1
            ==> (between (f x) (f y,f z) <=> between x (y,z)))) /\
      ((forall x. norm x < &1 ==> norm (f' x) < &1) /\
       (forall x y.
            norm x < &1 /\ norm y < &1 ==> ddist (f' x,f' y) = ddist (x,y)) /\
       (forall x y z.
            norm x < &1 /\ norm y < &1 /\ norm z < &1
            ==> (between (f' x) (f' y,f' z) <=> between x (y,z)))) /\
      f b = vec 0 /\
      f' (vec 0) = b /\
      (forall x. norm x < &1 ==> f (f' x) = x) /\
      (forall x. norm x < &1 ==> f' (f x) = x)
      ==> ((forall x. norm x < &1 ==> norm (g x) < &1) /\
           (forall x y.
                norm x < &1 /\ norm y < &1 ==> ddist (g x,g y) = ddist (x,y)) /\
           (forall x y z.
                norm x < &1 /\ norm y < &1 /\ norm z < &1
                ==> (between (g x) (g y,g z) <=> between x (y,z)))) /\
          ((forall x. norm x < &1 ==> norm (g' x) < &1) /\
           (forall x y.
                norm x < &1 /\ norm y < &1
                ==> ddist (g' x,g' y) = ddist (x,y)) /\
           (forall x y z.
                norm x < &1 /\ norm y < &1 /\ norm z < &1
                ==> (between (g' x) (g' y,g' z) <=> between x (y,z)))) /\
          g b' = vec 0 /\
          g' (vec 0) = b' /\
          (forall x. norm x < &1 ==> g (g' x) = x) /\
          (forall x. norm x < &1 ==> g' (g x) = x)
      ==> ddist (c,x) = ddist (c',x')
      proof
        assume ((forall x. norm x < &1 ==> norm (f x) < &1) /\
         (forall x y.
              norm x < &1 /\ norm y < &1 ==> ddist (f x,f y) = ddist (x,y)) /\
         (forall x y z.
              norm x < &1 /\ norm y < &1 /\ norm z < &1
              ==> (between (f x) (f y,f z) <=> between x (y,z)))) /\
        ((forall x. norm x < &1 ==> norm (f' x) < &1) /\
         (forall x y.
              norm x < &1 /\ norm y < &1 ==> ddist (f' x,f' y) = ddist (x,y)) /\
         (forall x y z.
              norm x < &1 /\ norm y < &1 /\ norm z < &1
              ==> (between (f' x) (f' y,f' z) <=> between x (y,z)))) /\
        f b = vec 0 /\
        f' (vec 0) = b /\
        (forall x. norm x < &1 ==> f (f' x) = x) /\
        (forall x. norm x < &1 ==> f' (f x) = x) [hyp10];
        forall x. norm x < &1 ==> norm (f x) < &1 [part8] by MESON_TAC, hyp10;
        forall x y.
            norm x < &1 /\ norm y < &1 ==> ddist (f x,f y) = ddist (x,y) [part9] by MESON_TAC, hyp10;
        forall x y z.
            norm x < &1 /\ norm y < &1 /\ norm z < &1
            ==> (between (f x) (f y,f z) <=> between x (y,z)) [part10] by MESON_TAC, hyp10;
        forall x. norm x < &1 ==> norm (f' x) < &1 [part11] by MESON_TAC, hyp10;
        forall x y.
            norm x < &1 /\ norm y < &1 ==> ddist (f' x,f' y) = ddist (x,y) [part12] by MESON_TAC, hyp10;
        forall x y z.
            norm x < &1 /\ norm y < &1 /\ norm z < &1
            ==> (between (f' x) (f' y,f' z) <=> between x (y,z)) [part13] by MESON_TAC, hyp10;
        f b = vec 0 [part14] by MESON_TAC, hyp10;
        f' (vec 0) = b [part15] by MESON_TAC, hyp10;
        forall x. norm x < &1 ==> f (f' x) = x [part16] by MESON_TAC, hyp10;
        forall x. norm x < &1 ==> f' (f x) = x [part17] by MESON_TAC, hyp10;
        assume ((forall x. norm x < &1 ==> norm (g x) < &1) /\
         (forall x y.
              norm x < &1 /\ norm y < &1 ==> ddist (g x,g y) = ddist (x,y)) /\
         (forall x y z.
              norm x < &1 /\ norm y < &1 /\ norm z < &1
              ==> (between (g x) (g y,g z) <=> between x (y,z)))) /\
        ((forall x. norm x < &1 ==> norm (g' x) < &1) /\
         (forall x y.
              norm x < &1 /\ norm y < &1 ==> ddist (g' x,g' y) = ddist (x,y)) /\
         (forall x y z.
              norm x < &1 /\ norm y < &1 /\ norm z < &1
              ==> (between (g' x) (g' y,g' z) <=> between x (y,z)))) /\
        g b' = vec 0 /\
        g' (vec 0) = b' /\
        (forall x. norm x < &1 ==> g (g' x) = x) /\
        (forall x. norm x < &1 ==> g' (g x) = x) [hyp11];
        forall x. norm x < &1 ==> norm (g x) < &1 [part18] by MESON_TAC, hyp11;
        forall x y.
            norm x < &1 /\ norm y < &1 ==> ddist (g x,g y) = ddist (x,y) [part19] by MESON_TAC, hyp11;
        forall x y z.
            norm x < &1 /\ norm y < &1 /\ norm z < &1
            ==> (between (g x) (g y,g z) <=> between x (y,z)) [part20] by MESON_TAC, hyp11;
        forall x. norm x < &1 ==> norm (g' x) < &1 [part21] by MESON_TAC, hyp11;
        forall x y.
            norm x < &1 /\ norm y < &1 ==> ddist (g' x,g' y) = ddist (x,y) [part22] by MESON_TAC, hyp11;
        forall x y z.
            norm x < &1 /\ norm y < &1 /\ norm z < &1
            ==> (between (g' x) (g' y,g' z) <=> between x (y,z)) [part23] by MESON_TAC, hyp11;
        g b' = vec 0 [part24] by MESON_TAC, hyp11;
        g' (vec 0) = b' [part25] by MESON_TAC, hyp11;
        forall x. norm x < &1 ==> g (g' x) = x [part26] by MESON_TAC, hyp11;
        forall x. norm x < &1 ==> g' (g x) = x [part27] by MESON_TAC, hyp11;
        norm (f x) < &1 /\
        norm (f c) < &1 /\
        norm (g x') < &1 /\
        norm (g c') < &1 [first] by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27;
        (ddist (vec 0,f x) = ddist (vec 0,g x') /\
         ddist (f x,f c) = ddist (g x',g c') /\
         ddist (f c,vec 0) = ddist (g c',vec 0) <=>
         dist (vec 0,f x) = dist (vec 0,g x') /\
         dist (f x,f c) = dist (g x',g c') /\
         dist (f c,vec 0) = dist (g c',vec 0))
        ==> ddist (c,x) = ddist (c',x') [second]
        proof
          (ddist (vec 0,f x) = ddist (vec 0,g x') /\
           ddist (f x,f c) = ddist (g x',g c') /\
           ddist (f c,vec 0) = ddist (g c',vec 0)
           ==> ddist (c,x) = ddist (c',x')) /\
          dist (vec 0,f x) = dist (vec 0,g x') /\
          dist (f x,f c) = dist (g x',g c') /\
          dist (f c,vec 0) = dist (g c',vec 0) [sufficient8]
          proof
            thus ddist (vec 0,f x) = ddist (vec 0,g x') /\
            ddist (f x,f c) = ddist (g x',g c') /\
            ddist (f c,vec 0) = ddist (g c',vec 0)
            ==> ddist (c,x) = ddist (c',x') by ASM_MESON_TAC [DDIST_SYM], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27;
            thus dist (vec 0,f x) = dist (vec 0,g x') /\
            dist (f x,f c) = dist (g x',g c') /\
            dist (f c,vec 0) = dist (g c',vec 0)
            proof
              norm (f a) < &1 /\
              norm (f c) < &1 /\
              norm (g a') < &1 /\
              norm (g c') < &1 [first2] by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27;
              (ddist (vec 0,f a) = ddist (vec 0,g a') /\
               ddist (f a,f c) = ddist (g a',g c') /\
               ddist (f c,vec 0) = ddist (g c',vec 0) <=>
               dist (vec 0,f a) = dist (vec 0,g a') /\
               dist (f a,f c) = dist (g a',g c') /\
               dist (f c,vec 0) = dist (g c',vec 0))
              ==> dist (vec 0,f x) = dist (vec 0,g x') /\
                  dist (f x,f c) = dist (g x',g c') /\
                  dist (f c,vec 0) = dist (g c',vec 0) [second2]
              proof
                (ddist (vec 0,f a) = ddist (vec 0,g a') /\
                 ddist (f a,f c) = ddist (g a',g c') /\
                 ddist (f c,vec 0) = ddist (g c',vec 0)) /\
                (dist (vec 0,f a) = dist (vec 0,g a') /\
                 dist (f a,f c) = dist (g a',g c') /\
                 dist (f c,vec 0) = dist (g c',vec 0)
                 ==> dist (vec 0,f x) = dist (vec 0,g x') /\
                     dist (f x,f c) = dist (g x',g c') /\
                     dist (f c,vec 0) = dist (g c',vec 0)) [sufficient10]
                proof
                  thus ddist (vec 0,f a) = ddist (vec 0,g a') /\
                  ddist (f a,f c) = ddist (g a',g c') /\
                  ddist (f c,vec 0) = ddist (g c',vec 0)
                  proof
                    ddist (vec 0,f a) = ddist (vec 0,g a') /\
                    ddist (f c,vec 0) = ddist (g c',vec 0) [sufficient14]
                    proof
                      thus ddist (vec 0,f a) = ddist (vec 0,g a')
                      proof
                        ddist (f b,f a) = ddist (g b',g a') [sufficient18] by (ASM_SIMP_TAC [] THEN ASM_MESON_TAC [DDIST_SYM]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27;
                        ddist (f b,f a) = ddist (vec 0,g a') [sufficient17] by GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV)
                          [SYM (ASSUME `(g:complex->complex) b' = vec 0`)], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, sufficient18;
                      qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
                        [SYM (ASSUME `(f:complex->complex) b = vec 0`)], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, sufficient17;
                      thus ddist (f c,vec 0) = ddist (g c',vec 0)
                      proof
                        ddist (f c,f b) = ddist (g c',g b') [sufficient16] by (ASM_SIMP_TAC [] THEN ASM_MESON_TAC [DDIST_SYM]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27;
                        ddist (f c,f b) = ddist (g c',vec 0) [sufficient15] by GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV)
                          [SYM (ASSUME `(g:complex->complex) b' = vec 0`)], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, sufficient16;
                      qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
                        [SYM (ASSUME `(f:complex->complex) b = vec 0`)], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, sufficient15;
                    end;
                  qed by ASM_SIMP_TAC [GSYM DDIST_CONGRUENT_TRIPLES_0], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, sufficient14;
                  thus dist (vec 0,f a) = dist (vec 0,g a') /\
                  dist (f a,f c) = dist (g a',g c') /\
                  dist (f c,vec 0) = dist (g c',vec 0)
                  ==> dist (vec 0,f x) = dist (vec 0,g x') /\
                      dist (f x,f c) = dist (g x',g c') /\
                      dist (f c,vec 0) = dist (g c',vec 0)
                  proof
                    assume dist (vec 0,f a) = dist (vec 0,g a') /\
                    dist (f a,f c) = dist (g a',g c') /\
                    dist (f c,vec 0) = dist (g c',vec 0) [hyp12];
                    dist (vec 0,f a) = dist (vec 0,g a') [part28] by MESON_TAC, hyp12;
                    dist (f a,f c) = dist (g a',g c') [part29] by MESON_TAC, hyp12;
                    dist (f c,vec 0) = dist (g c',vec 0) [part30] by MESON_TAC, hyp12;
                    ddist (f b,f x) = ddist (g b',g x') [first3] by ASM_SIMP_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30;
                    ddist (f b,f x) = ddist (g b',g x')
                    ==> (~(f a = f b) /\
                         dist (f a,f b) = dist (g a',g b') /\
                         dist (f a,f c) = dist (g a',g c') /\
                         dist (f b,f c) = dist (g b',g c') /\
                         between (f b) (f a,f x) /\
                         between (g b') (g a',g x') /\
                         dist (f b,f x) = dist (g b',g x')
                         ==> dist (f c,f x) = dist (g c',g x'))
                    ==> dist (vec 0,f x) = dist (vec 0,g x') /\
                        dist (f x,f c) = dist (g x',g c') /\
                        dist (f c,vec 0) = dist (g c',vec 0) [second3]
                    proof
                      norm (f x) = norm (g x')
                      ==> (~(f a = vec 0) /\
                           dist (f a,vec 0) = dist (g a',vec 0) /\
                           dist (vec 0,f c) = dist (vec 0,g c') /\
                           between (vec 0) (f a,f x) /\
                           between (vec 0) (g a',g x') /\
                           dist (vec 0,f x) = dist (vec 0,g x')
                           ==> dist (f c,f x) = dist (g c',g x'))
                      ==> dist (vec 0,f x) = dist (vec 0,g x') /\
                          dist (f x,f c) = dist (g x',g c') [sufficient13]
                      proof
                        assume norm (f x) = norm (g x') [hyp13];
                      qed by ASM_MESON_TAC [DIST_SYM; DIST_0], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, hyp13;
                      ddist (vec 0,f x) = ddist (vec 0,g x')
                      ==> (~(f a = vec 0) /\
                           dist (f a,vec 0) = dist (g a',vec 0) /\
                           dist (vec 0,f c) = dist (vec 0,g c') /\
                           between (vec 0) (f a,f x) /\
                           between (vec 0) (g a',g x') /\
                           dist (vec 0,f x) = dist (vec 0,g x')
                           ==> dist (f c,f x) = dist (g c',g x'))
                      ==> dist (vec 0,f x) = dist (vec 0,g x') /\
                          dist (f x,f c) = dist (g x',g c') [sufficient12] by ASM_SIMP_TAC [DDIST_EQ_ORIGIN], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, sufficient13;
                    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, sufficient12;
                    (~(f a = f b) /\
                     dist (f a,f b) = dist (g a',g b') /\
                     dist (f a,f c) = dist (g a',g c') /\
                     dist (f b,f c) = dist (g b',g c') /\
                     between (f b) (f a,f x) /\
                     between (g b') (g a',g x') /\
                     dist (f b,f x) = dist (g b',g x')
                     ==> dist (f c,f x) = dist (g c',g x'))
                    ==> dist (vec 0,f x) = dist (vec 0,g x') /\
                        dist (f x,f c) = dist (g x',g c') /\
                        dist (f c,vec 0) = dist (g c',vec 0) [sufficient11] by SUBGOAL_THEN
                      `ddist((f:real^2->real^2) b,f x) = ddist((g:real^2->real^2) b',g x')`
                      MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, first3, second3;
                  qed by MP_TAC
                    (ISPECL
                       [`(f:real^2->real^2) a`;
                       `(f:real^2->real^2) b`;
                       `(f:real^2->real^2) c`;
                       `(f:real^2->real^2) x`;
                       `(g:real^2->real^2) a'`;
                       `(g:real^2->real^2) b'`;
                       `(g:real^2->real^2) c'`;
                       `(g:real^2->real^2) x'`] TARSKI_AXIOM_5_EUCLIDEAN), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, sufficient11;
                end;
              qed by MATCH_MP_TAC (TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`), sufficient10;
              (norm (f a) < &1 /\
               norm (f c) < &1 /\
               norm (g a') < &1 /\
               norm (g c') < &1
               ==> (ddist (vec 0,f a) = ddist (vec 0,g a') /\
                    ddist (f a,f c) = ddist (g a',g c') /\
                    ddist (f c,vec 0) = ddist (g c',vec 0) <=>
                    dist (vec 0,f a) = dist (vec 0,g a') /\
                    dist (f a,f c) = dist (g a',g c') /\
                    dist (f c,vec 0) = dist (g c',vec 0)))
              ==> dist (vec 0,f x) = dist (vec 0,g x') /\
                  dist (f x,f c) = dist (g x',g c') /\
                  dist (f c,vec 0) = dist (g c',vec 0) [sufficient9] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, first2, second2;
            qed by MP_TAC
              (ISPECL
                 [`(f:real^2->real^2) a`;
                 `(f:real^2->real^2) c`;
                 `(g:real^2->real^2) a'`;
                 `(g:real^2->real^2) c'`] DDIST_CONGRUENT_TRIPLES_0), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, sufficient9;
          end;
        qed by MATCH_MP_TAC (TAUT `(p ==> r) /\ q ==> (p <=> q) ==> r`), sufficient8;
        (norm (f x) < &1 /\
         norm (f c) < &1 /\
         norm (g x') < &1 /\
         norm (g c') < &1
         ==> (ddist (vec 0,f x) = ddist (vec 0,g x') /\
              ddist (f x,f c) = ddist (g x',g c') /\
              ddist (f c,vec 0) = ddist (g c',vec 0) <=>
              dist (vec 0,f x) = dist (vec 0,g x') /\
              dist (f x,f c) = dist (g x',g c') /\
              dist (f c,vec 0) = dist (g c',vec 0)))
        ==> ddist (c,x) = ddist (c',x') [sufficient7] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, first, second;
      qed by MP_TAC
        (ISPECL
           [`(f:real^2->real^2) x`;
           `(f:real^2->real^2) c`;
           `(g:real^2->real^2) x'`;
           `(g:real^2->real^2) c'`] DDIST_CONGRUENT_TRIPLES_0), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, sufficient7;
    end;
    forall f g f' g'.
        ((forall x.
              (norm :real^2->real) x < &1
              ==> (norm :real^2->real) (f x) < &1) /\
         (forall x y.
              (norm :real^2->real) x < &1 /\ (norm :real^2->real) y < &1
              ==> ddist (f x,f y) = ddist (x,y)) /\
         (forall x y z.
              (norm :real^2->real) x < &1 /\
              (norm :real^2->real) y < &1 /\
              (norm :real^2->real) z < &1
              ==> (between (f x) (f y,f z) <=> between x (y,z)))) /\
        ((forall x.
              (norm :real^2->real) x < &1
              ==> (norm :real^2->real) (g x) < &1) /\
         (forall x y.
              (norm :real^2->real) x < &1 /\ (norm :real^2->real) y < &1
              ==> ddist (g x,g y) = ddist (x,y)) /\
         (forall x y z.
              (norm :real^2->real) x < &1 /\
              (norm :real^2->real) y < &1 /\
              (norm :real^2->real) z < &1
              ==> (between (g x) (g y,g z) <=> between x (y,z)))) /\
        f b = vec 0 /\
        g (vec 0) = b /\
        (forall x. (norm :real^2->real) x < &1 ==> f (g x) = x) /\
        (forall x. (norm :real^2->real) x < &1 ==> g (f x) = x)
        ==> ((forall x.
                  (norm :real^2->real) x < &1
                  ==> (norm :real^2->real) (f' x) < &1) /\
             (forall x y.
                  (norm :real^2->real) x < &1 /\
                  (norm :real^2->real) y < &1
                  ==> ddist (f' x,f' y) = ddist (x,y)) /\
             (forall x y z.
                  (norm :real^2->real) x < &1 /\
                  (norm :real^2->real) y < &1 /\
                  (norm :real^2->real) z < &1
                  ==> (between (f' x) (f' y,f' z) <=> between x (y,z)))) /\
            ((forall x.
                  (norm :real^2->real) x < &1
                  ==> (norm :real^2->real) (g' x) < &1) /\
             (forall x y.
                  (norm :real^2->real) x < &1 /\
                  (norm :real^2->real) y < &1
                  ==> ddist (g' x,g' y) = ddist (x,y)) /\
             (forall x y z.
                  (norm :real^2->real) x < &1 /\
                  (norm :real^2->real) y < &1 /\
                  (norm :real^2->real) z < &1
                  ==> (between (g' x) (g' y,g' z) <=> between x (y,z)))) /\
            f' b' = vec 0 /\
            g' (vec 0) = b' /\
            (forall x. (norm :real^2->real) x < &1 ==> f' (g' x) = x) /\
            (forall x. (norm :real^2->real) x < &1 ==> g' (f' x) = x)
        ==> ddist (c,x) = ddist (c',x') [sufficient5] by MAP_EVERY X_GEN_TAC
      [`f:real^2->real^2`;
      `f':real^2->real^2`;
      `g:real^2->real^2`;
      `g':real^2->real^2`], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, sufficient6;
    forall f g f' g'.
        hyperbolic_isometry f /\
        hyperbolic_isometry g /\
        f b = vec 0 /\
        g (vec 0) = b /\
        (forall x. norm x < &1 ==> f (g x) = x) /\
        (forall x. norm x < &1 ==> g (f x) = x)
        ==> hyperbolic_isometry f' /\
            hyperbolic_isometry g' /\
            f' b' = vec 0 /\
            g' (vec 0) = b' /\
            (forall x. norm x < &1 ==> f' (g' x) = x) /\
            (forall x. norm x < &1 ==> g' (f' x) = x)
        ==> ddist (c,x) = ddist (c',x') [sufficient4] by REWRITE_TAC [hyperbolic_isometry], sufficient5;
    (norm b < &1
     ==> (exists f g.
              hyperbolic_isometry f /\
              hyperbolic_isometry g /\
              f b = vec 0 /\
              g (vec 0) = b /\
              (forall x. norm x < &1 ==> f (g x) = x) /\
              (forall x. norm x < &1 ==> g (f x) = x)))
    ==> (norm b' < &1
         ==> (exists f g.
                  hyperbolic_isometry f /\
                  hyperbolic_isometry g /\
                  f b' = vec 0 /\
                  g (vec 0) = b' /\
                  (forall x. norm x < &1 ==> f (g x) = x) /\
                  (forall x. norm x < &1 ==> g (f x) = x)))
    ==> ddist (c,x) = ddist (c',x') [sufficient3] by ASM_REWRITE_TAC [RIGHT_IMP_FORALL_THM; LEFT_IMP_EXISTS_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, sufficient4;
    (norm b' < &1
     ==> (exists f g.
              hyperbolic_isometry f /\
              hyperbolic_isometry g /\
              f b' = vec 0 /\
              g (vec 0) = b' /\
              (forall x. norm x < &1 ==> f (g x) = x) /\
              (forall x. norm x < &1 ==> g (f x) = x)))
    ==> ddist (c,x) = ddist (c',x') [sufficient2] by MP_TAC (ISPEC `b:real^2` HYPERBOLIC_TRANSLATION), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, sufficient3;
  qed by MP_TAC (ISPEC `b':real^2` HYPERBOLIC_TRANSLATION), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, part, part2, part3, part4, part5, part6, part7, sufficient2;
qed by REWRITE_TAC [FORALL_DEST_PLANE; pdist; pbetween; GSYM DEST_PLANE_EQ], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 6 (identity for between-ness).                                      *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_6_NONEUCLIDEAN = Miz3_inline.prove
 (`!a b. pbetween b (a,a) ==> a = b`,
  ("@binding:100/independence.ml:637:4:TARSKI_AXIOM_6_NONEUCLIDEAN:0", {miz|forall a b. pbetween b (a,a) ==> a = b by (REWRITE_TAC [pbetween; FORALL_DEST_PLANE; GSYM DEST_PLANE_EQ] THEN MESON_TAC [TARSKI_AXIOM_6_EUCLIDEAN]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 7 (Pasch's axiom).                                                  *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_7_NONEUCLIDEAN = Miz3_inline.prove
 (`!a b c p q.
    pbetween p (a,c) /\ pbetween q (b,c)
    ==> ?x. pbetween x (p,b) /\ pbetween x (q,a)`,
  ("@binding:100/independence.ml:646:4:TARSKI_AXIOM_7_NONEUCLIDEAN:0", {miz|forall a b c p q.
    pbetween p (a,c) /\ pbetween q (b,c)
    ==> (exists x. pbetween x (p,b) /\ pbetween x (q,a)) by (REWRITE_TAC [pbetween; FORALL_DEST_PLANE; EXISTS_DEST_PLANE] THEN MESON_TAC [BETWEEN_NORM_LT; TARSKI_AXIOM_7_EUCLIDEAN]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 8 (lower 2-dimensional axiom).                                      *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_8_NONEUCLIDEAN = Miz3_inline.prove
 (`?a b c. ~pbetween b (a,c) /\ ~pbetween c (b,a) /\ ~pbetween a (c,b)`,
  ("@binding:100/independence.ml:657:4:TARSKI_AXIOM_8_NONEUCLIDEAN:0", {miz|exists a b c.
    ~pbetween b (a,c) /\ ~pbetween c (b,a) /\ ~pbetween a (c,b)
proof
  ~(between :real^2->real^2#real^2->bool) (&1 / &2 % basis 1)
   (vec 0,&1 / &2 % basis 2) [branch]
  proof
    ~((&1 / &2 * &0 - &0) * (&1 / &2 * &0 - &0) =
      (&1 / &2 * &1 - &0) * (&1 / &2 * &1 - &0)) [sufficient4] by CONV_TAC REAL_RAT_REDUCE_CONV;
    (collinear :(real^2->bool)->bool)
    {vec 0, &1 / &2 % basis 1, &1 / &2 % basis 2}
    ==> false [sufficient3] by SIMP_TAC
      [COLLINEAR_3_2D;
      VECTOR_MUL_COMPONENT;
      VEC_COMPONENT;
      ARITH;
      BASIS_COMPONENT;
      DIMINDEX_2], sufficient4;
  qed by DISCH_THEN ((o) MP_TAC (MATCH_MP BETWEEN_IMP_COLLINEAR)), sufficient3;
  ~(between :real^2->real^2#real^2->bool) (&1 / &2 % basis 2)
   (&1 / &2 % basis 1,vec 0) [branch2]
  proof
    ~((&0 - &1 / &2 * &1) * (&1 / &2 * &1 - &1 / &2 * &0) =
      (&1 / &2 * &0 - &1 / &2 * &1) * (&0 - &1 / &2 * &0)) [sufficient6] by CONV_TAC REAL_RAT_REDUCE_CONV;
    (collinear :(real^2->bool)->bool)
    {&1 / &2 % basis 1, &1 / &2 % basis 2, vec 0}
    ==> false [sufficient5] by SIMP_TAC
      [COLLINEAR_3_2D;
      VECTOR_MUL_COMPONENT;
      VEC_COMPONENT;
      ARITH;
      BASIS_COMPONENT;
      DIMINDEX_2], sufficient6;
  qed by DISCH_THEN ((o) MP_TAC (MATCH_MP BETWEEN_IMP_COLLINEAR)), sufficient5;
  ~(between :real^2->real^2#real^2->bool) (vec 0)
   (&1 / &2 % basis 2,&1 / &2 % basis 1) [branch3]
  proof
    ~((&1 / &2 * &1 - &1 / &2 * &0) * (&0 - &1 / &2 * &1) =
      (&0 - &1 / &2 * &0) * (&1 / &2 * &0 - &1 / &2 * &1)) [sufficient8] by CONV_TAC REAL_RAT_REDUCE_CONV;
    (collinear :(real^2->bool)->bool)
    {&1 / &2 % basis 2, vec 0, &1 / &2 % basis 1}
    ==> false [sufficient7] by SIMP_TAC
      [COLLINEAR_3_2D;
      VECTOR_MUL_COMPONENT;
      VEC_COMPONENT;
      ARITH;
      BASIS_COMPONENT;
      DIMINDEX_2], sufficient8;
  qed by DISCH_THEN ((o) MP_TAC (MATCH_MP BETWEEN_IMP_COLLINEAR)), sufficient7;
  ~(between :real^2->real^2#real^2->bool) (&1 / &2 % basis 1)
   (vec 0,&1 / &2 % basis 2) /\
  ~(between :real^2->real^2#real^2->bool) (&1 / &2 % basis 2)
   (&1 / &2 % basis 1,vec 0) /\
  ~(between :real^2->real^2#real^2->bool) (vec 0)
   (&1 / &2 % basis 2,&1 / &2 % basis 1) [sufficient2] by REPEAT CONJ_TAC, branch, branch2, branch3;
  exists a.
      (&0 < &1 /\ a dot a < &1 pow 2) /\
      (exists b.
           (&0 < &1 /\ b dot b < &1 pow 2) /\
           (exists c.
                (&0 < &1 /\ c dot c < &1 pow 2) /\
                ~(between :real^2->real^2#real^2->bool) b (a,c) /\
                ~(between :real^2->real^2#real^2->bool) c (b,a) /\
                ~(between :real^2->real^2#real^2->bool) a (c,b))) [sufficient] by MAP_EVERY
    (fun t ->
       then_
         (then_
            (then_ (EXISTS_TAC t)
               (SIMP_TAC
                  [DOT_LMUL; DOT_RMUL; DOT_BASIS_BASIS; DIMINDEX_2; ARITH]))
            (REWRITE_TAC [DOT_LZERO])) (CONV_TAC REAL_RAT_REDUCE_CONV))
    [`vec 0:real^2`;
    `(&1 / &2) % basis 1:real^2`;
    `(&1 / &2) % basis 2:real^2`], sufficient2;
qed by REWRITE_TAC [pbetween; EXISTS_DEST_PLANE; NORM_LT_SQUARE; NORM_POW_2], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 9 (upper 2-dimensional axiom).                                      *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_9_NONEUCLIDEAN = Miz3_inline.prove
 (`!p q a b c.
        ~(p = q) /\
        pdist(a,p) = pdist(a,q) /\ pdist(b,p) = pdist(b,q) /\
        pdist(c,p) = pdist(c,q)
        ==> pbetween b (a,c) \/ pbetween c (b,a) \/ pbetween a (c,b)`,
  ("@binding:100/independence.ml:673:4:TARSKI_AXIOM_9_NONEUCLIDEAN:0", {miz|forall p q a b c.
    ~(p = q) /\
    pdist (a,p) = pdist (a,q) /\
    pdist (b,p) = pdist (b,q) /\
    pdist (c,p) = pdist (c,q)
    ==> pbetween b (a,c) \/ pbetween c (b,a) \/ pbetween a (c,b)
proof
  forall p q a b c.
      (norm :real^2->real) p < &1 /\
      (norm :real^2->real) q < &1 /\
      (norm :real^2->real) a < &1 /\
      (norm :real^2->real) b < &1 /\
      (norm :real^2->real) c < &1 /\
      ~(p = q) /\
      ddist (a,p) = ddist (a,q) /\
      ddist (b,p) = ddist (b,q) /\
      ddist (c,p) = ddist (c,q)
      ==> between b (a,c) \/ between c (b,a) \/ between a (c,b) [sufficient2]
  proof
    let p q a b c be real^2;
    assume norm p < &1 /\
    norm q < &1 /\
    norm a < &1 /\
    norm b < &1 /\
    norm c < &1 /\
    ~(p = q) /\
    ddist (a,p) = ddist (a,q) /\
    ddist (b,p) = ddist (b,q) /\
    ddist (c,p) = ddist (c,q) [hyp];
    forall x.
        between x (p,q) /\ ddist (x,p) = ddist (x,q)
        ==> between b (a,c) \/ between c (b,a) \/ between a (c,b) [sufficient4]
    proof
      let x be real^2;
      assume between x (p,q) /\ ddist (x,p) = ddist (x,q) [hyp2];
      norm x < &1 [fact] by ASM_MESON_TAC [BETWEEN_NORM_LT], hyp, hyp2;
      forall f g.
          ((forall (x :real^2).
                norm (x :real^2) < &1 ==> norm (f (x :real^2)) < &1) /\
           (forall (x :real^2) y.
                norm (x :real^2) < &1 /\ norm y < &1
                ==> ddist (f (x :real^2),f y) = ddist ((x :real^2),y)) /\
           (forall (x :real^2) y z.
                norm (x :real^2) < &1 /\ norm y < &1 /\ norm z < &1
                ==> (between (f (x :real^2)) (f y,f z) <=>
                     between (x :real^2) (y,z)))) /\
          ((forall (x :real^2).
                norm (x :real^2) < &1 ==> norm (g (x :real^2)) < &1) /\
           (forall (x :real^2) y.
                norm (x :real^2) < &1 /\ norm y < &1
                ==> ddist (g (x :real^2),g y) = ddist ((x :real^2),y)) /\
           (forall (x :real^2) y z.
                norm (x :real^2) < &1 /\ norm y < &1 /\ norm z < &1
                ==> (between (g (x :real^2)) (g y,g z) <=>
                     between (x :real^2) (y,z)))) /\
          f (x :real^2) = vec 0 /\
          g (vec 0) = (x :real^2) /\
          (forall (x :real^2).
               norm (x :real^2) < &1 ==> f (g (x :real^2)) = (x :real^2)) /\
          (forall (x :real^2).
               norm (x :real^2) < &1 ==> g (f (x :real^2)) = (x :real^2))
          ==> collinear {b, c, a} [sufficient8]
      proof
        let f g be real^2->real^2;
        assume ((forall x. norm x < &1 ==> norm (f x) < &1) /\
         (forall x y.
              norm x < &1 /\ norm y < &1 ==> ddist (f x,f y) = ddist (x,y)) /\
         (forall x y z.
              norm x < &1 /\ norm y < &1 /\ norm z < &1
              ==> (between (f x) (f y,f z) <=> between x (y,z)))) /\
        ((forall x. norm x < &1 ==> norm (g x) < &1) /\
         (forall x y.
              norm x < &1 /\ norm y < &1 ==> ddist (g x,g y) = ddist (x,y)) /\
         (forall x y z.
              norm x < &1 /\ norm y < &1 /\ norm z < &1
              ==> (between (g x) (g y,g z) <=> between x (y,z)))) /\
        f x = vec 0 /\
        g (vec 0) = x /\
        (forall x. norm x < &1 ==> f (g x) = x) /\
        (forall x. norm x < &1 ==> g (f x) = x) [hyp3];
        collinear {f b, f c, f a} [first]
        proof
          ddist (f a,f p) = ddist (f a,f q) /\
          ddist (f b,f p) = ddist (f b,f q) /\
          ddist (f c,f p) = ddist (f c,f q) /\
          ~(f q = f p) [first2] by ASM_MESON_TAC [], hyp, hyp2, fact, hyp3;
          ddist (f a,f p) = ddist (f a,f q) /\
          ddist (f b,f p) = ddist (f b,f q) /\
          ddist (f c,f p) = ddist (f c,f q) /\
          ~(f q = f p)
          ==> collinear {f b, f c, f a} [second]
          proof
            f q = --f p [first3]
            proof
              between (f x) (f p,f q) /\ ddist (f x,f p) = ddist (f x,f q) [first4] by ASM_MESON_TAC [], hyp, hyp2, fact, hyp3;
              between (f x) (f p,f q) /\ ddist (f x,f p) = ddist (f x,f q)
              ==> f q = --f p [second2]
              proof
                vec 0 = inv (&2) % (f p + f q) ==> f q = --f p [sufficient11] by VECTOR_ARITH_TAC, hyp, hyp2, fact, hyp3;
                between (vec 0) (f p,f q) /\ norm (f p) = norm (f q) ==> f q = --f p [sufficient10] by REWRITE_TAC
                  [GSYM MIDPOINT_BETWEEN;
                  midpoint;
                  NORM_ARITH
                    (parse_term "norm(a:real^N) = norm b <=> dist(a,vec 0) = dist(vec 0,b)")], sufficient11;
                between (vec 0) (f p,f q) /\ ddist (vec 0,f p) = ddist (vec 0,f q)
                ==> f q = --f p [sufficient9] by ASM_SIMP_TAC [DDIST_EQ_ORIGIN], hyp, hyp2, fact, hyp3, sufficient10;
              qed by ASM_REWRITE_TAC [], hyp, hyp2, fact, hyp3, sufficient9;
            qed by SUBGOAL_THEN
              (parse_term
                 "between ((f:real^2->real^2) x) (f p,f q) /\\\n                  ddist(f x,f p) = ddist(f x,f q)")
              MP_TAC, hyp, hyp2, fact, hyp3, first4, second2;
            ddist (f a,f p) = ddist (f a,--f p) /\
            ddist (f b,f p) = ddist (f b,--f p) /\
            ddist (f c,f p) = ddist (f c,--f p) /\
            ~(--f p = f p)
            ==> collinear {f b, f c, f a} [second3]
            proof
              (&1 - f a dot f p) pow 2 = (&1 - f a dot --f p) pow 2 /\
              (&1 - f b dot f p) pow 2 = (&1 - f b dot --f p) pow 2 /\
              (&1 - f c dot f p) pow 2 = (&1 - f c dot --f p) pow 2 /\
              ~(f p = vec 0)
              ==> collinear {f b, f c, f a} [sufficient15] by (REWRITE_TAC
                [COLLINEAR_3_2D;
                VECTOR_SUB_COMPONENT;
                DOT_2;
                GSYM DOT_EQ_0;
                VECTOR_NEG_COMPONENT] THEN CONV_TAC REAL_RING), hyp, hyp2, fact, hyp3;
              (&1 - f a dot f p) pow 2 = (&1 - f a dot --f p) pow 2 /\
              (&1 - f b dot f p) pow 2 = (&1 - f b dot --f p) pow 2 /\
              (&1 - f c dot f p) pow 2 = (&1 - f c dot --f p) pow 2 /\
              ~(--f p = f p)
              ==> collinear {f b, f c, f a} [sufficient14] by ONCE_REWRITE_TAC [VECTOR_ARITH (parse_term "--x:real^N = x <=> x = vec 0")], sufficient15;
              (&1 - f a dot f p) pow 2 *
              inv (&1 - norm (f a) pow 2) *
              inv (&1 - norm (f p) pow 2) -
              &1 =
              (&1 - f a dot --f p) pow 2 *
              inv (&1 - norm (f a) pow 2) *
              inv (&1 - norm (f p) pow 2) -
              &1 /\
              (&1 - f b dot f p) pow 2 *
              inv (&1 - norm (f b) pow 2) *
              inv (&1 - norm (f p) pow 2) -
              &1 =
              (&1 - f b dot --f p) pow 2 *
              inv (&1 - norm (f b) pow 2) *
              inv (&1 - norm (f p) pow 2) -
              &1 /\
              (&1 - f c dot f p) pow 2 *
              inv (&1 - norm (f c) pow 2) *
              inv (&1 - norm (f p) pow 2) -
              &1 =
              (&1 - f c dot --f p) pow 2 *
              inv (&1 - norm (f c) pow 2) *
              inv (&1 - norm (f p) pow 2) -
              &1 /\
              ~(--f p = f p)
              ==> collinear {f b, f c, f a} [sufficient13] by ASM_SIMP_TAC
                [REAL_SUB_LT;
                ABS_SQUARE_LT_1;
                REAL_ABS_NORM;
                REAL_FIELD
                  (parse_term
                     "&0 < x /\\ &0 < y\n      ==> (a * inv x * inv y - &1 = b * inv x * inv y - &1 <=> a = b)")], hyp, hyp2, fact, hyp3, sufficient14;
              (if norm (f a) < &1 /\ norm (f p) < &1
               then (&1 - f a dot f p) pow 2 /
                    ((&1 - norm (f a) pow 2) * (&1 - norm (f p) pow 2)) -
                    &1
               else dist (f a,f p)) =
              (if norm (f a) < &1 /\ norm (--f p) < &1
               then (&1 - f a dot --f p) pow 2 /
                    ((&1 - norm (f a) pow 2) * (&1 - norm (--f p) pow 2)) -
                    &1
               else dist (f a,--f p)) /\
              (if norm (f b) < &1 /\ norm (f p) < &1
               then (&1 - f b dot f p) pow 2 /
                    ((&1 - norm (f b) pow 2) * (&1 - norm (f p) pow 2)) -
                    &1
               else dist (f b,f p)) =
              (if norm (f b) < &1 /\ norm (--f p) < &1
               then (&1 - f b dot --f p) pow 2 /
                    ((&1 - norm (f b) pow 2) * (&1 - norm (--f p) pow 2)) -
                    &1
               else dist (f b,--f p)) /\
              (if norm (f c) < &1 /\ norm (f p) < &1
               then (&1 - f c dot f p) pow 2 /
                    ((&1 - norm (f c) pow 2) * (&1 - norm (f p) pow 2)) -
                    &1
               else dist (f c,f p)) =
              (if norm (f c) < &1 /\ norm (--f p) < &1
               then (&1 - f c dot --f p) pow 2 /
                    ((&1 - norm (f c) pow 2) * (&1 - norm (--f p) pow 2)) -
                    &1
               else dist (f c,--f p)) /\
              ~(--f p = f p)
              ==> collinear {f b, f c, f a} [sufficient12] by ASM_SIMP_TAC [NORM_NEG; real_div; REAL_INV_MUL], hyp, hyp2, fact, hyp3, sufficient13;
            qed by REWRITE_TAC [ddist], sufficient12;
          qed by SUBGOAL_THEN (parse_term "(f:real^2->real^2) q = --(f p)") SUBST1_TAC, hyp, hyp2, fact, hyp3, first3, second3;
        qed by SUBGOAL_THEN
          (parse_term
             "ddist(f a,f p) = ddist(f a,f q) /\\\n                ddist(f b,f p) = ddist(f b,f q) /\\\n                ddist(f c,f p) = ddist(f c,f q) /\\\n                ~((f:real^2->real^2) q = f p)")
          MP_TAC, hyp, hyp2, fact, hyp3, first2, second;
        collinear {f b, f c, f a} ==> collinear {b, c, a} [second4] by hyp, hyp2, fact, hyp3 from ASM_SIMP_TAC [COLLINEAR_BETWEEN_CASES];
      qed by SUBGOAL_THEN (parse_term "collinear{(f:real^2->real^2) b,f c,f a}") MP_TAC, hyp, hyp2, fact, hyp3, first, second4;
      forall f g.
          ((forall x.
                (norm :real^2->real) x < &1
                ==> (norm :real^2->real) (f x) < &1) /\
           (forall x y.
                (norm :real^2->real) x < &1 /\ (norm :real^2->real) y < &1
                ==> ddist (f x,f y) = ddist (x,y)) /\
           (forall x y z.
                (norm :real^2->real) x < &1 /\
                (norm :real^2->real) y < &1 /\
                (norm :real^2->real) z < &1
                ==> (between (f x) (f y,f z) <=> between x (y,z)))) /\
          ((forall x.
                (norm :real^2->real) x < &1
                ==> (norm :real^2->real) (g x) < &1) /\
           (forall x y.
                (norm :real^2->real) x < &1 /\ (norm :real^2->real) y < &1
                ==> ddist (g x,g y) = ddist (x,y)) /\
           (forall x y z.
                (norm :real^2->real) x < &1 /\
                (norm :real^2->real) y < &1 /\
                (norm :real^2->real) z < &1
                ==> (between (g x) (g y,g z) <=> between x (y,z)))) /\
          f x = vec 0 /\
          g (vec 0) = x /\
          (forall x. (norm :real^2->real) x < &1 ==> f (g x) = x) /\
          (forall x. (norm :real^2->real) x < &1 ==> g (f x) = x)
          ==> between b (c,a) \/ between c (a,b) \/ between a (b,c) [sufficient7] by REWRITE_TAC [GSYM COLLINEAR_BETWEEN_CASES], sufficient8;
      (norm x < &1
       ==> (exists f g.
                hyperbolic_isometry f /\
                hyperbolic_isometry g /\
                f x = vec 0 /\
                g (vec 0) = x /\
                (forall x. norm x < &1 ==> f (g x) = x) /\
                (forall x. norm x < &1 ==> g (f x) = x)))
      ==> between b (c,a) \/ between c (a,b) \/ between a (b,c) [sufficient6] by ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM; hyperbolic_isometry], hyp, hyp2, fact, sufficient7;
      (norm x < &1
       ==> (exists f g.
                hyperbolic_isometry f /\
                hyperbolic_isometry g /\
                f x = vec 0 /\
                g (vec 0) = x /\
                (forall x. norm x < &1 ==> f (g x) = x) /\
                (forall x. norm x < &1 ==> g (f x) = x)))
      ==> between b (a,c) \/ between c (b,a) \/ between a (c,b) [sufficient5] by ONCE_REWRITE_TAC [BETWEEN_SYM], sufficient6;
    qed by MP_TAC (ISPEC (parse_term "x:real^2") HYPERBOLIC_TRANSLATION), hyp, hyp2, sufficient5;
    (norm p < &1 /\ norm q < &1
     ==> (exists x. between x (p,q) /\ ddist (x,p) = ddist (x,q)))
    ==> between b (a,c) \/ between c (b,a) \/ between a (c,b) [sufficient3] by ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM], hyp, sufficient4;
  qed by MP_TAC
    (ISPECL [parse_term "p:real^2"; parse_term "q:real^2"] HYPERBOLIC_MIDPOINT), hyp, sufficient3;
  forall p.
      (norm :real^2->real) p < &1
      ==> (forall q.
               (norm :real^2->real) q < &1
               ==> (forall a.
                        (norm :real^2->real) a < &1
                        ==> (forall b.
                                 (norm :real^2->real) b < &1
                                 ==> (forall c.
                                          (norm :real^2->real) c < &1
                                          ==> ~(p = q) /\
                                              ddist (a,p) = ddist (a,q) /\
                                              ddist (b,p) = ddist (b,q) /\
                                              ddist (c,p) = ddist (c,q)
                                          ==> between b (a,c) \/
                                              between c (b,a) \/
                                              between a (c,b))))) [sufficient] by REWRITE_TAC [RIGHT_IMP_FORALL_THM; IMP_IMP; GSYM CONJ_ASSOC], sufficient2;
qed by REWRITE_TAC [pdist; pbetween; FORALL_DEST_PLANE; GSYM DEST_PLANE_EQ], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 10 (Euclidean axiom).                                               *)
(* ------------------------------------------------------------------------- *)

let NOT_TARSKI_AXIOM_10_NONEUCLIDEAN = Miz3_inline.prove
 (`~(!a b c d t.
      pbetween d (a,t) /\ pbetween d (b,c) /\ ~(a = d)
      ==> ?x y. pbetween b (a,x) /\ pbetween c (a,y) /\ pbetween t (x,y))`,
  ("@binding:100/independence.ml:716:4:NOT_TARSKI_AXIOM_10_NONEUCLIDEAN:0", {miz|~(forall a b c d t.
      pbetween d (a,t) /\ pbetween d (b,c) /\ ~(a = d)
      ==> (exists x y.
               pbetween b (a,x) /\ pbetween c (a,y) /\ pbetween t (x,y)))
proof
  ((((((((norm :real^2->real) (vec 0) < &1 /\
         (norm :real^2->real) (&1 / &2 % basis 1) < &1) /\
        (norm :real^2->real) (&1 / &2 % basis 2) < &1) /\
       (norm :real^2->real) (&1 / &4 % basis 1 + &1 / &4 % basis 2) < &1) /\
      (norm :real^2->real) (&3 / &5 % basis 1 + &3 / &5 % basis 2) < &1) /\
     between (&1 / &4 % basis 1 + &1 / &4 % basis 2)
     (vec 0,&3 / &5 % basis 1 + &3 / &5 % basis 2)) /\
    between (&1 / &4 % basis 1 + &1 / &4 % basis 2)
    (&1 / &2 % basis 1,&1 / &2 % basis 2)) /\
   ~(vec 0 = &1 / &4 % basis 1 + &1 / &4 % basis 2)) /\
  ~(exists x.
        (norm :real^2->real) x < &1 /\
        (exists y.
             (((norm :real^2->real) y < &1 /\
               between (&1 / &2 % basis 1) (vec 0,x)) /\
              between (&1 / &2 % basis 2) (vec 0,y)) /\
             between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y))) [sufficient3]
  proof
    thus (((((((norm :real^2->real) (vec 0) < &1 /\
          (norm :real^2->real) (&1 / &2 % basis 1) < &1) /\
         (norm :real^2->real) (&1 / &2 % basis 2) < &1) /\
        (norm :real^2->real) (&1 / &4 % basis 1 + &1 / &4 % basis 2) < &1) /\
       (norm :real^2->real) (&3 / &5 % basis 1 + &3 / &5 % basis 2) < &1) /\
      between (&1 / &4 % basis 1 + &1 / &4 % basis 2)
      (vec 0,&3 / &5 % basis 1 + &3 / &5 % basis 2)) /\
     between (&1 / &4 % basis 1 + &1 / &4 % basis 2)
     (&1 / &2 % basis 1,&1 / &2 % basis 2)) /\
    ~(vec 0 = &1 / &4 % basis 1 + &1 / &4 % basis 2)
    proof
      exists u.
          &0 <= u /\
          u <= &1 /\
          &1 / &4 % basis 1 + &1 / &4 % basis 2 =
          (&1 - u) % vec 0 + u % (&3 / &5 % basis 1 + &3 / &5 % basis 2) [branch]
      proof
        take &5 / &12;
        &0 <= &5 / &12 /\
        &5 / &12 <= &1 /\
        &1 / &4 * &1 + &1 / &4 * &0 =
        (&1 - &5 / &12) * &0 + &5 / &12 * (&3 / &5 * &1 + &3 / &5 * &0) /\
        &1 / &4 * &0 + &1 / &4 * &1 =
        (&1 - &5 / &12) * &0 + &5 / &12 * (&3 / &5 * &0 + &3 / &5 * &1) [sufficient30] by CONV_TAC REAL_RAT_REDUCE_CONV;
      qed by SIMP_TAC
        [CART_EQ;
        DIMINDEX_2;
        FORALL_2;
        ARITH;
        BASIS_COMPONENT;
        VECTOR_ADD_COMPONENT;
        VECTOR_MUL_COMPONENT;
        VEC_COMPONENT], sufficient30;
      exists u.
          &0 <= u /\
          u <= &1 /\
          &1 / &4 % basis 1 + &1 / &4 % basis 2 =
          (&1 - u) % &1 / &2 % basis 1 + u % &1 / &2 % basis 2 [branch2]
      proof
        take &1 / &2;
        &0 <= &1 / &2 /\
        &1 / &2 <= &1 /\
        &1 / &4 * &1 + &1 / &4 * &0 =
        (&1 - &1 / &2) * &1 / &2 * &1 + &1 / &2 * &1 / &2 * &0 /\
        &1 / &4 * &0 + &1 / &4 * &1 =
        (&1 - &1 / &2) * &1 / &2 * &0 + &1 / &2 * &1 / &2 * &1 [sufficient31] by CONV_TAC REAL_RAT_REDUCE_CONV;
      qed by SIMP_TAC
        [CART_EQ;
        DIMINDEX_2;
        FORALL_2;
        ARITH;
        BASIS_COMPONENT;
        VECTOR_ADD_COMPONENT;
        VECTOR_MUL_COMPONENT;
        VEC_COMPONENT], sufficient31;
      ~(vec 0 = &1 / &4 % basis 1 + &1 / &4 % basis 2) [branch3]
      proof
        ~(&0 = &1 / &4 * &1 + &1 / &4 * &0 /\ &0 = &1 / &4 * &0 + &1 / &4 * &1) [sufficient32] by CONV_TAC REAL_RAT_REDUCE_CONV;
      qed by SIMP_TAC
        [CART_EQ;
        DIMINDEX_2;
        FORALL_2;
        ARITH;
        BASIS_COMPONENT;
        VECTOR_ADD_COMPONENT;
        VECTOR_MUL_COMPONENT;
        VEC_COMPONENT], sufficient32;
      ((exists u.
            &0 <= u /\
            u <= &1 /\
            &1 / &4 % basis 1 + &1 / &4 % basis 2 =
            (&1 - u) % vec 0 + u % (&3 / &5 % basis 1 + &3 / &5 % basis 2)) /\
       (exists u.
            &0 <= u /\
            u <= &1 /\
            &1 / &4 % basis 1 + &1 / &4 % basis 2 =
            (&1 - u) % &1 / &2 % basis 1 + u % &1 / &2 % basis 2)) /\
      ~(vec 0 = &1 / &4 % basis 1 + &1 / &4 % basis 2) [sufficient29] by REPEAT CONJ_TAC, branch, branch2, branch3;
      (between (&1 / &4 % basis 1 + &1 / &4 % basis 2)
       (vec 0,&3 / &5 % basis 1 + &3 / &5 % basis 2) /\
       between (&1 / &4 % basis 1 + &1 / &4 % basis 2)
       (&1 / &2 % basis 1,&1 / &2 % basis 2)) /\
      ~(vec 0 = &1 / &4 % basis 1 + &1 / &4 % basis 2) [sufficient28] by REWRITE_TAC [BETWEEN_IN_SEGMENT; IN_SEGMENT], sufficient29;
      (((((((&0 < &1 /\ &0 < &1 pow 2) /\
            &0 < &1 /\
            &1 / &2 * &1 / &2 * &1 < &1 pow 2) /\
           &0 < &1 /\
           &1 / &2 * &1 / &2 * &1 < &1 pow 2) /\
          &0 < &1 /\
          &1 / &4 * (&1 / &4 * &1 + &1 / &4 * &0) +
          &1 / &4 * (&1 / &4 * &0 + &1 / &4 * &1) <
          &1 pow 2) /\
         &0 < &1 /\
         &3 / &5 * (&3 / &5 * &1 + &3 / &5 * &0) +
         &3 / &5 * (&3 / &5 * &0 + &3 / &5 * &1) <
         &1 pow 2) /\
        between (&1 / &4 % basis 1 + &1 / &4 % basis 2)
        (vec 0,&3 / &5 % basis 1 + &3 / &5 % basis 2)) /\
       between (&1 / &4 % basis 1 + &1 / &4 % basis 2)
       (&1 / &2 % basis 1,&1 / &2 % basis 2)) /\
      ~(vec 0 = &1 / &4 % basis 1 + &1 / &4 % basis 2) [sufficient27] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient28;
    qed by SIMP_TAC
      [NORM_LT_SQUARE;
      NORM_POW_2;
      DOT_LADD;
      DOT_RADD;
      DOT_LZERO;
      DOT_LMUL;
      DOT_RMUL;
      DOT_BASIS_BASIS;
      DIMINDEX_2;
      ARITH], sufficient27;
    thus ~(exists x.
          norm x < &1 /\
          (exists y.
               ((norm y < &1 /\ between (&1 / &2 % basis 1) (vec 0,x)) /\
                between (&1 / &2 % basis 2) (vec 0,y)) /\
               between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y)))
    proof
      forall x.
          norm x < &1
          ==> (forall y.
                   norm y < &1
                   ==> between (&1 / &2 % basis 1) (vec 0,x)
                   ==> between (&1 / &2 % basis 2) (vec 0,y)
                   ==> ~between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y)) [sufficient5]
      proof
        let x be real^2;
        assume norm x < &1 [hyp];
        let y be real^2;
        assume norm y < &1 [hyp2];
        now [sufficient16]
          let u be real;
          assume abs (y$2) <= norm y [hyp3];
          assume abs (x$1) <= norm x [hyp4];
          assume y$1 = &0 [hyp5];
          assume x$2 = &0 [hyp6];
          assume &0 <= u [hyp7];
          assume u <= &1 [hyp8];
          assume &3 / &5 % basis 1 + &3 / &5 % basis 2 = (&1 - u) % x + u % y [hyp9];
          thus false
          proof
            norm (&3 / &5 % basis 1 + &3 / &5 % basis 2) pow 2 <= &1 / &2 [first]
            proof
              (&3 / &5 % basis 1 + &3 / &5 % basis 2)$2 =
              (&3 / &5 % basis 1 + &3 / &5 % basis 2)$1 [first2]
              proof
                &3 / &5 * &0 + &3 / &5 * &1 = &3 / &5 * &1 + &3 / &5 * &0 [sufficient17] by REAL_ARITH_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
              qed by SIMP_TAC
                [CART_EQ;
                DIMINDEX_2;
                FORALL_2;
                ARITH;
                BASIS_COMPONENT;
                VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT;
                VEC_COMPONENT], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient17;
              (&3 / &5 % basis 1 + &3 / &5 % basis 2)$2 =
              (&3 / &5 % basis 1 + &3 / &5 % basis 2)$1
              ==> norm (&3 / &5 % basis 1 + &3 / &5 % basis 2) pow 2 <= &1 / &2 [second]
              proof
                abs ((&1 - u) * x$1) + abs (u * y$2) <= (&1 - u) * &1 + u * &1 [first3]
                proof
                  abs (&1 - u) * abs (x$1) <= (&1 - u) * &1 /\
                  abs u * abs (y$2) <= u * &1 [sufficient23]
                  proof
                    thus abs (&1 - u) * abs (x$1) <= (&1 - u) * &1
                    proof
                      &0 <= abs (&1 - u) /\
                      abs (&1 - u) <= &1 - u /\
                      &0 <= abs (x$1) /\
                      abs (x$1) <= &1 [sufficient25] by ASM_REAL_ARITH_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                    qed by MATCH_MP_TAC REAL_LE_MUL2, sufficient25;
                    thus abs u * abs (y$2) <= u * &1
                    proof
                      &0 <= abs u /\ abs u <= u /\ &0 <= abs (y$2) /\ abs (y$2) <= &1 [sufficient24] by ASM_REAL_ARITH_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                    qed by MATCH_MP_TAC REAL_LE_MUL2, sufficient24;
                  end;
                  abs (&1 - u) * abs (x$1) + abs u * abs (y$2) <= (&1 - u) * &1 + u * &1 [sufficient22] by MATCH_MP_TAC REAL_LE_ADD2, sufficient23;
                qed by REWRITE_TAC [REAL_ABS_MUL], sufficient22;
                abs ((&1 - u) * x$1) <= abs (&1 / &2) /\ abs (u * y$2) <= abs (&1 / &2)
                ==> (&1 - u) *
                    ((&1 - u) * (x$1 * x$1 + &0 * &0) + u * (x$1 * &0 + &0 * y$2)) +
                    u * ((&1 - u) * (&0 * x$1 + y$2 * &0) + u * (&0 * &0 + y$2 * y$2)) <=
                    &1 / &2 [second2] by (REWRITE_TAC [REAL_LE_SQUARE_ABS] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                (abs ((&1 - u) * x$1) + abs (u * y$2) <= (&1 - u) * &1 + u * &1
                 ==> abs ((&1 - u) * x$1) <= abs (&1 / &2) /\
                     abs (u * y$2) <= abs (&1 / &2))
                ==> (&1 - u) *
                    ((&1 - u) * (x$1 * x$1 + &0 * &0) + u * (x$1 * &0 + &0 * y$2)) +
                    u * ((&1 - u) * (&0 * x$1 + y$2 * &0) + u * (&0 * &0 + y$2 * y$2)) <=
                    &1 / &2 [sufficient21] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, first3, second2;
                (&1 - u) * &0 + u * y$2 = (&1 - u) * x$1 + u * &0
                ==> (&1 - u) *
                    ((&1 - u) * (x$1 * x$1 + &0 * &0) + u * (x$1 * &0 + &0 * y$2)) +
                    u * ((&1 - u) * (&0 * x$1 + y$2 * &0) + u * (&0 * &0 + y$2 * y$2)) <=
                    &1 / &2 [sufficient20] by DISCH_THEN
                  ((o) MP_TAC
                     (MATCH_MP
                        (REAL_ARITH
                           `a * &0 + y = x + b * &0 ==> abs x + abs y <= (&1 - u) * &1 + u * &1
                         ==> abs x <= abs(&1 / &2) /\ abs y <= abs(&1 / &2)`))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient21;
                ((&1 - u) % x + u % y)$2 = ((&1 - u) % x + u % y)$1
                ==> (&1 - u) * ((&1 - u) * (x dot x) + u * (x dot y)) +
                    u * ((&1 - u) * (y dot x) + u * (y dot y)) <=
                    &1 / &2 [sufficient19] by ASM_SIMP_TAC
                  [DIMINDEX_2;
                  FORALL_2;
                  DOT_2;
                  VECTOR_ADD_COMPONENT;
                  ARITH;
                  VECTOR_MUL_COMPONENT;
                  BASIS_COMPONENT;
                  DIMINDEX_2], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient20;
                ((&1 - u) % x + u % y)$2 = ((&1 - u) % x + u % y)$1
                ==> norm ((&1 - u) % x + u % y) pow 2 <= &1 / &2 [sufficient18] by REWRITE_TAC [NORM_POW_2; DOT_LADD; DOT_RADD; DOT_LMUL; DOT_RMUL], sufficient19;
              qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient18;
            qed by SUBGOAL_THEN
              `(&3 / &5 % basis 1 + &3 / &5 % basis 2:real^2)$2 =
                                (&3 / &5 % basis 1 + &3 / &5 % basis 2:real^2)$1`
              MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, first2, second;
            norm (&3 / &5 % basis 1 + &3 / &5 % basis 2) pow 2 <= &1 / &2 ==> false [second3]
            proof
              ~(&3 / &5 * (&3 / &5 * &1 + &3 / &5 * &0) +
                &3 / &5 * (&3 / &5 * &0 + &3 / &5 * &1) <=
                &1 / &2) [sufficient26] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
            qed by SIMP_TAC
              [NORM_LT_SQUARE;
              NORM_POW_2;
              DOT_LADD;
              DOT_RADD;
              DOT_LZERO;
              DOT_LMUL;
              DOT_RMUL;
              DOT_BASIS_BASIS;
              DIMINDEX_2;
              ARITH], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient26;
          qed by SUBGOAL_THEN
            `norm(&3 / &5 % basis 1 + &3 / &5 % basis 2:real^2) pow 2 <= &1 / &2`
            MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, first, second3;
        end;
        abs (y$2) <= norm y
        ==> abs (x$1) <= norm x
        ==> y$1 = &0
        ==> x$2 = &0
        ==> ~(exists u.
                  &0 <= u /\
                  u <= &1 /\
                  &3 / &5 % basis 1 + &3 / &5 % basis 2 = (&1 - u) % x + u % y) [sufficient15] by REPEAT STRIP_TAC, hyp, hyp2, sufficient16;
        abs (y$2) <= norm y
        ==> abs (x$1) <= norm x
        ==> y$1 = &0
        ==> x$2 = &0
        ==> ~between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y) [sufficient14] by SIMP_TAC [DIMINDEX_2; ARITH; BETWEEN_IN_SEGMENT; IN_SEGMENT], hyp, hyp2, sufficient15;
        abs (x$1) <= norm x
        ==> y$1 = &0
        ==> x$2 = &0
        ==> ~between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y) [sufficient13] by MP_TAC (ISPECL [`y:real^2`; `2`] COMPONENT_LE_NORM), hyp, hyp2, sufficient14;
        y$1 = &0
        ==> x$2 = &0
        ==> ~between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y) [sufficient12] by MP_TAC (ISPECL [`x:real^2`; `1`] COMPONENT_LE_NORM), hyp, hyp2, sufficient13;
        y$1 = &0 \/ &1 / &2 = &0
        ==> x$2 = &0
        ==> ~between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y) [sufficient11] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, hyp2, sufficient12;
        y$1 * &1 / &2 = &0
        ==> x$2 = &0
        ==> ~between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y) [sufficient10] by REWRITE_TAC [REAL_ENTIRE], sufficient11;
        (y$1 - &0) * &1 / &2 = &0 * (y$2 - &0)
        ==> (x$1 - &0) * &0 = &1 / &2 * (x$2 - &0)
        ==> ~between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y) [sufficient9] by REWRITE_TAC
          [REAL_SUB_LZERO;
          REAL_MUL_LZERO;
          REAL_MUL_RZERO;
          REAL_SUB_RZERO;
          REAL_ARITH `&0 = &1 / &2 * x <=> x = &0`], sufficient10;
        (y$1 - &0) * (&1 / &2 * &1 - &0) = (&1 / &2 * &0 - &0) * (y$2 - &0)
        ==> (x$1 - &0) * (&1 / &2 * &0 - &0) = (&1 / &2 * &1 - &0) * (x$2 - &0)
        ==> ~between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y) [sufficient8] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, hyp2, sufficient9;
        collinear {vec 0, &1 / &2 % basis 2, y}
        ==> collinear {vec 0, &1 / &2 % basis 1, x}
        ==> ~between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y) [sufficient7] by SIMP_TAC
          [COLLINEAR_3_2D;
          BASIS_COMPONENT;
          DIMINDEX_2;
          ARITH;
          VEC_COMPONENT;
          VECTOR_MUL_COMPONENT], hyp, hyp2, sufficient8;
        between (&1 / &2 % basis 1) (vec 0,x) /\
        between (&1 / &2 % basis 2) (vec 0,y)
        ==> ~between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y) [sufficient6] by DISCH_THEN (CONJUNCTS_THEN ((o) MP_TAC (MATCH_MP BETWEEN_IMP_COLLINEAR))), hyp, hyp2, sufficient7;
      qed by REWRITE_TAC [IMP_IMP], sufficient6;
      forall x.
          norm x < &1
          ==> (forall y.
                   (norm y < &1 /\ between (&1 / &2 % basis 1) (vec 0,x)) /\
                   between (&1 / &2 % basis 2) (vec 0,y)
                   ==> ~between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y)) [sufficient4] by REWRITE_TAC [IMP_CONJ], sufficient5;
    qed by REWRITE_TAC [NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`], sufficient4;
  end;
  ((norm :real^2->real) (vec 0) < &1 /\
   (norm :real^2->real) (&1 / &2 % basis 1) < &1 /\
   (norm :real^2->real) (&1 / &2 % basis 2) < &1 /\
   (norm :real^2->real) (&1 / &4 % basis 1 + &1 / &4 % basis 2) < &1 /\
   (norm :real^2->real) (&3 / &5 % basis 1 + &3 / &5 % basis 2) < &1 /\
   between (&1 / &4 % basis 1 + &1 / &4 % basis 2)
   (vec 0,&3 / &5 % basis 1 + &3 / &5 % basis 2) /\
   between (&1 / &4 % basis 1 + &1 / &4 % basis 2)
   (&1 / &2 % basis 1,&1 / &2 % basis 2) /\
   ~(vec 0 = &1 / &4 % basis 1 + &1 / &4 % basis 2)
   ==> (exists x.
            (norm :real^2->real) x < &1 /\
            (exists y.
                 (norm :real^2->real) y < &1 /\
                 between (&1 / &2 % basis 1) (vec 0,x) /\
                 between (&1 / &2 % basis 2) (vec 0,y) /\
                 between (&3 / &5 % basis 1 + &3 / &5 % basis 2) (x,y))))
  ==> false [sufficient2] by REWRITE_TAC [NOT_IMP; CONJ_ASSOC], sufficient3;
  ~(forall a b c d t.
        (norm :real^2->real) a < &1 /\
        (norm :real^2->real) b < &1 /\
        (norm :real^2->real) c < &1 /\
        (norm :real^2->real) d < &1 /\
        (norm :real^2->real) t < &1 /\
        between d (a,t) /\
        between d (b,c) /\
        ~(a = d)
        ==> (exists x.
                 (norm :real^2->real) x < &1 /\
                 (exists y.
                      (norm :real^2->real) y < &1 /\
                      between b (a,x) /\
                      between c (a,y) /\
                      between t (x,y)))) [sufficient] by DISCH_THEN
    ((o) MP_TAC
       (SPECL
          [`vec 0:real^2`;
          `&1 / &2 % basis 1:real^2`;
          `&1 / &2 % basis 2:real^2`;
          `&1 / &4 % basis 1 + &1 / &4 % basis 2:real^2`;
          `&3 / &5 % basis 1 + &3 / &5 % basis 2:real^2`])), sufficient2;
qed by REWRITE_TAC
  [pbetween;
  FORALL_DEST_PLANE;
  EXISTS_DEST_PLANE;
  GSYM DEST_PLANE_EQ;
  RIGHT_IMP_FORALL_THM;
  IMP_IMP], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Axiom 11 (Continuity).                                                    *)
(* ------------------------------------------------------------------------- *)

let TARSKI_AXIOM_11_NONEUCLIDEAN = Miz3_inline.prove
 (`!X Y. (?a. !x y. x IN X /\ y IN Y ==> pbetween x (a,y))
         ==> (?b. !x y. x IN X /\ y IN Y ==> pbetween b (x,y))`,
  ("@binding:100/independence.ml:774:4:TARSKI_AXIOM_11_NONEUCLIDEAN:0", {miz|forall X Y.
    (exists a. forall x y. x IN X /\ y IN Y ==> pbetween x (a,y))
    ==> (exists b. forall x y. x IN X /\ y IN Y ==> pbetween b (x,y))
proof
  let X Y be plane->bool;
  cases;
  suppose X = {} [case_hyp];
  qed by ASM_REWRITE_TAC [NOT_IN_EMPTY], case_hyp;
  suppose ~(X = {}) [case_hyp2];
    cases;
    suppose Y = {} [case_hyp3];
    qed by ASM_REWRITE_TAC [NOT_IN_EMPTY], case_hyp3;
    suppose ~(Y = {}) [case_hyp4];
      now [sufficient2]
        let a be real^2;
        assume norm a < &1 [hyp];
        assume forall x y.
            x IN X /\ y IN Y ==> between (dest_plane x) (a,dest_plane y) [hyp2];
        thus exists b.
            norm b < &1 /\
            (forall x y.
                 x IN X /\ y IN Y ==> between b (dest_plane x,dest_plane y))
        proof
          exists a.
              forall x y.
                  (exists x'. x = dest_plane x' /\ x' IN X) /\
                  (exists x. y = dest_plane x /\ x IN Y)
                  ==> between x (a,y) [first] by ASM SET_TAC [], case_hyp2, case_hyp4, hyp, hyp2;
          (exists b.
               forall x y.
                   (exists x'. x = dest_plane x' /\ x' IN X) /\
                   (exists x. y = dest_plane x /\ x IN Y)
                   ==> between b (x,y))
          ==> (exists b.
                   norm b < &1 /\
                   (forall x y.
                        x IN X /\ y IN Y
                        ==> between b (dest_plane x,dest_plane y))) [second]
          proof
            forall b.
                (forall x y.
                     (exists x'. x = dest_plane x' /\ x' IN X) /\
                     (exists x. y = dest_plane x /\ x IN Y)
                     ==> between b (x,y))
                ==> norm b < &1 /\
                    (forall x y.
                         x IN X /\ y IN Y ==> between b (dest_plane x,dest_plane y)) [sufficient5] by ASM_MESON_TAC [MEMBER_NOT_EMPTY; DEST_PLANE_NORM_LT; BETWEEN_NORM_LT], case_hyp2, case_hyp4, hyp, hyp2;
          qed by MATCH_MP_TAC MONO_EXISTS, sufficient5;
          ((exists a.
                forall x y.
                    (exists x'. x = dest_plane x' /\ x' IN X) /\
                    (exists x. y = dest_plane x /\ x IN Y)
                    ==> between x (a,y))
           ==> (exists b.
                    forall x y.
                        (exists x'. x = dest_plane x' /\ x' IN X) /\
                        (exists x. y = dest_plane x /\ x IN Y)
                        ==> between b (x,y)))
          ==> (exists b.
                   norm b < &1 /\
                   (forall x y.
                        x IN X /\ y IN Y
                        ==> between b (dest_plane x,dest_plane y))) [sufficient4] by ANTS_TAC, case_hyp2, case_hyp4, hyp, hyp2, first, second;
          ((exists a.
                forall x y.
                    x IN IMAGE dest_plane X /\ y IN IMAGE dest_plane Y
                    ==> between x (a,y))
           ==> (exists b.
                    forall x y.
                        x IN IMAGE dest_plane X /\ y IN IMAGE dest_plane Y
                        ==> between b (x,y)))
          ==> (exists b.
                   norm b < &1 /\
                   (forall x y.
                        x IN X /\ y IN Y
                        ==> between b (dest_plane x,dest_plane y))) [sufficient3] by REWRITE_TAC [IN_IMAGE], sufficient4;
        qed by MP_TAC
          (ISPECL [`IMAGE dest_plane X`; `IMAGE dest_plane Y`]
             TARSKI_AXIOM_11_EUCLIDEAN), case_hyp2, case_hyp4, hyp, hyp2, sufficient3;
      end;
      (exists a.
           norm a < &1 /\
           (forall x y.
                x IN X /\ y IN Y ==> between (dest_plane x) (a,dest_plane y)))
      ==> (exists b.
               norm b < &1 /\
               (forall x y.
                    x IN X /\ y IN Y
                    ==> between b (dest_plane x,dest_plane y))) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `a:real^2` STRIP_ASSUME_TAC), case_hyp2, case_hyp4, sufficient2;
    qed by REWRITE_TAC [pbetween; EXISTS_DEST_PLANE], sufficient;
  end;
end;
|miz}));;
